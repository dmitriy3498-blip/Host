

import asyncio
import hashlib
import html
import platform
import logging
import os
import re
import shlex
import shutil
import subprocess
import zipfile
from pathlib import Path
import sqlite3
from typing import Dict, List, Optional

import random
import string

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.filters import Command
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.types import (
    CallbackQuery,
    Message,
    InlineKeyboardMarkup,
    InlineKeyboardButton,
    FSInputFile,
)
from aiogram.exceptions import TelegramBadRequest

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s %(levelname)s %(message)s",
)
logger = logging.getLogger(__name__)

# ── Конфигурация ───────────────────────────────────
TOKEN = os.environ["A"]

BASE_DIR = Path("user_dirs").absolute()
DB_FILE = "users.db"

DOCKER_IMAGE = os.environ.get("USER_IMAGE", "python:3.12-slim")
DOCKER_STATIC_VERSION = os.environ.get("DOCKER_VERSION", "27.3.1")
CONTAINER_MEM = os.environ.get("USER_MEM", "256m")
CONTAINER_CPUS = os.environ.get("USER_CPUS", "0.5")
CONTAINER_PIDS = int(os.environ.get("USER_PIDS", "128"))

MAX_PROCESSES = 1                      # одновременно запущенных скриптов на юзера
MAX_FILE_STORAGE = 100 * 1024 * 1024   # лимит пользовательских файлов
MAX_LIB_STORAGE = 500 * 1024 * 1024    # лимит на установленные библиотеки
CAPTCHA_LENGTH = 8
PROTECTED_LIBS = {"pip", "setuptools", "wheel", "packaging"}

LIBS_MOUNT = "/data/.libs"

PKG_RE = re.compile(
    r"[A-Za-z0-9][A-Za-z0-9._+\-]*(\[[A-Za-z0-9,._\-]+\])?"
    r"([<>=!~]=?[0-9A-Za-z._*+\-]+)*"
)


def human_size(n: float) -> str:
    for unit in ("Б", "КБ", "МБ", "ГБ"):
        if n < 1024:
            return f"{n:.0f} {unit}"
        n /= 1024
    return f"{n:.0f} ТБ"


MAX_FILE_STORAGE_H = human_size(MAX_FILE_STORAGE)
MAX_LIB_STORAGE_H = human_size(MAX_LIB_STORAGE)

# ── База данных ────────────────────────────────
conn = sqlite3.connect(DB_FILE, check_same_thread=False)
conn.execute("PRAGMA journal_mode=WAL")
cursor = conn.cursor()
cursor.execute(
    """
    CREATE TABLE IF NOT EXISTS users (
        user_id INTEGER PRIMARY KEY,
        verified INTEGER NOT NULL DEFAULT 0
    )
    """
)
cursor.execute(
    """
    CREATE TABLE IF NOT EXISTS processes (
        user_id INTEGER,
        container TEXT,
        script_name TEXT,
        PRIMARY KEY (user_id, script_name)
    )
    """
)
conn.commit()


class Form(StatesGroup):
    captcha = State()
    upload_file = State()
    create_folder = State()
    install_lib = State()


_file_cache: Dict[int, List[str]] = {}
_lib_cache: Dict[int, List[str]] = {}
_run_cache: Dict[int, List[str]] = {}


# ── Каталоги ────────────────────────────────
def get_user_dir(user_id: int) -> Path:
    d = BASE_DIR / str(user_id)
    d.mkdir(parents=True, exist_ok=True)
    return d.absolute()


def get_logs_dir(user_id: int) -> Path:
    d = get_user_dir(user_id) / "logs"
    d.mkdir(parents=True, exist_ok=True)
    return d.absolute()


def get_libs_dir(user_id: int) -> Path:
    d = get_user_dir(user_id) / ".libs"
    d.mkdir(parents=True, exist_ok=True)
    return d.absolute()


RESERVED_TOP = (".libs", "logs")


def resolve_in(base: Path, rel: str) -> Optional[Path]:
    base = base.resolve()
    try:
        target = (base / rel).resolve()
    except Exception:
        return None
    if target == base or str(target).startswith(str(base) + os.sep):
        return target
    return None


def _is_reserved(user_dir: Path, path: Path) -> bool:
    try:
        return path.relative_to(user_dir).parts[0] in RESERVED_TOP
    except (ValueError, IndexError):
        return False


def dir_size(path: Path) -> int:
    total = 0
    if not path.exists():
        return 0
    for p in path.rglob("*"):
        try:
            if p.is_file() and not p.is_symlink():
                total += p.stat().st_size
        except OSError:
            pass
    return total


def get_files_size(user_id: int) -> int:
    fd = get_user_dir(user_id)
    total = 0
    for p in fd.rglob("*"):
        try:
            if p.is_file() and not p.is_symlink() and not _is_reserved(fd, p):
                total += p.stat().st_size
        except OSError:
            pass
    return total


def get_libs_size(user_id: int) -> int:
    return dir_size(get_libs_dir(user_id))


def list_files(user_id: int) -> List[str]:
    fd = get_user_dir(user_id)
    out = []
    for p in fd.rglob("*"):
        if p.is_file() and not _is_reserved(fd, p):
            out.append(str(p.relative_to(fd)))
    return sorted(out)


def delete_file(user_id: int, rel_path: str) -> None:
    fd = get_user_dir(user_id)
    t = resolve_in(fd, rel_path)
    if t and t.is_file() and not _is_reserved(fd, t):
        t.unlink(missing_ok=True)


def delete_all_user_files(user_id: int) -> None:
    fd = get_user_dir(user_id)
    for item in fd.iterdir():
        if item.name in RESERVED_TOP:
            continue
        if item.is_dir():
            shutil.rmtree(item, ignore_errors=True)
        else:
            item.unlink(missing_ok=True)


# ── Процессы (DB) ───────────────────────────
def get_running_processes(user_id: int) -> Dict[str, str]:
    cursor.execute(
        "SELECT script_name, container FROM processes WHERE user_id = ?",
        (user_id,),
    )
    return {row[0]: row[1] for row in cursor.fetchall()}


def add_process(user_id: int, script_name: str, container: str) -> None:
    cursor.execute(
        "INSERT OR REPLACE INTO processes (user_id, container, script_name) "
        "VALUES (?,?,?)",
        (user_id, container, script_name),
    )
    conn.commit()


def remove_process(user_id: int, script_name: str) -> None:
    cursor.execute(
        "DELETE FROM processes WHERE user_id = ? AND script_name = ?",
        (user_id, script_name),
    )
    conn.commit()


def sanitize_filename(name: str) -> str:
    return re.sub(r'[\\/:*?"<>|]', "_", name)


def container_name(user_id: int, script_name: str) -> str:
    h = hashlib.sha1(script_name.encode("utf-8")).hexdigest()[:12]
    return f"us_{user_id}_{h}"


def is_verified(user_id: int) -> bool:
    cursor.execute("SELECT verified FROM users WHERE user_id = ?", (user_id,))
    row = cursor.fetchone()
    return bool(row and row[0])


def set_verified(user_id: int) -> None:
    cursor.execute(
        "INSERT INTO users (user_id, verified) VALUES (?, 1) "
        "ON CONFLICT(user_id) DO UPDATE SET verified = 1",
        (user_id,),
    )
    conn.commit()


def _pkg_base(name: str) -> str:
    return re.split(r"[<>=!~\[]", name, 1)[0].strip()


def _norm(name: str) -> str:
    return re.sub(r"[-_.]+", "-", _pkg_base(name)).lower()


def _valid_pkg(name: str) -> bool:
    if not name or name[0] == "-":
        return False
    return PKG_RE.fullmatch(name) is not None


# ── Docker ──────────────────────────────────
async def _docker(*args: str) -> tuple:
    proc = await asyncio.create_subprocess_exec(
        "docker", *args,
        stdout=asyncio.subprocess.PIPE,
        stderr=asyncio.subprocess.STDOUT,
    )
    out, _ = await proc.communicate()
    return proc.returncode, out.decode(errors="replace")


def _install_docker_blocking() -> None:
    """Скачивает статические бинарники Docker (docker + dockerd + containerd +
    runc и пр.) и кладёт их в /usr/local/bin. Выполняется в отдельном
    потоке (блокирующий ввод/вывод).
    """
    import tarfile
    import tempfile
    import urllib.request

    arch_map = {
        "x86_64": "x86_64",
        "amd64": "x86_64",
        "aarch64": "aarch64",
        "arm64": "aarch64",
        "armv7l": "armhf",
    }
    machine = platform.machine().lower()
    darch = arch_map.get(machine, "x86_64")
    url = (
        "https://download.docker.com/linux/static/stable/"
        f"{darch}/docker-{DOCKER_STATIC_VERSION}.tgz"
    )
    logger.info("Скачивание Docker из %s", url)
    with tempfile.TemporaryDirectory() as tmp:
        tgz = os.path.join(tmp, "docker.tgz")
        urllib.request.urlretrieve(url, tgz)
        with tarfile.open(tgz) as tf:
            tf.extractall(tmp)
        src_dir = os.path.join(tmp, "docker")
        dest = "/usr/local/bin"
        os.makedirs(dest, exist_ok=True)
        for fname in os.listdir(src_dir):
            src = os.path.join(src_dir, fname)
            dst = os.path.join(dest, fname)
            shutil.copy2(src, dst)
            os.chmod(dst, 0o755)
    logger.info("Docker установлен в %s", "/usr/local/bin")


async def install_docker() -> None:
    await asyncio.to_thread(_install_docker_blocking)


async def ensure_docker() -> None:
    # Если CLI нет — скачиваем Docker-in-Docker самостоятельно.
    if not shutil.which("docker") or not shutil.which("dockerd"):
        logger.info("docker CLI не найден — устанавливаю...")
        try:
            await install_docker()
        except Exception as e:  # noqa: BLE001
            raise RuntimeError(f"Не удалось скачать Docker: {e}") from e
    docker_bin = shutil.which("docker")
    dockerd_bin = shutil.which("dockerd")
    if not docker_bin or not dockerd_bin:
        raise RuntimeError("docker CLI не установлен")

    started = False
    for _ in range(60):
        rc, _out = await _docker("info")
        if rc == 0:
            break
        if not started:
            logger.info("Запуск dockerd (Docker-in-Docker)...")
            try:
                os.makedirs("/var/log", exist_ok=True)
                subprocess.Popen(
                    [dockerd_bin, "--host=unix:///var/run/docker.sock"],
                    stdout=open("/tmp/dockerd.log", "ab"),
                    stderr=subprocess.STDOUT,
                )
            except Exception as e:  # noqa: BLE001
                logger.warning("Не удалось запустить dockerd: %s", e)
            started = True
        await asyncio.sleep(2)
    else:
        raise RuntimeError(
            "Docker daemon недоступен (запускайте контейнер с --privileged)"
        )
    logger.info("Скачивание базового образа %s...", DOCKER_IMAGE)
    rc, out = await _docker("pull", DOCKER_IMAGE)
    if rc != 0:
        logger.warning("Не удалось скачать образ: %s", out[:500])


async def prune_dead(user_id: int) -> None:
    rc, out = await _docker("ps", "--format", "{{.Names}}")
    alive = set(out.split()) if rc == 0 else set()
    for script, cname in list(get_running_processes(user_id).items()):
        if cname not in alive:
            remove_process(user_id, script)


async def reconcile_all() -> None:
    rc, out = await _docker("ps", "--format", "{{.Names}}")
    alive = set(out.split()) if rc == 0 else set()
    cursor.execute("SELECT user_id, script_name, container FROM processes")
    for uid, script, cname in cursor.fetchall():
        if cname not in alive:
            remove_process(uid, script)


async def run_script(user_id: int, script_name: str) -> bool:
    await prune_dead(user_id)
    processes = get_running_processes(user_id)
    if len(processes) >= MAX_PROCESSES:
        return False
    if script_name in processes:
        return False

    user_dir = get_user_dir(user_id)
    script_path = resolve_in(user_dir, script_name)
    if (
        not script_path
        or not script_path.is_file()
        or script_path.suffix.lower() != ".py"
        or _is_reserved(user_dir, script_path)
    ):
        return False

    rel = str(script_path.relative_to(user_dir))
    get_logs_dir(user_id)
    get_libs_dir(user_id)
    safe_log = f"logs/{sanitize_filename(script_name)}.log"
    cname = container_name(user_id, script_name)

    # Удаляем возможный старый контейнер с таким же именем
    await _docker("rm", "-f", cname)

    inner_cmd = (
        f"python {shlex.quote(rel)} > {shlex.quote(safe_log)} 2>&1"
    )
    rc, out = await _docker(
        "run", "-d", "--name", cname,
        "--restart", "unless-stopped",
        "--memory", CONTAINER_MEM, "--memory-swap", CONTAINER_MEM,
        "--cpus", CONTAINER_CPUS, "--pids-limit", str(CONTAINER_PIDS),
        "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
        "--tmpfs", "/tmp:size=64m",
        "-e", f"PYTHONPATH={LIBS_MOUNT}",
        "-e", "PYTHONDONTWRITEBYTECODE=1",
        "-e", "HOME=/data",
        "-v", f"{user_dir}:/data",
        "-w", "/data",
        DOCKER_IMAGE,
        "sh", "-c", inner_cmd,
    )
    if rc != 0:
        logger.error("docker run failed (%s): %s", cname, out[:500])
        return False
    add_process(user_id, script_name, cname)
    return True


async def stop_script(user_id: int, script_name: str) -> None:
    processes = get_running_processes(user_id)
    cname = processes.get(script_name) or container_name(user_id, script_name)
    await _docker("rm", "-f", cname)
    remove_process(user_id, script_name)


async def stop_all_scripts(user_id: int) -> None:
    for script_name in list(get_running_processes(user_id)):
        await stop_script(user_id, script_name)


# ── Библиотеки (pip --target в контейнере) ──────────
async def install_library(user_id: int, lib_name: str, bot: Bot) -> None:
    lib_name = lib_name.strip()
    if not _valid_pkg(lib_name):
        await bot.send_message(user_id, "<b>❌ Недопустимое имя пакета.</b>")
        return
    user_dir = get_user_dir(user_id)
    get_libs_dir(user_id)
    try:
        rc, out = await _docker(
            "run", "--rm", "--network", "bridge",
            "--memory", CONTAINER_MEM, "--cpus", CONTAINER_CPUS,
            "-v", f"{user_dir}:/data", "-w", "/data",
            DOCKER_IMAGE,
            "pip", "install", "--no-cache-dir", "--target", LIBS_MOUNT, lib_name,
        )
        if rc != 0:
            await bot.send_message(
                user_id,
                f"<b>❌ Ошибка установки {html.escape(lib_name)}</b>\n"
                f"{html.escape(out[-2000:])}",
            )
            return
        if get_libs_size(user_id) > MAX_LIB_STORAGE:
            delete_library_sync(user_id, _pkg_base(lib_name))
            await bot.send_message(
                user_id,
                f"<b>⚠️ Лимит {MAX_LIB_STORAGE_H} превышен после установки "
                f"{html.escape(lib_name)}. Пакет удалён.</b>",
            )
            return
        await bot.send_message(
            user_id, f"<b>✅ Установлено: {html.escape(lib_name)}</b>"
        )
    except Exception as e:  # noqa: BLE001
        await bot.send_message(user_id, f"<b>❌ Ошибка: {html.escape(str(e))}</b>")


def list_libraries_sync(user_id: int) -> List[str]:
    libs_dir = get_libs_dir(user_id)
    names = {}
    for di in libs_dir.glob("*.dist-info"):
        stem = di.name[: -len(".dist-info")]
        name = stem.rpartition("-")[0] or stem
        display = name.replace("_", "-")
        if display.lower() in PROTECTED_LIBS:
            continue
        names[display.lower()] = display
    return sorted(names.values())


async def list_libraries(user_id: int) -> List[str]:
    return list_libraries_sync(user_id)


def delete_library_sync(user_id: int, lib_name: str) -> bool:
    libs_dir = get_libs_dir(user_id).resolve()
    if not libs_dir.is_dir():
        return False
    target = _norm(lib_name)
    removed = False
    for di in list(libs_dir.glob("*.dist-info")):
        stem = di.name[: -len(".dist-info")]
        name = stem.rpartition("-")[0] or stem
        if _norm(name) != target:
            continue
        record = di / "RECORD"
        if record.exists():
            try:
                lines = record.read_text(errors="replace").splitlines()
            except OSError:
                lines = []
            for line in lines:
                rel = line.split(",")[0].strip()
                if not rel:
                    continue
                fp = (libs_dir / rel).resolve()
                if str(fp).startswith(str(libs_dir) + os.sep):
                    try:
                        if fp.is_file() or fp.is_symlink():
                            fp.unlink()
                    except OSError:
                        pass
        shutil.rmtree(di, ignore_errors=True)
        removed = True
    # чистим оставшиеся пустые каталоги
    for d in sorted(libs_dir.rglob("*"), reverse=True):
        if d.is_dir():
            try:
                d.rmdir()
            except OSError:
                pass
    return removed


async def delete_library(user_id: int, lib_name: str) -> None:
    base = _pkg_base(lib_name)
    if base.lower() in PROTECTED_LIBS:
        raise ValueError("Защищённая библиотека")
    if not _valid_pkg(base):
        raise ValueError("Недопустимое имя библиотеки")
    if not delete_library_sync(user_id, base):
        raise RuntimeError("Библиотека не найдена")


# ── ZIP ────────────────────────────────────
async def handle_zip_upload(user_id: int, zip_path: Path, target_dir: Path) -> bool:
    target_dir = target_dir.resolve()
    temp = BASE_DIR / f"tmp_unzip_{user_id}"
    try:
        if temp.exists():
            shutil.rmtree(temp, ignore_errors=True)
        temp.mkdir(parents=True, exist_ok=True)
        temp_r = temp.resolve()
        with zipfile.ZipFile(zip_path) as z:
            for member in z.namelist():
                dest = (temp_r / member).resolve()
                if dest != temp_r and not str(dest).startswith(str(temp_r) + os.sep):
                    return False
            z.extractall(temp_r)
        added = dir_size(temp_r)
        if get_files_size(user_id) + added > MAX_FILE_STORAGE:
            return False
        for item in temp_r.iterdir():
            if item.name in RESERVED_TOP:
                continue
            dst = target_dir / item.name
            if item.is_dir():
                shutil.copytree(item, dst, dirs_exist_ok=True)
            else:
                shutil.copy2(item, dst)
        return True
    finally:
        shutil.rmtree(temp, ignore_errors=True)
        zip_path.unlink(missing_ok=True)


# ── Капча ─────────────────────────────────
def generate_captcha_text(length: int = CAPTCHA_LENGTH) -> str:
    return "".join(random.choices(string.ascii_letters + string.digits, k=length))


def generate_captcha_image(text: str, user_id: int) -> Path:
    w = len(text) * 50
    h = 100
    fig, ax = plt.subplots(figsize=(w / 100, h / 100))
    ax.set_axis_off()
    ax.imshow(np.ones((h, w, 3)) * 0.95)
    for i, c in enumerate(text):
        x = i * 50 + 25 + random.uniform(-12, 12)
        y = 50 + random.uniform(-25, 25)
        ax.text(
            x, y, c,
            fontsize=36 + random.randint(-8, 8),
            rotation=random.randint(-40, 40),
            ha="center", va="center",
        )
    BASE_DIR.mkdir(parents=True, exist_ok=True)
    path = BASE_DIR / f"cap_{user_id}.png"
    fig.savefig(path, bbox_inches="tight", pad_inches=0, dpi=100)
    plt.close(fig)
    return path


# ── Клавиатуры ────────────────────────────
def main_menu() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="📁 Файлы", callback_data="menu:files"),
            InlineKeyboardButton(text="🚀 Скрипты", callback_data="menu:scripts"),
        ],
        [InlineKeyboardButton(text="📚 Библиотеки", callback_data="menu:libs")],
    ])


def files_menu_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="📤 Загрузить файл", callback_data="files:upload"),
            InlineKeyboardButton(text="📂 Создать папку", callback_data="files:mkdir"),
        ],
        [
            InlineKeyboardButton(text="📋 Список файлов", callback_data="files:list"),
            InlineKeyboardButton(text="🗑 Удалить все", callback_data="files:delall"),
        ],
        [InlineKeyboardButton(text="🏠 В главное меню", callback_data="menu:main")],
    ])


def scripts_menu_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🚀 Запущенные скрипты", callback_data="scripts:running")],
        [InlineKeyboardButton(text="🏠 В главное меню", callback_data="menu:main")],
    ])


def libraries_menu_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="📥 Установить", callback_data="libs:install"),
            InlineKeyboardButton(text="📋 Список", callback_data="libs:list"),
        ],
        [InlineKeyboardButton(text="🏠 В главное меню", callback_data="menu:main")],
    ])


WELCOME = (
    "<b>🌟 Добро пожаловать в бот-хостинг!</b>\n\n"
    "Загружайте .py скрипты — каждый запускается в отдельном Docker-контейнере."
)


async def safe_edit(msg: Message, text: str, kb=None) -> None:
    try:
        await msg.edit_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    except TelegramBadRequest as e:
        if "not modified" not in str(e):
            raise


async def require_verified(c: CallbackQuery) -> bool:
    if not is_verified(c.from_user.id):
        await c.answer("❌ Сначала пройдите проверку: /start", show_alert=True)
        return False
    return True


def _cached(cache: Dict[int, List[str]], user_id: int, data: str) -> Optional[str]:
    try:
        idx = int(data.rsplit(":", 1)[1])
    except (ValueError, IndexError):
        return None
    items = cache.get(user_id, [])
    if 0 <= idx < len(items):
        return items[idx]
    return None


# ── Хендлеры ──────────────────────────────
router = Router()


@router.message(Command("start"))
async def cmd_start(m: Message, state: FSMContext):
    user_id = m.from_user.id
    cursor.execute("SELECT 1 FROM users WHERE user_id = ?", (user_id,))
    is_new = cursor.fetchone() is None
    cursor.execute(
        "INSERT OR IGNORE INTO users (user_id, verified) VALUES (?, 0)",
        (user_id,),
    )
    conn.commit()

    if is_new:
        await m.answer("<b>Сервер создаётся, ждите...</b>")

    get_user_dir(user_id)
    get_libs_dir(user_id)
    get_logs_dir(user_id)

    if is_verified(user_id):
        await m.answer(WELCOME, reply_markup=main_menu())
        return

    cap_text = generate_captcha_text()
    await state.set_state(Form.captcha)
    await state.update_data(captcha=cap_text)
    path = generate_captcha_image(cap_text, user_id)
    try:
        await m.answer_photo(
            FSInputFile(path),
            caption="<b>Введите текст с картинки:</b>",
            parse_mode=ParseMode.HTML,
        )
    finally:
        try:
            os.remove(path)
        except OSError:
            pass


@router.message(Form.captcha)
async def check_captcha(m: Message, state: FSMContext):
    data = await state.get_data()
    if (m.text or "").strip().lower() == data.get("captcha", "").lower():
        set_verified(m.from_user.id)
        await state.clear()
        await m.answer(WELCOME, reply_markup=main_menu())
    else:
        await m.answer("<b>❌ Неправильно. Попробуйте снова.</b>")


@router.callback_query(F.data == "menu:main")
async def cb_back_main(c: CallbackQuery):
    if not await require_verified(c):
        return
    await safe_edit(c.message, "<b>🌟 Главное меню</b>", main_menu())
    await c.answer()


# ─── Файлы ───────────────────────────────
@router.callback_query(F.data == "menu:files")
async def cb_files(c: CallbackQuery):
    if not await require_verified(c):
        return
    await safe_edit(c.message, "<b>📁 Управление файлами</b>", files_menu_kb())
    await c.answer()


@router.callback_query(F.data == "files:upload")
async def cb_upload(c: CallbackQuery, state: FSMContext):
    if not await require_verified(c):
        return
    await c.message.answer(
        f"<b>📤 Отправьте файл или ZIP-архив (лимит {MAX_FILE_STORAGE_H})</b>"
    )
    await state.set_state(Form.upload_file)
    await c.answer()


@router.message(Form.upload_file, F.document)
async def handle_upload(m: Message, state: FSMContext):
    user_id = m.from_user.id
    if not is_verified(user_id):
        await m.answer("<b>❌ Сначала пройдите проверку: /start</b>")
        await state.clear()
        return
    doc = m.document
    safe_name = sanitize_filename(os.path.basename(doc.file_name or "file"))
    temp = BASE_DIR / f"tmp_{user_id}_{safe_name}"
    try:
        file_info = await m.bot.get_file(doc.file_id)
        await m.bot.download(file_info, temp)
        size = temp.stat().st_size
        if get_files_size(user_id) + size > MAX_FILE_STORAGE:
            await m.answer(f"<b>❌ Лимит хранилища {MAX_FILE_STORAGE_H} превышен!</b>")
            return
        user_dir = get_user_dir(user_id)
        if doc.file_name and doc.file_name.lower().endswith(".zip"):
            if await handle_zip_upload(user_id, temp, user_dir):
                await m.answer("<b>✅ ZIP-архив успешно распакован!</b>")
            else:
                await m.answer(
                    f"<b>❌ Не удалось распаковать (лимит {MAX_FILE_STORAGE_H} "
                    "или небезопасный архив)!</b>"
                )
        else:
            target = user_dir / (safe_name or "unnamed_file")
            shutil.move(str(temp), str(target))
            await m.answer("<b>✅ Файл успешно загружен!</b>")
    except Exception as e:  # noqa: BLE001
        await m.answer(f"<b>❌ Ошибка загрузки:</b> {html.escape(str(e))[:1000]}")
    finally:
        Path(temp).unlink(missing_ok=True)
        await state.clear()


@router.callback_query(F.data == "files:mkdir")
async def cb_create_folder(c: CallbackQuery, state: FSMContext):
    if not await require_verified(c):
        return
    await c.message.answer("<b>📂 Введите имя папки (можно folder/subfolder):</b>")
    await state.set_state(Form.create_folder)
    await c.answer()


@router.message(Form.create_folder)
async def handle_create_folder(m: Message, state: FSMContext):
    user_id = m.from_user.id
    if not is_verified(user_id):
        await m.answer("<b>❌ Сначала пройдите проверку: /start</b>")
        await state.clear()
        return
    folder_name = (m.text or "").strip()
    new_dir = resolve_in(get_user_dir(user_id), folder_name)
    if not folder_name or new_dir is None or new_dir.name in RESERVED_TOP:
        await m.answer("<b>❌ Недопустимое имя папки.</b>")
        await state.clear()
        return
    try:
        new_dir.mkdir(parents=True, exist_ok=True)
        await m.answer(f"<b>✅ Папка '{html.escape(folder_name)}' создана!</b>")
    except Exception as e:  # noqa: BLE001
        await m.answer(f"<b>❌ Ошибка создания папки:</b> {html.escape(str(e))}")
    await state.clear()


@router.callback_query(F.data == "files:list")
async def cb_list_files(c: CallbackQuery):
    if not await require_verified(c):
        return
    user_id = c.from_user.id
    files = list_files(user_id)
    _file_cache[user_id] = files
    if not files:
        await safe_edit(c.message, "<b>📁 У вас нет файлов.</b>", files_menu_kb())
        await c.answer("Нет файлов.")
        return
    kb = []
    for i, f in enumerate(files):
        row = [InlineKeyboardButton(text=f"📄 {f}"[:60], callback_data=f"file:view:{i}")]
        if f.lower().endswith(".py"):
            row.append(InlineKeyboardButton(text="🚀", callback_data=f"file:run:{i}"))
        row.append(InlineKeyboardButton(text="🗑", callback_data=f"file:del:{i}"))
        kb.append(row)
    kb.append([InlineKeyboardButton(text="🔙 Назад", callback_data="menu:files")])
    await safe_edit(
        c.message, "<b>📋 Ваш список файлов:</b>",
        InlineKeyboardMarkup(inline_keyboard=kb),
    )
    await c.answer()


@router.callback_query(F.data.startswith("file:view:"))
async def cb_view_file(c: CallbackQuery):
    if not await require_verified(c):
        return
    user_id = c.from_user.id
    name = _cached(_file_cache, user_id, c.data)
    if not name:
        await c.answer("❌ Список устарел, откройте заново.", show_alert=True)
        return
    path = resolve_in(get_user_dir(user_id), name)
    if path and path.is_file():
        await c.message.answer_document(FSInputFile(path))
    else:
        await c.answer("❌ Файл не найден!", show_alert=True)
    await c.answer()


@router.callback_query(F.data.startswith("file:run:"))
async def cb_run_script(c: CallbackQuery):
    if not await require_verified(c):
        return
    user_id = c.from_user.id
    name = _cached(_file_cache, user_id, c.data)
    if not name:
        await c.answer("❌ Список устарел.", show_alert=True)
        return
    await c.answer("⏳ Запуск...")
    if await run_script(user_id, name):
        await c.message.answer(f"<b>✅ Скрипт '{html.escape(name)}' запущен!</b>")
    else:
        await c.message.answer("<b>❌ Не удалось запустить скрипт!</b>")


@router.callback_query(F.data.startswith("file:del:"))
async def cb_delete_file(c: CallbackQuery):
    if not await require_verified(c):
        return
    user_id = c.from_user.id
    name = _cached(_file_cache, user_id, c.data)
    if not name:
        await c.answer("❌ Список устарел.", show_alert=True)
        return
    delete_file(user_id, name)
    await c.answer(f"✅ Файл '{name}' удалён!")
    await cb_list_files(c)


@router.callback_query(F.data == "files:delall")
async def cb_delete_all_files(c: CallbackQuery):
    if not await require_verified(c):
        return
    delete_all_user_files(c.from_user.id)
    await c.answer("✅ Вс�� файлы удалены!")
    await cb_files(c)


# ─── Скрипты ────────────────────────────
@router.callback_query(F.data == "menu:scripts")
async def cb_scripts(c: CallbackQuery):
    if not await require_verified(c):
        return
    await safe_edit(c.message, "<b>🚀 Управление скриптами</b>", scripts_menu_kb())
    await c.answer()


@router.callback_query(F.data == "scripts:running")
async def cb_running_scripts(c: CallbackQuery):
    if not await require_verified(c):
        return
    user_id = c.from_user.id
    await prune_dead(user_id)
    names = list(get_running_processes(user_id))
    _run_cache[user_id] = names
    if not names:
        await safe_edit(c.message, "<b>🚀 Нет запущенных скриптов.</b>", scripts_menu_kb())
        await c.answer("Нет запущенных скриптов.")
        return
    kb = []
    for i, script in enumerate(names):
        kb.append([
            InlineKeyboardButton(text=f"🛑 {script}"[:55], callback_data=f"script:stop:{i}"),
            InlineKeyboardButton(text="📜 Логи", callback_data=f"script:log:{i}"),
        ])
    kb.append([InlineKeyboardButton(text="🔙 Назад", callback_data="menu:scripts")])
    await safe_edit(
        c.message, "<b>🚀 Запущенные скрипты:</b>",
        InlineKeyboardMarkup(inline_keyboard=kb),
    )
    await c.answer()


@router.callback_query(F.data.startswith("script:stop:"))
async def cb_stop_script(c: CallbackQuery):
    if not await require_verified(c):
        return
    user_id = c.from_user.id
    script = _cached(_run_cache, user_id, c.data)
    if not script:
        await c.answer("❌ Список устарел.", show_alert=True)
        return
    await stop_script(user_id, script)
    await c.answer(f"✅ Скрипт '{script}' остановлен!")
    await cb_running_scripts(c)


@router.callback_query(F.data.startswith("script:log:"))
async def cb_view_log(c: CallbackQuery):
    if not await require_verified(c):
        return
    user_id = c.from_user.id
    script = _cached(_run_cache, user_id, c.data)
    if not script:
        await c.answer("❌ Список устарел.", show_alert=True)
        return
    log_path = get_logs_dir(user_id) / f"{sanitize_filename(script)}.log"
    if log_path.exists():
        with open(log_path, "r", encoding="utf-8", errors="replace") as f:
            content = f.read()
        if content:
            content = content[-3500:]
            await c.message.answer(
                f"<b>📜 Логи '{html.escape(script)}':</b>\n"
                f"<pre>{html.escape(content)}</pre>",
                parse_mode=ParseMode.HTML,
            )
        else:
            await c.message.answer(f"<b>📜 Логи '{html.escape(script)}' пусты.</b>")
    else:
        await c.answer("❌ Логи не найдены!", show_alert=True)
    await c.answer()


# ─── Библиотеки ──────────────────────────
@router.callback_query(F.data == "menu:libs")
async def cb_libraries(c: CallbackQuery):
    if not await require_verified(c):
        return
    await safe_edit(c.message, "<b>📚 Управление библиотеками</b>", libraries_menu_kb())
    await c.answer()


@router.callback_query(F.data == "libs:install")
async def cb_install_lib(c: CallbackQuery, state: FSMContext):
    if not await require_verified(c):
        return
    await c.message.answer(
        "<b>📥 Введите имя библиотеки (например: requests==2.31.0):</b>"
    )
    await state.set_state(Form.install_lib)
    await c.answer()


@router.message(Form.install_lib)
async def handle_install_lib(m: Message, state: FSMContext):
    user_id = m.from_user.id
    if not is_verified(user_id):
        await m.answer("<b>❌ Сначала пройдите проверку: /start</b>")
        await state.clear()
        return
    lib = (m.text or "").strip()
    await m.answer(f"<b>⏳ Установка '{html.escape(lib)}' начата...</b>")
    asyncio.create_task(install_library(user_id, lib, m.bot))
    await state.clear()


@router.callback_query(F.data == "libs:list")
async def cb_list_libs(c: CallbackQuery):
    if not await require_verified(c):
        return
    user_id = c.from_user.id
    libs = await list_libraries(user_id)
    _lib_cache[user_id] = libs
    if not libs:
        await safe_edit(c.message, "<b>📚 Нет установленных библиотек.</b>", libraries_menu_kb())
        await c.answer("Нет библиотек.")
        return
    kb = []
    for i, lib in enumerate(libs):
        kb.append([
            InlineKeyboardButton(text=f"📦 {lib}"[:55], callback_data=f"lib:noop:{i}"),
            InlineKeyboardButton(text="🗑 Удалить", callback_data=f"lib:del:{i}"),
        ])
    kb.append([InlineKeyboardButton(text="🔙 Назад", callback_data="menu:libs")])
    await safe_edit(
        c.message, "<b>📋 Установленные библиотеки:</b>",
        InlineKeyboardMarkup(inline_keyboard=kb),
    )
    await c.answer()


@router.callback_query(F.data.startswith("lib:del:"))
async def cb_delete_lib(c: CallbackQuery):
    if not await require_verified(c):
        return
    user_id = c.from_user.id
    lib = _cached(_lib_cache, user_id, c.data)
    if not lib:
        await c.answer("❌ Список устарел.", show_alert=True)
        return
    await c.answer("⏳ Удаляю...")
    try:
        await delete_library(user_id, lib)
        await c.message.answer(f"<b>✅ Библиотека '{html.escape(lib)}' удалена!</b>")
    except Exception as e:  # noqa: BLE001
        await c.message.answer(f"<b>❌ Ошибка удаления:</b> {html.escape(str(e))}")
    await cb_list_libs(c)


@router.callback_query(F.data.startswith("lib:noop:"))
async def cb_view_lib(c: CallbackQuery):
    await c.answer("Подробности недоступны.", show_alert=False)


# ── Запуск ───────────────────────────────
async def main():
    await ensure_docker()
    await reconcile_all()
    bot = Bot(token=TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
    dp = Dispatcher()
    dp.include_router(router)
    try:
        await dp.start_polling(bot)
    finally:
        await bot.session.close()


if __name__ == "__main__":
    asyncio.run(main())
