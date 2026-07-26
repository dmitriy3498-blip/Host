

import asyncio
import html
import logging
import os
import re
import shutil
import signal
import subprocess
import sys
import platform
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

import psutil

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

MAX_PROCESSES = 1                      # одновременно запущенных скриптов на юзера
MAX_FILE_STORAGE = 100 * 1024 * 1024   # лимит пользовательских файлов
MAX_VENV_STORAGE = 500 * 1024 * 1024   # лимит на установленные библиотеки
CAPTCHA_LENGTH = 8
PROTECTED_LIBS = {"pip", "setuptools", "wheel", "packaging"}

MEM_LIMIT_BYTES = 256 * 1024 * 1024    # RLIMIT_AS для скрипта
CPU_LIMIT_PERCENT = 90                 # мягкий лимит CPU (мониторинг)
NPROC_LIMIT = 64                       # макс процессов/потоков у скрипта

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
MAX_VENV_STORAGE_H = human_size(MAX_VENV_STORAGE)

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
        process_id INTEGER,
        script_name TEXT,
        PRIMARY KEY (user_id, script_name)
    )
    """
)
conn.commit()


# ── Состояния ───────────────────────────────
class Form(StatesGroup):
    captcha = State()
    upload_file = State()
    create_folder = State()
    install_lib = State()


# ── Кэши для индексных callback'ов ────────────────
_file_cache: Dict[int, List[str]] = {}
_lib_cache: Dict[int, List[str]] = {}
_run_cache: Dict[int, List[str]] = {}
_venv_locks: Dict[int, asyncio.Lock] = {}


# ── Каталоги ───────────────────────────────
def get_user_dir(user_id: int) -> Path:
    d = BASE_DIR / str(user_id)
    d.mkdir(parents=True, exist_ok=True)
    return d.absolute()


def get_files_dir(user_id: int) -> Path:
    d = get_user_dir(user_id) / "files"
    d.mkdir(parents=True, exist_ok=True)
    return d.absolute()


def get_venv_dir_path(user_id: int) -> Path:
    return (get_user_dir(user_id) / "venv").absolute()


def get_logs_dir(user_id: int) -> Path:
    d = get_user_dir(user_id) / "logs"
    d.mkdir(parents=True, exist_ok=True)
    return d.absolute()


def resolve_in(base: Path, rel: str) -> Optional[Path]:
    """Безопасно разрешает относительный путь внутри base."""
    base = base.resolve()
    try:
        target = (base / rel).resolve()
    except Exception:
        return None
    if target == base or str(target).startswith(str(base) + os.sep):
        return target
    return None


# ── venv ────────────────────────────────────
def get_python_path(venv_dir: Path) -> Optional[Path]:
    if platform.system() == "Windows":
        p = venv_dir / "Scripts" / "python.exe"
        return p if p.exists() else None
    for name in ("python", "python3"):
        p = venv_dir / "bin" / name
        if p.exists():
            return p
    return None


def get_pip_path(venv_dir: Path) -> Optional[Path]:
    if platform.system() == "Windows":
        p = venv_dir / "Scripts" / "pip.exe"
        return p if p.exists() else None
    for name in ("pip", "pip3"):
        p = venv_dir / "bin" / name
        if p.exists():
            return p
    return None


async def _pip_works(python_path: Path) -> bool:
    try:
        proc = await asyncio.create_subprocess_exec(
            str(python_path), "-m", "pip", "--version",
            stdout=asyncio.subprocess.DEVNULL,
            stderr=asyncio.subprocess.DEVNULL,
        )
        await proc.communicate()
        return proc.returncode == 0
    except Exception:  # noqa: BLE001
        return False


async def _ensure_pip(python_path: Path) -> bool:
    """Гарантирует наличие pip внутри venv.

    В slim-образах `python -m venv` часто создаёт окружение без pip.
    Сначала пробуем ensurepip, затем — запасной вариант через get-pip.py.
    Возвращает True, если `python -m pip` работает.
    """
    if await _pip_works(python_path):
        return True
    # 1) ensurepip
    try:
        proc = await asyncio.create_subprocess_exec(
            str(python_path), "-m", "ensurepip", "--upgrade",
            stdout=asyncio.subprocess.DEVNULL,
            stderr=asyncio.subprocess.DEVNULL,
        )
        await proc.communicate()
    except Exception:  # noqa: BLE001
        pass
    if await _pip_works(python_path):
        return True
    # 2) get-pip.py (если ensurepip недоступен)
    try:
        import tempfile
        import urllib.request

        tmp = tempfile.mkdtemp()
        getpip = os.path.join(tmp, "get-pip.py")
        await asyncio.to_thread(
            urllib.request.urlretrieve,
            "https://bootstrap.pypa.io/get-pip.py",
            getpip,
        )
        proc = await asyncio.create_subprocess_exec(
            str(python_path), getpip, "--no-warn-script-location",
            stdout=asyncio.subprocess.DEVNULL,
            stderr=asyncio.subprocess.DEVNULL,
        )
        await proc.communicate()
        shutil.rmtree(tmp, ignore_errors=True)
    except Exception:  # noqa: BLE001
        pass
    return await _pip_works(python_path)


async def ensure_venv(user_id: int) -> Path:
    venv_dir = get_venv_dir_path(user_id)
    lock = _venv_locks.setdefault(user_id, asyncio.Lock())
    async with lock:
        if get_python_path(venv_dir) is None:
            venv_dir.mkdir(parents=True, exist_ok=True)
            proc = await asyncio.create_subprocess_exec(
                sys.executable, "-m", "venv", str(venv_dir)
            )
            await proc.communicate()
            if proc.returncode != 0 or get_python_path(venv_dir) is None:
                raise RuntimeError("Не удалось создать виртуальное окружение")

            python_path = get_python_path(venv_dir)
            # Надёжно поднимаем pip внутри venv (в slim-образах
            # он может отсутствовать по умолчанию).
            if await _ensure_pip(python_path):
                # Обновляем pip ТОЛЬКО один раз — при создании venv.
                proc = await asyncio.create_subprocess_exec(
                    str(python_path), "-m", "pip", "install", "--upgrade",
                    "pip", "setuptools", "wheel",
                    stdout=asyncio.subprocess.DEVNULL,
                    stderr=asyncio.subprocess.DEVNULL,
                )
                await proc.communicate()
    return venv_dir


async def get_python_exec(user_id: int) -> str:
    venv_dir = await ensure_venv(user_id)
    path = get_python_path(venv_dir)
    if path is None:
        raise RuntimeError("Python не найден в venv")
    return str(path.absolute())


async def get_pip_exec(user_id: int) -> str:
    venv_dir = await ensure_venv(user_id)
    path = get_pip_path(venv_dir)
    if path is None:
        raise RuntimeError("pip не найден в venv")
    return str(path.absolute())


async def get_pip_cmd(user_id: int) -> List[str]:
    """Команда для запуска pip внутри venv пользователя.

    Использует `python -m pip`, что работает даже без bin/pip,
    если модуль pip установлен.
    """
    venv_dir = await ensure_venv(user_id)
    python_path = get_python_path(venv_dir)
    if python_path is None:
        raise RuntimeError("Python не найден в venv")
    if not await _ensure_pip(python_path):
        raise RuntimeError("Не удалось установить pip в venv")
    return [str(python_path.absolute()), "-m", "pip"]


# ── Размеры / файлы ───────────────────────────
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
    return dir_size(get_files_dir(user_id))


def get_venv_size(user_id: int) -> int:
    return dir_size(get_venv_dir_path(user_id))


def list_files(user_id: int) -> List[str]:
    fd = get_files_dir(user_id)
    return sorted(
        str(p.relative_to(fd))
        for p in fd.rglob("*")
        if p.is_file()
    )


def delete_file(user_id: int, rel_path: str) -> None:
    t = resolve_in(get_files_dir(user_id), rel_path)
    if t and t.is_file():
        t.unlink(missing_ok=True)


def delete_all_user_files(user_id: int) -> None:
    fd = get_files_dir(user_id)
    for item in fd.iterdir():
        if item.is_dir():
            shutil.rmtree(item, ignore_errors=True)
        else:
            item.unlink(missing_ok=True)


# ── Процессы ───────────────────────────────
def get_running_processes(user_id: int) -> Dict[str, int]:
    cursor.execute(
        "SELECT script_name, process_id FROM processes WHERE user_id = ?",
        (user_id,),
    )
    return {row[0]: row[1] for row in cursor.fetchall()}


def add_process(user_id: int, script_name: str, pid: int) -> None:
    cursor.execute(
        "INSERT OR REPLACE INTO processes (user_id, process_id, script_name) "
        "VALUES (?,?,?)",
        (user_id, pid, script_name),
    )
    conn.commit()


def remove_process(user_id: int, script_name: str) -> None:
    cursor.execute(
        "DELETE FROM processes WHERE user_id = ? AND script_name = ?",
        (user_id, script_name),
    )
    conn.commit()


def prune_dead_processes(user_id: int) -> None:
    """Удаляет из БД записи о процессах, которых уже нет в системе.

    Без этого «повисшая» строка (например после перезапуска бота или
    аварийного завершения скрипта) навсегда занимала бы слот
    MAX_PROCESSES и не давала запустить новый скрипт.
    """
    for name, pid in list(get_running_processes(user_id).items()):
        alive = False
        try:
            alive = psutil.pid_exists(pid) and (
                psutil.Process(pid).status() != psutil.STATUS_ZOMBIE
            )
        except Exception:  # noqa: BLE001
            alive = False
        if not alive:
            remove_process(user_id, name)


def sanitize_filename(name: str) -> str:
    return re.sub(r'[\\/:*?"<>|]', "_", name)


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


def _valid_pkg(name: str) -> bool:
    if not name or name[0] == "-":
        return False
    if any(ch in name for ch in " \t\n\r;&|`$<>()"):
        # разрешаем только < > в спецификаторах версий — см. regex ниже
        pass
    return PKG_RE.fullmatch(name) is not None


def _kill(pid: int) -> None:
    try:
        if platform.system() != "Windows":
            os.killpg(os.getpgid(pid), signal.SIGKILL)
        else:
            os.kill(pid, signal.SIGTERM)
    except OSError:
        try:
            os.kill(pid, 9)
        except OSError:
            pass


async def monitor_process(pid: int, user_id: int) -> None:
    try:
        p = psutil.Process(pid)
        p.cpu_percent(None)  # прайминг
        over = 0
        while psutil.pid_exists(pid):
            await asyncio.sleep(2)
            try:
                cpu = p.cpu_percent(None)
                mem = p.memory_info().rss
            except psutil.NoSuchProcess:
                break
            if mem > MEM_LIMIT_BYTES or cpu > CPU_LIMIT_PERCENT:
                over += 1
            else:
                over = 0
            if over >= 3:
                logger.warning(
                    "Process %s (user %s) exceeded limits: CPU %.0f%%, RAM %.1f MB",
                    pid, user_id, cpu, mem / 1024 / 1024,
                )
                _kill(pid)
                break
    except psutil.NoSuchProcess:
        pass
    except Exception as e:  # noqa: BLE001
        logger.error("Monitor error for %s: %s", pid, e)
    finally:
        procs = get_running_processes(user_id)
        name = next((s for s, pp in procs.items() if pp == pid), None)
        if name:
            remove_process(user_id, name)
            logger.info("Removed process %s for %s (%s)", pid, user_id, name)


# ── Песочница для пользовательских скриптов ──────────
WRAPPER_TEMPLATE = r'''
import os, sys, io, builtins, shutil, subprocess, runpy

ALLOWED = os.path.realpath(os.environ["ALLOWED_DIR"])
try:
    os.chdir(ALLOWED)
except Exception:
    pass

def _inside(path):
    try:
        rp = os.path.realpath(os.fspath(path))
    except Exception:
        return False
    return rp == ALLOWED or rp.startswith(ALLOWED + os.sep)

def _deny(path):
    raise PermissionError("Доступ запрещён вне рабочего каталога: %r" % (path,))

_real_open = builtins.open
def _safe_open(file, mode="r", *a, **k):
    if any(c in mode for c in ("w", "a", "x", "+")) and not _inside(file):
        _deny(file)
    return _real_open(file, mode, *a, **k)
builtins.open = _safe_open
io.open = _safe_open

def _guard(func, argcount=1):
    def wrapper(*args, **kwargs):
        for p in args[:argcount]:
            if isinstance(p, (str, bytes, os.PathLike)) and not _inside(p):
                _deny(p)
        return func(*args, **kwargs)
    return wrapper

for _n in ("remove", "unlink", "rmdir", "mkdir", "makedirs", "rename",
           "replace", "chmod", "chown", "truncate", "symlink", "link",
           "removedirs"):
    if hasattr(os, _n):
        setattr(os, _n, _guard(getattr(os, _n), 2))

_real_os_open = os.open
def _safe_os_open(path, flags, *a, **k):
    _wr = os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_APPEND | os.O_TRUNC
    if (flags & _wr) and not _inside(path):
        _deny(path)
    return _real_os_open(path, flags, *a, **k)
os.open = _safe_os_open

for _n in ("rmtree", "move", "copy", "copy2", "copytree", "copyfile"):
    if hasattr(shutil, _n):
        setattr(shutil, _n, _guard(getattr(shutil, _n), 2))

def _forbidden(*a, **k):
    raise PermissionError("Запуск внешних процессов запрещён")

for _n in ("call", "check_call", "check_output", "run", "Popen",
           "getoutput", "getstatusoutput"):
    if hasattr(subprocess, _n):
        setattr(subprocess, _n, _forbidden)

for _n in ("system", "popen", "execv", "execve", "execvp", "execvpe",
           "execl", "execle", "execlp", "spawnv", "spawnve", "spawnl",
           "spawnle", "spawnlp", "fork", "forkpty", "posix_spawn",
           "posix_spawnp", "forkpty"):
    if hasattr(os, _n):
        setattr(os, _n, _forbidden)

# Блокируем ctypes (обход всех ограничений через libc)
import importlib.abc
_BLOCKED = {"ctypes", "_ctypes"}
class _Blocker(importlib.abc.MetaPathFinder):
    def find_spec(self, fullname, path=None, target=None):
        if fullname.split(".")[0] in _BLOCKED:
            raise ImportError("Импорт модуля %r запрещён" % fullname)
        return None
sys.meta_path.insert(0, _Blocker())

_target = os.path.join(ALLOWED, __SCRIPT_BASE__)
runpy.run_path(_target, run_name="__main__")
'''


def _limits_preexec():
    import resource

    def apply():
        for res, val in (
            (getattr(resource, "RLIMIT_AS", None), MEM_LIMIT_BYTES),
            (getattr(resource, "RLIMIT_NPROC", None), NPROC_LIMIT),
            (getattr(resource, "RLIMIT_FSIZE", None), MAX_FILE_STORAGE),
        ):
            if res is not None:
                try:
                    resource.setrlimit(res, (val, val))
                except (ValueError, OSError):
                    pass
        try:
            os.setsid()
        except OSError:
            pass

    return apply


async def run_script(user_id: int, script_name: str) -> bool:
    prune_dead_processes(user_id)
    processes = get_running_processes(user_id)
    if len(processes) >= MAX_PROCESSES:
        return False
    if script_name in processes:
        return False

    files_dir = get_files_dir(user_id)
    script_path = resolve_in(files_dir, script_name)
    if (
        not script_path
        or not script_path.is_file()
        or script_path.suffix.lower() != ".py"
    ):
        return False

    try:
        python = await get_python_exec(user_id)
    except Exception as e:  # noqa: BLE001
        logger.error("venv error %s: %s", user_id, e)
        return False

    rel = str(script_path.relative_to(files_dir))
    log_path = get_logs_dir(user_id) / f"{sanitize_filename(script_name)}.log"
    wrapper_code = WRAPPER_TEMPLATE.replace("__SCRIPT_BASE__", repr(rel))

    venv_dir = get_venv_dir_path(user_id)
    bindir = "Scripts" if platform.system() == "Windows" else "bin"
    # Минимальное окружение — без токена бота и прочих секретов!
    env = {
        "PATH": os.pathsep.join(
            [str(venv_dir / bindir), "/usr/local/bin", "/usr/bin", "/bin"]
        ),
        "HOME": str(files_dir),
        "TMPDIR": str(files_dir),
        "ALLOWED_DIR": str(files_dir),
        "VIRTUAL_ENV": str(venv_dir),
        "PYTHONDONTWRITEBYTECODE": "1",
        "LANG": os.environ.get("LANG", "C.UTF-8"),
    }
    if platform.system() == "Windows":
        env["SYSTEMROOT"] = os.environ.get("SYSTEMROOT", "")

    preexec = _limits_preexec() if platform.system() != "Windows" else None

    try:
        f = open(log_path, "w", encoding="utf-8", errors="replace")
        proc = subprocess.Popen(
            [python, "-I", "-c", wrapper_code],
            cwd=str(files_dir),
            env=env,
            stdout=f,
            stderr=subprocess.STDOUT,
            preexec_fn=preexec,
            close_fds=True,
        )
        f.close()
        add_process(user_id, script_name, proc.pid)
        asyncio.create_task(monitor_process(proc.pid, user_id))
        return True
    except Exception as e:  # noqa: BLE001
        logger.error("run_script error %s %s: %s", user_id, script_name, e)
        return False


async def stop_script(user_id: int, script_name: str) -> None:
    processes = get_running_processes(user_id)
    pid = processes.get(script_name)
    if pid:
        _kill(pid)
    remove_process(user_id, script_name)


async def stop_all_scripts(user_id: int) -> None:
    for script_name in list(get_running_processes(user_id)):
        await stop_script(user_id, script_name)


async def restart_all_scripts() -> None:
    cursor.execute("SELECT DISTINCT user_id FROM processes")
    user_ids = [row[0] for row in cursor.fetchall()]
    for user_id in user_ids:
        for script_name in list(get_running_processes(user_id)):
            remove_process(user_id, script_name)  # ��истим старые PID
            try:
                if await run_script(user_id, script_name):
                    logger.info("Restarted %s for %s", script_name, user_id)
                else:
                    logger.warning(
                        "Failed to restart %s for %s", script_name, user_id
                    )
            except Exception as e:  # noqa: BLE001
                logger.warning("Restart error %s: %s", script_name, e)


# ── Библиотеки ──────────────────────────────
def _pkg_base(name: str) -> str:
    return re.split(r"[<>=!~\[]", name, 1)[0].strip()


async def install_library(user_id: int, lib_name: str, bot: Bot) -> None:
    lib_name = lib_name.strip()
    if not _valid_pkg(lib_name):
        await bot.send_message(
            user_id, "<b>❌ Недопустимое имя пакета.</b>"
        )
        return
    try:
        pip = await get_pip_cmd(user_id)
        proc = await asyncio.create_subprocess_exec(
            *pip, "install", "--no-input", "--no-cache-dir", lib_name,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE,
        )
        _, stderr = await proc.communicate()
        if proc.returncode != 0:
            err = stderr.decode(errors="replace")
            await bot.send_message(
                user_id,
                f"<b>❌ Ошибка установки {html.escape(lib_name)}</b>\n"
                f"{html.escape(err[:2000])}",
            )
            return
        if get_venv_size(user_id) > MAX_VENV_STORAGE:
            try:
                await delete_library(user_id, _pkg_base(lib_name))
            except Exception:  # noqa: BLE001
                pass
            await bot.send_message(
                user_id,
                f"<b>⚠️ Лимит {MAX_VENV_STORAGE_H} превышен после установки "
                f"{html.escape(lib_name)}. Пакет удалён.</b>",
            )
            return
        await bot.send_message(
            user_id, f"<b>✅ Установлено: {html.escape(lib_name)}</b>"
        )
    except Exception as e:  # noqa: BLE001
        await bot.send_message(
            user_id, f"<b>❌ Ошибка: {html.escape(str(e))}</b>"
        )


async def list_libraries(user_id: int) -> List[str]:
    try:
        pip = await get_pip_cmd(user_id)
        proc = await asyncio.create_subprocess_exec(
            *pip, "list", "--format=freeze",
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.DEVNULL,
        )
        out, _ = await proc.communicate()
        libs = [
            line.split("==")[0]
            for line in out.decode(errors="replace").splitlines()
            if "==" in line
        ]
        return [lib for lib in libs if lib.lower() not in PROTECTED_LIBS]
    except Exception:  # noqa: BLE001
        return []


async def delete_library(user_id: int, lib_name: str) -> None:
    base = _pkg_base(lib_name)
    if base.lower() in PROTECTED_LIBS:
        raise ValueError("Защищённая библиотека")
    if not _valid_pkg(base):
        raise ValueError("Недопустимое имя библиотеки")
    pip = await get_pip_cmd(user_id)
    proc = await asyncio.create_subprocess_exec(
        *pip, "uninstall", "-y", base,
        stdout=asyncio.subprocess.PIPE,
        stderr=asyncio.subprocess.PIPE,
    )
    out, err = await proc.communicate()  # <-- главный фикс: ждём завершения
    if proc.returncode != 0:
        msg = (err or out).decode(errors="replace").strip()
        raise RuntimeError(msg[:500] or "uninstall failed")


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
            # Защита от zip-slip
            for member in z.namelist():
                dest = (temp_r / member).resolve()
                if dest != temp_r and not str(dest).startswith(str(temp_r) + os.sep):
                    return False
            z.extractall(temp_r)
        added = dir_size(temp_r)
        if get_files_size(user_id) + added > MAX_FILE_STORAGE:
            return False
        for item in temp_r.iterdir():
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
    "Загружайте .py скрипты и запускайте их в изолированном окружении."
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

    try:
        await ensure_venv(user_id)
    except Exception as e:  # noqa: BLE001
        await m.answer(
            f"<b>Ошибка инициализации окружения</b>\n{html.escape(str(e))[:800]}"
        )
        return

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


# ─── Файлы ──���────────────────────────────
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
        files_dir = get_files_dir(user_id)
        if doc.file_name and doc.file_name.lower().endswith(".zip"):
            if await handle_zip_upload(user_id, temp, files_dir):
                await m.answer("<b>✅ ZIP-архив успешно распакован!</b>")
            else:
                await m.answer(
                    f"<b>❌ Не удалось распаковать (лимит {MAX_FILE_STORAGE_H} "
                    "или небезопасный архив)!</b>"
                )
        else:
            target = files_dir / (safe_name or "unnamed_file")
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
    await c.message.answer(
        "<b>📂 Введите имя папки (можно folder/subfolder):</b>"
    )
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
    new_dir = resolve_in(get_files_dir(user_id), folder_name)
    if not folder_name or new_dir is None:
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


def _cached(cache: Dict[int, List[str]], user_id: int, data: str) -> Optional[str]:
    try:
        idx = int(data.rsplit(":", 1)[1])
    except (ValueError, IndexError):
        return None
    items = cache.get(user_id, [])
    if 0 <= idx < len(items):
        return items[idx]
    return None


@router.callback_query(F.data.startswith("file:view:"))
async def cb_view_file(c: CallbackQuery):
    if not await require_verified(c):
        return
    user_id = c.from_user.id
    name = _cached(_file_cache, user_id, c.data)
    if not name:
        await c.answer("❌ Список устарел, откройте список заново.", show_alert=True)
        return
    path = resolve_in(get_files_dir(user_id), name)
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
    if await run_script(user_id, name):
        await c.answer(f"✅ Скрипт '{name}' запущен!")
    else:
        await c.answer("❌ Не удалось запустить скрипт!", show_alert=True)
    await cb_list_files(c)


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
    await c.answer("✅ Все файлы удалены!")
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
                f"<b>�� Логи '{html.escape(script)}':</b>\n"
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
        "<b>📥 Введите имя библиотеки (например: aiogram==3.4.1):</b>"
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
    bot = Bot(token=TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
    dp = Dispatcher()
    dp.include_router(router)
    await restart_all_scripts()
    try:
        await dp.start_polling(bot)
    finally:
        await bot.session.close()


if __name__ == "__main__":
    asyncio.run(main())
