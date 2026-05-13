#l
import asyncio
import html
import logging
import os
import re
import shutil
import subprocess
import sys
import platform
import zipfile
from datetime import date
from pathlib import Path
import sqlite3
from typing import Dict, List

import numpy as np
import matplotlib.pyplot as plt
import random
import string

import psutil  # For CPU/RAM monitoring

from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.filters import Command
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.types import CallbackQuery, Document, Message, InlineKeyboardMarkup, InlineKeyboardButton, FSInputFile
from aiogram.exceptions import TelegramBadRequest

# Логирование
logging.basicConfig(level=logging.INFO)
logger = logging.getLogger(__name__)

# Константы
TOKEN = "8498245797:AAH_eeDMYqd2rMTffZkGC4Hok3dWXd9SEXM"  # ← ваш токен


BASE_DIR = Path("user_dirs").absolute()
DB_FILE = "users.db"

MAX_PROCESSES = 1               # ← только 1 скрипт одновременно
MAX_STORAGE = 1000 * 1024 * 1024  # ← 50 МБ на пользователя
CAPTCHA_LENGTH = 8
PROTECTED_LIBS = {'pip', 'setuptools', 'wheel', 'packaging'}

CPU_LIMIT_PERCENT = 97  # Лимит CPU 20%
RAM_LIMIT_BYTES = 1000 * 1024 * 1024  # Лимит RAM 100 МБ

# Инициализация БД
conn = sqlite3.connect(DB_FILE)
cursor = conn.cursor()
cursor.execute('''
CREATE TABLE IF NOT EXISTS users (
    user_id INTEGER PRIMARY KEY,
    last_checkin DATE
)
''')
cursor.execute('''
CREATE TABLE IF NOT EXISTS processes (
    user_id INTEGER,
    process_id INTEGER,
    script_name TEXT,
    PRIMARY KEY (user_id, process_id)
)
''')
# Миграция: добавляем столбец last_checkin если его нет
try:
    cursor.execute("ALTER TABLE users ADD COLUMN last_checkin DATE")
    conn.commit()
except sqlite3.OperationalError:
    pass  # столбец уже существует
conn.commit()

# Состояния
class Form(StatesGroup):
    captcha = State()
    upload_file = State()
    delete_file = State()
    run_script = State()
    stop_script = State()
    install_lib = State()
    delete_lib = State()
    create_folder = State()

# ────────────────────────────────────────────────
# Хелперы
# ────────────────────────────────────────────────

def get_user_dir(user_id: int) -> Path:
    d = BASE_DIR / str(user_id)
    d.mkdir(parents=True, exist_ok=True)
    return d.absolute()

async def get_venv_dir(user_id: int) -> Path:
    user_dir = get_user_dir(user_id)
    venv_dir = user_dir / "venv"
    venv_dir.mkdir(parents=True, exist_ok=True)
    
    python_path = get_python_path(venv_dir)
    if python_path is None:
        proc = await asyncio.create_subprocess_exec(
            sys.executable, "-m", "venv", str(venv_dir)
        )
        await proc.communicate()
        if proc.returncode != 0:
            raise RuntimeError("Не удалось создать виртуальное окружение")
        python_path = get_python_path(venv_dir)
        if python_path is None:
            raise RuntimeError("python не найден после создания venv")

    # Убедимся, что pip установлен
    pip_path = get_pip_path(venv_dir)
    if pip_path is None:
        proc = await asyncio.create_subprocess_exec(
            str(python_path), "-m", "ensurepip",
            stdout=asyncio.subprocess.DEVNULL,
            stderr=asyncio.subprocess.DEVNULL
        )
        await proc.communicate()
        if proc.returncode != 0:
            raise RuntimeError("Failed to install pip with ensurepip")
        pip_path = get_pip_path(venv_dir)
        if pip_path is None:
            raise RuntimeError("Pip still not found after ensurepip")

    # Обновляем pip и сопутствующие
    await asyncio.create_subprocess_exec(
        str(pip_path), "install", "--upgrade", "pip", "setuptools", "wheel",
        stdout=asyncio.subprocess.DEVNULL, stderr=asyncio.subprocess.DEVNULL
    )
    
    return venv_dir.absolute()

def get_python_path(venv_dir: Path) -> Path | None:
    if platform.system() == "Windows":
        p = venv_dir / "Scripts" / "python.exe"
        return p if p.exists() else None
    else:
        for name in ["python", "python3"]:
            p = venv_dir / "bin" / name
            if p.exists():
                return p
    return None

def get_pip_path(venv_dir: Path) -> Path | None:
    if platform.system() == "Windows":
        p = venv_dir / "Scripts" / "pip.exe"
        return p if p.exists() else None
    else:
        for name in ["pip", "pip3"]:
            p = venv_dir / "bin" / name
            if p.exists():
                return p
    return None

async def get_python_exec(user_id: int) -> str:
    venv_dir = await get_venv_dir(user_id)
    path = get_python_path(venv_dir)
    if path is None:
        raise RuntimeError("Python not found")
    return str(path.absolute())

async def get_pip_exec(user_id: int) -> str:
    venv_dir = await get_venv_dir(user_id)
    path = get_pip_path(venv_dir)
    if path is None:
        raise RuntimeError("Pip not found")
    return str(path.absolute())

def get_user_dir_size(user_id: int) -> int:
    total = 0
    for path in get_user_dir(user_id).rglob("*"):
        if path.is_file():
            total += path.stat().st_size
    return total

def list_files(user_id: int) -> List[str]:
    user_dir = get_user_dir(user_id)
    return [
        str(p.relative_to(user_dir))
        for p in user_dir.rglob("*")
        if p.is_file() and not str(p.relative_to(user_dir)).startswith(("venv/", "logs/"))
    ]

def delete_file(user_id: int, rel_path: str):
    (get_user_dir(user_id) / rel_path).unlink(missing_ok=True)

def delete_all_user_files(user_id: int):
    user_dir = get_user_dir(user_id)
    for item in user_dir.iterdir():
        if item.name not in ("venv", "logs"):
            if item.is_dir():
                shutil.rmtree(item, ignore_errors=True)
            else:
                item.unlink(missing_ok=True)

def get_running_processes(user_id: int) -> Dict[str, int]:
    cursor.execute("SELECT script_name, process_id FROM processes WHERE user_id = ?", (user_id,))
    return {row[0]: row[1] for row in cursor.fetchall()}

def add_process(user_id: int, script_name: str, pid: int):
    cursor.execute("INSERT OR REPLACE INTO processes VALUES (?,?,?)", (user_id, pid, script_name))
    conn.commit()

def remove_process(user_id: int, script_name: str):
    cursor.execute("DELETE FROM processes WHERE user_id = ? AND script_name = ?", (user_id, script_name))
    conn.commit()

def sanitize_filename(name: str) -> str:
    return re.sub(r'[\\/:*?"<>|]', '_', name)

def get_last_checkin(user_id: int) -> date | None:
    cursor.execute("SELECT last_checkin FROM users WHERE user_id = ?", (user_id,))
    row = cursor.fetchone()
    if row and row[0]:
        return date.fromisoformat(row[0])
    return None

def update_last_checkin(user_id: int):
    cursor.execute("INSERT OR IGNORE INTO users (user_id) VALUES (?)", (user_id,))
    today = date.today().isoformat()
    cursor.execute("UPDATE users SET last_checkin = ? WHERE user_id = ?", (today, user_id))
    conn.commit()

async def check_daily_checkin(user_id: int) -> bool:
    last = get_last_checkin(user_id)
    if last is None or last < date.today():
        return False
    return True

async def stop_all_scripts(user_id: int):
    processes = get_running_processes(user_id)
    for script_name in list(processes):
        await stop_script(user_id, script_name)

async def monitor_process(pid: int, user_id: int):
    try:
        p = psutil.Process(pid)
        while psutil.pid_exists(pid):
            cpu = p.cpu_percent(interval=0.1)
            mem = p.memory_info().rss
            if cpu > CPU_LIMIT_PERCENT or mem > RAM_LIMIT_BYTES:
                logger.warning(f"Process {pid} for {user_id} exceeded limits: CPU {cpu}%, RAM {mem/1024/1024} MB")
                p.kill()
                break
            await asyncio.sleep(1)
    except psutil.NoSuchProcess:
        pass
    except Exception as e:
        logger.error(f"Monitor error for {pid}: {e}")
    finally:
        # Remove the process from DB after it ends (normally or killed)
        processes = get_running_processes(user_id)
        script_name = next((script for script, proc_pid in processes.items() if proc_pid == pid), None)
        if script_name:
            remove_process(user_id, script_name)
            logger.info(f"Removed completed/terminated process {pid} for {user_id} ({script_name})")

def get_wrapper_code(script_base: str) -> str:
    return f"""
import os
import builtins
import shutil
import subprocess
import runpy

allowed_dir = os.environ['ALLOWED_DIR']

def restrict_file_op(func):
    def wrapper(*args, **kwargs):
        paths = []
        if args:
            paths.append(args[0])
        if len(args) > 1:
            paths.append(args[1])
        for p in paths:
            if isinstance(p, (str, bytes, os.PathLike)):
                abs_p = os.path.abspath(os.fspath(p))
                if not abs_p.startswith(allowed_dir):
                    raise PermissionError(f"Access denied to {{p}}")
        return func(*args, **kwargs)
    return wrapper

# Patch builtins.open
builtins.open = restrict_file_op(builtins.open)

# os functions
for name in ['remove', 'unlink', 'rmdir', 'mkdir', 'makedirs', 'listdir', 'stat', 'access', 'chdir', 'rename', 'replace']:
    if hasattr(os, name):
        setattr(os, name, restrict_file_op(getattr(os, name)))

# shutil functions
for name in ['rmtree', 'copy', 'copy2', 'copytree', 'move']:
    if hasattr(shutil, name):
        setattr(shutil, name, restrict_file_op(getattr(shutil, name)))

# Prevent external executions
def forbidden(*args, **kwargs):
    raise PermissionError("Execution of external commands or processes is not allowed")

for name in ['call', 'check_call', 'check_output', 'run', 'Popen']:
    if hasattr(subprocess, name):
        setattr(subprocess, name, forbidden)

os.system = forbidden
os.popen = forbidden

for name in ['execv', 'execve', 'execl', 'execle', 'spawnv', 'spawnve']:
    if hasattr(os, name):
        setattr(os, name, forbidden)

# Run the user script
runpy.run_path({script_base!r}, run_name='__main__')
"""

async def run_script(user_id: int, script_name: str, ignore_checkin: bool = False) -> bool:
    if not ignore_checkin and not await check_daily_checkin(user_id):
        await stop_all_scripts(user_id)
        return False

    processes = get_running_processes(user_id)
    if len(processes) >= MAX_PROCESSES:
        return False
    if script_name in processes:
        return False

    user_dir = get_user_dir(user_id)
    script_path = user_dir / script_name
    if not script_path.is_file() or script_path.suffix.lower() != ".py":
        return False

    python = await get_python_exec(user_id)
    log_dir = user_dir / "logs"
    log_dir.mkdir(exist_ok=True)
    log_path = log_dir / f"{sanitize_filename(script_name)}.log"

    script_dir = script_path.parent
    script_base = script_path.name

    env = os.environ.copy()
    env['ALLOWED_DIR'] = str(user_dir.absolute())

    wrapper_code = get_wrapper_code(script_base)

    try:
        with open(log_path, "w", encoding="utf-8", errors="replace") as f:
            proc = subprocess.Popen(
                [python, "-c", wrapper_code],
                cwd=str(script_dir),
                env=env,
                stdout=f,
                stderr=subprocess.STDOUT,
            )
        add_process(user_id, script_name, proc.pid)
        asyncio.create_task(monitor_process(proc.pid, user_id))
        return True
    except Exception as e:
        logger.error(f"run_script error {user_id} {script_name}: {e}")
        return False

async def restart_all_scripts():
    cursor.execute("SELECT DISTINCT user_id FROM processes")
    user_ids = [row[0] for row in cursor.fetchall()]
    for user_id in user_ids:
        processes = get_running_processes(user_id)
        for script_name in list(processes.keys()):
            remove_process(user_id, script_name)  # Очистка старых PID
            if await run_script(user_id, script_name, ignore_checkin=True):  # Игнорируем checkin при рестарте
                logger.info(f"Restarted {script_name} for {user_id}")
            else:
                logger.warning(f"Failed to restart {script_name} for {user_id}")

async def stop_script(user_id: int, script_name: str):
    processes = get_running_processes(user_id)
    pid = processes.get(script_name)
    if pid:
        try:
            os.kill(pid, 9)
        except OSError:
            pass
        remove_process(user_id, script_name)

async def install_library(user_id: int, lib_name: str, bot: Bot):
    if not await check_daily_checkin(user_id):
        await bot.send_message(user_id, "<b>❌ Доступ истёк. Нажмите 'Продлить' раз в день.</b>")
        return

    pip = await get_pip_exec(user_id)
    try:
        proc = await asyncio.create_subprocess_exec(
            pip, "install", lib_name,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE
        )
        stdout, stderr = await proc.communicate()
        if proc.returncode != 0:
            err = stderr.decode(errors="replace")
            await bot.send_message(user_id, f"<b>❌ Ошибка установки {html.escape(lib_name)}</b>\n{html.escape(err[:2000])}")
            return

        size_after = get_user_dir_size(user_id)
        if size_after > MAX_STORAGE:
            await delete_library(user_id, lib_name.split('==')[0].strip())
            await bot.send_message(user_id,
                f"<b>⚠️ Лимит 50 МБ превышен после установки {html.escape(lib_name)}. Пакет удалён.</b>")
        else:
            await bot.send_message(user_id,
                f"<b>✅ Установлено: {html.escape(lib_name)}</b>")
    except Exception as e:
        await bot.send_message(user_id, f"<b>❌ Ошибка: {html.escape(str(e))}</b>")

async def list_libraries(user_id: int) -> List[str]:
    pip = await get_pip_exec(user_id)
    try:
        proc = await asyncio.create_subprocess_exec(
            pip, "list", "--format=freeze",
            stdout=asyncio.subprocess.PIPE
        )
        out, _ = await proc.communicate()
        libs = [line.split('==')[0] for line in out.decode().splitlines() if '==' in line]
        return [lib for lib in libs if lib.lower() not in PROTECTED_LIBS]
    except:
        return []

async def delete_library(user_id: int, lib_name: str):
    if lib_name.lower() in PROTECTED_LIBS:
        raise ValueError("Защищённая библиотека")
    pip = await get_pip_exec(user_id)
    await asyncio.create_subprocess_exec(pip, "uninstall", "-y", lib_name,
                                         stdout=asyncio.subprocess.DEVNULL,
                                         stderr=asyncio.subprocess.DEVNULL)

async def handle_zip_upload(user_id: int, zip_path: Path, target_dir: Path) -> bool:
    temp = BASE_DIR / f"tmp_unzip_{user_id}"
    try:
        temp.mkdir(exist_ok=True)
        with zipfile.ZipFile(zip_path) as z:
            z.extractall(temp)
        added_size = sum(f.stat().st_size for f in temp.rglob("*") if f.is_file())
        if get_user_dir_size(user_id) + added_size > MAX_STORAGE:
            return False
        for item in temp.iterdir():
            dst = target_dir / item.name
            if item.is_dir():
                shutil.copytree(item, dst, dirs_exist_ok=True)
            else:
                shutil.copy2(item, dst)
        return True
    finally:
        shutil.rmtree(temp, ignore_errors=True)
        zip_path.unlink(missing_ok=True)

def generate_captcha_text(l=CAPTCHA_LENGTH) -> str:
    return ''.join(random.choices(string.ascii_letters + string.digits, k=l))

def generate_captcha_image(text: str) -> str:
    w = len(text) * 50
    h = 100
    fig, ax = plt.subplots(figsize=(w/100, h/100))
    ax.set_axis_off()
    ax.imshow(np.ones((h, w, 3)) * 0.95)
    for i, c in enumerate(text):
        x = i * 50 + 25 + random.uniform(-12, 12)
        y = 50 + random.uniform(-25, 25)
        ax.text(x, y, c, fontsize=36 + random.randint(-8,8),
                rotation=random.randint(-40,40), ha='center', va='center')
    path = "cap.png"
    plt.savefig(path, bbox_inches='tight', pad_inches=0, dpi=100)
    plt.close()
    return path

# ────────────────────────────────────────────────
# Клавиатуры (улучшенные с эмодзи и структурой)
# ────────────────────────────────────────────────

def main_menu() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="📁 Файлы", callback_data="files"),
            InlineKeyboardButton(text="🚀 Скрипты", callback_data="scripts")
        ],
        [
            InlineKeyboardButton(text="📚 Библиотеки", callback_data="libraries"),
            InlineKeyboardButton(text="🕒 Продлить доступ", callback_data="daily_checkin")
        ],
    ])

def files_menu_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="📤 Загрузить файл", callback_data="upload_file"),
            InlineKeyboardButton(text="📂 Создать папку", callback_data="create_folder")
        ],
        [
            InlineKeyboardButton(text="📋 Список файлов", callback_data="list_files"),
            InlineKeyboardButton(text="🗑 Удалить все", callback_data="delete_all_files")
        ],
        [InlineKeyboardButton(text="🏠 В главное меню", callback_data="back_main")],
    ])

def scripts_menu_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🚀 Запущенные скрипты", callback_data="running_scripts")],
        [InlineKeyboardButton(text="🏠 В главное меню", callback_data="back_main")],
    ])

def libraries_menu_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="📥 Установить", callback_data="install_lib"),
            InlineKeyboardButton(text="📋 Список", callback_data="list_libs")
        ],
        [InlineKeyboardButton(text="🏠 В главное меню", callback_data="back_main")],
    ])

async def safe_edit(msg: Message, text: str, kb=None):
    try:
        await msg.edit_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    except TelegramBadRequest as e:
        if "not modified" not in str(e):
            raise

# ────────────────────────────────────────────────
# Хендлеры
# ────────────────────────────────────────────────

router = Router()

@router.message(Command("start"))
async def cmd_start(m: Message, state: FSMContext):
    user_id = m.from_user.id
    cursor.execute("SELECT 1 FROM users WHERE user_id = ?", (user_id,))
    is_new = cursor.fetchone() is None
    cursor.execute("INSERT OR IGNORE INTO users (user_id) VALUES (?)", (user_id,))
    conn.commit()

    if is_new:
        await m.answer("<b>Сервак создаётся, ждите...</b>")

    try:
        await get_venv_dir(user_id)  # создаём venv если нет
    except Exception as e:
        await m.answer(f"<b>Ошибка инициализации окружения</b>\n{html.escape(str(e))[:800]}")
        return

    if await check_daily_checkin(user_id):
        await m.answer(
            "<b>🌟 Добро пожаловать в бот-хостинг!</b>\n\nНажимайте 'Продлить доступ' раз в день (сброс в 00:00), иначе скрипты остановятся.",
            reply_markup=main_menu()
        )
        return

    cap_text = generate_captcha_text()
    await state.set_data({"captcha": cap_text})
    path = generate_captcha_image(cap_text)
    await m.answer_photo(
        FSInputFile(path),
        caption="<b>Введите текст с картинки:</b>",
        parse_mode=ParseMode.HTML
    )
    os.remove(path)
    await state.set_state(Form.captcha)

@router.message(Form.captcha)
async def check_captcha(m: Message, state: FSMContext):
    data = await state.get_data()
    if m.text.strip().lower() == data.get("captcha", "").lower():
        update_last_checkin(m.from_user.id)
        await state.clear()
        await m.answer(
            "<b>🌟 Добро пожаловать в бот-хостинг!</b>\n\nНажимайте 'Продлить доступ' раз в день (сброс в 00:00), иначе скрипты остановятся.",
            reply_markup=main_menu()
        )
    else:
        await m.answer("<b>❌ Неправильно. Попробуйте снова.</b>")

@router.callback_query(F.data == "daily_checkin")
async def cb_daily_checkin(c: CallbackQuery):
    user_id = c.from_user.id
    if await check_daily_checkin(user_id):
        await c.answer("✅ Уже продлено на сегодня!")
    else:
        update_last_checkin(user_id)
        await c.answer("✅ Доступ продлён на 24 часа!")
        await safe_edit(c.message, c.message.text, main_menu())  # Refresh

# ─── Файлы ───────────────────────────────────────

@router.callback_query(F.data == "files")
async def cb_files(c: CallbackQuery):
    if not await check_daily_checkin(c.from_user.id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    await safe_edit(c.message, "<b>📁 Управление файлами</b>", files_menu_kb())
    await c.answer()

@router.callback_query(F.data == "upload_file")
async def cb_upload(c: CallbackQuery, state: FSMContext):
    if not await check_daily_checkin(c.from_user.id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    await c.message.answer("<b>📤 Отправьте файл или ZIP-архив (общий лимит 50 МБ)</b>")
    await state.set_state(Form.upload_file)
    await c.answer()

@router.message(Form.upload_file, F.document)
async def handle_upload(m: Message, state: FSMContext):
    user_id = m.from_user.id
    if not await check_daily_checkin(user_id):
        await m.answer("<b>❌ Доступ истёк! Нажмите 'Продлить доступ'.</b>")
        await state.clear()
        return
    doc = m.document
    temp = BASE_DIR / f"tmp_{user_id}_{doc.file_name or 'file'}"

    try:
        file_info = await m.bot.get_file(doc.file_id)
        await m.bot.download(file_info, temp)
        size = temp.stat().st_size

        if get_user_dir_size(user_id) + size > MAX_STORAGE:
            await m.answer("<b>❌ Лимит хранилища 50 МБ превышен!</b>")
            return

        user_dir = get_user_dir(user_id)

        if doc.file_name and doc.file_name.lower().endswith(".zip"):
            if await handle_zip_upload(user_id, temp, user_dir):
                await m.answer("<b>✅ ZIP-архив успешно распакован!</b>")
            else:
                await m.answer("<b>❌ Распаковка ZIP превысит лимит 50 МБ!</b>")
        else:
            target = user_dir / (doc.file_name or "unnamed_file")
            shutil.move(temp, target)
            await m.answer("<b>✅ Файл успешно загружен!</b>")

    except Exception as e:
        await m.answer(f"<b>❌ Ошибка загрузки:</b> {html.escape(str(e))[:1000]}")
    finally:
        temp.unlink(missing_ok=True)
        await state.clear()

@router.callback_query(F.data == "create_folder")
async def cb_create_folder(c: CallbackQuery, state: FSMContext):
    if not await check_daily_checkin(c.from_user.id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    await c.message.answer("<b>📂 Введите имя папки (можно с подпапками, например: folder/subfolder):</b>")
    await state.set_state(Form.create_folder)
    await c.answer()

@router.message(Form.create_folder)
async def handle_create_folder(m: Message, state: FSMContext):
    user_id = m.from_user.id
    if not await check_daily_checkin(user_id):
        await m.answer("<b>❌ Доступ истёк! Нажмите 'Продлить доступ'.</b>")
        await state.clear()
        return
    folder_name = m.text.strip()
    try:
        new_dir = get_user_dir(user_id) / folder_name
        new_dir.mkdir(parents=True, exist_ok=True)
        await m.answer(f"<b>✅ Папка '{html.escape(folder_name)}' создана!</b>")
    except Exception as e:
        await m.answer(f"<b>❌ Ошибка создания папки:</b> {html.escape(str(e))}")
    await state.clear()

@router.callback_query(F.data == "list_files")
async def cb_list_files(c: CallbackQuery):
    user_id = c.from_user.id
    if not await check_daily_checkin(user_id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    files = list_files(user_id)
    if not files:
        await safe_edit(c.message, "<b>📁 У вас нет файлов.</b>", files_menu_kb())
        await c.answer("Нет файлов.")
        return

    kb = []
    for f in files:
        row = [InlineKeyboardButton(text=f"📄 {f}", callback_data=f"view_file_{f}")]
        if f.endswith('.py'):
            row.append(InlineKeyboardButton(text="🚀 Запустить", callback_data=f"run_{f}"))
        row.append(InlineKeyboardButton(text="🗑 Удалить", callback_data=f"delete_{f}"))
        kb.append(row)
    kb.append([InlineKeyboardButton(text="🔙 Назад в файлы", callback_data="files")])

    await safe_edit(c.message, "<b>📋 Ваш список файлов:</b>", InlineKeyboardMarkup(inline_keyboard=kb))
    await c.answer()

@router.callback_query(F.data.startswith("delete_"))
async def cb_delete_file(c: CallbackQuery):
    user_id = c.from_user.id
    if not await check_daily_checkin(user_id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    filename = c.data[7:]
    delete_file(user_id, filename)
    await c.answer(f"✅ Файл '{filename}' удалён!")
    await cb_list_files(c)

@router.callback_query(F.data == "delete_all_files")
async def cb_delete_all_files(c: CallbackQuery):
    user_id = c.from_user.id
    if not await check_daily_checkin(user_id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    delete_all_user_files(user_id)
    await c.answer("✅ Все файлы удалены!")
    await cb_files(c)

@router.callback_query(F.data.startswith("view_file_"))
async def cb_view_file(c: CallbackQuery):
    user_id = c.from_user.id
    if not await check_daily_checkin(user_id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    filename = c.data[10:]
    path = get_user_dir(user_id) / filename
    if path.exists():
        await c.message.answer_document(FSInputFile(path))
    else:
        await c.answer("❌ Файл не найден!", show_alert=True)
    await c.answer()

# ─── Скрипты ─────────────────────────────────────

@router.callback_query(F.data == "scripts")
async def cb_scripts(c: CallbackQuery):
    if not await check_daily_checkin(c.from_user.id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    await safe_edit(c.message, "<b>🚀 Управление скриптами</b>", scripts_menu_kb())
    await c.answer()

@router.callback_query(F.data == "running_scripts")
async def cb_running_scripts(c: CallbackQuery):
    user_id = c.from_user.id
    if not await check_daily_checkin(user_id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    processes = get_running_processes(user_id)
    if not processes:
        await safe_edit(c.message, "<b>🚀 Нет запущенных скриптов.</b>", scripts_menu_kb())
        await c.answer("Нет запущенных скриптов.")
        return

    kb = []
    for script in processes:
        kb.append([
            InlineKeyboardButton(text=f"🛑 Остановить {script}", callback_data=f"stop_{script}"),
            InlineKeyboardButton(text="📜 Просмотреть логи", callback_data=f"log_{script}")
        ])
    kb.append([InlineKeyboardButton(text="🔙 Назад в скрипты", callback_data="scripts")])

    await safe_edit(c.message, "<b>🚀 Запущенные скрипты:</b>", InlineKeyboardMarkup(inline_keyboard=kb))
    await c.answer()

@router.callback_query(F.data.startswith("run_"))
async def cb_run_script(c: CallbackQuery):
    user_id = c.from_user.id
    if not await check_daily_checkin(user_id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    script = c.data[4:]
    if await run_script(user_id, script):
        await c.answer(f"✅ Скрипт '{script}' запущен!")
    else:
        await c.answer("❌ Не удалось запустить скрипт!", show_alert=True)
    await cb_list_files(c)

@router.callback_query(F.data.startswith("stop_"))
async def cb_stop_script(c: CallbackQuery):
    user_id = c.from_user.id
    if not await check_daily_checkin(user_id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    script = c.data[5:]
    await stop_script(user_id, script)
    await c.answer(f"✅ Скрипт '{script}' остановлен!")
    await cb_running_scripts(c)

@router.callback_query(F.data.startswith("log_"))
async def cb_view_log(c: CallbackQuery):
    user_id = c.from_user.id
    if not await check_daily_checkin(user_id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    script = c.data[4:]
    log_path = get_user_dir(user_id) / "logs" / f"{sanitize_filename(script)}.log"
    if log_path.exists():
        with open(log_path, 'r', encoding='utf-8', errors='replace') as f:
            content = f.read()
        if content:
            await c.message.answer(f"<b>📜 Логи скрипта '{script}':</b>\n<pre>{html.escape(content)}</pre>", parse_mode=ParseMode.HTML)
        else:
            await c.message.answer(f"<b>📜 Логи для '{script}' пусты.</b>")
    else:
        await c.answer("❌ Логи не найдены!", show_alert=True)
    await c.answer()

# ─── Библиотеки ──────────────────────────────────

@router.callback_query(F.data == "libraries")
async def cb_libraries(c: CallbackQuery):
    if not await check_daily_checkin(c.from_user.id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    await safe_edit(c.message, "<b>📚 Управление библиотеками</b>", libraries_menu_kb())
    await c.answer()

@router.callback_query(F.data == "install_lib")
async def cb_install_lib(c: CallbackQuery, state: FSMContext):
    if not await check_daily_checkin(c.from_user.id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    await c.message.answer("<b>📥 Введите имя библиотеки для установки (например: aiogram==2.25.2):</b>")
    await state.set_state(Form.install_lib)
    await c.answer()

@router.message(Form.install_lib)
async def handle_install_lib(m: Message, state: FSMContext):
    user_id = m.from_user.id
    if not await check_daily_checkin(user_id):
        await m.answer("<b>❌ Доступ истёк! Нажмите 'Продлить доступ'.</b>")
        await state.clear()
        return
    lib = m.text.strip()
    await m.answer(f"<b>⏳ Установка '{html.escape(lib)}' начата...</b>")
    asyncio.create_task(install_library(user_id, lib, m.bot))
    await state.clear()

@router.callback_query(F.data == "list_libs")
async def cb_list_libs(c: CallbackQuery):
    user_id = c.from_user.id
    if not await check_daily_checkin(user_id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    libs = await list_libraries(user_id)
    if not libs:
        await safe_edit(c.message, "<b>📚 Нет установленных библиотек.</b>", libraries_menu_kb())
        await c.answer("Нет библиотек.")
        return

    kb = []
    for lib in libs:
        kb.append([
            InlineKeyboardButton(text=f"📦 {lib}", callback_data=f"view_lib_{lib}"),
            InlineKeyboardButton(text="🗑 Удалить", callback_data=f"delete_lib_{lib}")
        ])
    kb.append([InlineKeyboardButton(text="🔙 Назад в библиотеки", callback_data="libraries")])

    await safe_edit(c.message, "<b>📋 Установленные библиотеки:</b>", InlineKeyboardMarkup(inline_keyboard=kb))
    await c.answer()

@router.callback_query(F.data.startswith("delete_lib_"))
async def cb_delete_lib(c: CallbackQuery):
    user_id = c.from_user.id
    if not await check_daily_checkin(user_id):
        await c.answer("❌ Доступ истёк! Нажмите 'Продлить доступ'.", show_alert=True)
        return
    lib = c.data[11:]
    try:
        await delete_library(user_id, lib)
        await c.answer(f"✅ Библиотека '{lib}' удалена!")
    except Exception as e:
        await c.answer(f"❌ Ошибка удаления: {str(e)}", show_alert=True)
    await cb_list_libs(c)

@router.callback_query(F.data.startswith("view_lib_"))
async def cb_view_lib(c: CallbackQuery):
    lib = c.data[9:]
    await c.answer(f"Просмотр деталей '{lib}' не реализован в текущей версии.", show_alert=True)

@router.callback_query(F.data == "back_main")
async def cb_back_main(c: CallbackQuery):
    await safe_edit(c.message, "<b>🌟 Главное меню</b>", main_menu())
    await c.answer()

async def main():
    bot = Bot(token=TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
    dp = Dispatcher()
    dp.include_router(router)
    await restart_all_scripts()  # Автоматический перезапуск скриптов при старте бота
    await dp.start_polling(bot)

if __name__ == "__main__":
    asyncio.run(main())
