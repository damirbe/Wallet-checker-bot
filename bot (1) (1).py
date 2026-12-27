"""Telegram bot that reports public balances of user-supplied wallet addresses."""
from __future__ import annotations

import asyncio
import fcntl
import hashlib
import hmac
import io
import json
import logging
import os
import re
import sys
import tempfile
import threading
import time
from datetime import datetime, timedelta
from decimal import Decimal, InvalidOperation
from pathlib import Path
from urllib.parse import urlsplit
from zoneinfo import ZoneInfo

import httpx
from telegram import BotCommand, InlineKeyboardButton, InlineKeyboardMarkup, Update
from telegram.error import Conflict, RetryAfter, TelegramError, TimedOut
from telegram.request import HTTPXRequest
from telegram.ext import (
    Application, ApplicationBuilder, CallbackQueryHandler, CommandHandler, ContextTypes,
    MessageHandler, filters,
)

import checker as checker_module
from checker import (
    Asset, BalanceChecker, Result, ResumedError, bounded, close_client_later,
    decode_file, detect, extract_addresses, make_api_client, partial_results_var, update_clock,
)

BASE = Path(__file__).resolve().parent
STATE_PATH = BASE / "state.json"
HISTORY_PATH = BASE / "checked_history.json"
MAX_FILE_BYTES = 20 * 1024 * 1024
MAX_ADDRESSES = 50_000
TZ = ZoneInfo("Asia/Tashkent")
TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
POST_TO_CHANNEL = os.environ.get("POST_TO_CHANNEL", "always").strip().lower()
CONFIGURED_OWNER = os.environ.get("OWNER_CHAT_ID", "").strip()

log = logging.getLogger("wallet_bot")


class RedactingFormatter(logging.Formatter):
    def format(self, record: logging.LogRecord) -> str:
        text = super().format(record)
        return text.replace(TOKEN, "[REDACTED]") if TOKEN else text


def now_text() -> str:
    return datetime.now(TZ).strftime("%d.%m.%Y %H:%M") + " (Toshkent vaqti)"


def fmt(value: Decimal | str) -> str:
    d = Decimal(value)
    if d == 0:
        return "0"
    text = format(d, "f")
    return text.rstrip("0").rstrip(".") if "." in text else text


class PersistenceWriter:
    """Serialize atomic writes in background threads without blocking the event loop."""
    def __init__(self):
        self.lock = threading.Lock()
        self.pending = None
        self.async_lock = asyncio.Lock()

    @staticmethod
    def write(path: Path, data, indent=None):
        fd, name = tempfile.mkstemp(prefix=path.name + ".", suffix=".tmp", dir=path.parent)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False, indent=indent)
            os.replace(name, path)
        except BaseException:
            try:
                os.unlink(name)
            except OSError:
                pass
            raise

    async def save(self, path: Path, data: dict, timeout: float = 30.0, indent=None):
        try:
            await asyncio.wait_for(self.async_lock.acquire(), timeout=timeout)
        except TimeoutError:
            log.error("Faylni saqlash navbati vaqti tugadi: %s", path.name)
            raise
        try:
            await self._save(path, data, timeout, indent)
        finally:
            self.async_lock.release()

    async def _save(self, path: Path, data: dict, timeout: float, indent=None):
        started = time.monotonic()
        # Wait for an earlier write, including one whose caller timed out.
        previous = self.pending
        if previous is not None and not previous.done():
            done, _ = await asyncio.wait({previous}, timeout=timeout)
            if not done:
                log.error("Faylni saqlash vaqti tugadi: %s; oldingi yozish hali tugamagan.", path.name)
                raise TimeoutError(f"{path.name}: previous write is still running")

        snapshot = data.copy()
        loop = asyncio.get_running_loop()
        future = loop.create_future()
        self.pending = future

        def deliver(error):
            if not future.done():
                if error is None:
                    future.set_result(None)
                else:
                    future.set_exception(error)

        def worker():
            error = None
            try:
                with self.lock:
                    self.write(path, snapshot, indent)
            except BaseException as exc:
                error = exc
            try:
                loop.call_soon_threadsafe(deliver, error)
            except RuntimeError:
                pass

        def consume(f):
            if not f.cancelled():
                f.exception()

        future.add_done_callback(consume)
        threading.Thread(target=worker, name=f"save-{path.name}", daemon=True).start()
        try:
            await bounded(asyncio.shield(future), timeout, f"Faylni saqlash {path.name}", exclude_suspend=True)
        except TimeoutError:
            log.error("Faylni saqlash vaqti tugadi: %s (%.0fs)", path.name, timeout)
            raise
        elapsed = time.monotonic() - started
        if elapsed > 2:
            log.warning("Fayl sekin saqlandi: %s, %.1fs", path.name, elapsed)


class BoundedTelegramRequest(HTTPXRequest):
    __slots__ = ()

    def _reset_client(self, expected=None):
        old = self._client
        if expected is not None and old is not expected:
            return
        self._client = self._build_client()
        self._client._wallet_generation = update_clock()
        close_client_later(old)

    async def do_request(self, url, method, request_data=None, **kwargs):
        generation = update_clock()
        previous = getattr(self._client, "_wallet_generation", generation)
        if previous != generation:
            self._reset_client()
        self._client._wallet_generation = generation

        endpoint = url.split("?", 1)[0].rsplit("/", 1)[-1]
        polling = endpoint == "getUpdates"
        download = "/file/bot" in url
        if polling:
            label = "Telegram getUpdates"
            timeout = 60.0
        elif download:
            label = "Telegram fayl yuklash"
            timeout = 150.0
        else:
            label = "Telegram " + (endpoint if endpoint.isalnum() else "request")
            timeout = 150.0 if request_data is not None and request_data.multipart_data else 90.0

        attempts = 2 if polling or download else 1
        for attempt in range(attempts):
            client = self._client
            try:
                return await bounded(
                    super().do_request(url, method, request_data=request_data, **kwargs),
                    timeout, label, resume_abort=True,
                )
            except ResumedError:
                self._reset_client(expected=client)
                if attempt + 1 < attempts:
                    continue
                raise TimedOut(f"{label}: connection reset after resume") from None
            except TimeoutError:
                self._reset_client(expected=client)
                log.error("%s vaqti tugadi (%.0fs).", label, timeout)
                raise TimedOut(f"{label}: timeout") from None


class State:
    def __init__(self, path: Path = STATE_PATH):
        self.path = path
        self.data = {
            "owner_id": None,
            "addresses": [],
            "source": "",
            "updated_at": None,
            "last_channel_id": None,
        }
        if path.exists():
            loaded = json.loads(path.read_text(encoding="utf-8"))
            if not isinstance(loaded, dict):
                raise ValueError("state.json noto'g'ri formatda")
            self.data.update(loaded)
            for obsolete in ("watch", "next_watch", "baseline"):
                self.data.pop(obsolete, None)
        if CONFIGURED_OWNER:
            self.data["owner_id"] = int(CONFIGURED_OWNER)
        if configured_webhook_url():
            owner = os.environ.get("OWNER_CHAT_ID", "").strip()
            if owner:
                self.data["owner_id"] = int(owner)
            channel = os.environ.get("REPORT_CHANNEL_ID", "").strip()
            title = os.environ.get("REPORT_CHANNEL_TITLE", "").strip()
            if channel:
                channel_id = int(channel)
                if self.data.get("report_channel_id") != channel_id:
                    self.data.pop("report_channel_title", None)
                self.data["report_channel_id"] = channel_id
            if title and (channel or self.data.get("report_channel_id")):
                self.data["report_channel_title"] = title[:200]

    def save(self):
        tmp = self.path.with_suffix(".tmp")
        fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(self.data, f, ensure_ascii=False, indent=2)
        os.replace(tmp, self.path)

    def owner(self) -> int | None:
        return self.data.get("owner_id")


def display_amount(d: Decimal) -> str:
    if d == 0:
        return "0"
    if abs(d) < Decimal("0.00000001"):
        return f"{d:.4E}"
    if d >= Decimal("1e20"):
        rounded = d
    elif d >= 1:
        rounded = d.quantize(Decimal("0.000001"), rounding="ROUND_HALF_UP")
    else:
        rounded = d.quantize(Decimal("0.00000001"), rounding="ROUND_HALF_UP")
    text = fmt(rounded)
    whole, _, frac = text.partition(".")
    whole = f"{int(whole):,}".replace(",", " ")
    return whole + ("." + frac if frac else "")


def asset_line(a: Asset, full: bool = False) -> str:
    amount = fmt(a.amount) if full else display_amount(a.amount)
    text = f"   • {amount} {a.symbol}"
    if a.raw_units:
        text += " (eng kichik birlik)"
    if a.usd is not None:
        if 0 < a.usd < Decimal("0.01"):
            text += " (< $0.01)"
        else:
            text += " ($" + f"{a.usd:,.2f}" + ")"
    if full and not a.native:
        details = []
        if a.name and a.name != a.symbol:
            details.append(a.name)
        if a.standard:
            details.append(a.standard)
        if a.contract:
            details.append(a.contract)
        if details:
            text += " — " + " | ".join(details)
    return text


def result_line(r: Result, full: bool = False, limit: int | None = None) -> str:
    lines = [r.address]
    assets = [a for a in r.assets if a.amount > 0]
    shown = assets
    if limit is not None and len(assets) > limit:
        ranked = sorted(assets, key=lambda a: (not a.native, -(a.usd or Decimal(0))))
        chosen = {id(a) for a in ranked[:limit]}
        shown = [a for a in assets if id(a) in chosen]
    chain = None
    for a in shown:
        if a.chain != chain:
            chain = a.chain
            lines.append(f"  [{chain}]")
        lines.append(asset_line(a, full))
    if len(shown) < len(assets):
        lines.append(f"   … yana {len(assets) - len(shown)} ta aktiv. Jami: {len(assets)}. To'liq ro'yxat faylda.")
    if not assets:
        lines.append("   Balans topilmadi." if not r.errors else "   Balans aniqlanmadi.")
    if r.unconfirmed:
        sign = "+" if r.unconfirmed > 0 else ""
        lines.append(f"   (BTC balansida tasdiqlanmagan o'zgarish: {sign}{fmt(r.unconfirmed)} BTC)")
    for label, error in r.errors.items():
        lines.append(f"   ⚠️ {label}: xatolik ({error})")
    for warning in r.warnings:
        lines.append(f"   ℹ️ {warning}")
    return "\n".join(lines)


def summary(results: list[Result]) -> str:
    positive = sum(r.positive for r in results)
    zero = sum(not r.positive and not r.errors for r in results)
    errors = sum(bool(r.errors) for r in results)
    checked = sum(r.checked or bool(r.assets) for r in results)
    assets = sum(len(r.assets) for r in results)
    lines = [
        f"📊 Balans hisoboti — {now_text()}", "",
        f"Jami manzillar: {len(results)}",
        f"Tekshirilgan: {checked}",
        f"Balansi bor: {positive}",
        f"Balansi 0: {zero}",
        f"Xatoliklar: {errors}",
        f"Topilgan coin va tokenlar: {assets}",
    ]
    if any(r.errors and (r.checked or r.assets) for r in results):
        lines.append("(Ayrim manzillar qisman tekshirildi; xatoliklar batafsil ko'rsatilgan.)")
    if any(r.warnings for r in results):
        lines.append("(Ayrim natijalar bo'yicha eslatmalar batafsil hisobotda.)")
    return "\n".join(lines)


def build_report(results: list[Result]) -> tuple[str, str]:
    head = summary(results)
    sections = [head]
    relevant = [r for r in results if r.positive or r.errors or r.warnings]
    if relevant:
        sections.append("💰 Hamyonlar:\n\n" + "\n\n".join(
            f"{i}. {result_line(r)}" for i, r in enumerate(relevant, 1)
        ))
    if len(results) <= 15:
        zero = [r for r in results if not r.positive and not r.errors and not r.warnings]
        if zero:
            sections.append("Balansi 0 bo'lgan hamyonlar:\n" + "\n".join(r.address for r in zero))
    full = head + "\n\n" + "\n\n".join(
        f"{i}. {result_line(r, full=True)}" for i, r in enumerate(results, 1)
    )
    full += (
        "\n\nEslatma: ommaviy API'lar qaytargan coin va tokenlar ko'rsatilgan. "
        "Base, Arbitrum, Polygon va Optimism tarmoqlarida LI.FI ro'yxatidagi tokenlar tekshiriladi. "
        "Noma'lum yoki spam tokenlar ham ko'rsatilishi mumkin; ularning havolalariga kirmang.\n"
    )
    return "\n\n".join(sections), full


def split_text(text: str, limit: int = 3500) -> list[str]:
    # Telegram measures message length in UTF-16 code units.
    chunks: list[str] = []
    current = ""
    size = 0
    for line in text.splitlines(keepends=True):
        length = len(line.encode("utf-16-le")) // 2
        if size + length > limit and current:
            chunks.append(current)
            current, size = "", 0
        if length > limit:
            for char in line:
                n = 2 if ord(char) > 0xFFFF else 1
                if size + n > limit:
                    chunks.append(current)
                    current, size = "", 0
                current += char
                size += n
            continue
        current += line
        size += length
    if current.strip():
        chunks.append(current)
    return [c.strip() for c in chunks if c.strip()]


async def tg_call(func, **kwargs):
    for attempt in range(3):
        try:
            return await bounded(func(**kwargs), 180.0, "Telegram " + getattr(func, "__name__", "request"), exclude_suspend=True)
        except TimeoutError:
            log.error("Telegram so'rovi vaqti tugadi: %s", getattr(func, "__name__", "request"))
            raise TimedOut("Telegram request timeout") from None
        except RetryAfter as exc:
            if attempt == 2:
                raise
            delay = exc.retry_after
            seconds = delay.total_seconds() if isinstance(delay, timedelta) else float(delay)
            if seconds > 60:
                raise
            await asyncio.sleep(seconds + 0.5)


async def send_text(bot, chat_id: int, text: str, reply_markup=None):
    chunks = split_text(text)
    for i, chunk in enumerate(chunks):
        if i and i % 10 == 0:
            await asyncio.sleep(1)
        kwargs = {"chat_id": chat_id, "text": chunk}
        if reply_markup is not None and i == len(chunks) - 1:
            kwargs["reply_markup"] = reply_markup
        await tg_call(bot.send_message, **kwargs)


async def send_report(bot, chat_id: int, results: list[Result], prefix: str = "", reply_markup=None):
    try:
        return await bounded(
            _send_report(bot, chat_id, results, prefix, reply_markup),
            240.0, "Telegram hisobotini yuborish", exclude_suspend=True,
        )
    except TimeoutError:
        log.error("Hisobot yuborish vaqti tugadi: chat %s", chat_id)
        raise TimedOut("Telegram report timeout") from None


async def _send_report(bot, chat_id: int, results: list[Result], prefix: str = "", reply_markup=None):
    if len(results) > 100:
        message, full = await bounded(
            asyncio.to_thread(build_report, results), 60.0, "Hisobotni tayyorlash", exclude_suspend=True,
        )
    else:
        message, full = build_report(results)
    attach = len(results) > 15 or len(message) > 7000 or sum(len(r.assets) for r in results) > 30
    if len(message) > 7000:
        sections = [summary(results)]
        used = len(sections[0])
        relevant = [r for r in results if r.positive or r.errors or r.warnings]
        for i, r in enumerate(relevant, 1):
            line = f"{i}. {result_line(r, limit=12)}"
            if len(line) > 2200:
                line = line[:2200] + "\n   … qolgan ma'lumotlar faylda."
            if used + len(line) > 6500:
                sections.append("Qolgan hamyonlar biriktirilgan faylda.")
                break
            sections.append(line)
            used += len(line) + 2
        sections.append("Barcha coin va tokenlarning to'liq ro'yxati biriktirilgan faylda.")
        message = "\n\n".join(sections)
    if prefix:
        message = prefix + "\n\n" + message
    if attach and len(message) <= 950:
        document = io.BytesIO(full.encode("utf-8"))
        kwargs = {
            "chat_id": chat_id,
            "document": document,
            "filename": "balans_hisobot.txt",
            "caption": message,
        }
        if reply_markup is not None:
            kwargs["reply_markup"] = reply_markup
        await tg_call(bot.send_document, **kwargs)
    else:
        await send_text(bot, chat_id, message, reply_markup=reply_markup)
        if attach:
            document = io.BytesIO(full.encode("utf-8"))
            await tg_call(
                bot.send_document, chat_id=chat_id, document=document,
                filename="balans_hisobot.txt", caption="Barcha manzillar bo'yicha to'liq hisobot",
            )


WELCOME = """Assalomu alaykum! Men ochiq kripto hamyon manzillaridagi coinlar, tokenlar va memecoinlarni tekshiraman.

Tarmoqlar:
• Bitcoin — BTC
• Ethereum, BSC, Base, Arbitrum, Polygon, Optimism, Avalanche, Mantle — asosiy coinlar va tokenlar
• Solana — SOL, SPL va Token-2022
• Tron — TRX, TRC-20 va TRC-10
• TON — TON va Jetton tokenlari

Qanday foydalaniladi:
1. Botni kanalingizga admin qilib qo'shing va .txt faylni kanalga tashlang — bot faylni tekshiradi.
2. Yoki .txt faylni / manzillarni to'g'ridan-to'g'ri shu yerga yuboring. Kanalda yuborilgan faylni menga forward qilsangiz ham bo'ladi.

Tekshiruv faqat fayl yoki manzil yuborganingizda yoki /check buyrug'ini berganingizda bajariladi.
Natijalar shu shaxsiy chatga yuboriladi. Yangi fayl yoki manzillar oldingi saqlangan ro'yxat o'rnini egallaydi.

Buyruqlar:
/check — saqlangan manzillarni qayta tekshirish
/list — saqlangan manzillar soni
/found — topilgan coinlar va tokenlar

Faqat ochiq hamyon manzillarini yuboring. Seed-ibora yoki maxfiy kalitni hech kimga yubormang."""


FOUND_BUTTON = "💰 Topilgan coinlar"
FOUND_TEXT_PATTERN = re.compile(r"^\s*(?:💰\s*)?topilgan coinlar\s*$", re.IGNORECASE)
LEGACY_NETWORKS = {"BTC": "Bitcoin", "EVM": "EVM", "SOL": "Solana", "TRX": "Tron", "TON": "TON"}
LEGACY_ASSET = re.compile(
    r"(?:^|,\s*)(.+?):\s*(-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)(?=,\s|$)"
)


def utf16_len(text: str) -> int:
    return len(text.encode("utf-16-le")) // 2


def stored_decimal(value) -> Decimal | None:
    try:
        d = Decimal(str(value))
        return d if d.is_finite() else None
    except (InvalidOperation, ValueError, TypeError):
        return None


def history_assets(info: dict) -> list[Asset]:
    assets: list[Asset] = []
    if "assets" in info:
        for a in info.get("assets") or []:
            amount = stored_decimal(a.get("amount"))
            if amount is None or amount <= 0:
                continue
            usd = stored_decimal(a["usd"]) if a.get("usd") is not None else None
            assets.append(Asset(
                chain=a.get("chain") or info.get("kind") or "?",
                symbol=a.get("symbol") or "?",
                amount=amount,
                name=a.get("name") or "",
                contract=a.get("contract") or "",
                usd=usd,
                native=bool(a.get("native")),
                standard=a.get("standard") or "",
                raw_units=bool(a.get("raw_units")),
            ))
        return assets

    # Older history stored only a short text summary of the first five assets.
    balance = info.get("balance") or ""
    if balance in ("0", "xatolik", "tekshirilgan"):
        return assets
    kind = info.get("kind") or ""
    chain = LEGACY_NETWORKS.get(kind, kind or "?")
    for match in LEGACY_ASSET.finditer(balance):
        amount = stored_decimal(match.group(2))
        if amount is not None and amount > 0:
            assets.append(Asset(chain=chain, symbol=match.group(1), amount=amount))
    return assets


def build_found_report(items: list[tuple[str, dict]]) -> tuple[str, bytes | None]:
    sections: list[str] = []
    full_sections: list[str] = []
    asset_count = 0
    total_usd = Decimal(0)
    priced = 0

    for address, info in items:
        balance = info.get("balance")
        if "assets" not in info and balance in (None, "", "0", "xatolik", "tekshirilgan"):
            continue
        assets = history_assets(info)
        if not assets:
            continue
        idx = len(sections) + 1
        lines = [f"{idx}. {address}"]
        full_lines = [f"{idx}. {address}"]
        networks: dict[str, list[Asset]] = {}
        for a in assets:
            networks.setdefault(a.chain, []).append(a)
            asset_count += 1
            if a.usd is not None:
                total_usd += a.usd
                priced += 1
        for chain, group in networks.items():
            lines.append(f"  [{chain}]")
            full_lines.append(f"  [{chain}]")
            for a in group:
                # Bound chat rendering work; the document always contains every asset.
                if len(lines) < 200:
                    lines.append(asset_line(a))
                full_lines.append(asset_line(a, full=True))
        if "assets" not in info:
            note = "   ℹ️ Eski tarix yozuvi: to'liq ma'lumot uchun manzilni qayta tekshiring."
            lines.append(note)
            full_lines.append(note)
        if info.get("partial"):
            note = "   ⚠️ Oxirgi tekshiruvda ayrim tarmoqlarni tekshirib bo'lmadi."
            lines.append(note)
            full_lines.append(note)
        if info.get("checked_at"):
            full_lines.append(f"   Tekshirilgan vaqt: {info['checked_at']}")
        sections.append("\n".join(lines))
        full_sections.append("\n".join(full_lines))

    if not sections:
        return (
            f"💰 Topilgan coinlar\n\n"
            f"Shu paytgacha {len(items)} ta manzil tekshirildi.\n"
            "Hozircha balansi bor hamyon topilmadi.",
            None,
        )

    head_lines = [
        "💰 Topilgan coinlar",
        "",
        f"Tekshirilgan manzillar: {len(items)} ta",
        f"Balansi bor hamyonlar: {len(sections)} ta",
        f"Topilgan coin va tokenlar: {asset_count} ta",
    ]
    if priced:
        value = "< $0.01" if 0 < total_usd < Decimal("0.01") else "$" + f"{total_usd:,.2f}"
        suffix = " (narxi ma'lum bo'lgan aktivlar)" if priced < asset_count else ""
        head_lines.append(f"Umumiy qiymat: {value}{suffix}")
    head = "\n".join(head_lines)
    message = head + "\n\n" + "\n\n".join(sections)
    full = head + "\n\n" + "\n\n".join(full_sections) + "\n"
    if utf16_len(message) <= 3500:
        return message, None

    footer = "…\nBarcha topilgan coin va tokenlarning to'liq ro'yxati biriktirilgan faylda."
    budget = 3500 - utf16_len(footer) - 2
    short = head
    for i, section in enumerate(sections):
        if utf16_len(short) + 2 + utf16_len(section) <= budget:
            short += "\n\n" + section
            continue
        # Include as much as possible of the next wallet, especially if it is the first one.
        if i == 0 or budget - utf16_len(short) > 300:
            parts = section.splitlines()
            if utf16_len(short) + 2 + utf16_len(parts[0]) <= budget:
                short += "\n\n" + parts[0]
                for part in parts[1:]:
                    if utf16_len(short) + 1 + utf16_len(part) > budget:
                        break
                    short += "\n" + part
        break
    return short + "\n\n" + footer, full.encode("utf-8")


class WalletBot:
    def __init__(self, state: State):
        self.state = state
        self.lock = asyncio.Lock()
        self.client: httpx.AsyncClient | None = None
        self.checker: BalanceChecker | None = None
        self.history: dict[str, dict] = self._load_history()
        self.history_writer = PersistenceWriter()
        self.state_writer = PersistenceWriter()
        self.monitor_task: asyncio.Task | None = None
        self.webhook_stop = None

    async def save_state(self, required: bool = False):
        try:
            await self.state_writer.save(self.state.path, self.state.data, indent=2)
        except (OSError, TimeoutError) as exc:
            log.error("Holatni saqlab bo'lmadi: %s", type(exc).__name__)
            if required:
                raise ValueError("Ro'yxatni saqlab bo'lmadi. Keyinroq qayta urinib ko'ring.") from None

    def _load_history(self) -> dict[str, dict]:
        if HISTORY_PATH.exists():
            try:
                raw = json.loads(HISTORY_PATH.read_text(encoding="utf-8"))
                if isinstance(raw, dict):
                    return raw
            except (OSError, json.JSONDecodeError):
                pass
        seeded: dict[str, dict] = {}
        ts = self.state.data.get("updated_at") or now_text()
        for addr in self.state.data.get("addresses", []):
            seeded[addr] = {"kind": detect(addr) or "", "balance": "tekshirilgan", "checked_at": ts}
        return seeded

    def _save_history(self):
        tmp = HISTORY_PATH.with_suffix(".tmp")
        tmp.write_text(json.dumps(self.history, ensure_ascii=False), encoding="utf-8")
        tmp.replace(HISTORY_PATH)

    def record_history(self, results: list[Result], save: bool = True):
        ts = now_text()
        for r in results:
            if r.positive:
                bal = ", ".join(f"{a.symbol}: {a.amount}" for a in r.assets[:5])
            elif r.errors:
                bal = "xatolik"
            else:
                bal = "0"
            entry = {"kind": r.kind, "balance": bal, "checked_at": ts}
            positive = [a for a in r.assets if a.amount > 0]
            if positive:
                entry["assets"] = [
                    {
                        "chain": a.chain,
                        "symbol": a.symbol,
                        "amount": str(a.amount),
                        "name": a.name,
                        "contract": a.contract,
                        "usd": str(a.usd) if a.usd is not None else None,
                        "native": a.native,
                        "standard": a.standard,
                        "raw_units": a.raw_units,
                    }
                    for a in positive
                ]
                if r.errors:
                    entry["partial"] = True
            self.history[r.address] = entry
        if save:
            self._save_history()

    def history_keyboard(self) -> InlineKeyboardMarkup:
        n = len(self.history)
        label = f"📋 Tekshirilgan barcha manzillar ({n})" if n else "📋 Tekshirilgan barcha manzillar"
        return InlineKeyboardMarkup([
            [InlineKeyboardButton(label, callback_data="export_checked")],
            [InlineKeyboardButton(FOUND_BUTTON, callback_data="show_found")],
        ])

    async def export_checked(self, update: Update, context: ContextTypes.DEFAULT_TYPE):
        query = update.callback_query
        if not query:
            return
        owner = self.state.owner()
        if owner is not None and query.from_user and query.from_user.id != owner:
            await query.answer("Bu tugma faqat bot egasi uchun.", show_alert=True)
            return
        await query.answer("Ro'yxat tayyorlanmoqda...")
        target_chat = query.message.chat_id if query.message else owner
        if not target_chat:
            return
        if not self.history:
            await send_text(context.bot, target_chat, "Hali tekshirilgan manzillar yo'q.")
            return
        items = list(self.history.items())

        def render_history():
            pos_count = sum(1 for _, v in items if v.get("balance") not in ("0", "xatolik", "tekshirilgan", ""))
            lines = [
                f"Tekshirilgan barcha manzillar ro'yxati ({len(items)} ta)",
                f"Balansi bor: {pos_count} ta | Yangilangan: {now_text()}",
                "-" * 60,
            ]
            for idx, (addr, info) in enumerate(items, 1):
                kind = info.get("kind", "")
                bal = info.get("balance", "0")
                ts = info.get("checked_at", "")
                lines.append(f"{idx}. [{kind}] {addr} | {bal} | {ts}")
            full_text = "\n".join(lines) + "\n"
            return pos_count, full_text

        pos_count, full_text = await bounded(
            asyncio.to_thread(render_history), 60.0, "Tarix ro'yxatini tayyorlash", exclude_suspend=True,
        )
        if len(items) <= 25:
            await send_text(context.bot, target_chat, full_text)
        else:
            doc = io.BytesIO(full_text.encode("utf-8"))
            caption = f"📋 Tekshirilgan barcha manzillar: {len(items)} ta (balansi bor: {pos_count} ta)"
            try:
                await tg_call(
                    context.bot.send_document, chat_id=target_chat, document=doc,
                    filename="tekshirilgan_manzillar.txt", caption=caption,
                )
            except TelegramError:
                if owner and target_chat != owner:
                    doc.seek(0)
                    await tg_call(
                        context.bot.send_document, chat_id=owner, document=doc,
                        filename="tekshirilgan_manzillar.txt", caption=caption,
                    )

    async def found_callback(self, update: Update, context: ContextTypes.DEFAULT_TYPE):
        query = update.callback_query
        if not query:
            return
        owner = self.state.owner()
        if owner is None or not query.from_user or query.from_user.id != owner:
            await query.answer("Bu tugma faqat bot egasi uchun.", show_alert=True)
            return
        await query.answer("Topilgan coinlar tayyorlanmoqda...")
        target_chat = query.message.chat_id if query.message else owner
        if target_chat:
            await self.send_found(context.bot, target_chat)

    async def found_command(self, update: Update, context: ContextTypes.DEFAULT_TYPE):
        if not await self.authorized(update):
            return
        await self.send_found(context.bot, update.effective_chat.id)

    async def send_found(self, bot, chat_id: int):
        items = list(self.history.items())
        message, document = await bounded(
            asyncio.to_thread(build_found_report, items), 60.0,
            "Topilgan coinlar ro'yxatini tayyorlash", exclude_suspend=True,
        )
        owner = self.state.owner()

        async def deliver(target: int):
            await tg_call(bot.send_message, chat_id=target, text=message)
            if document is not None:
                await tg_call(
                    bot.send_document, chat_id=target, document=io.BytesIO(document),
                    filename="topilgan_coinlar.txt",
                    caption="💰 Topilgan barcha coin va tokenlarning to'liq ro'yxati",
                )

        try:
            await deliver(chat_id)
        except TelegramError:
            if owner and chat_id != owner:
                await deliver(owner)
            else:
                raise

    async def post_init(self, app: Application):
        self.client = make_api_client()
        self.checker = BalanceChecker(self.client, concurrency=10, client_factory=make_api_client)

        async def monitor_resume():
            # Only monitors the process itself; never starts wallet checks.
            last_wall, last_mono = time.time(), time.monotonic()
            while True:
                await asyncio.sleep(2)
                wall, mono = time.time(), time.monotonic()
                update_clock()
                if self.checker:
                    self.checker.refresh_connections()
                    self.client = self.checker.client
                if mono - last_mono > 15:
                    log.warning("Botning asosiy sikli %.1fs davomida javob bermadi.", mono - last_mono)
                last_wall, last_mono = wall, mono

        self.monitor_task = asyncio.create_task(monitor_resume())
        try:
            await bounded(app.bot.set_my_commands([
            BotCommand("start", "Botdan foydalanish"),
            BotCommand("check", "Saqlangan manzillarni tekshirish"),
            BotCommand("list", "Saqlangan manzillar soni"),
            BotCommand("found", "Topilgan coinlar"),
        ]), 30.0, "Telegram buyruqlarini o'rnatish")
        except (TelegramError, TimeoutError) as exc:
            log.warning("Telegram buyruqlari o'rnatilmadi: %s", type(exc).__name__)
        log.info("Bot ishga tushdi: @%s", app.bot.username)

    async def post_shutdown(self, app: Application):
        if self.monitor_task:
            self.monitor_task.cancel()
        client = self.checker.client if self.checker else self.client
        if client:
            try:
                await bounded(client.aclose(), 5.0, "API ulanishlarini yopish")
            except TimeoutError:
                pass

    async def authorized(self, update: Update, register: bool = False) -> bool:
        chat = update.effective_chat
        user = update.effective_user
        if not chat or chat.type != "private" or not user:
            return False
        owner = self.state.owner()
        if owner is None and register:
            self.state.data["owner_id"] = chat.id
            await self.save_state()
            log.info("Bot egasi ro'yxatga olindi.")
            return True
        if owner == chat.id:
            return True
        if update.effective_message:
            text = (
                "Bu shaxsiy bot. Undan faqat bot egasi foydalana oladi."
                if owner is not None else "Boshlash uchun /start buyrug'ini yuboring."
            )
            await update.effective_message.reply_text(text)
        return False

    async def start(self, update: Update, context: ContextTypes.DEFAULT_TYPE):
        if await self.authorized(update, register=True):
            await self.save_state()
            await update.effective_message.reply_text(WELCOME, reply_markup=self.history_keyboard())

    async def check(self, addresses: list[str]) -> list[Result]:
        assert self.checker is not None
        t0 = asyncio.get_running_loop().time()
        wall0 = time.time()
        limit_sec = max(180.0, min(900.0, len(addresses) * 0.5))
        log.info("Tekshiruv boshlandi: %d ta manzil (limit %.0fs)", len(addresses), limit_sec)
        holder = {}
        token = partial_results_var.set(holder)
        try:
            if hasattr(self.checker, "refresh_connections"):
                self.checker.refresh_connections()
            results = await bounded(
                self.checker.check_many(addresses), limit_sec,
                f"Fayl tekshiruvi ({len(addresses)} ta manzil)", exclude_suspend=True,
            )
        except asyncio.TimeoutError:
            log.error(
                "Tekshiruv vaqti tugadi (%.0fs): %d ta manzil; haqiqiy vaqt %.1fs",
                limit_sec, len(addresses), time.time() - wall0,
            )
            partial = holder.get("results") or [None] * len(addresses)
            results = [
                partial[i] if partial[i] is not None else
                Result(a, detect(a) or "", errors={"Tekshiruv": "Vaqt tugadi (timeout)"})
                for i, a in enumerate(addresses)
            ]
            log.error("Tekshiruv to'xtatildi; tayyor natijalar: %d/%d",
                      sum(r is not None for r in partial), len(addresses))
        finally:
            partial_results_var.reset(token)

        self.record_history(results, save=False)
        try:
            await self.history_writer.save(HISTORY_PATH, self.history)
        except (OSError, TimeoutError) as exc:
            log.error("Tekshiruv tarixi saqlanmadi: %s. Hisobot yuborish davom etadi.", type(exc).__name__)
        dt = asyncio.get_running_loop().time() - t0
        wall_dt = time.time() - wall0
        pos = sum(1 for r in results if r.positive)
        log.info("Tekshiruv tugadi: %d ta manzil, balansi bor: %d, vaqt: %.1fs", len(results), pos, dt)
        if wall_dt - dt > 10:
            log.warning("Tekshiruv davomida virtual mashina to'xtagan bo'lishi mumkin: haqiqiy vaqt %.1fs, faol vaqt %.1fs", wall_dt, dt)
        return results

    async def read_document(self, message) -> str:
        doc = message.document
        if doc.file_size and doc.file_size > MAX_FILE_BYTES:
            raise ValueError("Fayl juda katta. Hajmi 20 MB dan oshmaydigan .txt fayl yuboring.")
        try:
            file = await bounded(
                doc.get_file(read_timeout=60, write_timeout=60, connect_timeout=30),
                90.0, "Telegram fayl ma'lumoti", exclude_suspend=True,
            )
            data = bytes(await bounded(
                file.download_as_bytearray(read_timeout=120, write_timeout=60, connect_timeout=30),
                150.0, "Telegram faylini yuklash", exclude_suspend=True,
            ))
        except TimeoutError:
            log.error("Faylni yuklab olish vaqti tugadi.")
            raise ValueError("Faylni yuklab olish vaqti tugadi. Faylni qayta yuboring.") from None
        if len(data) > MAX_FILE_BYTES:
            raise ValueError("Fayl juda katta. Hajmi 20 MB dan oshmaydigan .txt fayl yuboring.")
        try:
            return decode_file(data)
        except UnicodeError:
            raise ValueError("Fayl kodlanishini o'qib bo'lmadi. UTF-8 formatidagi .txt fayl yuboring.") from None

    def prepare(self, text: str, source: str, save: bool = True) -> tuple[list[str], str]:
        extracted = extract_addresses(text)
        if not extracted.addresses:
            raise ValueError("To'g'ri ochiq hamyon manzili topilmadi. BTC, EVM, Solana, TRX yoki TON manzillarini yuboring. Oldingi ro'yxat o'zgartirilmadi.")
        if len(extracted.addresses) > MAX_ADDRESSES:
            raise ValueError(f"Manzillar juda ko'p. Bir martada ko'pi bilan {MAX_ADDRESSES} ta manzil yuboring. Oldingi ro'yxat o'zgartirilmadi.")
        self.state.data.update({
            "addresses": extracted.addresses,
            "source": source,
            "updated_at": now_text(),
        })
        if save:
            self.state.save()
        notes = []
        if extracted.duplicates:
            notes.append(f"Takrorlangan manzillar olib tashlandi: {extracted.duplicates}")
        if extracted.invalid:
            notes.append(f"Noto'g'ri manzilga o'xshash qiymatlar o'tkazib yuborildi: {extracted.invalid}")
        return extracted.addresses, "\n".join(notes)

    async def prepare_async(self, text: str, source: str) -> tuple[list[str], str]:
        # Parse large inputs off the event loop before changing shared state.
        extracted = await bounded(
            asyncio.to_thread(extract_addresses, text), 60.0,
            "Manzillarni o'qish", exclude_suspend=True,
        )
        if not extracted.addresses or len(extracted.addresses) > MAX_ADDRESSES:
            # Reuse validation messages; invalid input does not change state.
            if not extracted.addresses:
                raise ValueError("To'g'ri ochiq hamyon manzili topilmadi. BTC, EVM, Solana, TRX yoki TON manzillarini yuboring. Oldingi ro'yxat o'zgartirilmadi.")
            raise ValueError(f"Manzillar juda ko'p. Bir martada ko'pi bilan {MAX_ADDRESSES} ta manzil yuboring. Oldingi ro'yxat o'zgartirilmadi.")
        self.state.data.update({
            "addresses": extracted.addresses,
            "source": source,
            "updated_at": now_text(),
        })
        await self.save_state(required=True)
        notes = []
        if extracted.duplicates:
            notes.append(f"Takrorlangan manzillar olib tashlandi: {extracted.duplicates}")
        if extracted.invalid:
            notes.append(f"Noto'g'ri manzilga o'xshash qiymatlar o'tkazib yuborildi: {extracted.invalid}")
        return extracted.addresses, "\n".join(notes)

    async def send_to_report_channel(self, bot, results: list[Result], prefix: str = "", skip_chat_id: int | None = None):
        target = self.state.data.get("report_channel_id")
        if not target or target == skip_chat_id:
            return
        try:
            await bounded(
                send_report(bot, target, results, prefix, reply_markup=self.history_keyboard()),
                90.0, "Hisobot kanaliga yuborish", exclude_suspend=True,
            )
        except (TelegramError, asyncio.TimeoutError) as exc:
            log.warning("Hisobot kanaliga yuborilmadi (%s): %s", target, type(exc).__name__)

    async def bind_channel(self, bot, channel_id: int, title: str) -> bool:
        if not await self.channel_allowed(bot, channel_id):
            return False
        self.state.data["report_channel_id"] = channel_id
        self.state.data["report_channel_title"] = title[:200]
        await self.save_state()
        return True

    async def set_channel(self, update: Update, context: ContextTypes.DEFAULT_TYPE):
        msg = update.effective_message
        if not msg:
            return
        if update.channel_post:
            chat = update.channel_post.chat
            title = chat.title or str(chat.id)
            if await self.bind_channel(context.bot, chat.id, title):
                try:
                    await send_text(context.bot, chat.id, f"✅ «{title}» kanali ulandi. Endi barcha balans hisobotlari shu kanalga yuboriladi.")
                except TelegramError:
                    pass
                owner = self.state.owner()
                if owner:
                    try:
                        await send_text(context.bot, owner, f"✅ «{title}» kanali hisobot kanali sifatida ulandi.")
                    except TelegramError:
                        pass
            return
        if not await self.authorized(update):
            return
        if not context.args:
            current = self.state.data.get("report_channel_title") or self.state.data.get("report_channel_id")
            info = f"Hozirgi hisobot kanali: {current}\n\n" if current else ""
            await msg.reply_text(
                info + "Kanalni ulash uchun quyidagilardan birini qiling:\n"
                "1. «Scan wallet» kanalidagi istalgan xabarni menga forward qiling\n"
                "2. Yoki kanal ichida /setchannel deb yozing\n"
                "3. Yoki /setchannel @kanal_username (yoki kanal ID) yuboring."
            )
            return
        raw = context.args[0].strip()
        try:
            chat_ref = int(raw) if raw.lstrip("-").isdigit() else raw
            chat = await bounded(context.bot.get_chat(chat_ref), 90.0, "Telegram kanalini olish", exclude_suspend=True)
        except (TelegramError, TimeoutError):
            await msg.reply_text("Kanal topilmadi. Avval botni kanalga admin qilib qo'shing va to'g'ri @username yoki ID kiriting.")
            return
        title = chat.title or str(chat.id)
        if not await self.bind_channel(context.bot, chat.id, title):
            await msg.reply_text("Bu kanalga ulab bo'lmadi: bot ham, siz ham kanal admini bo'lishingiz kerak.")
            return
        await msg.reply_text(f"✅ «{title}» kanali ulandi! Endi barcha balans hisobotlari shu kanalga ham yuboriladi.")

    async def channel_text(self, update: Update, context: ContextTypes.DEFAULT_TYPE):
        post = update.channel_post
        if not post:
            return
        text = (post.text or "").strip()
        chat = post.chat
        title = (chat.title or "").strip()
        if text.startswith("/setchannel"):
            await self.set_channel(update, context)
            return
        if title.lower() == "scan wallet" and self.state.data.get("report_channel_id") != chat.id:
            if await self.bind_channel(context.bot, chat.id, title):
                owner = self.state.owner()
                if owner:
                    try:
                        await send_text(context.bot, owner, f"✅ «{title}» kanali avtomatik ulandi! Endi balans hisobotlari shu kanalga yuboriladi.")
                    except TelegramError:
                        pass

    async def direct(self, update: Update, context: ContextTypes.DEFAULT_TYPE):
        if not await self.authorized(update):
            return
        message = update.effective_message
        if not message:
            return
        # Detect forwarded post from a channel (without a .txt document) to bind report channel
        fwd = getattr(message, "forward_origin", None)
        if not message.document and fwd is not None and getattr(fwd, "type", None) == "channel":
            fchat = getattr(fwd, "chat", None)
            if fchat is not None:
                title = fchat.title or str(fchat.id)
                if await self.bind_channel(context.bot, fchat.id, title):
                    await message.reply_text(f"✅ «{title}» kanali ulandi! Endi barcha balans hisobotlari shu kanalga ham yuboriladi.")
                    return
                await message.reply_text(f"«{title}» kanaliga ulab bo'lmadi. Avval @{context.bot.username} botini shu kanalga admin qilib qo'shing (xabar yuborish ruxsati bilan).")
                return
        if self.lock.locked() and message.document:
            try:
                await bounded(message.reply_text("📥 Fayl qabul qilindi, navbatga qo'yildi..."), 30.0, "Navbat xabari")
            except (TelegramError, TimeoutError):
                pass
        async with self.lock:
            try:
                if message.document:
                    name = message.document.file_name or ""
                    if not name.lower().endswith(".txt"):
                        raise ValueError("Iltimos, ochiq hamyon manzillari yozilgan .txt fayl yuboring.")
                    text = await self.read_document(message)
                    source = name[:200]
                else:
                    text = message.text or message.caption or ""
                    source = "Shaxsiy xabar"
                addresses, notes = await self.prepare_async(text, source)
            except ValueError as exc:
                await message.reply_text(str(exc))
                return
            await message.reply_text(f"{len(addresses)} ta manzil saqlandi. Balanslar tekshirilmoqda...")
            results = await self.check(addresses)
            await send_report(context.bot, message.chat_id, results, notes, reply_markup=self.history_keyboard())
            await self.send_to_report_channel(context.bot, results, f"📄 Manba: {source}" + (f"\n{notes}" if notes else ""), skip_chat_id=message.chat_id)
            await self.save_state()

    async def channel_allowed(self, bot, channel_id: int) -> bool:
        owner = self.state.owner()
        if owner is None:
            return True
        try:
            admins = await bounded(bot.get_chat_administrators(channel_id), 90.0, "Kanal administratorlarini tekshirish", exclude_suspend=True)
        except (TelegramError, TimeoutError) as exc:
            log.warning("Kanal administratorlarini tekshirib bo'lmadi: %s", type(exc).__name__)
            return False
        return any(a.user.id == owner for a in admins)

    async def channel_document(self, update: Update, context: ContextTypes.DEFAULT_TYPE):
        message = update.channel_post
        if not message or not message.document:
            return
        name = message.document.file_name or ""
        if not name.lower().endswith(".txt"):
            return
        channel_id = message.chat_id
        if not await self.channel_allowed(context.bot, channel_id):
            log.warning("Kanal fayli o'tkazib yuborildi: bot egasi kanal administratori emas.")
            return

        async with self.lock:
            title = (message.chat.title or str(channel_id))[:200]
            try:
                text = await self.read_document(message)
                addresses, notes = await self.prepare_async(text, f"Kanal: {title} / {name[:200]}")
            except ValueError as exc:
                await self.channel_notice(context.bot, channel_id, str(exc))
                return
            self.state.data["last_channel_id"] = channel_id
            await self.save_state()
            results = await self.check(addresses)
            prefix = f"📢 «{title}» kanalidagi fayl: {name[:200]}"
            if notes:
                prefix += "\n" + notes

            owner = self.state.owner()
            delivered = False
            if owner is not None:
                try:
                    await send_report(context.bot, owner, results, prefix, reply_markup=self.history_keyboard())
                    delivered = True
                except (TelegramError, TimeoutError) as exc:
                    log.warning("Egaga hisobot yuborilmadi: %s", type(exc).__name__)

            if POST_TO_CHANNEL == "always":
                try:
                    await send_report(context.bot, channel_id, results, prefix, reply_markup=self.history_keyboard())
                except (TelegramError, TimeoutError) as exc:
                    log.warning("Kanalga hisobot yuborilmadi: %s", type(exc).__name__)
            elif POST_TO_CHANNEL == "auto" and not delivered:
                short = summary(results)
                short += f"\n\nTo'liq hisobotni shaxsiy chatda olish uchun @{context.bot.username} botiga /start yuboring."
                try:
                    await send_text(context.bot, channel_id, short)
                except TelegramError as exc:
                    log.warning("Kanalga xabar yuborilmadi: %s", type(exc).__name__)

            await self.send_to_report_channel(context.bot, results, prefix, skip_chat_id=channel_id)
            await self.save_state()

    async def channel_notice(self, bot, channel_id: int, text: str):
        owner = self.state.owner()
        if owner is not None:
            try:
                await send_text(bot, owner, text)
                return
            except TelegramError:
                pass
        if POST_TO_CHANNEL != "never":
            try:
                await send_text(bot, channel_id, text)
            except TelegramError as exc:
                log.warning("Kanalga xabar yuborilmadi: %s", type(exc).__name__)

    async def check_saved(self, update: Update, context: ContextTypes.DEFAULT_TYPE):
        if not await self.authorized(update):
            return
        async with self.lock:
            addresses = list(self.state.data["addresses"])
            if not addresses:
                await update.effective_message.reply_text("Saqlangan manzillar yo'q. .txt fayl yoki ochiq hamyon manzillarini yuboring.")
                return
            await update.effective_message.reply_text(f"{len(addresses)} ta manzil tekshirilmoqda...")
            results = await self.check(addresses)
            await send_report(context.bot, update.effective_chat.id, results, reply_markup=self.history_keyboard())
            await self.send_to_report_channel(context.bot, results, f"📄 Manba: {self.state.data.get('source', '')}", skip_chat_id=update.effective_chat.id)
            await self.save_state()

    async def list_saved(self, update: Update, context: ContextTypes.DEFAULT_TYPE):
        if not await self.authorized(update):
            return
        addresses = self.state.data["addresses"]
        counts = {"BTC": 0, "EVM": 0, "SOL": 0, "TRX": 0, "TON": 0}
        for a in addresses:
            kind = detect(a)
            if kind:
                counts[kind] += 1
        lines = [
            f"📋 Saqlangan manzillar: {len(addresses)}", "",
            f"BTC: {counts['BTC']}",
            f"EVM (Ethereum, BSC va boshqalar): {counts['EVM']}",
            f"SOL: {counts['SOL']}",
            f"TRX: {counts['TRX']}",
            f"TON: {counts['TON']}",
        ]
        if addresses:
            lines.append(f"Manba: {self.state.data.get('source', '')}")
        await update.effective_message.reply_text("\n".join(lines), reply_markup=self.history_keyboard())

    async def error_handler(self, update: object, context: ContextTypes.DEFAULT_TYPE):
        exc = context.error
        if isinstance(exc, Conflict):
            log.error("409 Conflict: shu token bilan boshqa bot nusxasi ishlayapti. Bu nusxa to'xtatildi.")
            if self.webhook_stop:
                self.webhook_stop()
            else:
                context.application.stop_running()
            return
        log.error("Bot xatoligi: %s", type(exc).__name__, exc_info=(type(exc), exc, exc.__traceback__) if exc else None)
        if isinstance(update, Update) and update.effective_chat and update.effective_chat.type == "private":
            if update.effective_chat.id == self.state.owner():
                try:
                    await send_text(context.bot, update.effective_chat.id, "Xatolik yuz berdi. Iltimos, birozdan so'ng qayta urinib ko'ring.")
                except TelegramError:
                    pass


def build_application(token: str, wallet: WalletBot) -> Application:
    app = (
        ApplicationBuilder()
        .token(token)
        .concurrent_updates(256)
        .connect_timeout(30)
        .read_timeout(60)
        .write_timeout(60)
        .media_write_timeout(120)
        .pool_timeout(30)
        .post_init(wallet.post_init)
        .post_shutdown(wallet.post_shutdown)
        .build()
    )
    # Preserve the builder's Telegram settings while adding hard request deadlines.
    for request in app.bot._request:
        if isinstance(request, HTTPXRequest):
            request.__class__ = BoundedTelegramRequest

    private = filters.ChatType.PRIVATE & filters.UpdateType.MESSAGE
    app.add_handler(CommandHandler(["start", "help"], wallet.start, filters=private))
    app.add_handler(CommandHandler("check", wallet.check_saved, filters=private))
    app.add_handler(CommandHandler("list", wallet.list_saved, filters=private))
    app.add_handler(CommandHandler("found", wallet.found_command, filters=private))
    app.add_handler(MessageHandler(
        private & filters.TEXT & ~filters.COMMAND & filters.Regex(FOUND_TEXT_PATTERN),
        wallet.found_command,
    ))
    app.add_handler(CommandHandler("setchannel", wallet.set_channel, filters=private))
    app.add_handler(MessageHandler(
        filters.UpdateType.CHANNEL_POST & filters.Document.ALL, wallet.channel_document
    ))
    app.add_handler(MessageHandler(
        filters.UpdateType.CHANNEL_POST & filters.TEXT, wallet.channel_text
    ))
    app.add_handler(MessageHandler(
        private & (filters.Document.ALL | (filters.TEXT & ~filters.COMMAND)), wallet.direct
    ))
    app.add_handler(CallbackQueryHandler(wallet.export_checked, pattern="^export_checked$"))
    app.add_handler(CallbackQueryHandler(wallet.found_callback, pattern="^show_found$"))
    app.add_error_handler(wallet.error_handler)
    return app


def configured_webhook_url() -> str:
    return (os.environ.get("WEBHOOK_URL", "").strip()
            or os.environ.get("RENDER_EXTERNAL_URL", "").strip())


def webhook_secret(token: str) -> str:
    key = os.environ.get("WEBHOOK_SECRET", "").strip() or token
    if not key:
        raise ValueError("Webhook uchun TELEGRAM_BOT_TOKEN yoki WEBHOOK_SECRET kerak.")
    return hmac.new(
        key.encode("utf-8"), b"wallet-checker-bot:telegram-webhook:v1", hashlib.sha256
    ).hexdigest()


def build_webhook_app(app: Application, base_url: str, wallet: WalletBot | None = None):
    from collections import OrderedDict
    from contextlib import asynccontextmanager

    from starlette.applications import Starlette
    from starlette.requests import Request
    from starlette.responses import PlainTextResponse
    from starlette.routing import Route

    parsed = urlsplit(base_url)
    if (parsed.scheme != "https" or not parsed.netloc or parsed.username
            or parsed.password or parsed.query or parsed.fragment):
        raise ValueError("WEBHOOK_URL yoki RENDER_EXTERNAL_URL to'g'ri HTTPS manzil bo'lishi kerak.")
    callback_url = base_url.rstrip("/")
    if not callback_url.endswith("/webhook"):
        callback_url += "/webhook"
    secret = webhook_secret(app.bot.token)
    seen: OrderedDict[int, None] = OrderedDict()
    ready = False

    async def retry(factory, label: str):
        from telegram.error import NetworkError
        for attempt in range(4):
            try:
                return await bounded(factory(), 100.0, label)
            except (NetworkError, TimeoutError) as exc:
                if attempt == 3:
                    raise RuntimeError(f"{label} bajarilmadi ({type(exc).__name__}).") from None
                log.warning("%s bajarilmadi (%s), qayta uriniladi.", label, type(exc).__name__)
                await asyncio.sleep(2 ** attempt)

    @asynccontextmanager
    async def lifespan(web):
        nonlocal ready
        initialized = False
        try:
            await retry(app.initialize, "Telegram botini ishga tushirish")
            initialized = True
            if app.post_init:
                await app.post_init(app)
            await app.start()
            result = await retry(
                lambda: app.bot.set_webhook(
                    url=callback_url,
                    secret_token=secret,
                    allowed_updates=["message", "channel_post", "callback_query"],
                    drop_pending_updates=False,
                ),
                "Telegram webhook o'rnatish",
            )
            if not result:
                raise RuntimeError("Telegram webhook o'rnatilmadi.")
            ready = True
            log.info("Bot webhook rejimida ishlayapti.")
            yield
        finally:
            ready = False
            # Keep the registered webhook: Render sleeps and redeploys instances,
            # and Telegram must still be able to wake the service.
            if initialized:
                if app.running:
                    try:
                        await bounded(app.stop(), 15.0, "Webhook botini to'xtatish")
                    except Exception as exc:
                        log.warning("Webhook botini to'xtatishda xatolik: %s", type(exc).__name__)
                try:
                    if not app.running:
                        await bounded(app.shutdown(), 5.0, "Telegram ulanishlarini yopish")
                except Exception as exc:
                    log.warning("Telegram ulanishlarini yopishda xatolik: %s", type(exc).__name__)
            if app.post_shutdown:
                try:
                    await bounded(app.post_shutdown(app), 6.0, "Bot resurslarini yopish")
                except Exception as exc:
                    log.warning("Bot resurslarini yopishda xatolik: %s", type(exc).__name__)

    async def health(request: Request):
        return PlainTextResponse("ok", status_code=200)

    async def receive(request: Request):
        supplied = request.headers.get("X-Telegram-Bot-Api-Secret-Token", "")
        if not hmac.compare_digest(supplied.encode("utf-8"), secret.encode("utf-8")):
            return PlainTextResponse("forbidden", status_code=403)
        if not ready:
            return PlainTextResponse("not ready", status_code=503)

        body = bytearray()
        async for chunk in request.stream():
            body.extend(chunk)
            if len(body) > 1024 * 1024:
                return PlainTextResponse("payload too large", status_code=413)
        try:
            data = json.loads(body)
            if (not isinstance(data, dict) or type(data.get("update_id")) is not int):
                raise ValueError("invalid update")
            update = Update.de_json(data, app.bot)
            if update is None:
                raise ValueError("invalid update")
        except (ValueError, TypeError, KeyError, AttributeError):
            return PlainTextResponse("bad request", status_code=400)

        if update.update_id in seen:
            return PlainTextResponse("ok", status_code=200)
        if app.update_queue.qsize() >= 1000:
            return PlainTextResponse("busy", status_code=503)
        app.update_queue.put_nowait(update)
        seen[update.update_id] = None
        if len(seen) > 2048:
            seen.popitem(last=False)
        return PlainTextResponse("ok", status_code=200)

    web = Starlette(
        routes=[
            Route("/", health, methods=["GET", "HEAD"]),
            Route("/health", health, methods=["GET", "HEAD"]),
            Route("/webhook", receive, methods=["POST"]),
        ],
        lifespan=lifespan,
    )
    web.state.wallet = wallet
    return web


def run_webhook_server(app: Application, base_url: str, wallet: WalletBot | None = None):
    import uvicorn

    web = build_webhook_app(app, base_url, wallet)
    config = uvicorn.Config(
        web,
        host="0.0.0.0",
        port=int(os.environ.get("PORT", "10000")),
        log_config=None,
        access_log=False,
        lifespan="on",
        timeout_graceful_shutdown=10,
    )
    server = uvicorn.Server(config)

    def stop_running():
        server.should_exit = True

    # PTB's default stop_running() stops the event loop used by run_polling().
    if wallet is not None:
        wallet.webhook_stop = stop_running
    server.run()


def main():
    handler = logging.StreamHandler(sys.stdout)
    handler.setFormatter(RedactingFormatter("%(asctime)s %(levelname)s %(name)s: %(message)s"))
    logging.basicConfig(level=logging.INFO, handlers=[handler])
    # HTTP request logs can contain the Telegram token in the URL.
    logging.getLogger("httpx").setLevel(logging.WARNING)
    logging.getLogger("httpcore").setLevel(logging.WARNING)

    if not TOKEN:
        raise SystemExit("TELEGRAM_BOT_TOKEN muhit o'zgaruvchisi o'rnatilmagan.")
    if POST_TO_CHANNEL not in ("auto", "always", "never"):
        raise SystemExit("POST_TO_CHANNEL qiymati auto, always yoki never bo'lishi kerak.")

    lock = open(BASE / ".bot.lock", "w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        raise SystemExit("Botning boshqa nusxasi allaqachon ishlayapti.")

    wallet = WalletBot(State())
    app = build_application(TOKEN, wallet)
    webhook_url = configured_webhook_url()
    if webhook_url:
        run_webhook_server(app, webhook_url, wallet)
        return
    app.run_polling(
        allowed_updates=["message", "channel_post", "callback_query"],
        drop_pending_updates=False,
        bootstrap_retries=3,
    )


if __name__ == "__main__":
    main()
