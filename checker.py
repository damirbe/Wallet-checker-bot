"""Read-only public balance checks for user-supplied public wallet addresses."""
from __future__ import annotations

import asyncio
import math
import weakref
from contextvars import ContextVar
import hashlib
import logging
import random
import re
from dataclasses import dataclass, field
from datetime import datetime, timezone
from decimal import Decimal
from email.utils import parsedate_to_datetime

import httpx

log = logging.getLogger(__name__)

B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
B58_INDEX = {c: i for i, c in enumerate(B58)}
BECH32 = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"

BTC_APIS = [
    "https://blockstream.info/api/address/",
    "https://mempool.space/api/address/",
]
BTC_BATCH_URL = "https://blockchain.info/balance?active="
BTC_BLOCKCYPHER_URL = "https://api.blockcypher.com/v1/btc/main/addrs/"
BTC_EXTRA_APIS = ["https://mempool.emzy.de/api/address/"]
BTC_BATCH_SIZE = 25
BTC_SUBBATCH_SIZE = 10
BTC_BLOCKCYPHER_SIZE = 5
BTC_PRIMARY_INTERVAL = 0.35
BTC_FALLBACK_INTERVAL = 0.15
BTC_FALLBACK_CONCURRENCY = 3
BTC_REQUEST_TIMEOUT = 10.0
BTC_CONNECT_TIMEOUT = 4.0
BTC_PROVIDER_COOLDOWN = 30.0
BTC_MAX_RETRY_WAIT = 12.0

ETH_APIS = [
    "https://ethereum-rpc.publicnode.com",
    "https://cloudflare-eth.com",
    "https://eth.drpc.org",
]
BSC_APIS = [
    "https://bsc-rpc.publicnode.com",
    "https://bsc-dataseed.binance.org",
    "https://bsc-dataseed1.defibit.io",
]
TRON_APIS = ["https://api.trongrid.io/v1/accounts/"]


def _base58check(address: str) -> bytes | None:
    if not address or len(address) > 35:
        return None
    n = 0
    try:
        for c in address:
            n = n * 58 + B58_INDEX[c]
    except KeyError:
        return None
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
    raw = b"\0" * (len(address) - len(address.lstrip("1"))) + raw
    if len(raw) != 25:
        return None
    payload, checksum = raw[:-4], raw[-4:]
    digest = hashlib.sha256(hashlib.sha256(payload).digest()).digest()
    return payload if digest[:4] == checksum else None


def _valid_segwit(address: str) -> bool:
    if not 8 <= len(address) <= 90:
        return False
    if address.lower() != address and address.upper() != address:
        return False
    a = address.lower()
    if not a.startswith("bc1"):
        return False
    try:
        data = [BECH32.index(c) for c in a[3:]]
    except ValueError:
        return False
    if len(data) < 7:
        return False
    chk = 1
    expanded = [ord(c) >> 5 for c in "bc"] + [0] + [ord(c) & 31 for c in "bc"]
    for value in expanded + data:
        top = chk >> 25
        chk = ((chk & 0x1FFFFFF) << 5) ^ value
        for i, gen in enumerate((0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3)):
            if (top >> i) & 1:
                chk ^= gen
    version = data[0]
    if version > 16 or chk != (1 if version == 0 else 0x2BC830A3):
        return False
    acc = bits = 0
    program = []
    for value in data[1:-6]:
        acc = (acc << 5) | value
        bits += 5
        while bits >= 8:
            bits -= 8
            program.append((acc >> bits) & 255)
        acc &= (1 << bits) - 1
    if bits >= 5 or acc:
        return False
    if not 2 <= len(program) <= 40:
        return False
    if version == 0 and len(program) not in (20, 32):
        return False
    return True



import base64
import time
import unicodedata
from urllib.parse import urljoin, urlparse

SOL_APIS = ["https://api.mainnet-beta.solana.com", "https://solana-rpc.publicnode.com"]
SPL_PROGRAM = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
TOKEN2022_PROGRAM = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"
MULTICALL = "0xcA11bde05977b3631167028862bE2a173976CA11"


@dataclass(frozen=True)
class EVMChain:
    name: str
    chain_id: int
    symbol: str
    rpcs: tuple[str, ...]
    tokens: str
    price_id: str


EVM_CHAINS = [
    EVMChain("Ethereum", 1, "ETH", tuple(ETH_APIS), "routescan", "ethereum"),
    EVMChain("BSC", 56, "BNB", tuple(BSC_APIS), "binplorer", "binancecoin"),
    EVMChain("Base", 8453, "ETH", ("https://base-rpc.publicnode.com", "https://mainnet.base.org"), "lifi", "ethereum"),
    EVMChain("Arbitrum", 42161, "ETH", ("https://arbitrum-one-rpc.publicnode.com", "https://arb1.arbitrum.io/rpc"), "lifi", "ethereum"),
    EVMChain("Polygon", 137, "POL", ("https://polygon-bor-rpc.publicnode.com", "https://polygon-rpc.com"), "lifi", "polygon-ecosystem-token"),
    EVMChain("Optimism", 10, "ETH", ("https://optimism-rpc.publicnode.com", "https://mainnet.optimism.io"), "lifi", "ethereum"),
    EVMChain("Avalanche", 43114, "AVAX", ("https://avalanche-c-chain-rpc.publicnode.com", "https://api.avax.network/ext/bc/C/rpc"), "routescan", "avalanche-2"),
    EVMChain("Mantle", 5000, "MNT", ("https://mantle-rpc.publicnode.com", "https://rpc.mantle.xyz"), "routescan", "mantle"),
]


def _ton_decode(address: str) -> bytes | None:
    if not re.fullmatch(r"(?:UQ|EQ)[A-Za-z0-9_-]{46}", address):
        return None
    try:
        raw = base64.urlsafe_b64decode(address)
    except ValueError:
        return None
    if len(raw) != 36:
        return None
    crc = 0
    for b in raw[:34]:
        crc ^= b << 8
        for _ in range(8):
            crc = ((crc << 1) ^ 0x1021) & 0xFFFF if crc & 0x8000 else (crc << 1) & 0xFFFF
    return raw[1:34] if crc == int.from_bytes(raw[34:], "big") else None


def _solana_valid(address: str) -> bool:
    if not re.fullmatch(r"[1-9A-HJ-NP-Za-km-z]{32,44}", address):
        return False
    n = 0
    for c in address:
        n = n * 58 + B58_INDEX[c]
    size = (n.bit_length() + 7) // 8
    size += len(address) - len(address.lstrip("1"))
    return size == 32


def detect(address: str) -> str | None:
    """Detect the network of a public mainnet wallet address."""
    if re.fullmatch(r"0x[a-fA-F0-9]{40}", address):
        return "EVM"
    if address.lower().startswith("bc1") and _valid_segwit(address):
        return "BTC"
    if address.startswith(("1", "3", "T")):
        payload = _base58check(address)
        if payload is not None:
            if address[0] == "1" and payload[0] == 0x00:
                return "BTC"
            if address[0] == "3" and payload[0] == 0x05:
                return "BTC"
            if address[0] == "T" and payload[0] == 0x41:
                return "TRX"
    if _ton_decode(address) is not None:
        return "TON"
    if _solana_valid(address):
        return "SOL"
    return None


def address_key(address: str) -> str:
    if address.startswith("0x") or (address.lower().startswith("bc1") and _valid_segwit(address)):
        return address.lower()
    ton = _ton_decode(address)
    if ton is not None:
        return "ton:" + ton.hex()
    return address


@dataclass
class Extraction:
    addresses: list[str] = field(default_factory=list)
    invalid: int = 0
    duplicates: int = 0


def extract_addresses(text: str) -> Extraction:
    out = Extraction()
    seen: set[str] = set()
    pattern = r"(?<![A-Za-z0-9_-])(?:UQ|EQ)[A-Za-z0-9_-]{46}(?![A-Za-z0-9_-])|[A-Za-z0-9_]+"
    for token in re.findall(pattern, text):
        kind = detect(token)
        if kind:
            key = address_key(token)
            if key in seen:
                out.duplicates += 1
            else:
                seen.add(key)
                out.addresses.append(token.lower() if kind == "BTC" and token.lower().startswith("bc1") else token)
        elif (
            re.fullmatch(r"0[xX][a-fA-F0-9]{30,}", token)
            or re.fullmatch(r"[13][1-9A-HJ-NP-Za-km-z]{25,34}", token)
            or re.fullmatch(r"T[1-9A-HJ-NP-Za-km-z]{33}", token)
            or re.fullmatch(r"(?i)bc1[a-z0-9]{20,87}", token)
            or re.fullmatch(r"(?:UQ|EQ)[A-Za-z0-9_-]{46}", token)
        ):
            out.invalid += 1
    return out


def decode_file(data: bytes) -> str:
    if data.startswith((b"\xff\xfe", b"\xfe\xff")):
        return data.decode("utf-16")
    return data.decode("utf-8-sig")


def clean(value, limit: int = 64) -> str:
    if value is None:
        return ""
    text = "".join(c if c.isprintable() else " " for c in str(value))
    text = "".join(c for c in text if unicodedata.category(c) != "Cf")
    return " ".join(text.split())[:limit]


def short(address: str) -> str:
    return address if len(address) <= 14 else f"{address[:6]}...{address[-4:]}"


def number(value) -> Decimal | None:
    if value is None or isinstance(value, bool):
        return None
    try:
        d = Decimal(str(value))
        return d if d.is_finite() else None
    except (ArithmeticError, ValueError):
        return None


def units(raw, decimals) -> Decimal:
    n = int(raw)
    d = int(decimals)
    if n < 0 or not 0 <= d <= 255:
        raise ValueError("Invalid token amount")
    return Decimal(f"{n}e-{d}")


@dataclass
class Asset:
    chain: str
    symbol: str
    amount: Decimal
    name: str = ""
    contract: str = ""
    usd: Decimal | None = None
    native: bool = False
    standard: str = ""
    raw_units: bool = False
    price_id: str = ""


@dataclass
class Result:
    address: str
    kind: str
    assets: list[Asset] = field(default_factory=list)
    errors: dict[str, str] = field(default_factory=dict)
    warnings: list[str] = field(default_factory=list)
    unconfirmed: Decimal = Decimal(0)
    checked: bool = False

    @property
    def positive(self) -> bool:
        return any(a.amount > 0 for a in self.assets)

    def add(self, chain: str, symbol, raw, decimals=0, *, name="", contract="",
            price=None, usd=None, native=False, standard="", price_id="") -> Asset | None:
        raw_units = decimals is None
        amount = units(raw, 0 if raw_units else decimals)
        if amount == 0:
            return None
        value = number(usd)
        p = number(price)
        if value is None and p is not None and p >= 0 and not raw_units:
            value = amount * p
        asset = Asset(
            chain=chain, symbol=clean(symbol, 32) or short(contract) or "?",
            amount=amount, name=clean(name), contract=clean(contract, 100),
            usd=value, native=native, standard=standard, raw_units=raw_units,
            price_id=price_id,
        )
        self.assets.append(asset)
        return asset


class APIError(RuntimeError):
    pass


class ResumedError(RuntimeError):
    """The virtual machine resumed after a suspension."""


_background_tasks: set[asyncio.Task] = set()
_clock_offset = time.time() - time.monotonic()
_suspend_generation = 0
_suspended_total = 0.0
partial_results_var: ContextVar = ContextVar("partial_results", default=None)


def update_clock() -> int:
    """Detect VM suspension: wall time advances while the monotonic clock does not."""
    global _clock_offset, _suspend_generation, _suspended_total
    offset = time.time() - time.monotonic()
    diff = offset - _clock_offset
    if diff >= 10:
        _suspend_generation += 1
        _suspended_total += diff
        _clock_offset = offset
        log.warning(
            "Virtual mashina to'xtatilgandan keyin uyg'ondi yoki soat o'zgardi: %.1fs. "
            "Eski tarmoq ulanishlari yangilanadi.", diff,
        )
    elif diff <= -10:
        _clock_offset = offset
        log.warning("Tizim soati orqaga o'zgardi: %.1fs", -diff)
    return _suspend_generation


def _finished(task: asyncio.Future):
    _background_tasks.discard(task)
    if not task.cancelled():
        task.exception()


def spawn(coro) -> asyncio.Task:
    task = asyncio.ensure_future(coro)
    _background_tasks.add(task)
    task.add_done_callback(_finished)
    return task


def discard(task: asyncio.Future):
    """Cancel without waiting for a task whose cleanup may never finish."""
    if not task.done():
        task.cancel()
    _background_tasks.add(task)
    task.add_done_callback(_finished)


class _Monitor:
    def __init__(self):
        self.callbacks = {}
        self.task = None

    def add(self, callback):
        key = object()
        self.callbacks[key] = callback
        if self.task is None or self.task.done():
            self.task = asyncio.get_running_loop().create_task(self.run())
        return key

    def remove(self, key):
        self.callbacks.pop(key, None)

    async def run(self):
        try:
            while self.callbacks:
                await asyncio.sleep(0.5)
                update_clock()
                for callback in list(self.callbacks.values()):
                    callback()
        finally:
            if self.task is asyncio.current_task():
                self.task = None


_monitors = weakref.WeakKeyDictionary()


async def bounded(awaitable, timeout: float, label: str = "operation", *,
                  resume_abort: bool = False, exclude_suspend: bool = False):
    """Hard timeout that never waits indefinitely for cancellation cleanup."""
    loop = asyncio.get_running_loop()
    generation = update_clock()
    start_mono = time.monotonic()
    start_wall = time.time()
    start_suspended = _suspended_total
    task = asyncio.ensure_future(awaitable)
    expired = loop.create_future()

    def check():
        if expired.done() or task.done():
            return
        current = update_clock()
        mono = time.monotonic() - start_mono
        wall = time.time() - start_wall
        if resume_abort and current != generation:
            expired.set_result("resume")
            return
        if exclude_suspend:
            elapsed = max(mono, wall - (_suspended_total - start_suspended))
        else:
            elapsed = max(mono, wall)
        if elapsed >= timeout:
            expired.set_result("timeout")

    monitor = _monitors.get(loop)
    if monitor is None:
        monitor = _monitors[loop] = _Monitor()
    key = monitor.add(check)
    timer = None

    def on_timer():
        nonlocal timer
        check()
        if not expired.done() and not task.done():
            # The deadline may have been extended because the VM was suspended.
            remaining = timeout - (time.monotonic() - start_mono)
            timer = loop.call_later(max(0.01, remaining), on_timer)

    timer = loop.call_later(max(0, timeout), on_timer)
    try:
        await asyncio.wait({task, expired}, return_when=asyncio.FIRST_COMPLETED)
        if task.done():
            return task.result()
        reason = expired.result()
        discard(task)
        if reason == "resume":
            log.warning("%s: virtual mashina uyg'ondi, eski so'rov bekor qilindi.", label)
            raise ResumedError(label)
        log.warning(
            "Timeout: %s; limit %.1fs, haqiqiy vaqt %.1fs. Amal bekor qilindi.",
            label, timeout, time.time() - start_wall,
        )
        raise TimeoutError(f"{label}: timeout")
    except asyncio.CancelledError:
        discard(task)
        raise
    finally:
        if timer is not None:
            timer.cancel()
        monitor.remove(key)
        if not expired.done():
            expired.cancel()


async def gather_bounded(*awaitables, return_exceptions: bool = False):
    """Gather tasks and cancel siblings promptly if the parent is cancelled."""
    tasks = [asyncio.ensure_future(a) for a in awaitables]
    if not tasks:
        return []
    try:
        pending = set(tasks)
        while pending:
            done, pending = await asyncio.wait(
                pending,
                return_when=asyncio.ALL_COMPLETED if return_exceptions else asyncio.FIRST_EXCEPTION,
            )
            if not return_exceptions:
                for task in done:
                    if task.cancelled():
                        raise asyncio.CancelledError()
                    exc = task.exception()
                    if exc is not None:
                        raise exc
        output = []
        for task in tasks:
            if task.cancelled():
                output.append(asyncio.CancelledError())
            elif task.exception() is not None:
                output.append(task.exception())
            else:
                output.append(task.result())
        return output
    except BaseException:
        for task in tasks:
            discard(task)
        raise


def close_client_later(client):
    async def close():
        try:
            await client.aclose()
        except Exception as exc:
            log.warning("Eski ulanishlarni yopishda xatolik: %s", type(exc).__name__)
    spawn(close())


def make_api_client() -> httpx.AsyncClient:
    return httpx.AsyncClient(
        timeout=httpx.Timeout(15.0, connect=10.0, write=15.0, pool=10.0),
        limits=httpx.Limits(max_connections=30, max_keepalive_connections=20, keepalive_expiry=15.0),
        headers={"User-Agent": "PublicWalletBalanceBot/2.0"},
        follow_redirects=True,
    )


def retry_delay(response: httpx.Response | None, attempt: int) -> float:
    delay = min(12.0, 1.5 * (2 ** attempt)) + random.uniform(0, 0.3)
    if response is not None:
        value = response.headers.get("Retry-After")
        if value:
            try:
                requested = float(value)
            except ValueError:
                try:
                    requested = (parsedate_to_datetime(value) - datetime.now(timezone.utc)).total_seconds()
                except (TypeError, ValueError, OverflowError):
                    requested = 0
            delay = max(delay, requested)
    return delay


def _word(n: int) -> bytes:
    return n.to_bytes(32, "big")


def multicall_encode(tokens: list[str], owner: str) -> str:
    calls = []
    for token in tokens:
        data = bytes.fromhex("70a08231") + bytes.fromhex(owner[2:]).rjust(32, b"\0")
        calls.append(bytes.fromhex(token[2:]).rjust(32, b"\0") + _word(1) + _word(96) + _word(len(data)) + data.ljust(64, b"\0"))
    offsets = []
    offset = 32 * len(calls)
    for call in calls:
        offsets.append(_word(offset))
        offset += len(call)
    return "0x82ad56cb" + (_word(32) + _word(len(calls)) + b"".join(offsets) + b"".join(calls)).hex()


def multicall_decode(value: str) -> list[bytes | None]:
    b = bytes.fromhex(value[2:])

    def n(i):
        return int.from_bytes(b[i:i + 32], "big")

    base = n(0)
    count = n(base)
    start = base + 32
    out = []
    for i in range(count):
        p = start + n(start + i * 32)
        dp = p + n(p + 32)
        length = n(dp)
        out.append(b[dp + 32:dp + 32 + length] if n(p) else None)
    return out


def abi_string(value: str | None) -> str:
    if not value or value == "0x":
        return ""
    try:
        b = bytes.fromhex(value[2:] if value.startswith("0x") else value)
        if len(b) >= 64:
            offset = int.from_bytes(b[:32], "big")
            if offset + 32 <= len(b):
                length = int.from_bytes(b[offset:offset + 32], "big")
                if offset + 32 + length <= len(b):
                    return b[offset + 32:offset + 32 + length].decode("utf-8", "replace")
        if len(b) == 32:
            return b.rstrip(b"\0").decode("utf-8", "replace")
    except ValueError:
        pass
    return ""


class _BTCRequestError(APIError):
    def __init__(self, message: str, kind: str = "transient"):
        super().__init__(message)
        self.kind = kind


@dataclass
class _BTCRun:
    deadline: float
    interval: float = BTC_PRIMARY_INTERVAL
    errors: dict[int, str] = field(default_factory=dict)
    closed: bool = False


def _btc_integer(value) -> int:
    if isinstance(value, bool) or value is None:
        raise ValueError("Invalid Bitcoin balance")
    if isinstance(value, int):
        return value
    if isinstance(value, str) and re.fullmatch(r"-?\d+", value):
        return int(value)
    raise ValueError("Invalid Bitcoin balance")


def _btc_retry_after(response: httpx.Response) -> float:
    value = response.headers.get("Retry-After")
    if not value:
        return 0.0
    try:
        seconds = float(value)
    except ValueError:
        try:
            seconds = (parsedate_to_datetime(value) - datetime.now(timezone.utc)).total_seconds()
        except (TypeError, ValueError, OverflowError):
            return 0.0
    if math.isnan(seconds):
        return 0.0
    return max(0.0, seconds)


class BalanceChecker:
    def __init__(self, client: httpx.AsyncClient, concurrency: int = 10, retry_base: float = 1.0, client_factory=None):
        self.client = client
        self.sem = asyncio.Semaphore(concurrency)
        self.retry_base = retry_base
        self.host_sems: dict[str, asyncio.Semaphore] = {}
        self.host_locks: dict[str, asyncio.Lock] = {}
        self.host_next: dict[str, float] = {}
        self.cache: dict[str, object] = {}
        self.prices: dict[str, Decimal] = {}
        self.prices_at = 0.0
        self.price_lock = asyncio.Lock()
        self.lifi: dict[str, list] = {}
        self.lifi_at = 0.0
        self.lifi_lock = asyncio.Lock()
        self.chain_timeout = 75.0
        self.max_pages = 80
        self.client_factory = client_factory
        self.client_generation = update_clock()
        self.api_timeout = 20.0
        self.queue_timeout = 90.0
        self.address_timeout = 180.0

    def refresh_connections(self, force: bool = False, expected_client=None):
        generation = update_clock()
        if self.client_factory is None:
            self.client_generation = generation
            return
        if expected_client is not None and expected_client is not self.client:
            return
        if force or generation != self.client_generation:
            old = self.client
            self.client = self.client_factory()
            self.client_generation = generation
            log.info("API ulanishlari yangilandi.")
            close_client_later(old)

    async def _pace(self, host: str):
        intervals = {
            "api.trongrid.io": 0.4,
            "tonapi.io": 0.5,
            "api.mainnet-beta.solana.com": 0.2,
            "lite-api.jup.ag": 0.25,
        }
        lock = self.host_locks.setdefault(host, asyncio.Lock())
        async with lock:
            wait = self.host_next.get(host, 0) - time.monotonic()
            if wait > 0:
                await asyncio.sleep(wait * self.retry_base if self.retry_base else 0)
            self.host_next[host] = time.monotonic() + intervals.get(host, 0)

    async def request(self, method: str, url: str, *, json=None, params=None, attempts: int = 3):
        host = urlparse(url).hostname or ""
        host_sem = self.host_sems.setdefault(host, asyncio.Semaphore(4))
        last = "API xatosi"
        attempt = 0
        resume_retries = 0
        while attempt < attempts:
            response = None
            retryable = True
            resumed = False
            used_client = None

            async def execute():
                nonlocal used_client
                async with host_sem:
                    await self._pace(host)
                    async with self.sem:
                        self.refresh_connections()
                        used_client = self.client
                        return await bounded(
                            used_client.request(method, url, json=json, params=params),
                            self.api_timeout,
                            f"API {method} {host}",
                            resume_abort=True,
                        )

            try:
                self.refresh_connections()
                response = await bounded(execute(), self.queue_timeout, f"API navbati {host}", exclude_suspend=True)
                if response.status_code >= 400:
                    retryable = response.status_code in (408, 425, 429) or response.status_code >= 500
                    last = f"HTTP {response.status_code}"
                    if response.status_code == 429:
                        retry_after = retry_delay(response, attempt)
                        if math.isfinite(retry_after):
                            self.host_next[host] = max(self.host_next.get(host, 0), time.monotonic() + min(retry_after, 30))
                else:
                    data = response.json()
                    if isinstance(data, dict) and data.get("error"):
                        err = str(data["error"]).lower()
                        last = "API xatosi"
                        retryable = any(x in err for x in ("rate", "limit", "timeout", "busy", "429"))
                    elif isinstance(data, dict) and data.get("Error"):
                        last = "API xatosi"
                        retryable = "rate" in str(data["Error"]).lower()
                    else:
                        return data
            except ResumedError:
                resumed = True
                last = "API ulanishi yangilandi"
                self.refresh_connections()
            except (httpx.TimeoutException, TimeoutError) as exc:
                last = "API javob berish vaqti tugadi"
                log.warning("API timeout: %s %s (urinish %d/%d, %s)", method, host, attempt + 1, attempts, type(exc).__name__)
                if isinstance(exc, httpx.PoolTimeout) and used_client is not None:
                    self.refresh_connections(force=True, expected_client=used_client)
            except httpx.HTTPError as exc:
                last = "API bilan aloqa xatosi"
                log.warning("API aloqa xatosi: %s %s (%s)", method, host, type(exc).__name__)
            except ValueError:
                last = "API noto'g'ri javob qaytardi"
            if resumed and resume_retries < 2:
                resume_retries += 1
                continue
            attempt += 1
            if not retryable or attempt >= attempts:
                break
            delay = retry_delay(response, attempt - 1)
            if not math.isfinite(delay) or delay > 30:
                break
            await asyncio.sleep(max(0, delay) * self.retry_base)
        raise APIError(last)

    async def get(self, url: str, **kwargs):
        return await self.request("GET", url, **kwargs)

    async def rpc(self, endpoints, method: str, params: list):
        last = None
        for i, url in enumerate(endpoints):
            try:
                data = await self.request(
                    "POST", url,
                    json={"jsonrpc": "2.0", "id": 1, "method": method, "params": params},
                    attempts=2,
                )
                if not isinstance(data, dict) or "result" not in data:
                    raise APIError("API noto'g'ri javob qaytardi")
                return data["result"]
            except APIError as exc:
                last = exc
        raise last or APIError("API xatosi")

    async def guard(self, result: Result, label: str, coro, timeout: float | None = None):
        try:
            await bounded(coro, timeout or self.chain_timeout, label, exclude_suspend=True)
        except asyncio.TimeoutError:
            result.errors[label] = "API javob berish vaqti tugadi; natija to'liq bo'lmasligi mumkin"
        except APIError as exc:
            result.errors[label] = str(exc)
        except Exception as exc:
            log.warning("%s tekshiruvida xatolik: %s", label, type(exc).__name__)
            result.errors[label] = "API noto'g'ri javob qaytardi"

    async def bitcoin(self, r: Result):
        last = None
        for base in BTC_APIS:
            try:
                data = await self.get(base + r.address, attempts=2)
                if address_key(data["address"]) != address_key(r.address):
                    raise APIError("API boshqa manzil qaytardi")
                chain, mempool = data["chain_stats"], data["mempool_stats"]
                confirmed = int(chain["funded_txo_sum"]) - int(chain["spent_txo_sum"])
                pending = int(mempool["funded_txo_sum"]) - int(mempool["spent_txo_sum"])
                r.add("Bitcoin", "BTC", confirmed + pending, 8, native=True, price_id="bitcoin")
                r.unconfirmed = Decimal(f"{pending}e-8")
                r.checked = True
                return
            except (APIError, KeyError, TypeError, ValueError) as exc:
                last = exc
        raise APIError(str(last) if isinstance(last, APIError) else "API noto'g'ri javob qaytardi")

    async def evm_native(self, r: Result, chain: EVMChain):
        value = await self.rpc(chain.rpcs, "eth_getBalance", [r.address, "latest"])
        if not isinstance(value, str) or not re.fullmatch(r"0x[0-9a-fA-F]+", value):
            raise APIError("API noto'g'ri javob qaytardi")
        r.add(chain.name, chain.symbol, int(value, 16), 18, native=True, price_id=chain.price_id)
        r.checked = True

    async def plorer(self, r: Result, chain: EVMChain):
        host = "api.binplorer.com" if chain.chain_id == 56 else "api.ethplorer.io"
        data = await self.get(f"https://{host}/getAddressInfo/{r.address}", params={"apiKey": "freekey"})
        if not isinstance(data, dict) or "ETH" not in data:
            raise APIError("API noto'g'ri javob qaytardi")
        tokens = data.get("tokens", [])
        if not isinstance(tokens, list):
            raise APIError("API noto'g'ri javob qaytardi")
        existing = {a.contract.lower() for a in r.assets if a.chain == chain.name and not a.native}
        for t in tokens:
            info = t.get("tokenInfo") or {}
            contract = info.get("address", "")
            if contract.lower() in existing:
                continue
            price = info.get("price") or {}
            raw = t.get("rawBalance", t.get("balance"))
            if raw is None:
                continue
            decimals = info.get("decimals")
            if decimals == "":
                decimals = None
            r.add(chain.name, info.get("symbol"), int(Decimal(str(raw))), decimals,
                  name=info.get("name"), contract=contract,
                  price=price.get("rate") if isinstance(price, dict) else None,
                  standard="BEP-20" if chain.chain_id == 56 else "ERC-20")
        r.checked = True
        if len(tokens) >= 100:
            r.warnings.append(f"{chain.name}: bepul API ko'pi bilan 100 ta token qaytardi; boshqa tokenlar ham bo'lishi mumkin.")

    async def routescan(self, r: Result, chain: EVMChain):
        url = f"https://api.routescan.io/v2/network/mainnet/evm/{chain.chain_id}/address/{r.address}/erc20-holdings?limit=100"
        seen: set[str] = set()
        try:
            for page in range(self.max_pages):
                data = await self.get(url)
                if not isinstance(data, dict) or not isinstance(data.get("items"), list):
                    raise APIError("API noto'g'ri javob qaytardi")
                r.checked = True
                for t in data["items"]:
                    contract = t.get("tokenAddress", "")
                    if contract.lower() in seen:
                        continue
                    seen.add(contract.lower())
                    r.add(chain.name, t.get("tokenSymbol"), t["tokenQuantity"], t.get("tokenDecimals"),
                          name=t.get("tokenName"), contract=contract, price=t.get("tokenPrice"),
                          usd=t.get("tokenValueInUsd"), standard="ERC-20")
                nxt = (data.get("link") or {}).get("next")
                if not nxt:
                    return
                url = urljoin("https://api.routescan.io", nxt)
                if urlparse(url).hostname != "api.routescan.io":
                    raise APIError("API noto'g'ri sahifalash manzilini qaytardi")
            r.warnings.append(f"{chain.name}: tokenlar juda ko'p, faqat dastlabki {self.max_pages * 100} ta yozuv olindi.")
        except APIError:
            if chain.chain_id == 1:
                await self.plorer(r, chain)
                r.warnings.append("Ethereum: asosiy token API'si to'liq javob bermadi, Ethplorer ma'lumotlari qo'shildi.")
                return
            raise

    async def lifi_tokens(self) -> dict[str, list]:
        async with self.lifi_lock:
            if self.lifi and time.monotonic() - self.lifi_at < 6 * 3600:
                return self.lifi
            try:
                data = await self.get("https://li.quest/v1/tokens", params={"chains": "8453,42161,137,10"}, attempts=2)
                tokens = data["tokens"]
                if not isinstance(tokens, dict):
                    raise APIError("Token ro'yxati olinmadi")
                self.lifi = tokens
                self.lifi_at = time.monotonic()
            except (APIError, KeyError, TypeError):
                if not self.lifi:
                    raise APIError("L2 tokenlari ro'yxati olinmadi")
            return self.lifi

    async def lifi_chain(self, r: Result, chain: EVMChain):
        all_tokens = await self.lifi_tokens()
        tokens = []
        seen = set()
        for t in all_tokens.get(str(chain.chain_id), []):
            address = t.get("address", "")
            if re.fullmatch(r"0x[a-fA-F0-9]{40}", address) and int(address, 16) and address.lower() not in seen:
                seen.add(address.lower())
                tokens.append(t)
        if not tokens:
            raise APIError("Token ro'yxati bo'sh")

        async def batch(part):
            call = {"to": MULTICALL, "data": multicall_encode([t["address"] for t in part], r.address)}
            value = await self.rpc(chain.rpcs, "eth_call", [call, "latest"])
            values = multicall_decode(value)
            if len(values) != len(part):
                raise APIError("API noto'g'ri javob qaytardi")
            for t, v in zip(part, values):
                if v and int.from_bytes(v, "big") > 0:
                    r.add(chain.name, t.get("symbol"), int.from_bytes(v, "big"), t.get("decimals"),
                          name=t.get("name"), contract=t["address"], price=t.get("priceUSD"),
                          standard="ERC-20")
            r.checked = True

        outcomes = await gather_bounded(
            *(batch(tokens[i:i + 300]) for i in range(0, len(tokens), 300)),
            return_exceptions=True,
        )
        failures = [o for o in outcomes if isinstance(o, BaseException)]
        if failures:
            raise APIError(f"{len(failures)} ta token so'rovi bajarilmadi")

    async def solana(self, r: Result):
        tokens: dict[tuple[str, str], list] = {}

        async def native():
            data = await self.rpc(SOL_APIS, "getBalance", [r.address])
            r.add("Solana", "SOL", data["value"], 9, native=True, price_id="solana")
            r.checked = True

        async def program(program_id: str, standard: str):
            data = await self.rpc(SOL_APIS, "getTokenAccountsByOwner", [
                r.address, {"programId": program_id}, {"encoding": "jsonParsed"}
            ])
            for account in data["value"]:
                info = account["account"]["data"]["parsed"]["info"]
                ta = info["tokenAmount"]
                amount = int(ta["amount"])
                if amount > 0:
                    key = (info["mint"], standard)
                    if key in tokens:
                        tokens[key][0] += amount
                    else:
                        tokens[key] = [amount, int(ta["decimals"])]
            r.checked = True

        await gather_bounded(
            self.guard(r, "Solana SOL", native(), 30),
            self.guard(r, "Solana SPL", program(SPL_PROGRAM, "SPL"), 30),
            self.guard(r, "Solana Token-2022", program(TOKEN2022_PROGRAM, "Token-2022"), 30),
        )
        added: dict[str, list[Asset]] = {}
        for (mint, standard), (amount, decimals) in tokens.items():
            a = r.add("Solana", short(mint), amount, decimals, contract=mint, standard=standard)
            if a:
                added.setdefault(mint, []).append(a)

        async def resolve():
            missing = []
            mints = list(added)
            cached = []
            for mint in mints:
                if ("sol", mint) in self.cache:
                    cached.append(mint)
                else:
                    missing.append(mint)

            async def jupiter(part):
                try:
                    data = await self.get("https://lite-api.jup.ag/tokens/v2/search",
                                          params={"query": ",".join(part)}, attempts=2)
                    if isinstance(data, list):
                        for t in data:
                            if t.get("id") in part:
                                self.cache[("sol", t["id"])] = {
                                    "symbol": t.get("symbol"), "name": t.get("name"), "price": t.get("usdPrice")
                                }
                except APIError:
                    pass

            # Bound metadata work for exceptionally large wallets; balances are still reported.
            for i in range(0, min(len(missing), 1000), 100):
                await jupiter(missing[i:i + 100])

            unresolved = [m for m in missing[:1000] if ("sol", m) not in self.cache]

            async def dex(part):
                try:
                    data = await self.get("https://api.dexscreener.com/tokens/v1/solana/" + ",".join(part), attempts=1)
                    if not isinstance(data, list):
                        return
                    wanted = set(part)
                    liquidity = {}
                    for pair in data:
                        base = pair.get("baseToken") or {}
                        quote = pair.get("quoteToken") or {}
                        liq = float((pair.get("liquidity") or {}).get("usd") or 0)
                        for token, is_base in ((base, True), (quote, False)):
                            mint = token.get("address")
                            if mint not in wanted:
                                continue
                            key = ("sol", mint)
                            previous = self.cache.get(key)
                            if previous is None or liq > liquidity.get(mint, -1):
                                if previous is not None and mint not in liquidity:
                                    continue
                                self.cache[key] = {
                                    "symbol": token.get("symbol"), "name": token.get("name"),
                                    "price": pair.get("priceUsd") if is_base else None,
                                }
                                liquidity[mint] = liq
                except (APIError, ValueError, TypeError):
                    pass

            # DexScreener fallback is limited to keep large spam-token wallets responsive.
            parts = [unresolved[i:i + 30] for i in range(0, min(len(unresolved), 300), 30)]
            for i in range(0, len(parts), 3):
                await gather_bounded(*(dex(p) for p in parts[i:i + 3]))

        try:
            await bounded(resolve(), 35, "Solana metadata", exclude_suspend=True)
        except asyncio.TimeoutError:
            r.warnings.append("Solana: ayrim tokenlarning nomi va narxi vaqtida olinmadi.")

        for mint, assets in added.items():
            meta = self.cache.get(("sol", mint))
            if isinstance(meta, dict):
                for a in assets:
                    a.symbol = clean(meta.get("symbol"), 32) or a.symbol
                    a.name = clean(meta.get("name"))
                    p = number(meta.get("price"))
                    if p is not None and p >= 0:
                        a.usd = a.amount * p

    async def tron_metadata(self, owner: str, contracts: list[str]):
        missing = [c for c in contracts if ("trc20", c) not in self.cache]
        for i in range(0, len(missing), 20):
            part = missing[i:i + 20]
            batch = []
            for j, contract in enumerate(part):
                payload = _base58check(contract)
                if payload is None:
                    continue
                to = "0x" + payload[1:].hex()
                for k, selector in enumerate(("0x95d89b41", "0x313ce567", "0x06fdde03")):
                    batch.append({"jsonrpc": "2.0", "id": j * 3 + k, "method": "eth_call",
                                  "params": [{"to": to, "data": selector}, "latest"]})
            try:
                data = await self.request("POST", "https://tron-rpc.publicnode.com/jsonrpc", json=batch, attempts=2)
                values = {x.get("id"): x.get("result") for x in data if isinstance(x, dict)} if isinstance(data, list) else {}
            except APIError:
                values = {}
            unresolved = []
            for j, contract in enumerate(part):
                symbol = abi_string(values.get(j * 3))
                decimals_hex = values.get(j * 3 + 1)
                decimals = None
                if isinstance(decimals_hex, str) and re.fullmatch(r"0x[0-9a-fA-F]{1,64}", decimals_hex):
                    decimals = int(decimals_hex, 16)
                    if decimals > 255:
                        decimals = None
                if decimals is not None:
                    self.cache[("trc20", contract)] = {
                        "symbol": symbol, "decimals": decimals,
                        "name": abi_string(values.get(j * 3 + 2)),
                    }
                else:
                    unresolved.append(contract)
            if unresolved:
                try:
                    data = await self.get("https://coins.llama.fi/prices/current/" + ",".join("tron:" + c for c in unresolved), attempts=1)
                    for contract in unresolved:
                        info = (data.get("coins") or {}).get("tron:" + contract)
                        if info and info.get("decimals") is not None:
                            self.cache[("trc20", contract)] = info
                except APIError:
                    pass

        # Add prices where available; price lookup failure does not affect balances.
        for i in range(0, len(contracts), 40):
            part = contracts[i:i + 40]
            try:
                data = await self.get("https://coins.llama.fi/prices/current/" + ",".join("tron:" + c for c in part), attempts=1)
                for contract in part:
                    info = (data.get("coins") or {}).get("tron:" + contract)
                    meta = self.cache.get(("trc20", contract))
                    if info and isinstance(meta, dict):
                        meta["price"] = info.get("price")
            except APIError:
                break

    async def tron(self, r: Result):
        try:
            data = await self.get(f"https://api.trongrid.io/v1/accounts/{r.address}")
            if not isinstance(data, dict) or data.get("success") is not True or not isinstance(data.get("data"), list):
                raise APIError("API noto'g'ri javob qaytardi")
            account = data["data"][0] if data["data"] else {}
        except APIError:
            # The alternative endpoint provides native TRX and TRC-10, but not TRC-20.
            account = await self.request("POST", "https://api.trongrid.io/wallet/getaccount",
                                         json={"address": r.address, "visible": True}, attempts=1)
            if not isinstance(account, dict):
                raise APIError("API noto'g'ri javob qaytardi")
            r.errors["Tron TRC-20"] = "TRC-20 tokenlarini olib bo'lmadi"

        r.add("Tron", "TRX", account.get("balance", 0), 6, native=True, price_id="tron")
        r.checked = True
        trc20 = {}
        for item in account.get("trc20", []) or []:
            for contract, raw in item.items():
                if int(raw) > 0:
                    trc20[contract] = int(raw)
        trc10 = {}
        for item in account.get("assetV2", []) or []:
            if int(item.get("value", 0)) > 0:
                trc10[str(item["key"])] = int(item["value"])

        # Record raw balances first so a metadata timeout cannot lose any holdings.
        assets20 = {}
        assets10 = {}
        for c, raw in trc20.items():
            assets20[c] = r.add("Tron", short(c), raw, None, contract=c, standard="TRC-20")
        for tid, raw in trc10.items():
            assets10[tid] = r.add("Tron", f"TRC-10 #{tid}", raw, None, contract=tid, standard="TRC-10")

        def apply(asset: Asset, meta):
            if not isinstance(meta, dict) or meta.get("decimals") is None:
                return
            raw = int(asset.amount)
            asset.amount = units(raw, meta["decimals"])
            asset.raw_units = False
            asset.symbol = clean(meta.get("symbol"), 32) or asset.symbol
            asset.name = clean(meta.get("name"))
            p = number(meta.get("price"))
            if p is not None and p >= 0:
                asset.usd = asset.amount * p

        async def resolve20():
            await self.tron_metadata(r.address, list(trc20))

        async def resolve10():
            queue = asyncio.Queue()
            for tid in trc10:
                queue.put_nowait(tid)

            async def worker():
                while not queue.empty():
                    tid = queue.get_nowait()
                    key = ("trc10", tid)
                    if key not in self.cache:
                        try:
                            info = await self.request(
                                "POST", "https://tron-rpc.publicnode.com/wallet/getassetissuebyid",
                                json={"value": int(tid)}, attempts=1,
                            )
                            if isinstance(info, dict) and (info.get("abbr") or info.get("name")):
                                def decode_hex(value):
                                    return bytes.fromhex(value or "").decode("utf-8", "replace")
                                name = decode_hex(info.get("name"))
                                self.cache[key] = {
                                    "symbol": decode_hex(info.get("abbr")) or name,
                                    "name": name,
                                    "decimals": int(info.get("precision") or 0),
                                }
                        except (APIError, ValueError, TypeError):
                            pass
                    if key not in self.cache:
                        try:
                            data = await self.get(f"https://api.trongrid.io/v1/assets/{tid}", attempts=2)
                            items = data.get("data") or []
                            if items:
                                info = items[0]
                                self.cache[key] = {
                                    "symbol": info.get("abbr") or info.get("name"),
                                    "name": info.get("name"),
                                    "decimals": int(info.get("precision") or 0),
                                }
                        except APIError:
                            continue
                    apply(assets10[tid], self.cache.get(key))

            await gather_bounded(*(worker() for _ in range(3)))

        try:
            await bounded(gather_bounded(resolve20(), resolve10()), 55, "Tron metadata", exclude_suspend=True)
        except asyncio.TimeoutError:
            pass
        finally:
            for c, a in assets20.items():
                if a.raw_units:
                    apply(a, self.cache.get(("trc20", c)))
        unknown = sum(a.raw_units for a in list(assets20.values()) + list(assets10.values()))
        if unknown:
            r.warnings.append(f"Tron: {unknown} ta tokenning kasr birligi aniqlanmadi; ular eng kichik birlikda ko'rsatildi.")

    async def ton(self, r: Result):
        async def native():
            data = await self.get(f"https://tonapi.io/v2/accounts/{r.address}")
            r.add("TON", "TON", data["balance"], 9, native=True, price_id="the-open-network")
            r.checked = True

        async def jettons():
            data = await self.get(f"https://tonapi.io/v2/accounts/{r.address}/jettons", params={"currencies": "usd"})
            if not isinstance(data, dict) or not isinstance(data.get("balances"), list):
                raise APIError("API noto'g'ri javob qaytardi")
            for b in data["balances"]:
                j = b.get("jetton") or {}
                price = ((b.get("price") or {}).get("prices") or {}).get("USD")
                # TonAPI returns zero when no market price is known.
                if number(price) == 0:
                    price = None
                r.add("TON", j.get("symbol"), b["balance"], j.get("decimals"),
                      name=j.get("name"), contract=j.get("address", ""), price=price,
                      standard="Jetton")
            r.checked = True

        await gather_bounded(
            self.guard(r, "TON", native(), 30),
            self.guard(r, "TON Jetton", jettons(), 30),
        )

    async def native_prices(self):
        async with self.price_lock:
            if self.prices and time.monotonic() - self.prices_at < 300:
                return
            ids = ["bitcoin", "ethereum", "binancecoin", "solana", "tron", "the-open-network",
                   "polygon-ecosystem-token", "avalanche-2", "mantle"]
            try:
                data = await self.get("https://coins.llama.fi/prices/current/" + ",".join("coingecko:" + i for i in ids), attempts=1)
                prices = {}
                for key, info in (data.get("coins") or {}).items():
                    p = number(info.get("price"))
                    if p is not None:
                        prices[key.split(":", 1)[1]] = p
                self.prices = prices
            except (APIError, AttributeError):
                pass
            self.prices_at = time.monotonic()

    async def check_one(self, address: str) -> Result:
        kind = detect(address)
        if kind is None:
            raise ValueError("Invalid public address")
        r = Result(address=address, kind=kind)
        tasks = [self.native_prices()]
        if kind == "BTC":
            tasks.append(self.guard(r, "Bitcoin", self.bitcoin(r), 40))
        elif kind == "EVM":
            for chain in EVM_CHAINS:
                tasks.append(self.guard(r, f"{chain.name} {chain.symbol}", self.evm_native(r, chain), 30))
                if chain.tokens == "routescan":
                    coro = self.routescan(r, chain)
                elif chain.tokens == "binplorer":
                    coro = self.plorer(r, chain)
                else:
                    coro = self.lifi_chain(r, chain)
                tasks.append(self.guard(r, f"{chain.name} tokenlari", coro))
        elif kind == "SOL":
            tasks.append(self.guard(r, "Solana", self.solana(r), 100))
        elif kind == "TRX":
            tasks.append(self.guard(r, "Tron", self.tron(r), 100))
        elif kind == "TON":
            tasks.append(self.guard(r, "TON", self.ton(r), 65))
        await gather_bounded(*tasks)
        for a in r.assets:
            if a.native and a.price_id in self.prices:
                a.usd = a.amount * self.prices[a.price_id]
        order = ["Bitcoin"] + [c.name for c in EVM_CHAINS] + ["Solana", "Tron", "TON"]
        r.assets.sort(key=lambda a: (
            order.index(a.chain) if a.chain in order else 99,
            not a.native,
            -(a.usd or Decimal(0)),
            a.symbol.lower(),
        ))
        return r

    def _btc_init(self):
        if not hasattr(self, "_btc_next"):
            self._btc_next: dict[str, float] = {}
            self._btc_down: dict[str, float] = {}
            self._btc_blocked: dict[str, float] = {}
            self._btc_fail: dict[str, int] = {}
            self._btc_locks: dict[str, asyncio.Lock] = {}

    def _btc_available(self, host: str, probe: bool = False) -> bool:
        self._btc_init()
        now = time.monotonic()
        if self._btc_blocked.get(host, 0.0) > now:
            return False
        return probe or self._btc_down.get(host, 0.0) <= now

    async def _btc_sleep(self, seconds: float, deadline: float):
        remaining = deadline - time.monotonic()
        if remaining <= 0 or seconds >= remaining:
            raise _BTCRequestError("API javob berish vaqti tugadi", "deadline")
        if seconds > 0:
            await asyncio.sleep(seconds)

    async def _btc_fetch(self, url: str, run: _BTCRun, deadline: float, *,
                         attempts: int = 3, probe: bool = False):
        self._btc_init()
        host = urlparse(url).hostname or ""
        scale = max(0.0, self.retry_base)
        primary = host == "blockchain.info"
        last = _BTCRequestError("API xatosi")
        timeouts = 0

        for attempt in range(attempts):
            if run.closed or time.monotonic() >= deadline:
                raise _BTCRequestError("API javob berish vaqti tugadi", "deadline")
            if not self._btc_available(host, probe=probe):
                if attempt == 0:
                    raise _BTCRequestError("API vaqtincha javob bermayapti", "skipped")
                break

            response = None
            retryable = True
            kind = "transient"
            used_client = None
            requested_wait = 0.0

            async def execute():
                nonlocal used_client
                lock = self._btc_locks.setdefault(host, asyncio.Lock())
                async with lock:
                    while True:
                        wait = self._btc_next.get(host, 0.0) - time.monotonic()
                        if wait <= 0:
                            break
                        await self._btc_sleep(wait, deadline)
                    if not self._btc_available(host, probe=probe):
                        raise _BTCRequestError("API vaqtincha javob bermayapti", "skipped")
                    if primary:
                        interval = run.interval
                    elif host == "api.blockcypher.com":
                        interval = 1.0
                    else:
                        interval = BTC_FALLBACK_INTERVAL
                    self._btc_next[host] = time.monotonic() + interval * scale
                async with self.sem:
                    self.refresh_connections()
                    used_client = self.client
                    return await used_client.request(
                        "GET", url,
                        timeout=httpx.Timeout(
                            BTC_REQUEST_TIMEOUT,
                            connect=min(BTC_CONNECT_TIMEOUT, BTC_REQUEST_TIMEOUT),
                            write=min(5.0, BTC_REQUEST_TIMEOUT),
                            pool=min(4.0, BTC_REQUEST_TIMEOUT),
                        ),
                    )

            try:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise _BTCRequestError("API javob berish vaqti tugadi", "deadline")
                response = await bounded(
                    execute(), min(BTC_REQUEST_TIMEOUT, remaining),
                    f"BTC API {host}", resume_abort=True,
                )
                status = response.status_code
                if host == "api.blockcypher.com" and status == 429:
                    # BlockCypher may return successful entries alongside a 429.
                    try:
                        partial = response.json()
                    except ValueError:
                        partial = None
                    if isinstance(partial, list) and any(
                        isinstance(x, dict) and "address" in x and "final_balance" in x
                        for x in partial
                    ):
                        cooldown = max(BTC_PROVIDER_COOLDOWN, _btc_retry_after(response) * scale)
                        self._btc_blocked[host] = time.monotonic() + cooldown
                        return partial

                if status >= 400:
                    retryable = status in (408, 425, 429) or status >= 500
                    kind = "rate" if status == 429 else ("transient" if retryable else "permanent")
                    last = _BTCRequestError(f"HTTP {status}", kind)
                    if status == 429 or status == 503:
                        requested_wait = _btc_retry_after(response)
                else:
                    data = response.json()
                    if isinstance(data, dict) and (data.get("error") or data.get("Error")):
                        err = str(data.get("error") or data.get("Error")).lower()
                        retryable = any(x in err for x in ("rate", "limit", "timeout", "busy", "429"))
                        kind = "rate" if ("rate" in err or "limit" in err or "429" in err) else "transient"
                        last = _BTCRequestError("API xatosi", kind if retryable else "permanent")
                    else:
                        self._btc_fail[host] = 0
                        self._btc_down.pop(host, None)
                        return data
            except _BTCRequestError as exc:
                if exc.kind in ("deadline", "skipped"):
                    raise
                last = exc
                kind = exc.kind
            except ResumedError:
                self.refresh_connections()
                last = _BTCRequestError("API ulanishi yangilandi", "transient")
                kind = last.kind
            except (httpx.TimeoutException, TimeoutError) as exc:
                timeouts += 1
                kind = "connect" if isinstance(exc, (httpx.ConnectTimeout, httpx.ConnectError)) else "timeout"
                last = _BTCRequestError("API javob berish vaqti tugadi", kind)
                if isinstance(exc, httpx.PoolTimeout) and used_client is not None:
                    self.refresh_connections(force=True, expected_client=used_client)
            except httpx.HTTPError as exc:
                kind = "connect" if isinstance(exc, httpx.ConnectError) else "transient"
                last = _BTCRequestError("API bilan aloqa xatosi", kind)
            except ValueError:
                last = _BTCRequestError("API noto'g'ri javob qaytardi", "invalid")
                kind = last.kind

            log.warning(
                "BTC API xatosi: %s (urinish %d/%d, %s)",
                host, attempt + 1, attempts, str(last),
            )
            if requested_wait > 0:
                wait = requested_wait * scale
                self._btc_blocked[host] = max(self._btc_blocked.get(host, 0.0), time.monotonic() + wait)

            # After two timeouts, try smaller batches or another provider.
            if not retryable or attempt + 1 >= attempts:
                break
            if timeouts >= 2:
                break
            if requested_wait > BTC_MAX_RETRY_WAIT:
                break

            delay = min(8.0, (2.0 if kind == "rate" else 1.0) * (2 ** attempt))
            delay += random.uniform(0, 0.25)
            delay = max(delay, requested_wait) * scale
            if delay >= deadline - time.monotonic():
                break
            await asyncio.sleep(delay)

        if last.kind != "permanent":
            failures = self._btc_fail.get(host, 0) + 1
            self._btc_fail[host] = failures
            threshold = 1 if last.kind in ("rate", "connect") else 2
            if failures >= threshold:
                self._btc_down[host] = time.monotonic() + BTC_PROVIDER_COOLDOWN
        raise last

    def _btc_store(self, run: _BTCRun, results: list[Result | None], i: int,
                   addr: str, sats: int, pending: int | None = None):
        if run.closed:
            return
        r = Result(addr, "BTC", checked=True)
        r.add("Bitcoin", "BTC", sats, 8, native=True, price_id="bitcoin")
        if pending is not None:
            r.unconfirmed = Decimal(f"{pending}e-8")
        price = self.prices.get("bitcoin")
        if price is not None:
            for a in r.assets:
                a.usd = a.amount * price
        results[i] = r
        run.errors.pop(i, None)

    async def _btc_primary(self, batch: list[tuple[int, str]], results: list[Result | None],
                           run: _BTCRun, deadline: float, *, attempts: int = 3,
                           probe: bool = False) -> _BTCRequestError | None:
        pending = [(i, addr) for i, addr in batch if results[i] is None]
        if not pending:
            return None
        error = None
        try:
            url = BTC_BATCH_URL + "|".join(dict.fromkeys(addr for _, addr in pending))
            data = await self._btc_fetch(url, run, deadline, attempts=attempts, probe=probe)
            if not isinstance(data, dict):
                raise _BTCRequestError("Batch API noto'g'ri javob qaytardi", "invalid")
            normalized = {address_key(k): v for k, v in data.items() if isinstance(k, str)}
            for i, addr in pending:
                info = data.get(addr, normalized.get(address_key(addr)))
                try:
                    if not isinstance(info, dict) or "final_balance" not in info:
                        raise ValueError("Missing balance")
                    self._btc_store(run, results, i, addr, _btc_integer(info["final_balance"]))
                except (ValueError, TypeError, OverflowError):
                    run.errors[i] = "API noto'g'ri javob qaytardi"
        except _BTCRequestError as exc:
            error = exc
        except Exception as exc:
            log.warning("BTC batch xatolik: %s", type(exc).__name__)
            error = _BTCRequestError("API noto'g'ri javob qaytardi", "invalid")
        if error is not None:
            for i, _ in pending:
                if results[i] is None and (error.kind != "skipped" or i not in run.errors):
                    run.errors[i] = str(error)
            if error.kind != "skipped":
                log.warning("BTC batch (%d ta) to'liq tekshirilmadi: %s", len(pending), str(error))
        return error

    async def _btc_blockcypher(self, items: list[tuple[int, str]], results: list[Result | None],
                               run: _BTCRun, deadline: float):
        for k in range(0, len(items), BTC_BLOCKCYPHER_SIZE):
            if run.closed or time.monotonic() >= deadline:
                return
            chunk = [(i, a) for i, a in items[k:k + BTC_BLOCKCYPHER_SIZE] if results[i] is None]
            if not chunk:
                continue
            if not self._btc_available("api.blockcypher.com"):
                return
            try:
                unique = list(dict.fromkeys(a for _, a in chunk))
                url = BTC_BLOCKCYPHER_URL + ";".join(unique) + "/balance"
                data = await self._btc_fetch(url, run, deadline, attempts=2)
                if isinstance(data, dict):
                    data = [data]
                if not isinstance(data, list):
                    raise _BTCRequestError("API noto'g'ri javob qaytardi", "invalid")
                found = {}
                for info in data:
                    if isinstance(info, dict) and isinstance(info.get("address"), str):
                        found[address_key(info["address"])] = info
                for i, addr in chunk:
                    info = found.get(address_key(addr))
                    try:
                        if not isinstance(info, dict) or "final_balance" not in info:
                            continue
                        sats = _btc_integer(info["final_balance"])
                        pending = _btc_integer(info.get("unconfirmed_balance", 0))
                        self._btc_store(run, results, i, addr, sats, pending)
                    except (ValueError, TypeError, OverflowError):
                        continue
            except _BTCRequestError as exc:
                for i, _ in chunk:
                    if results[i] is None and exc.kind != "skipped":
                        run.errors[i] = str(exc)
                if exc.kind in ("deadline", "rate", "connect", "skipped"):
                    return
            except Exception as exc:
                log.warning("BTC zaxira API xatosi: %s", type(exc).__name__)

    async def _btc_individual(self, items: list[tuple[int, str]], results: list[Result | None],
                              run: _BTCRun, bases: list[str], deadline: float):
        iterator = iter(items)

        async def worker():
            for i, addr in iterator:
                if run.closed or time.monotonic() >= deadline:
                    return
                if results[i] is not None:
                    continue
                for base in bases:
                    host = urlparse(base).hostname or ""
                    if not self._btc_available(host):
                        continue
                    try:
                        data = await self._btc_fetch(base + addr, run, deadline, attempts=2)
                        if not isinstance(data, dict) or not isinstance(data.get("address"), str):
                            raise _BTCRequestError("API noto'g'ri javob qaytardi", "invalid")
                        if address_key(data["address"]) != address_key(addr):
                            raise _BTCRequestError("API boshqa manzil qaytardi", "invalid")
                        chain, mempool = data["chain_stats"], data["mempool_stats"]
                        confirmed = _btc_integer(chain["funded_txo_sum"]) - _btc_integer(chain["spent_txo_sum"])
                        pending = _btc_integer(mempool["funded_txo_sum"]) - _btc_integer(mempool["spent_txo_sum"])
                        self._btc_store(run, results, i, addr, confirmed + pending, pending)
                        break
                    except _BTCRequestError as exc:
                        if exc.kind != "skipped":
                            run.errors[i] = str(exc)
                        if exc.kind == "deadline":
                            return
                    except Exception:
                        run.errors[i] = "API noto'g'ri javob qaytardi"

        count = min(BTC_FALLBACK_CONCURRENCY, len(items))
        if count:
            await gather_bounded(*(worker() for _ in range(count)))

    async def btc_batch(self, batch: list[tuple[int, str]], results: list[Result | None], fallback: asyncio.Queue[tuple[int, str]]):
        # Preserve the existing method interface for callers of btc_batch.
        deadline = time.monotonic() + 60.0
        run = _BTCRun(deadline=deadline)
        await self._btc_primary(batch, results, run, deadline)
        for item in batch:
            if results[item[0]] is None:
                fallback.put_nowait(item)

    async def _check_btc_many(self, items: list[tuple[int, str]], results: list[Result | None],
                              total_addresses: int, started: float, has_other: bool):
        # Stay within the deployed bot's overall file-check time limit.
        bot_limit = max(180.0, min(900.0, total_addresses * 0.5))
        budget = bot_limit - 15.0
        if has_other:
            budget *= 0.7
        deadline = started + budget
        size = BTC_BATCH_SIZE if len(items) <= 5000 else max(BTC_BATCH_SIZE, 50)
        batches = [items[k:k + size] for k in range(0, len(items), size)]
        interval = BTC_PRIMARY_INTERVAL
        if len(batches) > 1:
            interval = min(interval, max(0.1, budget * 0.35 / len(batches)))
        run = _BTCRun(deadline=deadline, interval=interval)
        self._btc_init()

        def missing():
            return [(i, addr) for i, addr in items if results[i] is None]

        async def process():
            now = time.monotonic()
            available = max(0.0, deadline - now)
            primary_deadline = now + available * 0.70
            recovery_deadline = now + available * 0.82

            for batch in batches:
                if time.monotonic() >= primary_deadline:
                    break
                await self._btc_primary(batch, results, run, primary_deadline)

            pending = missing()
            if not pending:
                return

            # Give the primary service a short pause, then retry only unresolved
            # addresses in smaller batches.
            try:
                pause = 2.0 * max(0.0, self.retry_base)
                blocked = self._btc_blocked.get("blockchain.info", 0.0) - time.monotonic()
                if blocked <= BTC_MAX_RETRY_WAIT:
                    await self._btc_sleep(max(pause, blocked, 0.0), recovery_deadline)
                    probe = True
                    for k in range(0, len(pending), BTC_SUBBATCH_SIZE):
                        if time.monotonic() >= recovery_deadline:
                            break
                        chunk = pending[k:k + BTC_SUBBATCH_SIZE]
                        error = await self._btc_primary(
                            chunk, results, run, recovery_deadline, attempts=2, probe=probe,
                        )
                        probe = False
                        if error is not None:
                            if error.kind == "timeout" and len(chunk) > 5:
                                # Split a timed-out sub-batch once more.
                                half = (len(chunk) + 1) // 2
                                stop = False
                                for part in (chunk[:half], chunk[half:]):
                                    part_error = await self._btc_primary(
                                        part, results, run, recovery_deadline,
                                        attempts=1, probe=True,
                                    )
                                    if part_error is not None:
                                        stop = True
                                        break
                                if stop:
                                    break
                            elif error.kind != "permanent":
                                break
                # If Retry-After is longer, proceed directly to alternative APIs.
            except _BTCRequestError:
                pass

            pending = missing()
            if not pending:
                return

            # Reserve a portion of the remaining time for each alternative.
            now = time.monotonic()
            remaining = max(0.0, deadline - now)
            await self._btc_individual(
                pending, results, run, list(BTC_APIS), now + remaining * 0.70,
            )
            pending = missing()
            if pending and time.monotonic() < deadline:
                now = time.monotonic()
                remaining = max(0.0, deadline - now)
                await self._btc_blockcypher(pending, results, run, now + remaining * 0.55)
            pending = missing()
            if pending and time.monotonic() < deadline:
                await self._btc_individual(pending, results, run, list(BTC_EXTRA_APIS), deadline)

        try:
            remaining = deadline - time.monotonic()
            if remaining > 0:
                await bounded(process(), remaining, "BTC tekshiruvi", exclude_suspend=True)
        except TimeoutError:
            log.warning("BTC tekshiruvining umumiy vaqti tugadi.")
        except Exception as exc:
            log.warning("BTC tekshiruvida kutilmagan xatolik: %s", type(exc).__name__)
        finally:
            run.closed = True

        for i, addr in missing():
            results[i] = Result(
                addr, "BTC",
                errors={"Bitcoin": run.errors.get(i, "API javob berish vaqti tugadi")},
            )

    async def check_many(self, addresses: list[str]) -> list[Result]:
        if not addresses:
            return []
        started = time.monotonic()
        results: list[Result | None] = [None] * len(addresses)
        holder = partial_results_var.get()
        if holder is not None:
            holder["results"] = results
        self.refresh_connections()
        try:
            await bounded(self.native_prices(), 30.0, "Narxlarni olish", exclude_suspend=True)
        except TimeoutError:
            log.warning("Narxlar vaqtida olinmadi; balanslarni tekshirish davom etadi.")
        queue: asyncio.Queue[tuple[int, str]] = asyncio.Queue()
        btc_items: list[tuple[int, str]] = []
        for i, address in enumerate(addresses):
            if detect(address) == "BTC":
                btc_items.append((i, address))
            else:
                queue.put_nowait((i, address))

        if btc_items:
            await self._check_btc_many(
                btc_items, results, len(addresses), started,
                has_other=len(btc_items) < len(addresses),
            )

        async def worker():
            while not queue.empty():
                i, address = queue.get_nowait()
                try:
                    results[i] = await bounded(
                        self.check_one(address), self.address_timeout,
                        f"Manzil tekshiruvi ({detect(address) or 'unknown'})",
                        exclude_suspend=True,
                    )
                except TimeoutError:
                    results[i] = Result(address, detect(address) or "", errors={"Tekshiruv": "Vaqt tugadi (timeout)"})
                except Exception as exc:
                    log.warning("Manzilni tekshirishda xatolik: %s", type(exc).__name__)
                    results[i] = Result(address, detect(address) or "", errors={"Tekshiruv": "Kutilmagan xatolik"})
                queue.task_done()

        if not queue.empty():
            await gather_bounded(*(worker() for _ in range(min(3, queue.qsize()))))
        return [r for r in results if r is not None]
