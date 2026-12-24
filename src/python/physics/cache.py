"""The caches: on disk (disk_cache) and keyed by settings (setting_cache, tick_cache) (Batch 20 B.2).

Everything returned by a cached function must be deeply immutable so callers cannot mutate cached objects in place:
`FrozenDict` and `freeze` do that; they live in physics.frozen (which reads nothing, so the data modules can freeze
their tables below config) and are handed on here.
"""
from __future__ import annotations

import collections
import functools
import hashlib
import os
import pathlib
import pickle
import sys
import tempfile
import threading
from typing import Any, Callable

from physics.frozen import FrozenDict, freeze  # noqa: F401  (handed on: a cached function freezes what it returns)

_PKG_ROOT = pathlib.Path(__file__).resolve().parent
_HASH_SIZE = 16
CacheInfo = collections.namedtuple("CacheInfo", ["hits", "misses", "maxsize", "currsize"])


@functools.lru_cache(maxsize=1)
def package_hash() -> str:
    """Short SHA-256 of every .py source file under physics/ excluding tests/ and __pycache__/."""
    h = hashlib.sha256()
    files = sorted(
        p for p in _PKG_ROOT.rglob("*.py")
        if "tests" not in p.relative_to(_PKG_ROOT).parts
        and "__pycache__" not in p.parts
    )
    for p in files:
        rel = p.relative_to(_PKG_ROOT).as_posix().encode("utf-8")
        h.update(rel)
        h.update(b"\0")
        h.update(p.read_bytes())
        h.update(b"\0")
    return h.hexdigest()[:_HASH_SIZE]


def _cache_dir() -> pathlib.Path:
    base = os.environ.get("PHYSICS_CACHE_DIR", "").strip()
    root = pathlib.Path(base) if base else (pathlib.Path.home() / ".cache" / "physics")
    return root / package_hash()


def _disk_enabled() -> bool:
    return os.environ.get("PHYSICS_NO_DISK_CACHE", "") != "1"


def _is_default_state() -> bool:
    if os.environ.get("PHYSICS_SET", "").strip():
        return False
    cfg = sys.modules.get("physics.config")
    if cfg is None:
        return True
    settings = getattr(cfg, "SETTINGS", None)
    defaults = getattr(cfg, "DEFAULTS", None)
    if settings is None or defaults is None:
        return True
    for k, d in defaults.items():
        s = settings.get(k)
        if s is None or type(s.value) is not type(d.value) or s.value != d.value:
            return False
    return True


def _disk_key(qualname: str, mem_key: tuple[Any, ...]) -> str | None:
    try:
        payload = pickle.dumps((qualname, mem_key), protocol=pickle.HIGHEST_PROTOCOL)
    except (pickle.PicklingError, TypeError, AttributeError):
        return None
    return hashlib.sha256(payload).hexdigest()


def _read_disk(path: pathlib.Path) -> tuple[bool, Any]:
    try:
        data = path.read_bytes()
        return True, freeze(pickle.loads(data))
    except (OSError, EOFError, pickle.UnpicklingError, ValueError, TypeError, AttributeError, ImportError):
        return False, None


def _write_disk(path: pathlib.Path, value: Any) -> None:
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp_name = tempfile.mkstemp(dir=path.parent, prefix=".tmp_", suffix=".pkl")
        tmp_path = pathlib.Path(tmp_name)
        try:
            with os.fdopen(fd, "wb") as fh:
                pickle.dump(value, fh, protocol=pickle.HIGHEST_PROTOCOL)
            os.replace(tmp_path, path)
        except BaseException:
            try:
                tmp_path.unlink(missing_ok=True)
            except OSError:
                pass
            raise
    except (OSError, pickle.PicklingError, TypeError, AttributeError):
        pass


def disk_cache(fn: Callable[..., Any] | None = None, *, maxsize: int | None = None, pure_args: bool = False) -> Any:
    """Memoize pure functions in memory and on disk under PHYSICS_CACHE_DIR (default home/.cache/physics/<package_hash>/), freezing outputs.

    Bypasses both memory and disk whenever config differs from DEFAULTS or PHYSICS_SET is set (unless pure_args=True
    for pure mathematical functions independent of config and alphabet); bypasses disk when PHYSICS_NO_DISK_CACHE=1.
    Safe under read-only/sandboxed directories and corrupt cache files."""
    if fn is None:
        return lambda f: disk_cache(f, maxsize=maxsize, pure_args=pure_args)

    mem: dict[Any, Any] = {}
    lock = threading.Lock()
    hits = 0
    misses = 0
    qualname = f"{fn.__module__}.{fn.__qualname__}"

    @functools.wraps(fn)
    def wrapper(*args: Any, **kwargs: Any) -> Any:
        nonlocal hits, misses
        if not pure_args and not _is_default_state():
            return freeze(fn(*args, **kwargs))

        mem_key = (args, tuple(sorted(kwargs.items())))
        with lock:
            if mem_key in mem:
                hits += 1
                return mem[mem_key]

        dkey = _disk_key(qualname, mem_key) if _disk_enabled() else None
        if dkey is not None:
            ok, cached = _read_disk(_cache_dir() / f"{dkey}.pkl")
            if ok:
                with lock:
                    hits += 1
                    if maxsize is None or maxsize > 0:
                        if maxsize is not None and len(mem) >= maxsize and mem_key not in mem:
                            mem.pop(next(iter(mem)))
                        mem[mem_key] = cached
                return cached

        val = freeze(fn(*args, **kwargs))
        with lock:
            misses += 1
            if maxsize is None or maxsize > 0:
                if maxsize is not None and len(mem) >= maxsize and mem_key not in mem:
                    mem.pop(next(iter(mem)))
                mem[mem_key] = val
        if dkey is not None:
            _write_disk(_cache_dir() / f"{dkey}.pkl", val)
        return val

    def cache_clear() -> None:
        nonlocal hits, misses
        with lock:
            mem.clear()
            hits = 0
            misses = 0

    def cache_info() -> CacheInfo:
        with lock:
            return CacheInfo(hits, misses, maxsize, len(mem))

    wrapper.__disk_cache__ = True  # type: ignore[attr-defined]
    wrapper.__freezes__ = True  # type: ignore[attr-defined]
    wrapper.cache_clear = cache_clear  # type: ignore[attr-defined]
    wrapper.cache_info = cache_info  # type: ignore[attr-defined]
    return wrapper


def _key_of(value: Any) -> Any:
    """a setting's value as a cache key (a list or a set read as a tuple or a frozenset)"""
    try:
        hash(value)
        return value                               # most are: a number, a word, a tuple of numbers
    except TypeError:
        pass
    if isinstance(value, (list, tuple)):
        return tuple(_key_of(x) for x in value)
    if isinstance(value, (set, frozenset)):
        return frozenset(_key_of(x) for x in value)
    if isinstance(value, dict):
        return tuple(sorted((k, _key_of(v)) for k, v in value.items()))
    return value


def setting_cache(*names: str, maxsize: int | None = None) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """lru_cache keyed on the named settings as well, each read at the call (config.get): a cached value that hangs on
    a setting is computed once per value of the setting and never answered from another value's entry, so
    config.override cannot be answered from the cache (as math.alphabet.turn_cache does for the turn). The function's
    own arguments are keyed as lru_cache keys them."""
    def deco(f: Callable[..., Any]) -> Callable[..., Any]:
        @functools.lru_cache(maxsize=maxsize)
        def at(_settings: tuple[Any, ...], *args: Any, **kwargs: Any) -> Any:
            return freeze(f(*args, **kwargs))

        @functools.wraps(f)
        def read(*args: Any, **kwargs: Any) -> Any:
            from physics import config
            return at(tuple(_key_of(config.get(n)) for n in names), *args, **kwargs)
        read.__freezes__ = True                    # type: ignore[attr-defined]
        read.cache_clear = at.cache_clear          # type: ignore[attr-defined]
        read.cache_info = at.cache_info            # type: ignore[attr-defined]
        return read
    return deco


TICK_SETTINGS = ("reflection_order", "tick_element")     # what the tick in use is made of (machine.tick.applied)


def tick_cache(maxsize: int | None = None) -> Callable[[Callable[..., Any]], Callable[..., Any]]:
    """lru_cache keyed on the tick in use as well (the settings reflection_order and tick_element): for every cached
    function whose value hangs on the tick, so a changed order is never answered from the cache (18 Dec;
    tests/test_order_in_use.py, tests/test_order_sweep.py)."""
    return setting_cache(*TICK_SETTINGS, maxsize=maxsize)
