"""Immutability helpers for cached values (Batch 20 B.2).

Everything returned by a cached function must be deeply immutable so callers cannot mutate cached objects in place:
`FrozenDict` (picklable read-only Mapping), `freeze` (recursive converter to tuples, frozensets, FrozenDicts,
ImmutableMatrix, and read-only numpy arrays with writeable=False).
"""
from __future__ import annotations

import collections
import collections.abc
import dataclasses
import functools
import hashlib
import os
import pathlib
import pickle
import sys
import tempfile
import threading
from typing import Any, Callable, Iterator, TypeVar

import numpy as np
import sympy as sp

K = TypeVar("K")
V = TypeVar("V")

_PKG_ROOT = pathlib.Path(__file__).resolve().parent
_HASH_SIZE = 16
CacheInfo = collections.namedtuple("CacheInfo", ["hits", "misses", "maxsize", "currsize"])


class FrozenDict(collections.abc.Mapping[K, V]):
    """Picklable immutable mapping for cached dictionaries."""

    __slots__ = ("_data",)

    def __init__(self, data: collections.abc.Mapping[K, V] | collections.abc.Iterable[tuple[K, V]] = ()) -> None:
        object.__setattr__(self, "_data", dict(data))

    def __getitem__(self, key: K) -> V:
        return self._data[key]

    def __iter__(self) -> Iterator[K]:
        return iter(self._data)

    def __len__(self) -> int:
        return len(self._data)

    def __contains__(self, key: object) -> bool:
        return key in self._data

    def __repr__(self) -> str:
        return f"FrozenDict({self._data!r})"

    def __setattr__(self, name: str, value: Any) -> None:
        raise AttributeError("FrozenDict is immutable")

    def __delattr__(self, name: str) -> None:
        raise AttributeError("FrozenDict is immutable")

    def __or__(self, other: Any) -> dict[Any, Any]:
        if isinstance(other, collections.abc.Mapping):
            out = dict(self._data)
            out.update(other)
            return out
        return NotImplemented

    def __ror__(self, other: Any) -> dict[Any, Any]:
        if isinstance(other, collections.abc.Mapping):
            out = dict(other)
            out.update(self._data)
            return out
        return NotImplemented

    def copy(self) -> dict[K, V]:
        return dict(self._data)

    def __reduce__(self) -> tuple[Any, ...]:
        return (FrozenDict, (list(self._data.items()),))


def _freeze_array(arr: np.ndarray) -> np.ndarray:
    if arr.dtype == object:
        items = [freeze(x) for x in arr.flat]
        out = np.empty(arr.shape, dtype=object)
        out.flat[:] = items
        out.setflags(write=False)
        return out
    if not arr.flags.writeable:
        return arr
    if arr.base is not None or not arr.flags.owndata:
        arr = arr.copy()
    arr.setflags(write=False)
    return arr


def freeze(obj: Any) -> Any:
    """Recursively convert/mark mutable containers and numpy arrays as immutable."""
    if isinstance(obj, np.ndarray):
        return _freeze_array(obj)
    if isinstance(obj, sp.ImmutableMatrix):
        return obj
    if isinstance(obj, sp.MatrixBase):
        return sp.ImmutableMatrix(obj)
    if isinstance(obj, tuple):
        if hasattr(obj, "_fields"):
            return type(obj)(*(freeze(x) for x in obj))
        if type(obj) is not tuple:
            return type(obj)(freeze(x) for x in obj)
        return tuple(freeze(x) for x in obj)
    if isinstance(obj, list):
        return tuple(freeze(x) for x in obj)
    if isinstance(obj, set):
        return frozenset(freeze(x) for x in obj)
    if isinstance(obj, (dict, collections.abc.MutableMapping)):
        return FrozenDict({freeze(k): freeze(v) for k, v in obj.items()})
    if isinstance(obj, FrozenDict):
        return obj
    if isinstance(obj, frozenset):
        return frozenset(freeze(x) for x in obj)
    if dataclasses.is_dataclass(obj) and not isinstance(obj, type):
        params = getattr(obj, "__dataclass_params__", None)
        if params and params.frozen:
            return obj
    return obj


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
    wrapper.cache_clear = cache_clear  # type: ignore[attr-defined]
    wrapper.cache_info = cache_info  # type: ignore[attr-defined]
    return wrapper


def _key_of(value: Any) -> Any:
    """a setting's value as a cache key (a list or a set read as a tuple or a frozenset)"""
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
            return f(*args, **kwargs)

        @functools.wraps(f)
        def read(*args: Any, **kwargs: Any) -> Any:
            from physics import config
            return at(tuple(_key_of(config.get(n)) for n in names), *args, **kwargs)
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
