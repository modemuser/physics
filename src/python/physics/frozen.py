"""Deeply immutable values: what a cached function and a data module hand out (Batch 20 B.2).

`FrozenDict` (a picklable read-only Mapping) and `freeze` (the recursive converter to tuples, frozensets, FrozenDicts,
ImmutableMatrix and read-only numpy arrays with writeable=False), so no caller can change a kept value in place.
This module reads nothing of physics: the data modules (physics.data) freeze their tables with it, and the caches
(physics.cache), which read the settings, stand above both (18 Dec: it was part of physics.cache, and then the cache
read config, config read the data and the data read the cache).
"""
from __future__ import annotations

import collections
import collections.abc
import dataclasses
from typing import Any, Iterator, TypeVar

import numpy as np
import sympy as sp

K = TypeVar("K")
V = TypeVar("V")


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
