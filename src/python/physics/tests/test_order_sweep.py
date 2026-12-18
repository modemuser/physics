"""The sweep behind tests/test_order_in_use.py: every cached function, under a changed order. Level 2 (minutes).

Every cached function of the package that tests/test_cache.py can call (no argument, or a sample call there) is
called in two processes:

    warm    in the written order first (the caches fill), then again under config.override(reflection_order=o)
    fresh   in a process whose order is o from the start

A function whose value under the override is not the fresh one answered from a cache (or from a table built at
import) in the wrong order: the target is that there is none. First run (18 Dec, before the fix): 448 functions
called, 149 hang on the order, 147 of them stale. A cached function that needs arguments and has no sample call is
not swept (a limit, stated).

Run: PYTHONPATH=src/python python -m physics.tests.test_order_sweep
"""
from __future__ import annotations

import collections.abc
import dataclasses
import hashlib
import importlib
import json
import os
import pathlib
import subprocess
import sys
from fractions import Fraction
from functools import lru_cache
from typing import Any

import numpy as np

from physics.tests.targets import expected_failure, run_module

LEVEL = 2
ROOT = pathlib.Path(__file__).resolve().parents[4]
PKG = ROOT / "src" / "python" / "physics"
ORDER = (0, 1, 2, 3, 4, 5, 6, 7, 8)



def _canon(o: Any, depth: int = 0) -> str:
    if depth > 12:
        return "<deep>"
    if isinstance(o, float):
        return f"{o:.10g}"
    if isinstance(o, complex):
        return f"{o.real:.10g}+{o.imag:.10g}j"
    if isinstance(o, (int, str, bytes, bool, type(None), Fraction)):
        return repr(o)
    if isinstance(o, np.ndarray):
        if o.dtype == object:
            return "A[" + ",".join(_canon(x, depth + 1) for x in o.flat) + "]"
        a = np.round(o, 9) if o.dtype.kind in "fc" else np.ascontiguousarray(o)
        return "A" + str(o.shape) + hashlib.md5(a.tobytes()).hexdigest()
    if isinstance(o, np.generic):
        return _canon(o.item(), depth + 1)
    if isinstance(o, collections.abc.Mapping):
        return "{" + ",".join(sorted(_canon(k, depth + 1) + ":" + _canon(v, depth + 1) for k, v in o.items())) + "}"
    if isinstance(o, (set, frozenset)):
        return "S{" + ",".join(sorted(_canon(x, depth + 1) for x in o)) + "}"
    if isinstance(o, (tuple, list)):
        return "(" + ",".join(_canon(x, depth + 1) for x in o) + ")"
    if dataclasses.is_dataclass(o) and not isinstance(o, type):
        return type(o).__name__ + "(" + ",".join(f.name + "=" + _canon(getattr(o, f.name), depth + 1)
                                                 for f in dataclasses.fields(o)) + ")"
    if type(o).__module__.startswith("sympy"):
        return "sp:" + str(o)
    if callable(o):
        return "<fn " + getattr(o, "__qualname__", "?") + ">"
    try:
        return type(o).__name__ + _canon(vars(o), depth + 1)
    except TypeError:
        return "<" + type(o).__name__ + ">"


def digest(value: Any) -> str:
    """a short digest of a value by its content (floats to ten figures, sets and mappings sorted)"""
    return hashlib.md5(_canon(value).encode()).hexdigest()


def one_pass() -> dict[str, str]:
    """every cached function test_cache can call, called once: {file:name: digest, or what it raised}"""
    from physics.tests import test_cache as TC
    out = {}
    for rel, name, _line, req, _ret in TC.cached_functions():
        key = (rel, name)
        if not (key in TC.SAMPLE_CALLS or req == 0):
            continue
        try:
            fn = getattr(importlib.import_module(TC._module_name(rel)), name)
            out[f"{rel}:{name}"] = digest(TC.SAMPLE_CALLS[key](fn) if key in TC.SAMPLE_CALLS else fn())
        except Exception as e:
            out[f"{rel}:{name}"] = "RAISES " + type(e).__name__ + ": " + str(e)[:100].replace("\n", " ")
    return out


_PASS = r"""
import json, sys
from physics import config
from physics.tests.test_order_sweep import one_pass
order = tuple(json.loads(sys.argv[2]))
if sys.argv[1] == "fresh":
    config.set("reflection_order", order)
    out = {"fresh": one_pass()}
else:
    out = {"written": one_pass()}
    with config.override(reflection_order=order):
        out["override"] = one_pass()
print("__OUT__ " + json.dumps(out))
"""


@lru_cache(maxsize=1)
def sweep() -> dict:
    env = dict(os.environ, PYTHONPATH=str(ROOT / "src" / "python"), PHYSICS_NO_DISK_CACHE="1")
    env.pop("PHYSICS_SET", None)
    procs = [subprocess.Popen([sys.executable, "-c", _PASS, mode, json.dumps(ORDER)], env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, text=True) for mode in ("warm", "fresh")]
    out: dict = {}
    for p in procs:
        so, se = p.communicate(timeout=3000)
        line = next((x for x in so.splitlines() if x.startswith("__OUT__ ")), None)
        assert line, so[-1500:] + se[-3000:]
        out |= json.loads(line.removeprefix("__OUT__ "))
    return out


def stale() -> list[str]:
    s = sweep()
    return sorted(k for k, v in s["fresh"].items() if s["override"][k] != v)


def _reads_the_raster(key: str) -> bool:
    """is the function's module one that reads the raster's tables (built when the raster is imported)?"""
    src = (PKG / key.split(":")[0]).read_text(encoding="utf-8")
    return "from physics.modem.screen import raster" in src or key.startswith("modem/screen/raster.py")


@expected_failure(lambda: f"{len(stale())} of {len(sweep()['fresh'])} cached functions still answer a changed order "
                  "from the import's tick, each through the raster's tables, built when the raster is imported "
                  "(test_order_in_use.test_target_the_raster_builds_no_table_of_the_tick_at_import): "
                  + ", ".join(stale()))
def test_target_no_cached_function_answers_a_changed_order_from_its_cache() -> None:
    """Target: under config.override(reflection_order=(0, 1, .., 8)), after a call in the written order, every cached
    function the sweep can call gives what a fresh process started in that order gives"""
    assert not stale()


def test_every_cached_function_off_the_raster_follows_a_changed_order() -> None:
    """the same, reached for every cached function whose module does not read the raster's tables: none of them
    answers a changed order from a cache (147 did before 18 Dec), and none raises in the written order"""
    s = sweep()
    assert not [k for k, v in s["written"].items() if v.startswith("RAISES")]
    left = [k for k in stale() if not _reads_the_raster(k)]
    assert not left, f"{len(left)} of {len(s['fresh'])} stale: " + json.dumps(left, indent=1)


def test_the_sweep_sees_the_order() -> None:
    """the sweep is not blind: more than a hundred of the swept functions change with the order"""
    s = sweep()
    assert sum(1 for k, v in s["fresh"].items() if s["written"][k] != v) > 100


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
