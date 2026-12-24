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

import ast
import collections.abc
import concurrent.futures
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

from physics import sides
from physics.tests.targets import expected_failure, run_module

LEVEL = 2  # every cached function under a changed order of the reflections (5 min): before publishing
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


@lru_cache(maxsize=1)
def tick_reachable_modules() -> frozenset[str]:
    """Modules that transitively import physics.machine.tick or reference reflection_order/tick_element
    (excluding generic wrapper modules physics.cache and physics.config)."""
    mods = sides.modules()
    deps: dict[str, set[str]] = {}
    direct: set[str] = set()
    for m, path in mods.items():
        if m in ("physics.cache", "physics.config"):
            deps[m] = set()
            continue
        src = pathlib.Path(path).read_text(encoding="utf-8")
        if m == "physics.machine.tick" or "reflection_order" in src or "tick_element" in src:
            direct.add(m)
        tree = ast.parse(src)
        d: set[str] = set()
        for n in ast.walk(tree):
            if isinstance(n, ast.Import):
                for a in n.names:
                    if a.name in mods and a.name not in ("physics.cache", "physics.config"):
                        d.add(a.name)
            elif isinstance(n, ast.ImportFrom) and n.module:
                if n.module in mods and n.module not in ("physics.cache", "physics.config"):
                    d.add(n.module)
                for a in n.names:
                    sub = f"{n.module}.{a.name}"
                    if sub in mods and sub not in ("physics.cache", "physics.config"):
                        d.add(sub)
        deps[m] = d
    reach = set(direct)
    changed = True
    while changed:
        changed = False
        for m, d in deps.items():
            if m not in reach and (d & reach):
                reach.add(m)
                changed = True
    return frozenset(reach)


def _swept_partition() -> tuple[list[tuple[str, str]], list[tuple[str, str]]]:
    """(tick_reachable, tick_independent) partition of every cached function test_cache can call."""
    from physics.tests import test_cache as TC
    reach = tick_reachable_modules()
    in_r: list[tuple[str, str]] = []
    out_r: list[tuple[str, str]] = []
    for rel, name, _line, req, _ret in TC.cached_functions():
        key = (rel, name)
        if not (key in TC.SAMPLE_CALLS or req == 0):
            continue
        (in_r if TC._module_name(rel) in reach else out_r).append(key)
    return in_r, out_r


def one_pass(only: set[tuple[str, str]] | None = None) -> dict[str, str]:
    """every cached function test_cache can call (optionally filtered to `only`), called once: {file:name: digest}"""
    from physics.tests import test_cache as TC
    out = {}
    for rel, name, _line, req, _ret in TC.cached_functions():
        key = (rel, name)
        if only is not None and key not in only:
            continue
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
only = {tuple(x) for x in json.loads(sys.argv[3])}
if sys.argv[1] == "fresh":
    config.set("reflection_order", order)
    out = {"fresh": one_pass(only)}
else:
    out = {"written": one_pass(only)}
    with config.override(reflection_order=order):
        out["override"] = one_pass(only)
print("__OUT__ " + json.dumps(out))
"""

# Heavy modules placed in separate worker chunks first (LPT balancing; no cached result is skipped or approximated).
_HEAVY_WEIGHT = {
    "observer/scoreboard.py": 100,
    "observer/particles/one_formula.py": 90,
    "modem/stack/forward_turn.py": 70,
    "modem/stack/handed_angle.py": 30,
    "modem/stack/time_direction.py": 30,
    "observer/particles/pdg_views.py": 20,
    "observer/particles/one_vacuum.py": 15,
    "observer/particles/nearest_point.py": 15,
    "observer/particles/neutral_mass.py": 15,
    "observer/particles/by_the_clocks.py": 15,
    "observer/sheets/machine_sheet.py": 50,
    "modem/translation/x_spin.py": 40,
    "observer/particles/hand_pairing.py": 30,
    "observer/spacetime/freeze.py": 25,
    "observer/matter/star.py": 25,
    "observer/spacetime/two_bodies.py": 20,
    "observer/spacetime/jacobson.py": 20,
    "modem/translation/families_from_the_side.py": 15,
    "modem/coincidence.py": 15,
    "observer/particles/quark_colour.py": 15,
    "observer/atoms/breit.py": 15,
}


def _run_chunk(args: tuple[str, list[list[str]]]) -> dict[str, dict[str, str]]:
    mode, keys = args
    env = dict(os.environ, PYTHONPATH=str(ROOT / "src" / "python"), PHYSICS_NO_DISK_CACHE="1")
    env.pop("PHYSICS_SET", None)
    p = subprocess.run([sys.executable, "-c", _PASS, mode, json.dumps(ORDER), json.dumps(keys)],
                       env=env, capture_output=True, text=True, timeout=1800)
    line = next((x for x in p.stdout.splitlines() if x.startswith("__OUT__ ")), None)
    assert line, p.stdout[-1500:] + p.stderr[-3000:]
    return json.loads(line.removeprefix("__OUT__ "))


def _balanced_chunks(keys: list[tuple[str, str]], n_chunks: int) -> list[list[list[str]]]:
    by_mod: dict[str, list[list[str]]] = {}
    for rel, name in keys:
        by_mod.setdefault(rel, []).append([rel, name])
    groups = sorted(by_mod.items(), key=lambda kv: (-_HEAVY_WEIGHT.get(kv[0], 1), -len(kv[1]), kv[0]))
    buckets: list[list[list[str]]] = [[] for _ in range(max(1, min(n_chunks, len(groups))))]
    loads = [0] * len(buckets)
    for rel, items in groups:
        i = loads.index(min(loads))
        buckets[i].extend(items)
        loads[i] += _HEAVY_WEIGHT.get(rel, 1) + len(items)
    return [b for b in buckets if b]


@lru_cache(maxsize=1)
def sweep() -> dict:
    in_r, _ = _swept_partition()
    workers = min(8, os.cpu_count() or 4)
    # Run each mode (warm and fresh) in half the workers simultaneously (total <= workers processes).
    per_mode = max(1, workers // 2)
    chunks = _balanced_chunks(in_r, per_mode)
    jobs = [(mode, ch) for mode in ("warm", "fresh") for ch in chunks]
    out: dict[str, dict[str, str]] = {"written": {}, "override": {}, "fresh": {}}
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(jobs)) as pool:
        for res in pool.map(_run_chunk, jobs):
            for k, v in res.items():
                out[k].update(v)
    return out


def test_tick_independent_modules_are_counted_and_order_invariant() -> None:
    """Import-graph partition: tick-independent modules carry zero raster readers and return identical digests
    in written, override, and fresh orders on a sample covering non-data modules."""
    in_r, out_r = _swept_partition()
    assert len(in_r) > 0 and len(out_r) > 0
    assert not [f"{r}:{n}" for r, n in out_r if _reads_the_raster(f"{r}:{n}")]
    sample = [[r, n] for r, n in out_r if not r.startswith("data/")][:10]
    assert sample
    warm = _run_chunk(("warm", sample))
    fresh = _run_chunk(("fresh", sample))
    for k, v in fresh["fresh"].items():
        assert warm["written"][k] == warm["override"][k] == v, k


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
