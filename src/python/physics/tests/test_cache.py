"""Guard on every cached function (Batch 20 B.2): nothing cached returns a mutable object.

A cached list, dict, set, Counter, non-frozen dataclass, mutable sympy Matrix, or writeable numpy array lets a caller
mutate the cached object in place and corrupt every later call. Every cached function (@functools.cache,
@functools.lru_cache, @alphabet.turn_cache, @physics.cache.disk_cache, tick_cache, setting_cache) must return only:
  - immutable atoms (None, bool, int, float, complex, str, bytes, Fraction, Decimal, mpmath numbers, Enum, Path, ...),
  - tuples (including NamedTuples), frozensets, read-only Mappings (MappingProxyType / FrozenDict),
  - numpy arrays with flags.writeable == False,
  - frozen dataclasses (whose field values are themselves immutable),
  - SymPy Expr / Poly / ImmutableMatrix (never mutable sp.Matrix).

Run: .venv/bin/python -m physics.tests.test_cache
"""
from __future__ import annotations

import ast
import collections.abc
import dataclasses
import decimal
import weakref
import enum
import functools
import importlib
import inspect
import pathlib
import re
import sys
import types
from fractions import Fraction
from typing import Any, Callable

import mpmath
import numpy as np
import sympy as sp

from physics.tests.targets import run_module

ROOT = pathlib.Path(__file__).resolve().parents[1]
SLOW: list[str] = []

# Forbidden files per batch rules (never edited here); any cached mutability inside them is excluded by file+name.
FORBIDDEN_FILES_SKIP: set[tuple[str, str]] = {
    ("observer/sheets/machine_sheet.py", "left_off"),
    ("observer/sheets/cheatsheet.py", "_output"),
}

# Inner closures of decorator factories (not module-level cached functions).
SKIP_INNER: set[tuple[str, str]] = {
    ("math/alphabet.py", "at"),
}

_CACHE_DECS = ("cache", "lru_cache", "turn_cache", "disk_cache", "tick_cache", "mass_cache", "setting_cache")
_MUTABLE_ANNOTATION = re.compile(r"\b(?:list|dict|set|Counter)\b|(?<!Immutable)Matrix\b")
_EXACT_ATOMS = frozenset({
    type(None),
    bool,
    int,
    float,
    complex,
    str,
    bytes,
    Fraction,
    decimal.Decimal,
    range,
    slice,
    mpmath.mpf,
    mpmath.mpc,
    np.float64,
    np.int64,
    np.complex128,
})
_IMMUTABLE_ATOMS = (
    type(None),
    bool,
    int,
    float,
    complex,
    str,
    bytes,
    Fraction,
    decimal.Decimal,
    range,
    slice,
    type,
    types.FunctionType,
    types.MethodType,
    types.BuiltinFunctionType,
    mpmath.mpf,
    mpmath.mpc,
    pathlib.Path,
    re.Pattern,
    weakref.ReferenceType,   # a weak reference cannot be pointed elsewhere (net.Net._split holds its symbol so)
    enum.Enum,
    np.generic,
)


def find_mutability(obj: Any, path: str = "return", _seen: set[int] | None = None) -> list[str]:
    """Return a list of mutability violations inside `obj` (empty means deeply immutable)."""
    if type(obj) in _EXACT_ATOMS:
        return []
    if _seen is None:
        _seen = set()
    if isinstance(obj, _IMMUTABLE_ATOMS):
        return []
    if isinstance(obj, sp.ImmutableMatrix):
        return []
    if isinstance(obj, sp.MatrixBase):
        return [f"{path}: mutable SymPy {type(obj).__name__}"]
    if isinstance(obj, sp.Basic):
        return []

    oid = id(obj)
    if oid in _seen:
        return []
    _seen.add(oid)

    if isinstance(obj, (list, dict, set, bytearray,
                        collections.abc.MutableMapping,
                        collections.abc.MutableSequence,
                        collections.abc.MutableSet)):
        return [f"{path}: mutable {type(obj).__name__}"]

    if isinstance(obj, np.ndarray):
        errs: list[str] = []
        if obj.flags.writeable:
            errs.append(f"{path}: writeable ndarray (shape={obj.shape}, dtype={obj.dtype})")
        if obj.dtype == object:
            for idx, item in enumerate(obj.flat):
                errs.extend(find_mutability(item, f"{path}[{idx}]", _seen))
        return errs

    if isinstance(obj, tuple):
        errs = []
        for idx, item in enumerate(obj):
            errs.extend(find_mutability(item, f"{path}[{idx}]", _seen))
        return errs

    if isinstance(obj, frozenset):
        errs = []
        for idx, item in enumerate(obj):
            errs.extend(find_mutability(item, f"{path}{{{idx}}}", _seen))
        return errs

    if isinstance(obj, collections.abc.Mapping):
        errs = []
        for k, v in obj.items():
            errs.extend(find_mutability(k, f"{path}.key({k!r})", _seen))
            errs.extend(find_mutability(v, f"{path}[{k!r}]", _seen))
        return errs

    if dataclasses.is_dataclass(obj):
        params = getattr(obj, "__dataclass_params__", None)
        if not (params and params.frozen):
            return [f"{path}: non-frozen dataclass {type(obj).__name__}"]
        errs = []
        for f in dataclasses.fields(obj):
            errs.extend(find_mutability(getattr(obj, f.name), f"{path}.{f.name}", _seen))
        return errs

    if getattr(type(obj), "__frozen__", False):
        errs = []
        for k, v in vars(obj).items():
            errs.extend(find_mutability(v, f"{path}.{k}", _seen))
        return errs

    # SymPy Poly, scipy sparse matrices / interpolators, and custom classes: inspect attributes if mutable.
    if type(obj).__module__.startswith(("sympy.", "scipy.")):
        return []
    return [f"{path}: unverified custom class {type(obj).__module__}.{type(obj).__name__}"]


@functools.cache
def _cached_entries() -> tuple[tuple[str, str, int, int, str, str], ...]:
    """[(rel_path, fn_name, lineno, required_args, return_annotation, primary_decorator)] for all cached functions."""
    out: list[tuple[str, str, int, int, str, str]] = []
    for f in sorted(ROOT.rglob("*.py")):
        if "tests" in f.parts or "__pycache__" in f.parts:
            continue
        rel = f.relative_to(ROOT).as_posix()
        tree = ast.parse(f.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if not isinstance(node, ast.FunctionDef):
                continue
            decs = [ast.unparse(d).split("(")[0].split(".")[-1] for d in node.decorator_list]
            hit = next((d for d in decs if d in _CACHE_DECS), None)
            if hit is None:
                continue
            if (rel, node.name) in SKIP_INNER or (rel, node.name) in FORBIDDEN_FILES_SKIP:
                continue
            req = len(node.args.args) - len(node.args.defaults)
            ret = ast.unparse(node.returns) if node.returns else ""
            out.append((rel, node.name, node.lineno, req, ret, hit))
    return tuple(out)


@functools.cache
def cached_functions() -> tuple[tuple[str, str, int, int, str], ...]:
    """[(rel_path, fn_name, lineno, required_args, return_annotation)] for all cached functions in physics."""
    return tuple(e[:5] for e in _cached_entries())


def cached_by_decorator() -> dict[str, list[tuple[str, str, int]]]:
    """Partition all swept (0-arg or sampled) cached functions by decorator kind."""
    out: dict[str, list[tuple[str, str, int]]] = {k: [] for k in _CACHE_DECS}
    for rel, name, _line, req, _ret, dec in _cached_entries():
        if (rel, name) in SAMPLE_CALLS or req == 0:
            out[dec].append((rel, name, req))
    return out


_FREEZING_DECS = ("disk_cache", "tick_cache", "mass_cache", "setting_cache")


def _module_name(rel_path: str) -> str:
    mod = "physics." + rel_path[:-3].replace("/", ".")
    return mod[:-len(".__init__")] if mod.endswith(".__init__") else mod


# Representative fast sample calls for cached functions with required arguments returning non-scalar values.
SAMPLE_CALLS: dict[tuple[str, str], Callable[[Any], Any]] = {
    ("observer/atoms/on_the_net.py", "_solve_net_atom"): lambda fn: fn(16, 0.25, 4, "kernel", 0.5, 1.0, "kl", 1),
    ("observer/atoms/walkers/feynman_kac.py", "lattice_green_function"): lambda fn: fn(8),
    ("observer/atoms/walkers/signed.py", "core_cusp_table"): lambda fn: fn(1, 0.2),
    ("observer/atoms/walkers/signed.py", "_charges"): lambda fn: fn(1),
    ("data/pdg.py", "values"): lambda fn: fn("S067DM1"),
    ("modem/reach.py", "primitive"): lambda fn: fn(1),
    ("modem/reach.py", "directions"): lambda fn: fn(1),
    ("observer/dictionary/numbers.py", "_hour_pair"): lambda fn: _call_with_roots(fn, 1),
    ("observer/light/fock.py", "_monomials"): lambda fn: fn(2),
    ("observer/light/fock.py", "harmonics"): lambda fn: fn(1),
    ("modem/screen/reflect.py", "elastic"): lambda fn: _call_with_roots(fn, 2),
    ("modem/screen/reflect.py", "sides"): lambda fn: _call_with_roots(fn, 1),
    ("modem/screen/reflect.py", "seesaw_kept"): lambda fn: _call_with_roots(fn, 2),
    ("modem/readout.py", "_powers_of"): lambda fn: fn((4, 2, 3, 5, 1, 6, 7, 8, 0)),
    ("modem/translation/trinification.py", "_quad_symmetries"): lambda fn: fn((0, 1, 2, 3)),
    ("modem/translation/angular_momentum.py", "_basis_bracket"): lambda fn: fn(0, 1),
    ("modem/demodulation/durations.py", "_link_map_cached"): lambda fn: fn(4, 1, "forward then mirror"),
    ("modem/translation/family_wheel.py", "plane"): lambda fn: fn("family"),
    ("modem/modulation/__init__.py", "projector"): lambda fn: fn(1),
    ("modem/modulation/__init__.py", "form"): lambda fn: fn(1),
    ("modem/translation/momentum.py", "tick_forms"): lambda fn: fn(1),
    ("modem/demodulation/numbers.py", "table"): lambda fn: fn(3),
    ("observer/particles/rolling_triangle.py", "steps"): lambda fn: fn("up"),
    ("modem/screen/__init__.py", "_v4_setup_for"): lambda fn: fn((4, 2, 3, 5, 1, 6, 7, 8, 0)),
    ("modem/screen/__init__.py", "_screen_basis_data_for"): lambda fn: fn((4, 2, 3, 5, 1, 6, 7, 8, 0)),
    ("modem/screen/__init__.py", "_exact_glue_maps_for"): lambda fn: fn((4, 2, 3, 5, 1, 6, 7, 8, 0)),
    ("modem/translation/x_spin.py", "density"): lambda fn: _call_with_roots(fn, 1),
    ("observer/molecules/hydrogen.py", "net"): lambda fn: fn(16),
    ("observer/molecules/water_views.py", "_cached_monomer"): lambda fn: fn((1, 0, 0), (-1, 0, 0), 16),
    ("observer/molecules/water_views.py", "water_coarse_dimer_audit"): lambda fn: fn(16),
    ("observer/nuclei/chart.py", "green"): lambda fn: fn(16, 1.3),
    ("observer/nuclei/chart.py", "_spread_table"): lambda fn: fn(10, 16, 1.3),
    ("observer/nuclei/crust.py", "_table"): lambda fn: fn("chart"),
    ("observer/nuclei/crust.py", "_sequence"): lambda fn: fn("chart", False),
    ("observer/nuclei/day_split.py", "_kernel_table"): lambda fn: fn(1.0, 4),
    ("observer/nuclei/day_split.py", "kernel_at_frequency"): lambda fn: fn(1, 16),
    ("observer/nuclei/deformation.py", "shape"): lambda fn: fn(12, 12, True),
    ("observer/nuclei/deformation.py", "table"): lambda fn: fn("a_rigid"),
    ("observer/nuclei/established.py", "_drop"): lambda fn: fn(2, 2),
    ("observer/nuclei/few_body.py", "hamiltonian"): lambda fn: fn(2, 2),
    ("observer/nuclei/few_body.py", "ground"): lambda fn: fn(2, 1.0, 2),
    ("observer/nuclei/few_body.py", "inverse_distances"): lambda fn: fn(2, 2),
    ("observer/nuclei/few_body.py", "_pair_parts"): lambda fn: _call_with_roots(fn, 2),
    ("observer/nuclei/rotor.py", "r42_table"): lambda fn: fn(),
    ("observer/nuclei/seesaws.py", "quark_triples"): lambda fn: fn(frozenset({0, 1}), "p"),
    ("observer/nuclei/spin_isospin.py", "states"): lambda fn: fn(2, 1),
    ("observer/nuclei/spin_isospin.py", "shape"): lambda fn: fn((frozenset({0, 1}), frozenset({2, 3}))),
    ("observer/nuclei/spin_isospin.py", "ground_pull"): lambda fn: fn(2, 1),
    ("observer/nuclei/spin_isospin.py", "touching"): lambda fn: fn(2, 1),
    ("observer/nuclei/star.py", "white_dwarf_radius"): lambda fn: fn(1.0),
    ("observer/nuclei/star.py", "end_star"): lambda fn: fn(1.4),
    ("observer/nuclei/star.py", "end_star_centre"): lambda fn: fn(1.4),
    ("observer/nuclei/star.py", "end_star_tidal"): lambda fn: fn(1.4),
    ("observer/nuclei/star.py", "end_star_torsion"): lambda fn: fn(1.4),
    ("observer/nuclei/weizsaecker.py", "_fit"): lambda fn: fn(((2, 2), (6, 6), (8, 8))),
    ("observer/particles/__init__.py", "_bl_direction"): lambda fn: fn(4),
    ("observer/particles/angle_guesses.py", "part_sides"): lambda fn: fn("up"),
    ("observer/particles/angle_guesses.py", "free_candidates"): lambda fn: fn("p/q"),
    ("observer/particles/anomalous_moment.py", "_phase_weights"): lambda fn: fn(1),
    ("observer/particles/chain.py", "_bits"): lambda fn: fn((2, 0, 0, 0, 0, 0, 0, 0)),
    ("observer/particles/colour_table.py", "_colour_images"): lambda fn: fn("up"),
    ("observer/particles/colour_table.py", "rolling_orbit"): lambda fn: fn("up"),
    ("observer/particles/colour_table.py", "_row"): lambda fn: fn("down", "family", "tick", "singlet"),
    ("observer/particles/colour_table.py", "clock_projector"): lambda fn: fn(1),
    ("observer/particles/family_ladder.py", "root_invariants"): lambda fn: _call_with_roots(fn, 1),
    ("observer/particles/mass_law_guesses.py", "fused_pair_sides"): lambda fn: fn("leptons"),
    ("observer/particles/mixing.py", "second_order"): lambda fn: fn("X"),
    ("observer/particles/mixing_broken.py", "_terms"): lambda fn: fn("H"),
    ("observer/particles/mixing_broken.py", "_carrier_day"): lambda fn: fn(1),
    ("observer/particles/mixing_broken.py", "corners"): lambda fn: fn("H"),
    ("observer/particles/mixing_broken.py", "history_matrix"): lambda fn: fn(("H",), "three", 0.0),
    ("observer/particles/pmns_guesses.py", "candidates"): lambda fn: fn("clock", "s12"),
    ("observer/particles/pmns_tick.py", "_ring_terms"): lambda fn: fn(0),
    ("observer/particles/pmns_tick.py", "_ring_day"): lambda fn: fn(0),
    ("observer/particles/pmns_turn.py", "coxeter_family_steps"): lambda fn: fn("e"),
    ("observer/particles/quark_angle.py", "triple"): lambda fn: fn("leptons", "quoted"),
    ("observer/quantum/born.py", "shell_lines"): lambda fn: fn(1),
    ("observer/scoreboard.py", "_rows"): lambda fn: fn("CODATA"),
    ("observer/spacetime/higher.py", "_link_gram_k"): lambda fn: fn(4),
    ("observer/spacetime/higher.py", "_blades"): lambda fn: fn(4, 2),
    ("observer/spacetime/net.py", "box"): lambda fn: fn(4),
    ("observer/spacetime/two_bodies.py", "link_field"): lambda fn: fn(0, 1),
    ("observer/matter/thermo/boltzmann.py", "_bcc_grid"): lambda fn: fn(4),
    ("observer/matter/thermo/boltzmann.py", "_cached_jaynes_1s"): lambda fn: _call_jaynes_1s(fn),
    ("observer/matter/thermo/boltzmann.py", "_coset_ids_for_grid"): lambda fn: fn(4),
    ("observer/matter/thermo/boltzmann.py", "_cached_modem_audit"): lambda fn: fn(16, (2.0, 4.0)),
    ("observer/matter/thermo/boltzmann.py", "_cached_2p_candidates"): lambda fn: _call_2p(fn),
    ("observer/matter/thermo/information.py", "_particle_data_cached"): lambda fn: fn((4, 2, 3, 5, 1, 6, 7, 8, 0), "A", "ground_5"),
    ("observer/matter/thermo/modem_information.py", "carrier_lattice"): lambda fn: fn(2),
    ("observer/matter/thermo/moving.py", "reader_lens"): lambda fn: fn(0.0),
}


def _call_with_roots(fn: Any, n: int) -> Any:
    from physics.math.e8 import ROOTS, Root
    return fn(*(Root(ROOTS[i]) for i in range(n)))


def _call_jaynes_1s(fn: Any) -> Any:
    from physics import config
    return fn(16, float(config.get("a_B")), int(config.get("boltzmann_day_period")),
              str(config.get("boltzmann_measure")), str(config.get("jaynes_1s_target")),
              float(config.get("mass_angle")))


def _call_2p(fn: Any) -> Any:
    from physics import config
    return fn(24, 2.0, float(config.get("mass_angle")),
              str(config.get("jaynes_2p_constraint")))


def test_find_mutability_catches_mutable_values() -> None:
    """Unit test: the mutability checker catches lists, dicts, sets, writeable arrays, mutable matrices, and
    non-frozen dataclasses, while accepting tuples, frozensets, MappingProxyType, read-only arrays, and frozen
    dataclasses."""
    @dataclasses.dataclass
    class MutableBox:
        x: int

    @dataclasses.dataclass(frozen=True)
    class FrozenBox:
        x: int
        arr: np.ndarray

    arr_rw = np.array([1.0, 2.0])
    arr_ro = np.array([1.0, 2.0])
    arr_ro.setflags(write=False)

    assert find_mutability([1, 2])
    assert find_mutability({"a": 1})
    assert find_mutability({1, 2})
    assert find_mutability(bytearray(b"ab"))
    assert find_mutability(arr_rw)
    assert find_mutability((1, [2]))
    assert find_mutability(types.MappingProxyType({"a": [1]}))
    assert find_mutability(MutableBox(1))
    assert find_mutability(sp.Matrix([[1]]))

    assert find_mutability((1, "x", Fraction(1, 2), frozenset({3, 4}), arr_ro)) == []
    assert find_mutability(types.MappingProxyType({"a": arr_ro})) == []
    assert find_mutability(FrozenBox(1, arr_ro)) == []
    assert find_mutability(sp.ImmutableMatrix([[1]])) == []


def test_no_cached_function_annotates_a_mutable_container() -> None:
    """Static guard: no cached function in the editable package declares list/dict/set/Counter/mutable Matrix."""
    bad = [
        f"{rel}:{line} {name} -> {ret}"
        for rel, name, line, _req, ret in cached_functions()
        if ret and _MUTABLE_ANNOTATION.search(ret)
    ]
    assert bad == [], "cached functions annotating mutable return types:\n  " + "\n  ".join(bad)


def _check_module_cached_functions(args: tuple[str, list[tuple[str, int]]]) -> list[str]:
    """Check every cached 0-arg or sampled function in one module; top-level for worker pool pickling."""
    rel, entries = args
    mod = importlib.import_module(_module_name(rel))
    out: list[str] = []
    for name, req in entries:
        fn = getattr(mod, name)
        key = (rel, name)
        if key in SAMPLE_CALLS:
            val = SAMPLE_CALLS[key](fn)
        elif req == 0:
            val = fn()
        else:
            continue
        out.extend(find_mutability(val, path=f"{rel}:{name}"))
    return out


_HEAVY_FIRST = {"observer/sheets/machine_sheet.py": 0, "observer/scoreboard.py": 1, "observer/spacetime/two_bodies.py": 2, "data/iaea.py": 3}


def test_setting_cache_and_tick_cache_freeze_mutable_returns() -> None:
    """Unit test: setting_cache and tick_cache deeply freeze mutable return values (lists, dicts, sets, arrays)."""
    from physics import cache as C

    @C.setting_cache("turn")
    def _sc() -> tuple[Any, ...]:
        return ([1, 2], {"a": np.array([3.0, 4.0])}, {5})

    @C.tick_cache()
    def _tc() -> tuple[Any, ...]:
        return ([6, 7], {"b": np.array([8.0, 9.0])}, {10})

    for fn in (_sc, _tc):
        assert getattr(fn, "__freezes__", False) is True
        v = fn()
        assert find_mutability(v) == []
        assert isinstance(v[0], tuple) and isinstance(v[2], frozenset)


def test_every_cached_function_returns_immutable_value() -> None:
    """Runtime guard: every freezing-decorator cached function (disk_cache/tick_cache/setting_cache) enforces
    freeze() at the decorator boundary (checked on every entry + one fast live representative per kind), and every
    non-freezing cached function (lru_cache/turn_cache/cache) is swept at runtime in parallel."""
    import concurrent.futures
    import os

    by_dec = cached_by_decorator()
    swept_total = sum(1 for rel, name, _line, req, _ret in cached_functions() if (rel, name) in SAMPLE_CALLS or req == 0)
    assert sum(len(v) for v in by_dec.values()) == swept_total

    violations: list[str] = []
    # Freezing decorators: verify every decorated function carries __freezes__ == True, plus 1 fast live check per kind
    for dec in _FREEZING_DECS:
        entries = by_dec[dec]
        for rel, name, _req in entries:
            fn = getattr(importlib.import_module(_module_name(rel)), name)
            if not getattr(fn, "__freezes__", False):
                violations.append(f"{rel}:{name}: {dec} missing __freezes__")
        rep = next(((rel, name, req) for rel, name, req in entries if req == 0 and "scoreboard" not in rel
                    and "machine_sheet" not in rel and "star.py" not in rel and "many_electron" not in rel), None)
        if rep is not None:
            violations.extend(_check_module_cached_functions((rep[0], [(rep[1], rep[2])])))

    # Non-freezing decorators (lru_cache, turn_cache, cache): full runtime mutability sweep in parallel
    by_mod: dict[str, list[tuple[str, int]]] = {}
    for dec in _CACHE_DECS:
        if dec in _FREEZING_DECS:
            continue
        for rel, name, req in by_dec[dec]:
            by_mod.setdefault(rel, []).append((name, req))
    tasks = sorted(by_mod.items(), key=lambda kv: (_HEAVY_FIRST.get(kv[0], 99), kv[0]))
    workers = min(8, os.cpu_count() or 4, len(tasks)) or 1
    if workers > 1:
        try:
            with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
                for errs in pool.map(_check_module_cached_functions, tasks):
                    violations.extend(errs)
        except (OSError, PermissionError):
            for t in tasks:
                violations.extend(_check_module_cached_functions(t))
    else:
        for t in tasks:
            violations.extend(_check_module_cached_functions(t))
    assert violations == [], "mutable cached return values:\n  " + "\n  ".join(violations)


def test_disk_cache_cold_warm_bypass_and_recovery() -> None:
    """Unit test: @disk_cache hashes package source, persists frozen results across cache_clear(), respects
    PHYSICS_NO_DISK_CACHE=1 and config.override, and recovers cleanly from corrupt cache files."""
    import os
    import tempfile
    from physics import cache as C, config

    h = C.package_hash()
    assert len(h) == 16 and all(c in "0123456789abcdef" for c in h)
    assert C.package_hash() == h

    calls = 0
    pure_calls = 0

    @C.disk_cache
    def _sample(x: int) -> tuple[Any, ...]:
        nonlocal calls
        calls += 1
        arr = np.array([x, x + 1], dtype=float)
        return ([x, x * 2], {"v": arr}, {x})

    @C.disk_cache(pure_args=True)
    def _sample_pure(x: int) -> int:
        nonlocal pure_calls
        pure_calls += 1
        return x * x

    prev_dir = os.environ.get("PHYSICS_CACHE_DIR")
    prev_off = os.environ.get("PHYSICS_NO_DISK_CACHE")
    try:
        with tempfile.TemporaryDirectory() as tmp:
            os.environ["PHYSICS_CACHE_DIR"] = tmp
            os.environ.pop("PHYSICS_NO_DISK_CACHE", None)

            # Cold compute -> cached in memory and on disk, deeply frozen
            v1 = _sample(7)
            assert calls == 1
            assert find_mutability(v1) == []
            assert isinstance(v1[1]["v"], np.ndarray) and not v1[1]["v"].flags.writeable

            # Clear in-memory cache -> hits disk without recomputing
            _sample.cache_clear()
            v2 = _sample(7)
            assert calls == 1
            assert v2[0] == (7, 14) and v2[2] == frozenset({7})
            assert np.array_equal(v2[1]["v"], np.array([7.0, 8.0]))
            assert find_mutability(v2) == []

            # Corrupt pickle on disk -> recovers by recomputing
            _sample.cache_clear()
            for pkl in (pathlib.Path(tmp) / h).glob("*.pkl"):
                pkl.write_bytes(b"corrupt-pickle-data")
            v3 = _sample(7)
            assert calls == 2
            assert v3[0] == (7, 14)

            # PHYSICS_NO_DISK_CACHE=1 -> skips disk after cache_clear
            _sample.cache_clear()
            os.environ["PHYSICS_NO_DISK_CACHE"] = "1"
            _sample(7)
            assert calls == 3

            # config.override -> bypasses both memory and disk unless pure_args=True
            os.environ.pop("PHYSICS_NO_DISK_CACHE", None)
            assert _sample_pure(7) == 49 and pure_calls == 1
            with config.override(a_B=99):
                _sample(7)
                assert calls == 4
                _sample(7)
                assert calls == 5
                assert _sample_pure(7) == 49 and pure_calls == 1
    finally:
        if prev_dir is None:
            os.environ.pop("PHYSICS_CACHE_DIR", None)
        else:
            os.environ["PHYSICS_CACHE_DIR"] = prev_dir
        if prev_off is None:
            os.environ.pop("PHYSICS_NO_DISK_CACHE", None)
        else:
            os.environ["PHYSICS_NO_DISK_CACHE"] = prev_off


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
