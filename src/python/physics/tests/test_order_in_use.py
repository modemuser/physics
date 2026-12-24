"""The order in use, everywhere (18 Dec; after run 2796). Level 1.

The tick is one turn of the nine reflections; their order is the ledger's setting reflection_order. Run 2796 made the
dictionary name the roots in the order in use (math.kind's frames of the order it is handed). Three things stayed
open, and the targets here close two of them (the third, the ring's mixing, is tests/modem/translation):

1. One place knows the order in use: machine.tick.order_in_use(), read at the call. Nothing binds the order while a
   module is imported: importing the machine reads no setting, no module reads the tick's settings (reflection_order,
   tick_element) at import, and no name holds the order (the constant read at import is gone).
2. A changed order is never answered from a cache: every cached function whose value hangs on the tick is keyed by
   the tick in use (physics.cache.tick_cache), so under config.override(reflection_order=o) it gives what a fresh
   process started in the order o gives.
3. Every reader of a root's kind, frames, labels or name reads them in the order in use: through physics.modem.kind
   (math.kind's functions with the tick's order handed in) or through the dictionary (observer.dictionary.name, of);
   the modem, which may read the dictionary's names only, hands them tick.order_in_use(). Who reads math.kind
   directly is listed with the reason (WRITTEN: the mathematics of the kinds itself, which takes the order as an
   argument). The walk: under a changed order every listed module's name-dependent functions are called with a spy on
   math.kind, and no call may ask for the frames of a tick that is not the tick in use; with the frames of the order
   in use the names are what the machine reads live (the charges of the order's own tick, math.e8.orders.reading).

What is not reached stays an expected failure stating the target: the raster's tables are built at import.
"""
from __future__ import annotations

import ast
import json
import os
import pathlib
import subprocess
import sys
from functools import lru_cache

import numpy as np

from physics import config, sides
from physics.math import e8
from physics.math.e8 import ROOTS
from physics.math.e8 import orders as O
from physics.tests.targets import expected_failure, run_module

LEVEL = 1  # a guard on the tick in use, under a minute: every push
PKG = pathlib.Path(__file__).resolve().parents[1]
ROOT = PKG.parents[2]
WRITTEN_ORDER = (4, 2, 3, 5, 1, 6, 7, 8, 0)
CHANGED = ((0, 1, 2, 3, 4, 5, 6, 7, 8), (8, 7, 6, 5, 4, 3, 2, 1, 0))     # two other ticks (not the written one's)
TICK_SETTINGS = ("reflection_order", "tick_element")

# -- who may read math.kind directly, and why (everyone else reads physics.modem.kind or the dictionary) ----------
WRITTEN: dict[str, str] = {
    "physics.math.kind": "the mathematics of the kinds itself: every function takes the order as an argument",
    "physics.math.kind.invariants": "invariants of a Particle it is handed (no root is read off a frame here)",
    "physics.math.e8": "math: Root.charge and Root.particle of the written frames, the mathematics' own default",
    "physics.math.e8.lattice": "math: the lattice's frames are its own (lattice.frames), not the kinds'",
    "physics.math.e8.orders": "math: the kinds of every order, each asked for by its order (carried_kind, order_kinds)",
    "physics.modem.kind": "the one place: math.kind's functions with the tick's order in use handed in",
    "physics.observer.dictionary.names": "the names take the order as an argument and read no setting",
    "physics.observer.dictionary.numbers": "the dictionary hands math.kind the order in use (reflection_order())",
}
# the names' functions that read a root off a frame: outside the dictionary they are called with the order
NAMING = ("name", "of", "root_name", "root_label", "vertex_names")
# what a module may take from math.kind without an order: nothing read off a frame
ORDER_FREE = {"Particle", "Kind", "KINDS", "COLOUR", "WEAK", "in_family", "invariants"} | {
    "KIND_10_MIXED", "KIND_10_COLOUR", "KIND_10_WEAK", "KIND_10B_MIXED", "KIND_10B_COLOUR", "KIND_10B_WEAK",
    "KIND_5B_COLOUR", "KIND_5B_WEAK", "KIND_5_COLOUR", "KIND_5_WEAK", "KIND_GAUGE_COLOUR", "KIND_GAUGE_WEAK",
    "KIND_GAUGE_MIXED", "KIND_RING"}

# -- the walk: per reader module, functions without arguments whose output hangs on the names (found by calling every
#    public function of the module under the spy, 18 Dec; the cheap ones are kept) ---------------------------------
WALK: dict[str, tuple[str, ...]] = {
    "physics.modem.coincidence": ("charge_is_linear", "baryon_changed_in_fusions"),
    "physics.modem.modulation.two_ticks": ("hour_frame", "colour_family_hour"),
    "physics.modem.projection.reading_point": ("couplings", "reading_point_counts"),
    "physics.modem.screen.chain": ("electrons",),
    "physics.modem.stack.signs": ("sign_table",),
    "physics.modem.translation.angular_momentum": ("family_roots",),
    "physics.modem.translation.families_from_the_side": ("family_weights", "colour_weights", "place_cycle"),
    "physics.modem.translation.family_wheel": ("colour_triangles",),
    "physics.modem.translation.screening": ("charges_squared_per_family", "w_matching"),
    "physics.modem.translation.trinification": ("quad",),
    "physics.modem.translation.unification": ("generators", "higgs_doublet"),
    "physics.modem.translation.walk_spin": ("theta_doublet_names", "theta_partner_names"),
    "physics.modem.translation.x_spin": ("same_hand_sums",),
    "physics.observer.atoms.hydrogen": ("scale_ratio_audit",),
    "physics.observer.atoms.walkers.feynman_kac": ("bitstream_charges",),
    "physics.observer.dictionary.numbers": ("higgs_roots", "lepton_doublet_roots", "check"),
    "physics.observer.light.coupling": ("run_alpha_candidates",),
    "physics.observer.light.kernel": ("light_charges_audit",),
    "physics.observer.matter.thermo.information": ("base_layer_potential",),
    "physics.observer.nuclei.nucleon_views": ("nucleon_relativistic_vs_pdg", "nucleon_quantum"),
    "physics.observer.nuclei.one_holon": ("coloured_roots_by_charge",),
    "physics.observer.nuclei.slots": ("carrier_kinds",),
    "physics.observer.particles.angle_guesses": ("counts",),
    "physics.observer.particles.anomalous_moment": ("lines", "photon_corners"),
    "physics.observer.particles.colour_table": ("negated_names", "two_clock_census"),
    "physics.observer.particles.composites": ("form_reproduces_sides", "gluon_cycle"),
    "physics.observer.particles.family_ladder": ("cycle", "set_aside"),
    "physics.observer.particles.goldstones": ("complex_doublets", "doublet_roots"),
    "physics.observer.particles.hadrons": ("pi0_count",),
    "physics.observer.particles.hand_pairing": ("lepton_rules_tried",),
    "physics.observer.particles.kinematics": ("slow_limit_and_confinement", "matter_seesaw_table"),
    "physics.observer.particles.mass_law_guesses": ("boson_share_of_roots",),
    "physics.observer.particles.masses": ("ring_orbits", "standing_higgs"),
    "physics.observer.particles.mixing": ("ring_orbit_count",),
    "physics.observer.particles.neutrino_table": ("modem_z_mass_squared", "neutral_members"),
    "physics.observer.particles.pmns_tick": ("ring_orbit_cycle", "tick_signs"),
    "physics.observer.particles.pmns_turn": ("cycle", "exchange"),
    "physics.observer.particles.quark_angle": ("yukawa_pair_u",),
    "physics.observer.particles.quark_colour": ("colour_factors", "colour_invariants"),
    "physics.observer.particles.rolling_triangle": ("turns_colour_as_the_hour",),
    "physics.observer.particles.vertices": ("yukawa_families",),
    "physics.observer.pipeline": ("pipeline_bell_chsh",),
    "physics.observer.sheets.storeys": ("storey_alphabet_born",),
}


def _run(code: str, *args: str, timeout: int = 600) -> dict:
    env = dict(os.environ, PYTHONPATH=str(ROOT / "src" / "python"), PHYSICS_NO_DISK_CACHE="1")
    env.pop("PHYSICS_SET", None)
    r = subprocess.run([sys.executable, "-c", code, *args], env=env, capture_output=True, text=True, timeout=timeout)
    line = next((x for x in r.stdout.splitlines() if x.startswith("__OUT__ ")), None)
    assert line, r.stdout[-1500:] + r.stderr[-3000:]
    return json.loads(line.removeprefix("__OUT__ "))


# ================================================================ 1. nothing binds the order at import

_IMPORTS = r"""
import importlib, json, sys
from physics import config, sides
reads = {}
def spy(orig):
    def f(name, *a, **k):
        fr = sys._getframe(1)
        while fr is not None:
            if fr.f_code.co_name == "<module>" and fr.f_globals.get("__name__", "").startswith("physics."):
                reads.setdefault(fr.f_globals["__name__"], set()).add(config._canonical_name(name))
                break
            fr = fr.f_back
        return orig(name, *a, **k)
    return f
config.get, config.setting = spy(config.get), spy(config.setting)
for m in ("physics.machine.tick", "physics.machine.chronon", "physics.machine.holon"):
    importlib.import_module(m)
machine = {k: sorted(v) for k, v in reads.items()}
bad = {}
for m in sorted(sides.modules()):
    if not m.endswith("__main__"):
        try:
            importlib.import_module(m)
        except Exception as e:
            bad[m] = repr(e)[:200]
print("__OUT__ " + json.dumps({"machine": machine, "all": {k: sorted(v) for k, v in reads.items()}, "bad": bad}))
"""


@lru_cache(maxsize=1)
def _import_reads() -> dict:
    return _run(_IMPORTS)


def test_importing_the_machine_reads_no_setting() -> None:
    """Target 1 (traced: config.get and config.setting spied while the module's own top level runs): importing
    physics.machine.tick, chronon and holon reads no setting; the order is read where it is used"""
    assert _import_reads()["machine"] == {}, _import_reads()["machine"]


# what still reads the tick's settings at import, with the reason (an expected failure states the target)
IMPORT_DEBTS = {"physics.modem.screen.raster": "the raster's tables (TICK_PERM, HOP, D60, TICK_POW, ...) are built at import"}


def _tick_readers_at_import() -> dict[str, list[str]]:
    t = _import_reads()
    assert not t["bad"], t["bad"]
    return {m: [s for s in v if s in TICK_SETTINGS] for m, v in t["all"].items() if set(v) & set(TICK_SETTINGS)}


def test_no_module_reads_the_ticks_settings_while_it_is_imported() -> None:
    """Target 1, for the whole package: no module but the listed debts reads reflection_order or tick_element while
    it is imported (a table of the tick built at import stays in the import's order when the order changes)"""
    found = _tick_readers_at_import()
    assert set(found) <= set(IMPORT_DEBTS), {m: v for m, v in found.items() if m not in IMPORT_DEBTS}
    assert set(IMPORT_DEBTS) <= set(found), "a debt paid is struck off: " + str(sorted(set(IMPORT_DEBTS) - set(found)))


@expected_failure(lambda: "the raster's tables are built at import in the order in use then ("
                  + ", ".join(sorted(_tick_readers_at_import())) + "): a raster made after config.override("
                  "reflection_order=o) still ticks in the import's order; 32 modules read those tables by name")
def test_target_the_raster_builds_no_table_of_the_tick_at_import() -> None:
    """Target: no module at all reads the tick's settings while it is imported"""
    assert not _tick_readers_at_import()


def _sources() -> dict[str, str]:
    out = {m: pathlib.Path(p).read_text(encoding="utf-8") for m, p in sides.modules().items()}
    for p in (PKG / "tests").rglob("*.py"):
        out["physics." + p.relative_to(PKG).as_posix()[:-3].replace("/", ".")] = p.read_text(encoding="utf-8")
    return out


def test_no_name_holds_the_order() -> None:
    """Target 1: the order in use has one name, the function machine.tick.order_in_use(); the constant read at import
    is gone from the package and its tests (a retired name is not kept, not as an alias)"""
    retired = "STANDARD" + "_ORDER"
    hits = sorted(m for m, s in _sources().items() if retired in s)
    assert not hits, hits
    from physics.machine import tick
    assert not hasattr(tick, retired) and tick.order_in_use() == tuple(config.get("reflection_order"))


def test_no_default_argument_binds_the_order() -> None:
    """Target 1: no function's default argument calls the tick (a default is evaluated once, at import): the default
    of an order is None, read as tick.order_in_use() at the call"""
    hits = []
    for m, path in sides.modules().items():
        for n in ast.walk(ast.parse(pathlib.Path(path).read_text(encoding="utf-8"))):
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
                for d in n.args.defaults + [x for x in n.args.kw_defaults if x is not None]:
                    src = ast.unparse(d)
                    if any(w in src for w in ("order_in_use", "tick_matrix(", "applied(", "WRITTEN_ORDER")) \
                            and m != "physics.math.kind":
                        hits.append(f"{m}:{n.lineno} {src}")
    assert not hits, hits


def test_the_machine_ticks_in_the_order_in_use() -> None:
    """Target 1: under config.override(reflection_order=o) the tick is w_o = s_(o_9) ... s_(o_1), a chronon steps by
    it and so does the holon; back outside, the written order's tick again (nothing kept from the override)"""
    from physics.machine import chronon, holon, tick
    w0 = e8.word(WRITTEN_ORDER)
    for o in CHANGED:
        assert not (e8.word(o) == w0).all()
        with config.override(reflection_order=o):
            assert tick.order_in_use() == o and (tick.tick_matrix() == e8.word(o)).all() and tick.tick_order() == 30
            assert all(chronon.step(r) == e8.act(e8.word(o), r) for r in ROOTS)
            assert holon.step(holon.start()) == tuple(e8.act(e8.word(o), r) for r in ROOTS)
        assert (tick.tick_matrix() == w0).all() and chronon.step(ROOTS[0]) == e8.act(w0, ROOTS[0])


def test_the_modems_readings_follow_the_order_in_use() -> None:
    """Target 1: every reading of the tick with an order argument reads the order in use when none is given: under
    the override f(root) = f(root, o), on the readout, the day sums, the levels, the frames and the read-out matrix"""
    from physics.modem import day_sums, readout
    from physics.modem.demodulation import meeting, root_reading
    from physics.modem.stack import frame, levels
    sample = [ROOTS[i] for i in (0, 5, 77, 150, 239)]
    for o in CHANGED:
        with config.override(reflection_order=o):
            for r in sample:
                for f in (readout.bits, readout.counts, day_sums.day_sum, day_sums.alternating_sum, day_sums.latch_frame,
                          day_sums.latch_parts, day_sums.generation_day_sums, levels.level_after_a_day, frame.frame,
                          frame.light, root_reading.read_root):
                    assert f(r) == f(r, order=o), (f.__module__, f.__name__, o)
                assert levels.level_after(r, 7) == levels.level_after(r, 7, o)
            assert day_sums.day_vector() == day_sums.day_vector(o) and readout.mean_square_bit() == readout.mean_square_bit(o)
            assert (meeting.readout_matrix() == meeting.readout_matrix(o)).all()
            assert frame.renderings_gram() == frame.renderings_gram(o)
    assert day_sums.day_vector() == day_sums.day_vector(WRITTEN_ORDER) != day_sums.day_vector(CHANGED[0])


# ================================================================ 2. a changed order is not answered from a cache

def _phi(d: int, w: np.ndarray) -> np.ndarray:
    m = np.zeros((8, 8), dtype=object)
    for c in {1: (1, -1), 2: (1, 1), 3: (1, 1, 1), 5: (1, 1, 1, 1, 1)}[d]:
        m = m @ w.astype(object) + c * np.eye(8, dtype=object)
    return m


def test_the_carrier_spaces_are_the_ticks_in_use() -> None:
    """Target 2 (the condensate was named): condensate.carrier_space(d) is ker Phi_d(w) of the tick in use: called in
    the written order first (cached), then under the override, its vectors are killed by Phi_d(w_o); and the roots
    read off the spaces (the gauge roots, the ring's roots) are w_o's, closed under it"""
    from physics.modem.translation import condensate as C
    C.gauge_roots(), C.ring_roots(), C.gauge_cartan(), [C.carrier_space(d) for d in (1, 2, 3, 5)]
    for o in CHANGED:
        w = e8.word(o)
        with config.override(reflection_order=o):
            for d in (1, 2, 3, 5):
                assert all(not any(_phi(d, w) @ np.array(v, dtype=object)) for v in C.carrier_space(d)), (o, d)
            for roots in (C.gauge_roots(), C.ring_roots()):
                assert {e8.act(w, r) for r in roots} == set(roots), o
            assert len(C.ring_roots()) == 20 and len(C.gauge_roots()) == 8


# -- which functions reach the tick, read off the source: by names, to a fixpoint ----------------------------------
TICK_SEEDS = {"physics.machine.tick.tick_matrix", "physics.machine.tick.applied", "physics.machine.tick.order_in_use",
              "physics.machine.tick.tick_order", "physics.machine.chronon.step", "physics.machine.holon.step"}
CACHES = ("cache", "lru_cache", "turn_cache", "disk_cache", "tick_cache", "mass_cache", "setting_cache")


def _imports(tree: ast.Module) -> dict[str, str]:
    env: dict[str, str] = {}
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom) and n.module and n.level == 0 and n.module.startswith("physics"):
            env.update({a.asname or a.name: f"{n.module}.{a.name}" for a in n.names})
        elif isinstance(n, ast.Import):
            env.update({a.asname: a.name for a in n.names if a.asname and a.name.startswith("physics")})
    return env


def _names_read(node: ast.AST, env: dict[str, str], module: str, local: set[str]) -> set[str]:
    out: set[str] = set()
    for n in ast.walk(node):
        if isinstance(n, ast.Attribute):
            chain, x = [], n
            while isinstance(x, ast.Attribute):
                chain.append(x.attr)
                x = x.value
            if isinstance(x, ast.Name) and x.id in env:
                parts = list(reversed(chain))
                out |= {env[x.id] + "." + ".".join(parts[:k]) for k in range(1, len(parts) + 1)}
        elif isinstance(n, ast.Name):
            if n.id in env:
                out.add(env[n.id])
            elif n.id in local:
                out.add(f"{module}.{n.id}")
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr == "get" and n.args \
                and isinstance(n.args[0], ast.Constant) and n.args[0].value in TICK_SETTINGS:
            out.add("physics.machine.tick.order_in_use")
    return out


@lru_cache(maxsize=1)
def _cached_reaching_the_tick() -> tuple[tuple[str, str, str, tuple[str, ...]], ...]:
    """(module, function, its cache decorator, its arguments) for every cached function of the package whose body
    reaches the tick: it names a function of machine.tick (or chronon.step, holon.step, or config.get of a tick
    setting), or a function or a module-level table of the package that does, to a fixpoint"""
    defs: dict[str, tuple[str, ast.AST, set[str]]] = {}
    for m, path in sides.modules().items():
        tree = ast.parse(pathlib.Path(path).read_text(encoding="utf-8"))
        env = _imports(tree)
        local = {n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        local |= {t.id for n in tree.body if isinstance(n, (ast.Assign, ast.AnnAssign))
                  for t in (n.targets if isinstance(n, ast.Assign) else [n.target]) if isinstance(t, ast.Name)}
        for n in tree.body:
            if isinstance(n, (ast.FunctionDef, ast.ClassDef)):
                defs[f"{m}.{n.name}"] = (m, n, _names_read(n, env, m, local - {n.name}))
            elif isinstance(n, (ast.Assign, ast.AnnAssign)) and n.value is not None:
                for t in (n.targets if isinstance(n, ast.Assign) else [n.target]):
                    if isinstance(t, ast.Name):
                        defs[f"{m}.{t.id}"] = (m, n, _names_read(n.value, env, m, local - {t.id}))
    reach, grew = set(TICK_SEEDS), True
    while grew:
        grew = False
        for q, (m, _n, read) in defs.items():
            if q not in reach and m != "physics.machine.tick" and read & reach:
                reach.add(q)
                grew = True
    out = []
    for q, (m, n, _read) in defs.items():
        if q in reach and isinstance(n, ast.FunctionDef):
            decs = [ast.unparse(d) for d in n.decorator_list]
            dec = next((d for d in decs if d.split("(")[0].split(".")[-1] in CACHES), None)
            if dec:
                out.append((m, n.name, dec, tuple(a.arg for a in n.args.args)))
    return tuple(out)


def _keyed_by_the_tick(dec: str, args: tuple[str, ...]) -> bool:
    return dec.startswith(("tick_cache(", "mass_cache(")) or (dec.startswith("setting_cache(") and "TICK_SETTINGS" in dec) \
        or "disk_cache" in dec or "order" in args


def test_every_cached_function_that_reaches_the_tick_is_keyed_by_it() -> None:
    """Target 2 (static, every cached function of the package, with or without arguments): a cached function whose
    body reaches the tick (by the names it reads, to a fixpoint) is keyed by the tick in use (physics.cache.tick_cache,
    or setting_cache with the tick's settings), or takes the order as an argument, or is a disk_cache (bypassed
    whenever a setting is off its default: physics.cache.disk_cache)"""
    found = _cached_reaching_the_tick()
    assert len(found) > 250 and ("physics.modem.translation.condensate", "carrier_space") in {(m, f) for m, f, _d, _a in found}
    unkeyed = sorted(f"{m}.{f}  @{d}" for m, f, d, a in found if not _keyed_by_the_tick(d, a))
    assert not unkeyed, f"{len(unkeyed)} cached functions reach the tick and are not keyed by it:\n" + "\n".join(unkeyed)


def test_the_tick_cache_keeps_one_value_per_tick() -> None:
    """physics.cache.tick_cache: a value per tick in use (reflection_order and tick_element read at the call), kept:
    back in the first order the first value is answered without a new computation"""
    from physics import cache
    calls = []

    @cache.tick_cache()
    def f(x: int) -> tuple[int, ...]:
        calls.append(x)
        return tuple(config.get("reflection_order")) + (x,)

    a = f(1)
    with config.override(reflection_order=CHANGED[0]):
        b = f(1)
        assert b == CHANGED[0] + (1,) and f(1) is b
        with config.override(tick_element="eight reflections"):
            f(1)
    assert f(1) is a and a == WRITTEN_ORDER + (1,) and len(calls) == 3
    assert f.cache_info().currsize == 3
    f.cache_clear()
    assert f.cache_info().currsize == 0


# cached functions without arguments, cheap, whose value hangs on the tick: each must give under the override what it
# gives in a fresh process started in that order (the pins of the sweep, tests/test_order_sweep.py, level 2)
PINS = (
    ("physics.modem.translation.condensate", "gauge_roots"), ("physics.modem.translation.condensate", "ring_roots"),
    ("physics.modem.translation.condensate", "gauge_cartan"), ("physics.modem.screen.meeting", "whole_cartan"),
    ("physics.modem.translation.families_from_the_side", "tick_matrix"),
    ("physics.modem.translation.families_from_the_side", "planes"), ("physics.modem.translation.momentum", "clock_projectors"),
    ("physics.modem.screen.reflect", "pair_orbits"), ("physics.modem.stack.size_two", "size_two"),
    ("physics.modem.screen.screen_algebra", "fixed_roots"), ("physics.modem.screen.layers", "shadows"),
    ("physics.observer.dictionary.numbers", "neutral"), ("physics.observer.particles.family_ladder", "_w"),
    ("physics.observer.particles.pmns_tick", "_tick"), ("physics.observer.nuclei.seesaws", "w"),
    ("physics.observer.particles.anomalous_moment", "_tick_powers"),
)

_PINS = r"""
import importlib, json, sys
from physics import config
from physics.tests.test_order_sweep import digest
pins, order, fresh = json.loads(sys.argv[1]), tuple(json.loads(sys.argv[2])), sys.argv[3] == "fresh"
def values():
    out = {}
    for m, f in pins:
        try:
            out[m + "." + f] = digest(getattr(importlib.import_module(m), f)())
        except Exception as e:
            out[m + "." + f] = "RAISES " + type(e).__name__
    return out
if fresh:
    config.set("reflection_order", order)
    print("__OUT__ " + json.dumps(values()))
else:
    values()
    with config.override(reflection_order=order):
        print("__OUT__ " + json.dumps(values()))
"""


def test_a_changed_order_is_not_answered_from_a_cache() -> None:
    """Target 2: for each pinned cached function, the value under config.override(reflection_order=o), after a call
    in the written order filled the cache, is the value of a fresh process started in the order o.
    Pure numerics (10.6 s cold): spawns fresh Python subprocesses verifying cache isolation across changed config orders."""
    o = json.dumps(CHANGED[0])
    warm, fresh = _run(_PINS, json.dumps(PINS), o, "override"), _run(_PINS, json.dumps(PINS), o, "fresh")
    stale = sorted(k for k in fresh if warm[k] != fresh[k])
    assert not stale, stale
    assert not [k for k, v in fresh.items() if v.startswith("RAISES")], fresh


# ================================================================ 3. every reader of names uses the order in use

def test_the_kinds_in_use_are_what_the_tick_in_use_reads() -> None:
    """Target 3, the one place: physics.modem.kind reads a root in the frames of the tick in use; its charges are
    what that order's own tick reads live off the root's thirty bits, Y = -(E + O)/6, T3 = (E - O)/30, Q = T3 + Y
    (math.e8.orders.reading), and its kind is the order's own (orders.order_kinds), on all 240 roots"""
    from physics.modem import kind as K
    for o in (WRITTEN_ORDER,) + CHANGED:
        with config.override(reflection_order=o):
            kinds = O.order_kinds(o)
            for i, r in enumerate(ROOTS):
                p, x = K.particle(r), O.reading(r, o)
                assert (p.Y, p.T3, p.charge) == (x.hypercharge, x.weak_isospin, x.charge), (o, r)
                assert p.kind == kinds[i]
            assert [p.root for p in K.all_particles()] == [tuple(r) for r in ROOTS]
            assert K.frames() == K.frames(o) and K.with_kind(K.KIND_RING) == [p for p in K.all_particles() if p.kind == K.KIND_RING]


def _kind_readers() -> dict[str, list[str]]:
    """module -> what it takes from math.kind that is read off a frame (anything but ORDER_FREE), by line"""
    out: dict[str, list[str]] = {}
    for m, path in sides.modules().items():
        if m in WRITTEN:
            continue
        tree = ast.parse(pathlib.Path(path).read_text(encoding="utf-8"))
        for n in ast.walk(tree):
            hit = None
            if isinstance(n, ast.ImportFrom) and n.module == "physics.math" and any(a.name == "kind" for a in n.names):
                hit = "from physics.math import kind"
            elif isinstance(n, ast.ImportFrom) and n.module == "physics.math.kind":
                names = [a.name for a in n.names if a.name not in ORDER_FREE]
                hit = "from physics.math.kind import " + ", ".join(names) if names else None
            elif isinstance(n, ast.Import) and any(a.name == "physics.math.kind" for a in n.names):
                hit = "import physics.math.kind"
            elif isinstance(n, ast.Attribute) and ast.unparse(n) in ("physics.math.kind", "math.kind"):
                hit = ast.unparse(n)
            if hit:
                out.setdefault(m, []).append(f"{n.lineno}: {hit}")
    return out


def test_every_reader_of_kinds_reads_them_in_the_order_in_use() -> None:
    """Target 3 (static, every module of the package): a root's kind, frames and labels are read through
    physics.modem.kind (the order in use) or the dictionary; math.kind itself is read only by the listed modules, each
    with its reason"""
    offenders = _kind_readers()
    assert not offenders, f"{len(offenders)} modules read math.kind in the written order: " + json.dumps(offenders, indent=1)
    assert set(WRITTEN) <= set(sides.modules()), sorted(set(WRITTEN) - set(sides.modules()))


def _unordered_namings() -> dict[str, list[str]]:
    """module -> calls of the names' naming functions (dictionary.names: name, of, ...) without the order"""
    out: dict[str, list[str]] = {}
    for m, path in sides.modules().items():
        if m.startswith("physics.observer.dictionary"):
            continue
        tree = ast.parse(pathlib.Path(path).read_text(encoding="utf-8"))
        alias = {a.asname or a.name for n in ast.walk(tree) if isinstance(n, ast.ImportFrom)
                 and n.module == "physics.observer.dictionary" for a in n.names if a.name == "names"}
        direct = {a.asname or a.name for n in ast.walk(tree) if isinstance(n, ast.ImportFrom)
                  and n.module == "physics.observer.dictionary.names" for a in n.names if a.name in NAMING}
        for n in ast.walk(tree):
            if not isinstance(n, ast.Call):
                continue
            f = n.func
            named = (isinstance(f, ast.Attribute) and f.attr in NAMING and isinstance(f.value, ast.Name) and f.value.id in alias) \
                or (isinstance(f, ast.Name) and f.id in direct)
            if named and not any(k.arg == "order" for k in n.keywords):
                out.setdefault(m, []).append(f"{n.lineno}: {ast.unparse(n)[:80]}")
    return out


def test_every_name_read_off_the_names_part_is_given_the_order() -> None:
    """Target 3 (static): the dictionary's names part reads no setting, so whoever calls its name, of, root_name,
    root_label or vertex_names directly (the modem: sides.DEBTS) hands it the order in use, order=tick.order_in_use()"""
    offenders = _unordered_namings()
    assert not offenders, f"{len(offenders)} modules name roots in the written order: " + json.dumps(offenders, indent=1)


def _order_extractor(fn):
    """Precompute (order_pos, order_default) once per spied function to avoid inspect.signature.bind per call."""
    import inspect
    params = list(inspect.signature(fn).parameters.values())
    for i, p in enumerate(params):
        if p.name == "order":
            return i, p.default
    raise ValueError(f"{fn} has no 'order' parameter")


def test_fast_order_extractor_matches_signature_bind() -> None:
    """Guard: precomputed (pos, default) extractor matches inspect.signature.bind for positional, keyword, and default calls."""
    import inspect
    from physics.math import kind
    fn = kind.particle
    sig = inspect.signature(fn)
    pos, default = _order_extractor(fn)
    samples = [((None,), {}), ((None, (0, 1, 2, 3, 4, 5, 6, 7, 8)), {}), ((None,), {"order": (8, 7, 6, 5, 4, 3, 2, 1, 0)})]
    for a, k in samples:
        b = sig.bind(*a, **k)
        b.apply_defaults()
        got = k["order"] if "order" in k else (a[pos] if pos < len(a) else default)
        assert got == b.arguments["order"]


_WALK = r"""
import importlib, inspect, json, sys
from physics import config
from physics.math import kind
from physics.math.e8 import orders
walk, order = json.loads(sys.argv[1]), tuple(json.loads(sys.argv[2]))
asked, now = [], [None]
def spy(name):
    orig = getattr(kind, name)
    params = list(inspect.signature(orig).parameters.values())
    pos, default = next((i, p.default) for i, p in enumerate(params) if p.name == "order")
    def f(*a, **k):
        ord_arg = k["order"] if "order" in k else (a[pos] if pos < len(a) else default)
        if orders.join_signs(tuple(ord_arg)) != orders.join_signs(tuple(config.get("reflection_order"))):
            fr, who = sys._getframe(1), None
            while fr is not None and who is None:
                n = fr.f_globals.get("__name__", "")
                if n.startswith("physics.") and n not in ("physics.math.kind", "physics.observer.dictionary.names"):
                    who = n
                fr = fr.f_back
            asked.append((now[0], who, name))
        return orig(*a, **k)
    for x in ("cache_clear", "cache_info"):
        if hasattr(orig, x):
            setattr(f, x, getattr(orig, x))
    setattr(kind, name, f)
for n in ("frames", "particle", "all_particles", "with_kind", "b_minus_l"):
    spy(n)
config.set("reflection_order", order)
raised, called = {}, 0
for m, fns in walk.items():
    mod = importlib.import_module(m)
    for fn in fns:
        now[0] = m + "." + fn
        called += 1
        try:
            getattr(mod, fn)()
        except Exception as e:
            raised[now[0]] = type(e).__name__ + ": " + str(e)[:80]
wrong = {}
for at, who, name in asked:
    wrong.setdefault(who, set()).add(at + " -> kind." + name)
print("__OUT__ " + json.dumps({"wrong": {k: sorted(v) for k, v in wrong.items()}, "raised": raised, "called": called}))
"""

# functions of the walk that refuse a changed order for a reason of their own (not a name read in the wrong order)
_NO_PI5 = ("the screen's whole-number intertwiner Pi5 does not exist for this order (modem.screen: 'Could not construct "
           "integer Pi5 intertwiner'): the screen itself, not a name, refuses this tick (ONE-492: the dictionary as "
           "written holds in 2 of the 256 orders)")
WALK_REFUSES: dict[str, str] = {
    "physics.observer.atoms.walkers.feynman_kac.bitstream_charges": _NO_PI5,
    "physics.observer.matter.thermo.information.base_layer_potential": _NO_PI5,
    "physics.observer.pipeline.pipeline_bell_chsh": _NO_PI5,
    "physics.observer.light.kernel.light_charges_audit": "the audit rebuilds the twenty nucleon roots of CRY-1873 on the "
    "five places screen.five_chi() and finds none proton-like under this order (IndexError on the empty list): the "
    "construction, not a name, is the written tick's",
}


@lru_cache(maxsize=None)
def _walked(order: tuple[int, ...]) -> dict:
    return _run(_WALK, json.dumps(WALK), json.dumps(order))


def test_the_walk_no_module_asks_for_the_frames_of_another_tick() -> None:
    """Target 3 (dynamic): in a process whose order is changed to (0, 1, .., 8), every function of the walk is called
    with a spy on math.kind (frames, particle, all_particles, with_kind, b_minus_l): no call, from any module the
    walk reaches, asks for an order whose tick is not the tick in use. So every name in the walk's outputs is read
    off the frames whose charges the machine reads live (test_the_kinds_in_use_are_what_the_tick_in_use_reads)"""
    t = _walked(CHANGED[0])
    assert t["called"] == sum(len(v) for v in WALK.values())
    assert not t["wrong"], f"{len(t['wrong'])} modules ask math.kind for the written order: " + json.dumps(t["wrong"], indent=1)


def test_the_walk_runs_under_a_changed_order() -> None:
    """Target 3: with the names read in the order in use, the walk's functions run under the changed order; what
    still refuses it is listed with its reason"""
    raised = _walked(CHANGED[0])["raised"]
    assert set(raised) == set(WALK_REFUSES), json.dumps({k: v for k, v in raised.items() if k not in WALK_REFUSES}, indent=1)


def _roots_own_kind_reads() -> list[str]:
    """x.particle and x.charge where x is plainly a root (ROOTS[i], Root(...), or a name bound by a loop over ROOTS):
    math.e8.Root's two properties, which read the frames as written (math reads no setting)"""
    out = []
    for m, path in sides.modules().items():
        if sides.side(m) == "math":
            continue
        tree = ast.parse(pathlib.Path(path).read_text(encoding="utf-8"))
        for fn in (n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)):
            roots: set[str] = set()
            for n in ast.walk(fn):
                if isinstance(n, (ast.For, ast.comprehension)):
                    it = ast.unparse(n.iter)
                    if "ROOTS" in it and "enumerate" not in it and "zip" not in it:
                        roots |= {x.id for x in ast.walk(n.target) if isinstance(x, ast.Name)}
            for n in ast.walk(fn):
                if isinstance(n, ast.Attribute) and n.attr in ("charge", "particle"):
                    v, u = n.value, ast.unparse(n.value)
                    if (isinstance(v, ast.Name) and v.id in roots) or (isinstance(v, ast.Subscript) and "ROOTS" in u) \
                            or (isinstance(v, ast.Call) and u.startswith(("Root(", "e8.Root("))):
                        out.append(f"{m}:{n.lineno} {u[:40]}.{n.attr}")
    return out


def test_no_module_reads_a_roots_kind_off_the_root_itself() -> None:
    """Target 1 (static): math.e8.Root.particle and Root.charge read the frames as written (math reads no setting),
    so outside the mathematics a root's kind is asked of modem.kind (the walk catches the same at run time, by its
    spy on math.kind)"""
    found = _roots_own_kind_reads()
    assert not found, "a root's kind read off the root itself (the written frames):\n" + "\n".join(found)


def test_the_walk_entries_exist_and_take_no_required_args() -> None:
    """every module of the walk is a module of the package, and its functions take no required argument"""
    import importlib
    import inspect
    pkg_mods = set(sides.modules())
    assert set(WALK) <= pkg_mods, sorted(set(WALK) - pkg_mods)
    for m, fns in WALK.items():
        mod = importlib.import_module(m)
        for fn in fns:
            ps = inspect.signature(getattr(mod, fn)).parameters.values()
            assert all(p.default is not p.empty or p.kind in (p.VAR_POSITIONAL, p.VAR_KEYWORD) for p in ps), (m, fn)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
