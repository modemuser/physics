"""The machine is labels on E8 (run 2771; procedure rule 3, the owner, 16 Dec: "in our machine, the holon is literally ... 24
lines. It's just math ... Why do we have all this code that we need to define? Ideally, at some point, I don't want any
code in there. It should all come from E8"; "the files are more labels. We call the E8 the holon, and we call a part of
it the chronon, and we call another part of it the tick").

The three labels, each file its label's definition and nothing more:

    the tick      w = s_(o_9) ... s_(o_1), the nine reflections of affine E8 once each in an order o, and its order
                  DAY = min{n > 0 : w^n = 1} = 30
    the chronon   a root alpha of E8 carried by the tick: alpha -> w alpha
    the holon     E8 itself: the 240 roots, the state (where the tick has carried them), one step (every chronon at once)

Whatever is computed from them (bits g_t = <w^t alpha, theta>, counts, day sums, levels, rings, frames, turns,
generations) lives in a module of its own, named by what it computes, on its own side: the read-out against theta is the
modem's (modem.readout, modem.day_sums), the stack's levels are the stack's (modem.stack.levels), rings and turns are
Weyl-group facts (math.e8.orbits, math.e8.coxeter, math.e8.turns), the chronons' log and their bits the modem's
(modem.screen.chronons).

The targets of section 3 state what cannot yet come from E8 alone, each an expected failure naming its put-in.
"""
from __future__ import annotations

import ast
import pathlib
import re

import numpy as np

from physics.tests.targets import expected_failure, run_module

PKG = pathlib.Path(__file__).resolve().parents[2]
MACHINE = PKG / "machine"

# what each label file may define (top-level names), and nothing else
LABELS: dict[str, set[str]] = {
    "tick": {"order_in_use", "LITERAL_ORDER", "applied", "tick_matrix", "tick_order", "DAY"},
    "chronon": {"step"},
    "holon": {"State", "start", "step"},
}
# what a label file may read of the package: E8 (math.e8), E8's whole numbers (math.counts, which reads math.e8 alone:
# the day is counted there, its one home, test_counts), its sibling labels, and the settings ledger (config: the tick's
# one switch tick_element, a priced put-in)
READS = {"physics.math.e8", "physics.math.counts", "physics.machine.tick", "physics.machine.chronon", "physics.config"}
# a reading of a label: no name of the machine says one
READING = re.compile(r"bit|count|level|ring|sum|frame|generation|latch|turn|orbit|log|meet|bond", re.I)


def _tree(name: str) -> ast.Module:
    return ast.parse((MACHINE / f"{name}.py").read_text(encoding="utf-8"))


def _defined(tree: ast.Module) -> set[str]:
    out: set[str] = set()
    for n in tree.body:
        if isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.AsyncFunctionDef)):
            out.add(n.name)
        elif isinstance(n, ast.Assign):
            out |= {t.id for t in n.targets if isinstance(t, ast.Name)}
        elif isinstance(n, ast.AnnAssign) and isinstance(n.target, ast.Name):
            out.add(n.target.id)
    return out


def _reads(tree: ast.Module) -> set[str]:
    out: set[str] = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.ImportFrom) and n.module and n.module.startswith("physics"):
            out.add(n.module if n.module not in ("physics", "physics.math", "physics.machine")
                    else f"{n.module}.{n.names[0].name}")
        elif isinstance(n, ast.Import):
            out |= {a.name for a in n.names if a.name.startswith("physics")}
    return out


# ------------------------------------------------------------------------------ 1 (a): each file its definition only
def test_the_machine_is_the_three_labels() -> None:
    assert {p.stem for p in MACHINE.glob("*.py") if p.stem != "__init__"} == set(LABELS)


def test_each_label_file_defines_only_its_label() -> None:
    """tick: w (applied, tick_matrix, the orders) and DAY; chronon: alpha -> w alpha; holon: start, step, State."""
    extra = {name: sorted(_defined(_tree(name)) - allowed - {"_word"}) for name, allowed in LABELS.items()}   # _word: w, kept per order
    assert not any(extra.values()), extra


# ------------------------------------------------------------------------------ 1 (b): built from E8 and nothing else
def test_every_label_is_built_from_e8_alone() -> None:
    """Each label file reads physics.math.e8 (Cartan matrix, roots, reflections), its sibling labels and the settings,
    nothing else of the package (no counts, no cache, no bus)."""
    extra = {name: sorted(_reads(_tree(name)) - READS) for name in LABELS}
    assert not any(extra.values()), extra
    counted = ast.parse((PKG / "math" / "counts.py").read_text(encoding="utf-8"))
    assert _reads(counted) == {"physics.math.e8"}, "physics.math.counts reads E8 alone"


# ------------------------------------------------------------------------------ 1 (c): no reading in the machine
def test_no_function_of_the_machine_computes_a_reading() -> None:
    """No name defined anywhere in physics/machine (functions, classes, methods, constants) says a reading: bits,
    counts, levels, rings, sums, frames, generations, latches, turns, orbits, logs, meetings, bonds."""
    hits = []
    for p in MACHINE.glob("*.py"):
        for n in ast.walk(ast.parse(p.read_text(encoding="utf-8"))):
            if isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.AsyncFunctionDef)) and READING.search(n.name):
                hits.append(f"{p.stem}.{n.name}")
            elif isinstance(n, ast.Assign):
                hits += [f"{p.stem}.{t.id}" for t in n.targets if isinstance(t, ast.Name) and READING.search(t.id)]
    assert not hits, hits


def test_the_holon_steps_its_chronons() -> None:
    """The holon is E8: its state is the 240 roots and one step carries every chronon by w; DAY steps bring it home."""
    from physics.machine import chronon, holon, tick
    from physics.math import e8
    s = holon.start()
    assert s == tuple(e8.ROOTS) and holon.step(s) == tuple(chronon.step(r) for r in s)
    for _ in range(tick.DAY):
        s = holon.step(s)
    assert s == holon.start()


def test_the_chronon_is_a_root_carried_by_the_tick() -> None:
    """chronon.step(alpha) = w alpha, a root again."""
    from physics.machine import chronon, tick
    from physics.math import e8
    w = tick.tick_matrix()
    for r in e8.ROOTS[::17]:
        assert chronon.step(r) == e8.Root(w @ np.array(r)) and chronon.step(r) in e8.INDEX


# ------------------------------------------------------------------------------ 3: what cannot yet come from E8 alone
def test_e8s_roots_are_built_from_its_diagram() -> None:
    """Forced: physics.math.e8 builds the 240 roots as the closure of the simple roots under the eight simple
    reflections s_k = 1 - a_k a_k^T C, C the Cartan matrix of the diagram's edges; no root is typed."""
    from physics.math import e8
    simple = {tuple(int(x) for x in e8.I8[k]) for k in range(8)}
    seen, frontier = set(simple), list(simple)
    while frontier:
        frontier = [q for r in frontier for k in range(1, 9)
                    if (q := tuple(int(x) for x in e8.S[k] @ np.array(r))) not in seen and not seen.add(q)]
    assert sorted(seen) == sorted(tuple(r) for r in e8.ROOTS) and len(seen) == 240


def test_theta_is_the_highest_root_of_the_diagram() -> None:
    """Forced (run 2771 made it so): theta, the root the tick's node 0 reflects in and the read-out's direction, is the
    one root of greatest height sum(theta) = 29 = h - 1 among the 240 built from the diagram; physics.math.e8 finds it,
    it types no coefficient."""
    from physics.math import e8
    src = (PKG / "math" / "e8" / "__init__.py").read_text(encoding="utf-8")
    assert not re.search(r"^THETA\s*=\s*\(", src, re.M), "THETA typed as a tuple"
    top = max(e8.ROOTS, key=sum)
    assert tuple(e8.THETA) == tuple(top) and sum(top) == 29 and sum(1 for r in e8.ROOTS if sum(r) == 29) == 1


@expected_failure("put in: E8's diagram itself (the edges 1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8) is typed in "
                  "physics.math.e8 as EDGES; nothing in the package selects E8 among the Dynkin diagrams")
def test_target_e8s_diagram_is_forced() -> None:
    """Target: the diagram is found, not typed (for example as the one even unimodular positive-definite lattice of
    rank eight). The package types EDGES."""
    src = (PKG / "math" / "e8" / "__init__.py").read_text(encoding="utf-8")
    assert not re.search(r"^EDGES\s*=\s*\[", src, re.M)


def test_the_order_of_the_nine_reflections_is_a_put_in_in_the_ledger() -> None:
    """The owner, 16 Dec: "Let's leave the 256 orders hard-coded like we did for so long now. Let's just note it as a put
    in." The order out from the hub, (4, 2, 3, 5, 1, 6, 7, 8, 0), is the ledger's setting reflection_order, kind put in (it
    fixes the day vector b and so which roots carry which names, runs 2775, 2776); tick.order_in_use() reads it at the call
    (importing the tick reads no setting: tests/test_order_in_use.py) and tick.py types no order of its own."""
    from physics import config
    from physics.machine import tick
    entry = config.DEFAULTS["reflection_order"]
    assert entry.kind == "put in" and tuple(entry.value) == (4, 2, 3, 5, 1, 6, 7, 8, 0)
    assert tick.order_in_use() == tuple(config.get("reflection_order"))
    src = (MACHINE / "tick.py").read_text(encoding="utf-8")
    typed = [n for n in ast.walk(ast.parse(src)) if isinstance(n, ast.Tuple) and len(n.elts) == 9
             and sorted(getattr(e, "value", None) for e in n.elts) == list(range(9))]
    assert [ast.literal_eval(n) for n in typed] == [tick.LITERAL_ORDER], "tick.py types the paper's literal order only"


@expected_failure("put in: the order of the nine reflections (tick.order_in_use(), one of 256); all 256 are conjugate "
                  "in E8's Weyl group (CRY-258), which buys every conjugation-invariant reading (the order DAY = 30, the "
                  "ring lengths, the characteristic polynomial) but not the bits of a named root")
def test_target_the_order_of_the_nine_reflections_is_forced() -> None:
    """Target: one order of the nine reflections is singled out by E8 alone. What conjugacy buys: every one of the 256
    orders gives a w of order 30 with the same ring lengths and the same characteristic polynomial. What it does not:
    the bits g_t(alpha) of a fixed root alpha differ from order to order, so a named root's reading depends on the
    order chosen."""
    from physics.machine import tick
    from physics.math import e8
    from physics.math.e8 import coxeter
    from physics.modem import readout
    orders = coxeter.all_orders()
    assert len(orders) == 256
    assert {tick.tick_order(o) for o in orders} == {30}
    lengths = {tuple(sorted(len(r) for r in e8.orbits(tick.tick_matrix(o)))) for o in orders[::32]}
    assert len(lengths) == 1                                                   # bought by conjugacy
    a1 = e8.Root(e8.I8[0])                                                     # the simple root of node 1
    assert len({readout.bits(a1, o) for o in orders}) == 1                     # not bought: 238 roots read otherwise


@expected_failure("put in: the read-out direction theta (the bit g = <w^t alpha, theta>); theta is E8's highest root, "
                  "but that the modem reads against it is chosen: 60 of the 240 roots (the rings of +-theta) read the same census "
                  "of empty ticks, the other 180 another")
def test_target_theta_as_the_read_out_is_forced() -> None:
    """Target: the read-out direction is forced, so that reading the day against any root beta gives the same table:
    for every beta the census of empty ticks, #{t : <w^t alpha, beta> = 0} over the 240 alpha, is theta's. It holds
    for the 60 roots of the two rings of +-theta under w (a shift of the day) and for no other: theta is chosen."""
    from collections import Counter
    from physics.machine import tick
    from physics.math import e8
    w = tick.tick_matrix()
    powers = [np.linalg.matrix_power(w, t) for t in range(tick.DAY)]

    def census(beta: tuple[int, ...]) -> Counter:
        return Counter(sum(1 for P in powers if e8.inner(P @ np.array(a), beta) == 0) for a in e8.ROOTS)
    theta = census(e8.THETA)
    assert all(census(b) == theta for b in e8.ROOTS)


def test_day_is_the_ticks_order_and_e8s_coxeter_number() -> None:
    """Forced once w is the tick: DAY = order(w) = 30 = |roots| / rank = h, E8's Coxeter number (a different element,
    c = s_1 ... s_8, of the same order). DAY is computed, never typed."""
    from physics.machine import tick
    from physics.math import e8
    src = (MACHINE / "tick.py").read_text(encoding="utf-8")
    assert not re.search(r"^DAY\b[^=]*=\s*\d", src, re.M)
    assert tick.DAY == tick.tick_order() == e8.matrix_order(tick.tick_matrix()) == len(e8.ROOTS) // len(e8.CARTAN) == 30
    assert e8.matrix_order(e8.word(range(1, 9))) == tick.DAY


@expected_failure("put in: that the tick is the nine reflections once each (E9's Coxeter element) and not E8's own "
                  "c' = s_theta w (config tick_element, both of order 30); E8 alone does not choose the affine element")
def test_target_the_tick_is_forced_to_be_the_nine_reflections() -> None:
    """Target: E8 forces the tick to be E9's Coxeter element. The package carries the choice as the setting
    tick_element ('nine reflections' or 'eight reflections')."""
    from physics import config
    assert "tick_element" not in config.DEFAULTS


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
