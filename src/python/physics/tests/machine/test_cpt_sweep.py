"""The CPT sweep (run 2720, rule 21): every rule of motion of the package against CPT, the debugger.

The target (established, rule 22): Lueders 1954, Pauli 1955, Jost 1957: every local, Lorentz-invariant theory is
invariant under CPT, the product of charge conjugation C, parity P and time reversal T (antiunitary where the state is
complex: the conjugation of the one shared i). For a rule of motion `step` and maps X of its state:

    symmetry:   X step X^-1 = step          (wanted of C, P, CP: they keep the direction of time)
    reversal:   X step X^-1 = step^-1       (wanted of T, CT, PT, CPT), tested as  step^n X step^n = X

The target is that CPT is a reversal. Only that cell is a target: C, P, T, CP each broken alone is what nature does
(the weak force breaks C, P, CP and T), so those cells are guards that pin what each rule does, held or broken, with
the measure of the break. Where CPT is not a reversal the target is an expected failure stating it and the rule that
breaks it. Each module's C, P and T are its natural ones (said in each row's builder); where there are several
candidates (the sixty inverters of the tick, section reversing-the-turn) the row searches them all, as run 2718
did.

The table (`mirror_table`) is built from these checks: row x (C, P, T, CP, CT, PT, CPT) -> held, broken or none
(no such map: a dissipative rule has no reversal), with its measure. Every cell's test is the row's guard or its CPT
target (`cell_test`).

What is NOT a rule of motion: physics.math.markov.step (an index on the Markov ladder). Dissipative (no reversal, a fact):
the thread at real z and the walkers of observer.atoms.walkers (imaginary time); their T is detailed balance of the hop.

Run:  PYTHONPATH=src/python python src/python/physics/tests/machine/test_cpt_sweep.py
"""
from __future__ import annotations

import sys
from dataclasses import dataclass
from functools import lru_cache
from typing import Any, Callable, Sequence

import numpy as np

from physics.math import e8
from physics.observer import pipeline as PL
from physics.observer.atoms import on_the_net
from physics.math.e8 import Root
from physics.modem.screen import quasicrystal as H, raster as E
from physics.modem.modulation import loop as Lp
from physics.machine import tick
from physics.modem.screen import chronons as Wd
from physics.modem.screen import quasicrystal_meetings as HM, places as Pl, chronon_meetings as WM
from physics.modem.stack import links as Lk
from physics.observer.quantum import gravity_entangles as GE, thread as th, walk as QW
from physics.observer.spacetime import net as NT
from physics.tests.targets import expected_failure, run_module

OPS = ("C", "P", "T", "CP", "CT", "PT", "CPT")
SYMMETRIES = ("C", "P", "CP")
C0 = E.INVERTER
INVERTERS = E.inverters()
W = tick.tick_matrix()
ROOTS = [Root(r) for r in e8.ROOTS]
HERE = "machine/test_cpt_sweep.py::"


@dataclass(frozen=True)
class Cell:
    status: str          # 'held', 'broken' or 'none' (no such map)
    measure: float       # 0 where held: the share of states (or the norm) by which the check fails, minimised
    note: str = ""


Map = Callable[[Any], Any]


def _cells(run: Callable[[Any, int], Any], diff: Callable[[Any, Any], float], states: Sequence[Any], n: int,
           ops: dict[str, list[Map]], tol: float = 0.0) -> dict[str, Cell]:
    """Each op's candidates checked on every state: a symmetry op by X step^n = step^n X, the others by
    step^n X step^n = X; the cell is held when some candidate passes on all states (measure: the best candidate's
    largest failure)."""
    out = {}
    for op in OPS:
        cands = ops.get(op)
        if not cands:
            out[op] = Cell("none", float("nan"), "no such map")
            continue
        best = float("inf")
        for X in cands:
            worst = 0.0
            for s in states:
                if op in SYMMETRIES:
                    worst = max(worst, diff(X(run(s, n)), run(X(s), n)))
                else:
                    worst = max(worst, diff(run(X(run(s, n)), n), X(s)))
                if worst > best:
                    break
            best = min(best, worst)
            if best <= tol:
                break
        out[op] = Cell("held" if best <= tol else "broken", best)
    return out


def _compose(*fs: Map) -> Map:
    def g(s: Any) -> Any:
        for f in reversed(fs):
            s = f(s)
        return s
    return g


def _with(C: Map, P: Map, Ts: list[Map]) -> dict[str, list[Map]]:
    return {"C": [C], "P": [P], "CP": [_compose(C, P)], "T": Ts, "CT": [_compose(C, t) for t in Ts],
            "PT": [_compose(P, t) for t in Ts], "CPT": [_compose(C, P, t) for t in Ts]}


def _share(a: Sequence[Any], b: Sequence[Any]) -> float:
    if len(a) != len(b):
        return 1.0
    return sum(x != y for x, y in zip(a, b)) / max(1, len(a))


def _multiset_share(a: Sequence[Any], b: Sequence[Any]) -> float:
    from collections import Counter
    ca, cb = Counter(a), Counter(b)
    return 1 - sum((ca & cb).values()) / max(1, len(a), len(b))


# ---- C, P and the reversal of E12's tick with the modem's places (run 2720) ------------------------------------------
# The state needs the chronons' roots and the modem's places together: the modem may not read a root
# (tests/modem/test_places::test_places_read_the_chronons_only_through_the_bus), so the view across both lives here.
# A snapshot is the live places: (the roots of their living chronons, the point c, the heading), roots as they are now.
# `rebuild` starts a fresh chronons at tick 0 from it; with a run of a whole number of periods of the link order, tick 0
# and tick n lay bits on the same links.

Snapshot = tuple[tuple[tuple[tuple[int, ...], ...], tuple, tuple | None], ...]


def snapshot(pl: Pl.Places) -> Snapshot:
    """The live places, sorted: (roots now, point, heading)."""
    out = []
    for p in pl.live:
        roots = tuple(sorted(tuple(int(v) for v in pl.chronons.chronons[i].root) for i in pl.alive(p)))
        out.append((roots, tuple(p.c), p.heading))
    return tuple(sorted(out, key=repr))


def rebuild(snap: Snapshot, meeting: str = "annihilate", links: str = Lk.DEFAULT) -> Pl.Places:
    """A fresh chronons at tick 0 holding the snapshot's places (each place one body, its roots as given)."""
    pl = Pl.Places(Wd.Chronons(meeting=meeting), links=links)
    for roots, c, heading in snap:
        pl.add(roots, at=c, heading=heading)
    return pl


def conjugate(snap: Snapshot) -> Snapshot:
    """C: every root to its opposite; places and headings kept."""
    return tuple(sorted(((tuple(sorted(tuple(-v for v in r) for r in roots)), c, h) for roots, c, h in snap), key=repr))


def invert(snap: Snapshot) -> Snapshot:
    """P: every place through the centre, c -> -c (on the four links, as the raster's P); roots and headings kept (a
    heading is the rule's direction, as e_j is a body's)."""
    return tuple(sorted(((roots, tuple(-x for x in c), h) for roots, c, h in snap), key=repr))


def reverse(snap: Snapshot, c: Any, sign: int = 1, links: str = Lk.DEFAULT) -> Snapshot:
    """The reversal: every root alpha -> c alpha (c an inverter of the tick, c w c = w^-1), every place and heading
    relabelled by the order read backwards (links.reversed_links), the place times `sign`; the clock back to tick 0."""
    sigma = Lk.reversed_links(links)

    def mirror(v: Sequence[Any], s: int) -> tuple[Any, ...]:
        out: list[Any] = [0] * 4
        for j in range(4):
            out[sigma[j]] = s * v[j]
        return tuple(out)
    M = np.asarray(c, dtype=np.int64)
    out = []
    for roots, x, h in snap:
        rr = tuple(sorted(tuple(int(v) for v in M @ np.array(r, dtype=np.int64)) for r in roots))
        out.append((rr, mirror(x, sign), None if h is None else mirror(h, 1)))
    return tuple(sorted(out, key=repr))


# ---------------------------------------------------------------------------------------------------- the rows

@lru_cache(maxsize=None)
def row_tick() -> dict[str, Cell]:
    """The bare tick (modem.modulation.loop.Roots: alpha -> w alpha, no place). C: alpha -> -alpha; P: none of its own (no
    place), the identity; T: each of the sixty inverters c (c w c = w^-1)."""
    def run(s: tuple[Root, ...], n: int) -> tuple[Root, ...]:
        r = Lp.Roots(s)
        r.step(n)
        return tuple(Root(x) for x in r.roots)
    C = lambda s: tuple(-a for a in s)
    Ts = [(lambda s, c=c: tuple(Root(c @ np.array(a)) for a in s)) for c in INVERTERS]
    return _cells(run, _share, [tuple(ROOTS)], 7, _with(C, lambda s: s, Ts))


def tick_reversals() -> int:
    """How many of the sixty inverters reverse the bare tick on all 240 roots."""
    return sum(all(Root(c @ W @ c @ np.array(a)) == Root(np.linalg.inv(W).round().astype(np.int64) @ np.array(a))
                   for a in ROOTS) for c in INVERTERS)


@lru_cache(maxsize=None)
def row_pipeline() -> dict[str, Cell]:
    """The pipeline's machine (pipeline.Machine) with the pipeline's own flips: apply_C (a -> -a), apply_P (the
    reflection order reversed, w -> w^-1), apply_T (the E9 frame count's sign, delta -> -delta)."""
    def run(s: tuple[Any, ...], n: int) -> tuple[Any, ...]:
        roots, order, delta = s
        m = PL.Machine(roots=roots, order=order, delta_sign=delta)
        m.step(n)
        return (tuple(getattr(m, "_chronons")), order, delta)

    def diff(a: tuple[Any, ...], b: tuple[Any, ...]) -> float:
        return _share(a[0], b[0]) + (a[1] != b[1]) + (a[2] != b[2])
    C = lambda s: (tuple(PL.apply_C(s[0])), s[1], s[2])
    P = lambda s: (s[0], PL.apply_P(s[1]), s[2])
    T = lambda s: (s[0], s[1], PL.apply_T(s[2]))
    start = (tuple(tuple(r) for r in e8.ROOTS), tuple(tick.order_in_use()), 1)
    return _cells(run, diff, [start], 7, _with(C, P, [T]))


def _meet(kind: str) -> Callable[[tuple[Any, ...]], tuple[Any, ...]]:
    """The chronons' meeting rule as a map on a pair (a, b, a dead, b dead): the meeting at the tick's boundary."""
    w = Wd.Chronons(meeting=kind)

    def m(s: tuple[Any, ...]) -> tuple[Any, ...]:
        a, b, da, db = s
        if da or db:
            return s
        ca, cb = Wd.Chronon(Root(a), "", 0, 0), Wd.Chronon(Root(b), "", 0, 1)
        WM.meet_two(w, [ca, cb])                                         # the rule itself
        w.events.clear()
        return (ca.root, cb.root, ca.died is not None, cb.died is not None)
    return m


def _pairs(n: int = 1500, seed: int = 11) -> list[tuple[Any, ...]]:
    rng = np.random.default_rng(seed)
    out = [(a, -a, False, False) for a in ROOTS]
    for i, j in rng.integers(0, len(ROOTS), (n, 2)):
        if ROOTS[j] not in (ROOTS[i], -ROOTS[i]):
            out.append((ROOTS[i], ROOTS[j], False, False))
    return out


@lru_cache(maxsize=None)
def row_chronons(kind: str) -> dict[str, Cell]:
    """The chronons' meeting (modem.screen.chronons, 'reflect', 'recoil', 'annihilate', 'fuse') as a map M on the pair; the
    meeting sits at the tick's boundary, so its reversal is M X M = X. C: both roots negated; P: the chronons keeps no
    place (modem.screen.places has them), the identity; T: +-c0 on both (the only inverters that meet the hop, 2718).
    Measure: the share of the sampled pairs on which the check fails."""
    M = _meet(kind)
    states = _pairs()
    C = lambda s: (-s[0], -s[1], s[2], s[3])
    Ts = [(lambda s, c=c: (Root(c @ np.array(s[0])), Root(c @ np.array(s[1])), s[2], s[3])) for c in (C0, -C0)]

    def run(s: tuple[Any, ...], n: int) -> tuple[Any, ...]:
        return M(s)

    def cells() -> dict[str, Cell]:
        ops = _with(C, lambda s: s, Ts)
        out = {}
        for op in OPS:
            best = 1.0
            for X in ops[op]:
                bad = 0
                for s in states:
                    ok = X(run(s, 1)) == run(X(s), 1) if op in SYMMETRIES else run(X(run(s, 1)), 1) == X(s)
                    bad += not ok
                best = min(best, bad / len(states))
            out[op] = Cell("held" if best == 0 else "broken", best)
        return out
    return cells()


def _gas_free() -> tuple[tuple[Any, ...], ...]:
    rng = np.random.default_rng(3)
    return tuple(((ROOTS[int(i)],), (100 * k, -50 * k, 30 * k, 0), None)
                 for k, i in enumerate(rng.integers(0, 240, 10)))


def _gas_meeting() -> tuple[tuple[Any, ...], ...]:
    """Three opposite pairs placed to meet at tick 7 (as test_chronons), and two free chronons."""
    wd = Wd.Chronons()
    out = []
    for k, a in enumerate((ROOTS[5], ROOTS[77], ROOTS[150])):
        d = [0, 0, 0, 0]
        for s in range(7):
            d[Lk.link(s)] += 2 * wd.bit(Root(np.linalg.matrix_power(W, s) @ np.array(a)))
        base = (60 * k, 0, 0, 0)
        out += [((a,), base, None), ((-a,), tuple(x + y for x, y in zip(base, d)), None)]
    out += [((ROOTS[9],), (-300, 0, 0, 0), None), ((ROOTS[200],), (0, -300, 0, 0), None)]
    return tuple(out)


@lru_cache(maxsize=None)
def row_places(kind: str) -> dict[str, Cell]:
    """E12's tick with the modem's places (modem.screen.places on modem.screen.chronons; links 'forward then mirror'), n = 16 ticks
    (the link order's period divides it). C: every root negated; P: every place through the centre, c -> -c (the
    raster's P; the modem's own parity J/2 - I is no map of a body's hop, test_the_modems_parity_is_no_map_of_a_hop);
    T: reverse (below) with each of the sixty inverters and either sign (places mirrored by the reversed link order).
    'free': ten chronons far apart (no meeting); 'annihilate' and 'reflect': three opposite pairs that meet."""
    meeting = {"free": "annihilate", "annihilate": "annihilate", "reflect": "reflect"}[kind]
    gas = _gas_free() if kind == "free" else _gas_meeting()

    def run(s: tuple[Any, ...], n: int) -> tuple[Any, ...]:
        p = rebuild(s, meeting)
        p.step(n)
        return snapshot(p)
    Ts = [(lambda s, c=c, e=e: reverse(s, c, e)) for c in INVERTERS for e in (1, -1)]
    return _cells(run, _multiset_share, [gas], 16, _with(conjugate, invert, Ts))


def _holon_gas(seed: int) -> tuple[tuple[tuple[int, ...], ...], tuple[Root, ...]]:
    """Twelve chronons, two at each of six holons; each pair chosen with <a, b> = -1 or +1 or opposite bits, so the
    meetings act."""
    rng = np.random.default_rng(seed)
    xs, rs = [], []
    th_ = e8.THETA
    for k in range(6):
        x = tuple(int(v) * k for v in ROOTS[int(rng.integers(240))])
        a = ROOTS[int(rng.integers(240))]
        want = [b for b in ROOTS if (a @ b in (-1, 1)) and (k % 2 == 0 or (e8.inner(a, th_) == -e8.inner(b, th_)
                                                                          and abs(e8.inner(a, th_)) == 1))]
        b = want[int(rng.integers(len(want)))] if want else -a
        xs += [x, x]
        rs += [a, b]
    return tuple(xs), tuple(rs)


@lru_cache(maxsize=None)
def row_holons(rule: str, meet: str | None) -> dict[str, Cell]:
    """The screen (modem.screen.quasicrystal_meetings.Holons): a chronon at holon x crosses its edge, x -> x + k alpha, and turns,
    alpha -> w alpha, k by the rule ('bit', 'signed', 'every'); then the meetings ('reflect', 'pass'). C: every root
    negated; P: every holon through the centre, x -> -x; T: HM.reverse_state with each inverter c and sign s: the
    meeting of the boundary, then (x, alpha) -> (s c w x, c alpha)."""
    def run(s: tuple[Any, ...], n: int) -> tuple[Any, ...]:
        net = HM.Holons(s[1], s[0], rule=rule, meet=meet)
        net.step(n)
        return (tuple(net.x), tuple(Root(r) for r in net.roots))

    def diff(a: tuple[Any, ...], b: tuple[Any, ...]) -> float:
        return _share(list(zip(*a)), list(zip(*b)))
    Ts = [(lambda s, c=c, e=e: HM.reverse_state(s, c, e, rule, meet)) for c in INVERTERS for e in (1, -1)]
    return _cells(run, diff, [_holon_gas(1), _holon_gas(2)], 6, _with(H.conjugate_state, H.invert_state, Ts))


@lru_cache(maxsize=1)
def _thread_net() -> on_the_net.NetHamiltonian:
    return on_the_net.net_hamiltonian(L=12, a_B=2.0, potential="coulomb")


def _thread_psi() -> Any:
    net = _thread_net()
    rng = np.random.default_rng(4)
    psi = rng.normal(size=len(net.v_pot)) + 1j * rng.normal(size=len(net.v_pot))
    return psi / np.linalg.norm(psi)


@lru_cache(maxsize=None)
def row_thread(reading: str) -> dict[str, Cell]:
    """The thread (observer.quantum.thread), one step U(z) = exp(-z H) on the four links' net (L = 12, Coulomb). 'observer':
    z = i t, Schroedinger's evolution; 'count': z = t real, the machine's count (Feynman-Kac), which contracts toward
    1s and has no reversal (a fact, not a CPT failure). C: the module's sign, the -1 of W(E8) landing on the net as
    the inversion x -> -x (so C = P on the thread, as CRY-1107 on the walk); P: the inversion; T: K, the one shared i
    conjugated."""
    net = _thread_net()
    inv = th.inversion(net)
    z = 0.4j if reading == "observer" else 0.4 + 0j

    def run(s: Any, n: int) -> Any:
        return th.step(net, n * z, s)
    C = P = lambda s: s[inv]
    ops = _with(C, P, [np.conj]) if reading == "observer" else {k: [C] if k in ("C", "P") else [] for k in OPS}
    if reading == "count":
        ops["CP"] = [_compose(C, P)]
    return _cells(run, lambda a, b: float(np.linalg.norm(a - b)), [_thread_psi()], 1, ops, tol=1e-8)


def _dirac_state(seed: int = 6, L: int = 16) -> tuple[Any, Any]:
    rng = np.random.default_rng(seed)
    psi = rng.normal(size=(1, 2, L)) + 1j * rng.normal(size=(1, 2, L))
    return psi / np.linalg.norm(psi), rng.uniform(0.0, 1.2, (1, L))


@lru_cache(maxsize=None)
def row_dirac() -> dict[str, Cell]:
    """The walk of observer.quantum.gravity_entangles, psi <- S C(theta) psi, C(theta) = exp(-i theta sigma_x), with a field of
    coin angles theta(x) (the other body's clock, a source carried with the maps). C: sigma_z K; P: x -> -x with
    sigma_x (the field reflected with it); T: sigma_x K C(theta), the coin on the tick's boundary."""
    def run(s: tuple[Any, Any], n: int) -> tuple[Any, Any]:
        psi, theta = s
        for _ in range(n):
            psi = GE.step(psi, theta)
        return psi, theta

    def diff(a: tuple[Any, Any], b: tuple[Any, Any]) -> float:
        return float(np.linalg.norm(a[0] - b[0]) + np.linalg.norm(a[1] - b[1]))
    return _cells(run, diff, [_dirac_state()], 10, _with(GE.conjugate, GE.invert, [GE.reverse]), tol=1e-12)


def _solve(pairs: list[tuple[Any, Any]]) -> Any:
    """The k-independent X with X A = B X for every (A, B): a basis of the null space (rows: X flattened)."""
    n = pairs[0][0].shape[0]
    M = np.vstack([np.kron(np.eye(n), A.T) - np.kron(B, np.eye(n)) for A, B in pairs])
    _, s, vt = np.linalg.svd(M)
    return vt[np.sum(s > 1e-9):]


def _invertible(basis: Any, n: int, nontrivial: bool) -> bool:
    if nontrivial:          # leave out the multiples of the identity
        e = np.eye(n).reshape(-1) / np.sqrt(n)
        basis = basis - np.outer(basis @ e, e)
        basis = basis[np.linalg.norm(basis, axis=1) > 1e-9]
    if len(basis) == 0:
        return False
    rng = np.random.default_rng(0)
    X = (rng.normal(size=len(basis)) @ basis).reshape(n, n)
    return bool(np.linalg.cond(X) < 1e8)


@lru_cache(maxsize=None)
def walk_classes(which: str, m: float = 0.3) -> dict[str, int]:
    """For the pair walk U(k) or the massive walk W(k) of observer.quantum.walk (real 16 x 16, so complex conjugation in
    momentum space is k -> -k): the dimension of the k-independent X in each class, and whether one is invertible
    ('+' when it is, '-' when the class is only singular):
        S0  X V(k) = V(k) X          symmetry keeping k (CP)
        S1  X V(-k) = V(k) X         symmetry flipping k (C, antiunitary; P, unitary)
        R1  X V(-k) = V(k)^T X       reversal flipping k (T; and CPT)
        R0  X V(k) = V(k)^T X        reversal keeping k (CT and PT; the module's K is one)"""
    V = QW.pair_tick if which == "pair" else (lambda k: QW.mass_tick(k, m))
    ks = np.random.default_rng(1).uniform(-3, 3, (5, 3))
    eqs = {"S0": [(V(k), V(k)) for k in ks], "S1": [(V(-k), V(k)) for k in ks],
           "R1": [(V(-k), V(k).T) for k in ks], "R0": [(V(k), V(k).T) for k in ks]}
    out = {}
    for cls, pairs in eqs.items():
        b = _solve(pairs)
        out[cls] = len(b)
        out[cls + "+"] = int(_invertible(b, 16, False))
    return out


# first quantized: C (particle to hole) and T are antiunitary, so each flips k (K V(k) K = V(-k) for a real V); P is
# unitary and flips k. The products: CP antiunitary keeping k (the reality of V itself: the identity is in S0), CT and
# PT keep k, CPT flips k and reverses: CPT falls in T's class, CP = 1 (CRY-1107 on the walk: CP = 1, CPT = T).
WALK_CLASS = {"C": "S1", "P": "S1", "T": "R1", "CP": "S0", "CT": "R0", "PT": "R0", "CPT": "R1"}


@lru_cache(maxsize=None)
def row_walk(which: str) -> dict[str, Cell]:
    """The pair walk ('pair', U = diag(V_L, V_R)) or the massive walk ('mass', W = (cos m - sin m K) U): each cell
    held when its class (walk_classes, WALK_CLASS) holds an invertible X."""
    cl = walk_classes(which)
    return {op: Cell("held" if cl[WALK_CLASS[op] + "+"] else "broken", float(cl[WALK_CLASS[op]]),
                     f"class {WALK_CLASS[op]}, dimension {cl[WALK_CLASS[op]]}") for op in OPS}


ROWS: dict[str, Callable[[], dict[str, Cell]]] = {
    "tick": row_tick,
    "pipeline": row_pipeline,
    "chronons: reflect": lambda: row_chronons("reflect"),
    "chronons: recoil": lambda: row_chronons("recoil"),
    "chronons: annihilate": lambda: row_chronons("annihilate"),
    "chronons: fuse": lambda: row_chronons("fuse"),
    "places: free": lambda: row_places("free"),
    "places: annihilate": lambda: row_places("annihilate"),
    "places: reflect": lambda: row_places("reflect"),
    "holons: bit": lambda: row_holons("bit", None),
    "holons: signed": lambda: row_holons("signed", None),
    "holons: every": lambda: row_holons("every", None),
    "holons: reflect": lambda: row_holons("bit", "reflect"),
    "holons: pass": lambda: row_holons("bit", "pass"),
    "thread: observer": lambda: row_thread("observer"),
    "thread: count": lambda: row_thread("count"),
    "dirac walk": row_dirac,
    "pair walk": lambda: row_walk("pair"),
    "mass walk": lambda: row_walk("mass"),
}
# each row's guard and its CPT target (the cells' tests)
GUARD = {r: "test_" + r.replace(": ", "_").replace(" ", "_") + "_mirrors" for r in ROWS}
DISSIPATIVE = ("thread: count",)    # no reversal at all: its CPT cell is 'none', a fact pinned by its guard
TARGET = {r: "test_target_cpt_" + r.replace(": ", "_").replace(" ", "_") for r in ROWS if r not in DISSIPATIVE}


def mirror_table() -> dict[str, dict[str, Cell]]:
    """The debugger's output: every rule of motion x (C, P, T, CP, CT, PT, CPT), each cell from the row's checks."""
    return {r: f() for r, f in ROWS.items()}


def cell_test(row: str, op: str) -> str:
    """The test behind a cell: its CPT target for CPT, the row's guard for the others (a test:<file>::<fn> pointer)."""
    return "test:" + HERE + (TARGET[row] if op == "CPT" and row in TARGET else GUARD[row])


def _pattern(row: str) -> str:
    return "".join({"held": "+", "broken": "-", "none": "."}[ROWS[row]()[op].status] for op in OPS)


# ---------------------------------------------------------------------------------------------------- the CPT targets

def _cpt(row: str) -> None:
    c = ROWS[row]()["CPT"]
    assert c.status == "held", (row, c)


def test_target_cpt_tick() -> None:
    """Lueders-Pauli-Jost on the bare tick: CPT = (-1)(1)(c), c any inverter, reverses alpha -> w alpha."""
    _cpt("tick")


def test_target_cpt_pipeline() -> None:
    """The pipeline's own C, P, T: their product reverses the machine."""
    _cpt("pipeline")


def test_target_cpt_chronons_reflect() -> None:
    """CPT of the elastic hand-over (the chronons' 'reflect' meeting) at the tick's boundary: a reversal."""
    _cpt("chronons: reflect")


def test_target_cpt_chronons_recoil() -> None:
    """CPT of the recoil (energy and momentum kept, the chronons' 'recoil' meeting): a reversal."""
    _cpt("chronons: recoil")


@expected_failure("annihilation: two chronons leave and the rule never makes two from none; CPT (and T, CT, PT) fails "
                  "on exactly the 240 annihilating pairs of the 1729 sampled (0.139), with c0 and -c0 alike; C holds")
def test_target_cpt_chronons_annihilate() -> None:
    """CPT of annihilation (the chronons' 'annihilate' meeting): a reversal."""
    _cpt("chronons: annihilate")


@expected_failure("fusion: two become one and the rule never splits one into two; CPT fails on exactly the 277 pairs "
                  "the rule acts on (240 annihilating, 37 fusing) of 1729 (0.160); C holds (as on the raster, run 2718)")
def test_target_cpt_chronons_fuse() -> None:
    """CPT of fusion (the chronons' 'fuse' meeting): a reversal."""
    _cpt("chronons: fuse")


def test_target_cpt_places_free() -> None:
    """CPT on E12's tick with the modem's places, no meeting: a reversal."""
    _cpt("places: free")


@expected_failure("places that land on one point merge for ever and annihilated chronons leave: the modem's merge "
                  "rule has no split; on three meeting pairs and two free chronons the best of the 120 reversals misses "
                  "0.75 of the places; CP holds")
def test_target_cpt_places_annihilate() -> None:
    """CPT on E12's tick with places that meet and annihilate: a reversal."""
    _cpt("places: annihilate")


@expected_failure("opposites radiate as two lights, e_j to the one positive now and P e_j to the other (run "
                  "2750; until then by the order of adding), so even CP fails (0.75 of the places); the lights run "
                  "forward from the reversed state never fold back into the pair (best reversal misses 0.75)")
def test_target_cpt_places_reflect() -> None:
    """CPT on E12's tick with places under the 'reflect' meeting (opposites radiate): a reversal."""
    _cpt("places: reflect")


def test_target_cpt_holons_bit() -> None:
    """CPT on the screen, a chronon crossing its edge on the ticks it carries a bit: a reversal."""
    _cpt("holons: bit")


def test_target_cpt_holons_signed() -> None:
    """CPT on the screen, a chronon crossing its edge by the bit's sign: a reversal. (Predicted broken by P, run 2720:
    the prediction failed: C and P each map the family of reversals (s c w, c) into itself, C as (c, s) -> (-c, -s), P
    as s -> -s, so CPT is a reversal whenever one of the family is, though P and CP alone are broken.)"""
    _cpt("holons: signed")


def test_target_cpt_holons_every() -> None:
    """CPT on the screen, a chronon crossing its edge every tick: a reversal."""
    _cpt("holons: every")


def test_target_cpt_holons_reflect() -> None:
    """CPT on the screen with the reflecting meeting (<a, b> = -1: (a, b) -> (-b, -a); +1: swapped): a reversal."""
    _cpt("holons: reflect")


@expected_failure("passing reflects both roots in theta; every reversal (s c w, c) carries it to a reflection in c "
                  "theta, another root, so the best of the 120 misses 0.75 of the chronons; CP holds (as on the raster)")
def test_target_cpt_holons_pass() -> None:
    """CPT on the screen with the passing meeting: a reversal."""
    _cpt("holons: pass")


def test_target_cpt_thread_observer() -> None:
    """CPT of Schroedinger's evolution on the net, exp(-i t H): a reversal (antiunitary, K the one i conjugated)."""
    _cpt("thread: observer")


def test_target_cpt_dirac_walk() -> None:
    """CPT of the one-dimensional Dirac walk in any field of coin angles (the field carried): a reversal."""
    _cpt("dirac walk")


def test_target_cpt_pair_walk() -> None:
    """CPT of the pair walk U = diag(V_L, V_R): a k-independent X with X U(k) X^-1 = U(k)^-1."""
    _cpt("pair walk")


def test_target_cpt_mass_walk() -> None:
    """CPT of the massive walk W = (cos m - sin m K) U: a k-independent X with X W(k) X^-1 = W(k)^-1."""
    _cpt("mass walk")


# ---------------------------------------------------------------------------------------------------- the guards
# Each pins its row: '+' held, '-' broken, '.' no such map, in the order C P T CP CT PT CPT.

def test_tick_mirrors() -> None:
    """The bare tick: everything held; all sixty inverters reverse it."""
    assert _pattern("tick") == "+++++++"
    assert tick_reversals() == 60


def test_pipeline_mirrors() -> None:
    """The pipeline's flips: C a symmetry; its P (w -> w^-1) is not a symmetry but the reversal, so CP is a reversal too
    and no symmetry; its T (delta -> -delta) touches no step, so it is a symmetry and no reversal, and so is CT; PT and
    CPT reverse. The pipeline's P is the arrow; its T is a label (predicted CP held: failed, a slip by hand)."""
    assert _pattern("pipeline") == "+----++"


def test_chronons_reflect_mirrors() -> None:
    assert _pattern("chronons: reflect") == "+++++++"


def test_chronons_recoil_mirrors() -> None:
    assert _pattern("chronons: recoil") == "+++++++"


def test_chronons_annihilate_mirrors() -> None:
    assert _pattern("chronons: annihilate") == "++-+---"


def test_chronons_fuse_mirrors() -> None:
    assert _pattern("chronons: fuse") == "++-+---"


def test_places_free_mirrors() -> None:
    """As on the raster: C alone and P alone broken, CP held, the reversal held (c0 among the sixty), so CPT held."""
    assert _pattern("places: free") == "--+++++"


def test_places_annihilate_mirrors() -> None:
    """CP held; every reversal broken by the merge (two places into one for ever) and the annihilation."""
    assert _pattern("places: annihilate") == "---+---"


def test_places_reflect_mirrors() -> None:
    """Every mirror broken, CP too: two opposites radiate as two lights, and which takes e_j and which P e_j is read
    from the roots (the one positive now, run 2750; until then the order of adding); CP maps the pair to itself with
    the members' roles swapped, so no rule local in the pair that deals two distinct headings keeps CP
    (tests/machine/test_cpt_findings: test_the_cp_image_of_a_radiating_pair_is_the_pair_with_roles_swapped)."""
    assert _pattern("places: reflect") == "-------"


def test_holons_bit_mirrors() -> None:
    assert _pattern("holons: bit") == "--+++++"


def test_holons_signed_mirrors() -> None:
    assert _pattern("holons: signed") == "+-+-+++"


def test_holons_every_mirrors() -> None:
    assert _pattern("holons: every") == "--+++++"


def test_holons_reflect_mirrors() -> None:
    assert _pattern("holons: reflect") == "--+++++"


def test_holons_pass_mirrors() -> None:
    assert _pattern("holons: pass") == "---+---"


def test_thread_observer_mirrors() -> None:
    assert _pattern("thread: observer") == "+++++++"


def test_thread_count_mirrors() -> None:
    """The count keeps C = P and CP and has no reversal at all; it contracts."""
    assert _pattern("thread: count") == "++.+..."
    psi = _thread_psi()
    assert np.linalg.norm(th.step(_thread_net(), 0.4 + 0j, psi)) < 1.0


def test_dirac_walk_mirrors() -> None:
    assert _pattern("dirac walk") == "+++++++"


def test_pair_walk_mirrors() -> None:
    """The module's own K reverses U at fixed k (K U = U^T K): the class of PT and CPT."""
    K = QW.K_swap()
    for k in np.random.default_rng(2).uniform(-3, 3, (4, 3)):
        U = QW.pair_tick(k)
        assert np.abs(K @ U @ K.T - U.T).max() < 1e-12
    assert _pattern("pair walk") == "+++++++"


def test_mass_walk_mirrors() -> None:
    """K commutes with the mass coin cos m - sin m K, so K alone does not reverse W."""
    K = QW.K_swap()
    k = np.array([0.3, -0.7, 1.1])
    Wm = QW.mass_tick(k, 0.3)
    assert np.abs(K @ Wm @ K.T - Wm.T).max() > 1e-3
    assert _pattern("mass walk") == "+++++++"
    assert walk_classes("mass")["R0"] == 1 and walk_classes("pair")["R0"] == 2


def _places_misses(c: Any, sign: int, links: str, n: int = 16) -> int:
    """All 240 roots, one place each, far apart: the places on which Theta (c, sign) fails to carry n ticks back into n
    ticks forward."""
    g = tuple(((r,), (1000 * k, -700 * k, 300 * k, 0), None) for k, r in enumerate(ROOTS))
    p = rebuild(g, links=links)
    p.step(n)
    q = rebuild(reverse(snapshot(p), c, sign, links), links=links)
    q.step(n)
    return sum(x != y for x, y in zip(snapshot(q), reverse(g, c, sign, links)))


def test_the_places_have_a_second_reversal() -> None:
    """On the modem's places with the default link order ('forward then mirror') the reversal is not unique up to sign
    as on the raster (2718): besides +c0 (places +) and -c0 (places -), c0 w^15 and -c0 w^15 reverse every one of the
    240 roots (w^15, the half day, is -1 on the clock of two), and on the ten-chronon gas these four are all of the 120
    candidates. Under the raster's order 't mod 4' c0 w^15 fails on exactly the 114 doublet roots."""
    w15 = np.linalg.matrix_power(W, 15)
    for c, e in ((C0, 1), (-C0, -1), (C0 @ w15, 1), (-C0 @ w15, -1)):
        assert _places_misses(c, e, "forward then mirror") == 0
    assert _places_misses(C0, 1, "t mod 4") == 0 and _places_misses(C0 @ w15, 1, "t mod 4") == 114
    g = _gas_free()
    found = []
    for k, c in enumerate(INVERTERS):
        for e in (1, -1):
            p = rebuild(g)
            p.step(16)
            q = rebuild(reverse(snapshot(p), c, e))
            q.step(16)
            if snapshot(q) == reverse(g, c, e):
                found.append((k, e))
    assert found == [(0, 1), (1, -1), (30, 1), (31, -1)]          # inverters() lists +-c0 w^k at 2k, 2k + 1


def test_which_reversals_the_holon_rules_admit() -> None:
    """The reversals (x, alpha) -> (s c w x, c alpha) of the screen among the 120: 'every' all sixty inverters
    with s = -1; 'bit' +-c0 with s = -1; 'signed' (c0, +1) and (-c0, -1): the bit's sign rides on c."""
    def ok(rule: str) -> list[tuple[int, int]]:
        out = []
        for k, c in enumerate(INVERTERS):
            for e in (1, -1):
                good = True
                for st in (_holon_gas(1), _holon_gas(2)):
                    net = H.Holons(st[1], st[0], rule=rule)
                    net.step(6)
                    x = H.reverse_state((tuple(net.x), tuple(net.roots)), c, e, rule)
                    n2 = H.Holons(x[1], x[0], rule=rule)
                    n2.step(6)
                    good &= (tuple(n2.x), tuple(tuple(r) for r in n2.roots)) == H.reverse_state(st, c, e, rule)
                if good:
                    out.append((k, e))
        return out
    assert ok("bit") == [(0, -1), (1, -1)] and ok("signed") == [(0, 1), (1, -1)]
    assert ok("every") == [(k, -1) for k in range(60)]


def test_target_radiation_does_not_depend_on_the_order_of_adding() -> None:
    """Target (rule 2): an electron and its positron meeting radiate two lights, and the run is the same whichever of
    the two was added first: no rule of motion reads a label of bookkeeping. Reached in run 2750: e_j goes to the
    one positive now (modem.screen.chronons lists it first), P e_j to the other (tests/machine/test_cpt_findings)."""
    a = ROOTS[5]
    gas = _gas_meeting()[:2]
    assert gas[0][0] == (a,)
    p, q = rebuild(gas, "reflect"), rebuild(gas[::-1], "reflect")
    p.step(16)
    q.step(16)
    assert snapshot(p) == snapshot(q)


# ---------------------------------------------------------------------------------------------------- guards on the maps

def test_the_maps_are_involutions_and_keep_what_is_kept() -> None:
    """C, P and the reversals are each of order two, and keep the count of chronons (places, holons) or the norm
    (thread, walk)."""
    g = _gas_free()
    for X in (conjugate, invert, lambda s: reverse(s, C0, 1), lambda s: reverse(s, C0, -1)):
        assert _multiset_share(X(X(g)), g) == 0 and sum(len(p[0]) for p in X(g)) == sum(len(p[0]) for p in g)
    s = _holon_gas(1)
    for X in (H.conjugate_state, H.invert_state, lambda s: H.reverse_state(s, C0, 1, "bit")):
        assert X(X(s)) == s and len(X(s)[1]) == len(s[1])
    d = _dirac_state()
    for X in (GE.conjugate, GE.invert, GE.reverse):
        y = X(X(d))
        assert np.abs(y[0] - d[0]).max() < 1e-12 and abs(np.linalg.norm(X(d)[0]) - np.linalg.norm(d[0])) < 1e-12
    assert all(bool((c @ c == np.eye(8, dtype=np.int64)).all()) for c in INVERTERS)


def test_the_reversed_link_order_is_the_mirror() -> None:
    """'forward then mirror' (0 1 2 3 1 0 3 2) read backwards is its mirror 0 <-> 2, 1 <-> 3; 't mod 4' read backwards
    is 0 <-> 3, 1 <-> 2."""
    assert Lk.reversed_links("forward then mirror") == (2, 3, 0, 1)
    assert Lk.reversed_links("t mod 4") == (3, 2, 1, 0)


def test_the_modems_parity_is_no_map_of_a_hop() -> None:
    """The modem's parity on the links, P = J/2 - I (time kept, momentum negated), carries a body's step e_j to
    (1/2)(1, 1, 1, 1) - e_j, which is no step along a link: it maps headings of light, not the hop."""
    for j in range(4):
        assert Lk.parity(Lk.heading(j)) not in [Lk.heading(k) for k in range(4)]


def test_the_free_hop_keeps_detailed_balance() -> None:
    """The walkers' T (observer.atoms.walkers): the hop on the eight links is its own transpose (detailed balance with the
    uniform measure); the hop on the four forward links alone is not."""
    lat = NT.box(8)
    P = lat.hop
    assert abs(P - P.T).max() < 1e-15
    fwd = np.zeros((lat.n, lat.n))
    for dx, dy, dz in NT.FORWARD:
        for i in range(lat.n):
            j = lat.place_at[(lat.xs[i] + dx) % lat.L, (lat.ys[i] + dy) % lat.L, (lat.zs[i] + dz) % lat.L]
            fwd[j, i] += 0.25
    assert np.abs(fwd - fwd.T).max() > 0.1


# ---------------------------------------------------------------------------------------------------- the table

def test_the_table_has_every_rule_and_every_mirror() -> None:
    """The debugger's table: 19 rules of motion x 7 mirrors, each cell held, broken or none, each pointing at a test of
    this module."""
    t = mirror_table()
    assert len(t) == 19 and all(tuple(r) == OPS for r in t.values())
    assert all(c.status in ("held", "broken", "none") for r in t.values() for c in r.values())
    src = open(__file__, encoding="utf-8").read()
    for row in t:
        for op in OPS:
            assert f"def {cell_test(row, op).split('::')[1]}(" in src


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
