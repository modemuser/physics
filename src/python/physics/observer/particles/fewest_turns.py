"""A state goes to its other half by the fewest turns that do it, and every such way counts (run 2954).

Two rules stood in the equation: two turns that commute act as one, and the generation step's own turn is counted in C
(run 2939). One does the work of both. The eight turns take every mode of the leptons, the down quarks and the neutrinos
to its other half, one at a time, and two modes of the up quarks. One mode is left, the one the step leaves still. All
ordered pairs of the eight tried on it, two do it, one through each of the two empty places, each in both orders alike.
So

  - that the two commute is a result: no pair that does not commute reaches this mode;
  - that the step's own turn is not among them is a result: the mode is the one that turn leaves alone;
  - nothing needs three.

Pairs that reach what one turn has reached are longer ways and do not count. On the charged masses that changes nothing.
On the neutrinos pairs had counted beside the one turn. Without them the two lighter ones are lighter, and the two
brackets of C (row_of_brackets.py) may stand in either order, so the row is the form for all matter, and the sum of four
ways is not needed any more.

What is put in is "the fewest" (ledger: least_moved). Why a longer way does not count beside a shorter one is not shown.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction

import numpy as np

from physics.observer.particles.mass_choices import mass_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()
TOL = 1e-9
Pair = tuple[int, int]


def _st():
    from physics.observer.particles import still_turns as ST
    return ST


def _across(roots) -> np.ndarray:
    """the states that are another half of these: opposite hand, one mass (fewer_put_ins.py)"""
    from physics.modem import kind as P
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import masses as MS
    from physics.observer.particles import neutrino_mirror as N
    return N._columns(sorted(t for t in FP._three_generations()
                             if all(MS.is_mass(P.particle(r), P.particle(t)) for r in roots)))


def _matter(kind: str) -> tuple[list, np.ndarray]:
    from physics.observer.particles import fewer_put_ins as FP
    from physics.observer.particles import mode_apart as M
    from physics.observer.particles import neutrino_mirror as N
    if kind == "neutrinos":
        return list(N.neutrinos()), N._columns(N.neutrinos())
    roots = FP._halves(kind)[0]
    return roots, M._modes(roots)


@mass_cache()
def _both(i: int, j: int) -> np.ndarray:
    """the part of the i-th turn after the j-th in which both have a share"""
    one = [_st()._parts(_st().turns()[n])[1] @ _st().turns()[n].k for n in (i, j)]
    return one[0] @ one[1]


def _left(joined: list[np.ndarray]) -> np.ndarray:
    """the projector on what none of these take across"""
    values, X = np.linalg.eigh(sum(m.conj().T @ m for m in joined))
    U = X[:, values < TOL]
    return U @ U.conj().T


@mass_cache()
def left_by_one(kind: str) -> np.ndarray:
    """on the kind's modes, what no single turn takes to the other half"""
    roots, V = _matter(kind)
    own = _across(roots)
    return _left([own.T @ S @ V for S, _ in _st()._acts()])


def _on_what_is_left(kind: str) -> dict[Pair, np.ndarray]:
    roots, V = _matter(kind)
    own, Z = _across(roots), V @ left_by_one(kind)
    found = {p: own.T @ _both(*p) @ Z for p in itertools.permutations(range(len(_st().turns())), 2)}
    return {p: m for p, m in found.items() if np.abs(m).max() > TOL}


@mass_cache()
def fewest(kind: str) -> tuple[int, ...]:
    """how many turns each mode needs, sorted"""
    n = _matter(kind)[1].shape[1]
    left = round(float(np.trace(left_by_one(kind)).real))
    if left:
        joined = _on_what_is_left(kind)
        reached = round(float(np.trace(left_by_one(kind) @ (np.eye(n) - _left(list(joined.values())))).real))
        assert reached == left                                              # nothing needs three
    return (1,) * (n - left) + (2,) * left


def ways(kind: str) -> tuple[Pair, ...]:
    return tuple(sorted({tuple(sorted(p)) for p in _on_what_is_left(kind)}))


def ways_commute(kind: str) -> bool:
    k = [t.k for t in _st().turns()]
    return all(np.abs(k[i] @ k[j] - k[j] @ k[i]).max() < TOL for i, j in ways(kind))


def orders_agree(kind: str) -> bool:
    found = _on_what_is_left(kind)
    return all((j, i) in found and np.abs(m - found[j, i]).max() < TOL for (i, j), m in found.items())


def steps_own_turn() -> int:
    """the one of the eight a third of a round of which is the generations' step"""
    from physics.math import alphabet
    from scipy.linalg import expm
    third, P = float(alphabet.turn()) / 3, _st()._step()                    # number: three places
    (one,) = {i for i, t in enumerate(_st().turns()) for way in (1, -1) if np.abs(expm(way * third * t.k) - P).max() < TOL}
    return one


# ------------------------------------------------------------------------------------------------ in the equation

def table(kind: str, V: np.ndarray, delta: Fraction, cs=None) -> tuple[float, ...]:
    """m^2 at A = 1, sorted: the eight, and two in one go on what the eight leave; C the row of brackets"""
    from physics.observer.particles import mirror_both_ways as MB
    from physics.observer.particles import row_of_brackets as RB
    return _st()._table(_matter(kind)[0], V, delta, MB._acts(delta), cs=cs or RB.rows(delta), left=left_by_one(kind))


def neutrinos(delta: Fraction) -> tuple[float, ...]:
    """the three light masses at A = 1, as the equation has them"""
    from physics.observer.particles import each_way_half as EH
    return tuple(math.sqrt(x) for x in EH.neutrinos_squared(delta))


def neutrinos_by_order(delta: Fraction) -> tuple[tuple[float, ...], tuple[float, ...]]:
    from physics.observer.particles import row_of_brackets as RB
    V = _matter("neutrinos")[1]
    return tuple(tuple(math.sqrt(x) for x in table("neutrinos", V, delta, cs))
                 for cs in (RB.rows(delta), RB.rows(delta, -1)))


def off_the_rule_of_before(sector: str) -> float:
    """against the eight and all pairs that commute, on every mode"""
    from physics.observer.particles import each_way_half as EH
    from physics.observer.particles import mirror_both_ways as MB
    from physics.observer.particles import row_of_brackets as RB
    from physics.observer.particles import shift_order as SO
    (roots, V), d = _matter(sector), SO.step_angle(sector)
    before = _st()._table(roots, V, d, MB._acts(d), cs=RB.rows(d))
    return max(abs(math.sqrt(a) - math.sqrt(b)) for a, b in zip(EH.masses_squared(sector), before))


def off_with_a_sense_turned_round(sector: str, which: str) -> float:
    """C with the step, or the half mirror, the other way round, on the left modes and where the joining turns take them"""
    from physics.observer.particles import row_of_brackets as RB
    V, d, joined = RB._acting(sector)
    row, other = RB.rows(d), RB.rows(d, -1) if which == "mirror" else RB.rows(d, 1, -1)
    return max(float(np.abs((row[i] - other[i]) @ x).max()) for i, there in joined for x in (V, there))
