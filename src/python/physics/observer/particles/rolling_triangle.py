"""The rolling triangle (run 2608): a triangle rolling inside the pentagon, its corners clicking into place each step.

The owner, 15 Dec: "if we kind of see the two triangles from the side, and it turns out it's a triangle and a pentagon.
Now imagine a triangle rolling inside the pentagon, where the corners click into place at every step. That removes 2
things from the pentagon. So it leaves 3."

The tick w holds the clocks 2, 3, 5 side by side (modem.modulation.two_ticks): w^HOUR turns the carrier of three alone (colour,
t_colour) and w^(DAY/5) the carrier of five alone (the ring of places, one place a step, t_ring). One step of the
rolling advances both by one and the clock of two by none; by the Chinese remainder theorem

    R = t_colour t_ring = w^HOUR w^(DAY/5) = w^k,   k = 1 mod 3, 1 mod 5, 0 mod 2,   k = DAY/2 + 1,   R = w^(DAY/2) w,

the tick with its clock of two silenced. R has order DAY/2, the clocks Phi_1^2 Phi_3 Phi_5, and generates the even
ticks <w^2>. The fused counterpart is c*^k = -c* (Phi_15), which keeps no A2 of the quad.

The corners. The Q roots of one charge are five places by three colour slots, and they are one orbit of R:
(p, c) -> (next place, next slot). The triangle is three cells in a row on this orbit; at step s it occupies three
places in a row along the tick and leaves two empty, {cycle[s], cycle[s + 4]}: the set-aside pair of convention C1
with k0 = cycle[s]. The rolling walks the set-aside place round the ring.

The records. Colour corner c visits family place j three times in the cycle, with the phase sum

    b_jc = sum_s [c on j at step s] spiral(s/(DAY/2)) = spiral(t_jc/(DAY/2)) b_0,   b_0 = sum_(d < 3) spiral(-d/(DAY/2)),

t_jc the cell's index on the orbit: one size for every j and c, family j's phases at t = j mod 5 (up to whole thirds).

The families' table. The package's law on the families (mixing.family_matrix) has zero diagonal, entries of one size a
and the cycle invariant chi = M12 M23 M31/(M13 M32 M21) = -1. For any such table with chi = spiral(psi):

    det(x - M M^dag) = x^3 - 6 a^2 x^2 + 9 a^4 x - 2 a^6 (1 + cos(turn psi)),
    masses  m_k = 2 a |cos(turn (psi + k)/6)|,  k = 0, 1, 2                                (masses_of_the_phase)

so three different masses need psi != 0, 1/2; Koide's Q = sum m/(sum sqrt m)^2 is at most 1/2, and the heaviest is at
most twice the middle one, for every phase. The rolling enters the table three ways:
  - its average: each rolling step is an even tick and each even tick carries the same table (mixing.tick_profile),
    so the rolling's day is the table times sum_s spiral(m s/(DAY/2)): DAY/2 for m = 0, nothing else;
  - per family (the records): rows and columns, a unitary or scalar factor, masses unchanged;
  - per entry (directed): s(j -> i), the least s >= 1 with R^s carrying family j's one-place root onto family i's,
    as the phase spiral(s/n). With n the root's own orbit (rule 'own') the loop 1 -> 2 -> 3 -> 1 is one orbit and the
    reverse two: chi stays -1. With n = DAY/2 for every sector (rule 'fused') the quarks' steps are multiples of three
    and chi stays -1; the colourless leptons' loop is a third of the roll: chi = -spiral(+-1/3), three lepton masses.

Nothing is put in beyond the tick, E8's roots, the labels (particles), the quad of run 2600 and convention C1.
"""
from __future__ import annotations

import math
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache
from typing import Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.math import kind as P
from physics.cache import freeze
from physics.math.e8 import Root, act
from physics.modem.translation import trinification as TR
from physics.modem.modulation import two_ticks as T
from physics.machine.tick import DAY
from physics.math.counts import HOUR
from physics.modem.translation import families_from_the_side as FS
from physics.modem.translation import family_wheel as FW
from physics.observer.particles import family_ladder as FL
from physics.observer.particles import mixing as X
from physics.observer import dictionary

SILENT, *ROLLED = T.CLOCKS               # the clock of two is silenced; three and five each advance by one
FAMILIES = X.FAMILIES
COLOURS = X.COLOURS
SECTORS = tuple(FL.SECTORS)
RULES = ("own", "fused")
OFF_DIAGONAL = tuple((i, j) for i in range(len(FAMILIES)) for j in range(len(FAMILIES)) if i != j)
SIDE_OF_THE_TABLE = 6                    # the law of the table: a third (the cube in det) halved (a mass is a square root)
ZERO_TOL = 10 ** -9


# ---- F1: the element ---------------------------------------------------------------------------------------------------

def tick() -> NDArray[np.int64]:
    return T.tick()


@lru_cache(maxsize=1)
def rolling_power() -> int:
    """The least k advancing each rolled clock by one and the silent clock by none (Chinese remainder theorem)."""
    return next(k for k in range(1, DAY + 1) if k % SILENT == 0 and all(k % p == 1 for p in ROLLED))


@lru_cache(maxsize=1)
def colour_turn() -> NDArray[np.int64]:
    """t_colour = w^HOUR: the carrier of three turned by a third, the rest kept."""
    return freeze(np.linalg.matrix_power(tick(), HOUR))


@lru_cache(maxsize=1)
def ring_step() -> NDArray[np.int64]:
    """t_ring = w^(DAY/5): the carrier of five turned by one place, the rest kept."""
    return freeze(np.linalg.matrix_power(tick(), DAY // ROLLED[-1]))


@lru_cache(maxsize=1)
def rolling() -> NDArray[np.int64]:
    """R = w^k, k = rolling_power()."""
    return freeze(np.linalg.matrix_power(tick(), rolling_power()))


def order(M: NDArray[np.int64]) -> int:
    A = np.array(M)
    eye = np.eye(len(A), dtype=np.int64)
    for n in range(1, DAY + 1):
        if (A == eye).all():
            return n
        A = A @ M
    raise ValueError("order above the day")


def parts(M: NDArray[np.int64]) -> tuple[tuple[int, int], ...]:
    return T.clock_parts(M)


def fixed_dimension(M: NDArray[np.int64]) -> int:
    return T.fixed_dimension(M)


def coxeter_in_tick_order() -> NDArray[np.int64]:
    return T.fused_in_tick_order()


def fused_clock() -> NDArray[np.int64]:
    return TR.fused_clock()


def power_parts(c: NDArray[np.int64]) -> set[tuple[tuple[int, int], ...]]:
    """The clocks of c^n, n = 1 .. DAY."""
    out, A = set(), np.array(c)
    for _ in range(DAY):
        out.add(parts(A))
        A = A @ c
    return out


def fused_rolling() -> NDArray[np.int64]:
    """c*^k with the same k: the rolling made of the fused clock."""
    return np.linalg.matrix_power(fused_clock(), rolling_power())


def rolling_ticks() -> list[int]:
    """The powers of w the rolling's steps are: k s mod DAY over one roll."""
    return [rolling_power() * s % DAY for s in range(order(rolling()))]


def quad_images(M: NDArray[np.int64]) -> dict[str, str | None]:
    return TR.quad_images(M)


def turns_colour_as_the_hour() -> bool:
    return all(act(rolling(), r) == act(colour_turn(), r) for r in TR.quad_part("colour"))


# ---- F2: the corners and the empty pair ------------------------------------------------------------------------------

def cycle() -> tuple[int, ...]:
    """The ring places in the order w carries them (modem.translation.families_from_the_side.place_cycle)."""
    return FS.place_cycle()


@lru_cache(maxsize=1)
def _set_aside() -> tuple[int, ...]:
    return tuple(k for k in FS.place_cycle() if k not in FAMILIES)


def __getattr__(name: str):
    if name == "SET_ASIDE":
        return _set_aside()
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def family_triangle_places(s: int) -> frozenset[int]:
    """The places of R^s applied to the family A2 (the ring roots on places 1, 2, 3)."""
    Rs = np.linalg.matrix_power(rolling(), s)
    return frozenset(k for r in TR.quad_part("family") for k in P.particle(act(Rs, r)).places)


def occupied(s: int) -> frozenset[int]:
    return family_triangle_places(s)


def empty(s: int) -> frozenset[int]:
    return frozenset(cycle()) - occupied(s)


def orbit_lengths(name: str) -> set[int]:
    """The lengths of R's orbits on the left-handed roots of the name."""
    R, out = rolling(), set()
    for p in P.all_particles():
        if dictionary.name(p) == name and p.hand == 1:
            x, n = act(R, p.root), 1
            while x != p.root:
                x, n = act(R, x), n + 1
            out.add(n)
    return out


@lru_cache(maxsize=1)
def cell_orbit() -> tuple[tuple[int, int], ...]:
    """(place, colour slot) of R^t Q_0, t = 0 .. DAY/2 - 1, Q_0 the Q root of the down charge at the first family's place
    in colour slot COLOURS[0]: the cells in the order the triangle rolls over them."""
    q0 = FL.doublet("down", FAMILIES[0], COLOURS[0])
    out, x = [], q0.root
    while True:
        p = P.particle(x)
        (place,) = p.places
        out.append((place, X.colour_of(p)))
        x = act(rolling(), x)
        if x == q0.root:
            return tuple(out)


def cell_index(j: int, c: int) -> int:
    return cell_orbit().index((j, c))


def corners(s: int) -> tuple[tuple[int, int], ...]:
    """The triangle's three corners at step s: the cells s, s + 1, s + 2 of the orbit."""
    cells = cell_orbit()
    return tuple(cells[(s + d) % len(cells)] for d in range(len(FAMILIES)))


# ---- F3: the records ------------------------------------------------------------------------------------------------

def record(j: int) -> tuple[int | None, ...]:
    """The colour slot of the corner on place j at each step of one roll, None when the place is empty."""
    out = []
    for s in range(len(cell_orbit())):
        on = [c for p, c in corners(s) if p == j]
        out.append(on[0] if on else None)
    return tuple(out)


def _roll_phase(s: int) -> complex:
    return alphabet.spiral(Fraction(s, len(cell_orbit())))


def visit_phases(j: int) -> dict[int, complex]:
    """b_jc = sum over the steps colour corner c sits on place j of spiral(s/(DAY/2))."""
    rec = record(j)
    return {c: sum((_roll_phase(s) for s, x in enumerate(rec) if x == c), 0j) for c in COLOURS}


def common_visit_factor() -> complex:
    """b_0 = sum over the three steps a cell is a corner, spiral(-d/(DAY/2))."""
    return sum((_roll_phase(-d) for d in range(len(FAMILIES))), 0j)


def occupancy_phase(j: int) -> complex:
    """sum over the steps place j is occupied of spiral(s/(DAY/2)), colour-blind."""
    return sum((_roll_phase(s) for s, x in enumerate(record(j)) if x is not None), 0j)


# ---- F4: the families' table -----------------------------------------------------------------------------------------

def entry() -> int:
    return X.ENTRY


def table(sector: str) -> NDArray[np.complex128]:
    """The package's law on the families (mixing.family_matrix): rows family i's right-handed root, columns family j's
    doublet."""
    return np.array(FL.family_table(sector).tolist(), dtype=complex)


def cycle_invariant(M: NDArray) -> complex:
    return complex(M[0, 1] * M[1, 2] * M[2, 0] / (M[0, 2] * M[2, 1] * M[1, 0]))


def cycle_phase(M: NDArray) -> float:
    """psi in [0, 1): chi = spiral(psi), a fraction of the turn."""
    return (np.angle(cycle_invariant(M)) / alphabet.turn()) % 1


def singular_values(M: NDArray) -> NDArray[np.float64]:
    return np.sort(np.linalg.svd(np.asarray(M, dtype=complex), compute_uv=False))


def masses_of_the_phase(psi, a) -> NDArray[np.float64]:
    """2a |cos(turn (psi + k)/6)|, k = 0, 1, 2, ascending: the masses of a table with zero diagonal, entries of size a
    and cycle invariant spiral(psi)."""
    return np.sort([2 * a * abs(alphabet.spiral((psi + k) / SIDE_OF_THE_TABLE).real) for k in range(len(FAMILIES))])


def koide_q(m: Sequence[float]) -> float:
    return float(sum(m) / sum(math.sqrt(x) for x in m) ** 2)


def ratios(m: Sequence[float]) -> tuple[float, float]:
    """(m_2/m_1, m_3/m_2), ascending."""
    a, b, c = sorted(m)
    return (b / a if a > ZERO_TOL * c else math.inf, c / b if b > ZERO_TOL * c else math.inf)


def three_different(m: Sequence[float]) -> bool:
    a, b, c = sorted(m)
    return min(b - a, c - b) > ZERO_TOL * max(c, 1)


def one_place_root(sector: str, j: int) -> P.Particle:
    """Family j's root of the sector on one place: the right-handed root if it has one place, else the doublet."""
    return next(p for p in (FL.right(sector, j), FL.doublet(sector, j)) if len(p.places) == 1)


def _rolled_to(x: Root, y: Root) -> int:
    """The least s >= 1 with R^s x = y."""
    z = act(rolling(), x)
    for s in range(1, DAY + 1):
        if z == y:
            return s
        z = act(rolling(), z)
    raise ValueError("not on one rolling orbit")


def orbit_period(sector: str) -> int:
    r = one_place_root(sector, FAMILIES[0]).root
    return _rolled_to(r, r)


@lru_cache(maxsize=None)
def steps(sector: str) -> Mapping[tuple[int, int], int]:
    """(i, j) -> s(j -> i): the rolling steps carrying family j's one-place root onto family i's (the entry's direction:
    column j to row i)."""
    return freeze({(i, j): _rolled_to(one_place_root(sector, j).root, one_place_root(sector, i).root)
                   for i in FAMILIES for j in FAMILIES if i != j})


def loop_steps(sector: str, loop: Sequence[int]) -> int:
    st = steps(sector)
    return sum(st[(loop[(k + 1) % len(loop)], loop[k])] for k in range(len(loop)))


def _period(sector: str, rule: str) -> int:
    return orbit_period(sector) if rule == "own" else len(cell_orbit())


def rolling_weighted_table(sector: str, rule: str) -> NDArray[np.complex128]:
    """Entry (i, j) times spiral(s(j -> i)/n): n the root's own orbit ('own') or the roll's DAY/2 ('fused')."""
    M, st, n = table(sector), steps(sector), _period(sector, rule)
    out = M.copy()
    for i, a in enumerate(FAMILIES):
        for j, b in enumerate(FAMILIES):
            if a != b:
                out[i, j] *= alphabet.spiral(Fraction(st[(a, b)], n))
    return out


def rolling_masses(sector: str, rule: str) -> NDArray[np.float64]:
    return singular_values(rolling_weighted_table(sector, rule))


def mass_state_families(sector: str, rule: str) -> tuple[int, ...]:
    """The family with the largest share in each left-handed mass state, lightest first."""
    M = rolling_weighted_table(sector, rule)
    _, V = np.linalg.eigh(M.conj().T @ M)
    return tuple(FAMILIES[int(np.argmax(np.abs(V[:, k]) ** 2))] for k in range(len(FAMILIES)))


def brannen_phase(m: Sequence[float]) -> float:
    """Brannen's folded phase of three masses, sqrt m on the wheel (modem.translation.family_wheel)."""
    return FW.folded_phase(FW.wheel([math.sqrt(x) for x in m]))


def row_column_weighted_masses(sector: str) -> NDArray[np.float64]:
    """The table with row i times conj(b_i0)/|b_i0| and column j times b_j0/|b_j0| times family j's occupied steps: the
    per-family records as weights."""
    b = {j: visit_phases(j)[COLOURS[0]] for j in FAMILIES}
    occ = {j: sum(1 for x in record(j) if x is not None) for j in FAMILIES}
    F = np.diag([np.conj(b[j]) / abs(b[j]) for j in FAMILIES])
    G = np.diag([b[j] / abs(b[j]) * occ[j] for j in FAMILIES])
    return singular_values(F @ table(sector) @ G) / occ[FAMILIES[0]]


def rolling_day_factor(m: int) -> complex:
    """sum over one roll of spiral(m s/(DAY/2)): the one number a phase of the rolling multiplies the table by."""
    return sum((_roll_phase(m * s) for s in range(len(cell_orbit()))), 0j)
