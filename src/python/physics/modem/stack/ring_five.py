"""E8's roots on the ring's five places (run 2826): the half of E8 the links' map (still_five) leaves out.

The tick keeps one direction, reverses one and turns a plane by a third; a root's part in those four dimensions is a
whole sum of the four links (still_five.links_of). In the other four dimensions the tick has order five. There lie
five vectors p_0, .., p_4, the ring parts of the five roots that land on n_1 + n_2 + n_3 (the right-handed charged
leptons), with

    <p_i, p_i> = 4/5,   <p_i, p_j> = -1/5,   p_0 + .. + p_4 = 0,   tick: p_k -> p_(k+1),

the corners of a pentagon in four dimensions (A4's weights). A root's ring part is a whole sum y_0 p_0 + .. + y_4 p_4,
fixed up to adding one to every y: ring_of takes the least entry 0. E8's whole form on a root is its links' part
plus its ring part: 2 = (2 - n (5 - n)/5) + n (5 - n)/5 for a root on n places.

Conventions: place k is the place modem.kind gives the right-handed charged lepton there. Nothing is put in.

Side: the modem (reads the machine's tick and E8).
"""
from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from collections.abc import Mapping
from physics.cache import tick_cache
from physics.math import counts
from physics.machine import tick
from physics.math import e8
from physics.modem.stack import still_five

Vec = tuple[Fraction, ...]


def ring_part(v: Sequence) -> Vec:
    """a vector less its parts along the day vector, the reversed vector and the plane of thirds"""
    parts = still_five.parts(v)
    return tuple(Fraction(x) - a - b - c for x, a, b, c in zip(v, *parts))


@tick_cache()
def places() -> tuple[Vec, Vec, Vec, Vec, Vec]:
    """p_0, .., p_4: the ring parts of the five roots landing on n_1 + n_2 + n_3, by their place (modem.kind)"""
    from physics.modem import kind
    found = {}
    for r in e8.ROOTS:
        r = tuple(int(x) for x in r)
        if still_five.links_of(r) == (1, 1, 1, 0):
            (k,) = kind.particle(r).places
            found[k] = ring_part(r)
    return tuple(found[k] for k in range(5))


def stepped(v: Sequence) -> Vec:
    """the tick on a vector"""
    m = tick.tick_matrix()
    return tuple(sum((int(m[i][j]) * Fraction(v[j]) for j in range(8)), Fraction(0)) for i in range(8))


@tick_cache()
def _ring_of(r: tuple) -> tuple[int, ...]:
    z = [still_five._inner(r, p) for p in places()]          # y_k - (sum y)/5
    low = min(z)
    y = tuple(v - low for v in z)
    assert all(v.denominator == 1 for v in y), (r, y)
    return tuple(int(v) for v in y)


def ring_of(r: Sequence) -> tuple[int, ...]:
    """(y_0, .., y_4): the ring part of r is sum y_k p_k, least entry 0"""
    return _ring_of(tuple(int(x) for x in r))


def ring_length_squared(r: Sequence) -> Fraction:
    part = ring_part(r)
    return still_five._inner(part, part)


# ---- the energy as the clocks' turns a day (run 2827) -----------------------------------------------------------------

TURNS_A_DAY = {"day": 1, "two": counts.DAY // 2, "three": counts.DAY // 3, "five": counts.DAY // 5}      # the day itself once; 30/2, 30/3, 30/5


def energy_shares(v: Sequence) -> dict[str, Fraction]:
    """the four shares of a vector's energy: each clock's turns a day times the vector's length^2 on that clock's
    part (the day vector, the reversed vector, the plane of thirds, the ring)"""
    p1, p2, p3 = still_five.parts(v)
    ring = tuple(Fraction(x) - a - b - c for x, a, b, c in zip(v, p1, p2, p3))        # ring_part(v)
    lengths = {"day": still_five._inner(p1, p1), "two": still_five._inner(p2, p2),
               "three": still_five._inner(p3, p3), "five": still_five._inner(ring, ring)}
    return {k: TURNS_A_DAY[k] * lengths[k] for k in TURNS_A_DAY}


def energy_by_clocks(v: Sequence) -> Fraction:
    """E = |day part|^2 + 15 |two's part|^2 + 10 |three's part|^2 + 6 |ring part|^2"""
    return sum(energy_shares(v).values(), Fraction(0))


# ---- the two readings side by side (run 2828) -------------------------------------------------------------------------

def two_readings(v: Sequence) -> dict:
    """a vector read both ways: on the links (still_five.day_frame: hypercharge as the time part, mass squared,
    whether at rest against the day's time) and by the clocks (energy_shares: the energy, the ring's share of it;
    the momentum -12 Y T_3 with T_3 = -x_4/2)"""
    c = still_five.links_of(v)
    frame = still_five.day_frame(c)
    shares = energy_shares(v)
    energy = sum(shares.values(), Fraction(0))
    y = -frame["time"]
    return {"hypercharge": y, "at rest on the links": frame["speed squared"] == 0,
            "mass squared on the links": frame["mass squared"], "energy by the clocks": energy,
            "momentum by the clocks": -12 * y * (-Fraction(c[3]) / 2),
            "ring share": shares["five"] / energy if energy else None}


# ---- every bracket's sum (run 2829) -----------------------------------------------------------------------------------

@tick_cache()
def lattice_vectors(max_length_squared: int) -> tuple[tuple[int, ...], ...]:
    """every vector of E8's lattice (whole sums of roots) of length^2 up to the bound, the zero vector first"""
    import numpy as np
    gram = np.array(e8.CARTAN, dtype=np.int64)
    roots = np.array([[int(x) for x in r] for r in e8.ROOTS], dtype=np.int64)
    zero = (0,) * 8
    seen, frontier = {zero}, [zero]
    while frontier:
        new = set()
        for v in frontier:
            cand = roots + np.array(v, dtype=np.int64)
            norms = np.einsum("ij,jk,ik->i", cand, gram, cand)
            for c in cand[norms <= max_length_squared]:
                t = tuple(int(x) for x in c)
                if t not in seen:
                    new.add(t)
        seen |= new
        frontier = list(new)
    return tuple(sorted(seen, key=lambda v: (sum(abs(x) for x in v) != 0, v)))


@tick_cache()
def ladders_at_rest(max_length_squared: int) -> Mapping[int, Mapping[tuple, int]]:
    """the colourless vectors without weak isospin, by |hypercharge|: (mass^2 on the links, energy by the clocks)
    -> how many"""
    from collections import Counter
    out: dict[int, Counter] = {}
    for v in lattice_vectors(max_length_squared):
        c = still_five.links_of(v)
        if c[0] == c[1] == c[2] and c[3] == 0:
            two = two_readings(v)
            out.setdefault(int(abs(two["hypercharge"])), Counter())[
                int(two["mass squared on the links"]), int(two["energy by the clocks"])] += 1
    return {y: dict(c) for y, c in out.items()}


# ---- what a rung is (run 2830) ----------------------------------------------------------------------------------------

@tick_cache()
def _link_readers():
    """whole-number rows reading a vector's day part, two's part and the three weights of the plane of thirds"""
    import numpy as np
    import sympy as sp
    gram = sp.Matrix(e8.CARTAN)
    b, u2, weights = still_five._still()
    rows = []
    for x in (b, u2, *weights):
        row = (sp.Matrix([list(x)]) * gram)
        scale = sp.ilcm(*[sp.Rational(e).q for e in row])
        rows.append(([int(e * scale) for e in row], int(scale)))
    return np.array([r for r, _ in rows], dtype=np.int64), [s for _, s in rows]


def _link_numbers(v: Sequence) -> tuple[Fraction, ...]:
    import numpy as np
    rows, scales = _link_readers()
    return tuple(Fraction(int(n), s) for n, s in zip(rows @ np.array(v, dtype=np.int64), scales))


def on_no_link(v: Sequence) -> bool:
    """no hypercharge, no weak isospin, no colour: the vector lies in the ring alone"""
    return not any(_link_numbers(v))


@tick_cache()
def bodies_on_one_charge(max_length_squared: int) -> tuple[tuple[int, ...], ...]:
    """the colourless vectors without weak isospin and with hypercharge +-1 (<v, day vector> = +-6)"""
    out = []
    for v in lattice_vectors(max_length_squared):
        day, two, *thirds = _link_numbers(v)
        if abs(day) == 6 and two == 0 and not any(thirds):
            out.append(v)
    return tuple(out)


def rung(v: Sequence) -> int:
    """the rung of a body with hypercharge +-1: (|v|^2 - 2) / 2, the count of ring roots' energy above the lowest"""
    return (int(e8.inner(v, v)) - 2) // 2


def corner_and_rest(v: Sequence) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    """every way to read a body with hypercharge +-1 as a right-handed charged lepton's root r (or its opposite, by
    the sign of the hypercharge) and a rest w at right angles to it"""
    out = []
    sign = _link_numbers(v)[0]
    for r in bodies_on_one_charge(2):
        if _link_numbers(r)[0] == sign:
            w = tuple(int(a - b) for a, b in zip(v, r))
            if e8.inner(r, w) == 0:
                out.append((r, w))
    return out


def spread(v: Sequence) -> tuple[int, ...]:
    """a body with hypercharge +-1 on the five corners: its product with each right-handed charged lepton's root of
    its own sign, the corners in the order the tick turns them"""
    sign = _link_numbers(v)[0]
    w = tick.tick_matrix()
    r = min(c for c in bodies_on_one_charge(2) if _link_numbers(c)[0] == sign)
    out = []
    for _ in range(5):
        out.append(int(e8.inner(r, v)))
        r = tuple(int(x) for x in still_five._apply(w, r))
    return tuple(out)


# ---- every bracket's address: links and corners (run 2831) ------------------------------------------------------------

@tick_cache()
def corners() -> tuple[tuple[int, ...], ...]:
    """the five right-handed charged leptons' roots (hypercharge -1), in the order the tick turns them"""
    w = tick.tick_matrix()
    r = min(c for c in bodies_on_one_charge(2) if _link_numbers(c)[0] > 0)
    out = []
    for _ in range(5):
        out.append(r)
        r = tuple(int(x) for x in still_five._apply(w, r))
    return tuple(out)


def address(v: Sequence) -> tuple[int, ...]:
    """(x_1, x_2, x_3, x_4; c_1 .. c_5): the vector on the four links and its products with the five corners"""
    return (tuple(int(x) for x in still_five.links_of(v)) + tuple(int(e8.inner(c, v)) for c in corners()))


def complete_address(links: Sequence[int], first_four_corners: Sequence[int]) -> tuple[int, ...]:
    """the address with the fifth corner set by the sum rule c_1 + .. + c_5 = 2 (x_1 + x_2 + x_3) + 3 x_4"""
    x, c = tuple(links), tuple(first_four_corners)
    return x + c + (2 * (x[0] + x[1] + x[2]) + 3 * x[3] - sum(c),)


@tick_cache()
def _address_inverse():
    import sympy as sp
    rows = [address(tuple(int(i == j) for j in range(8)))[:8] for i in range(8)]
    return sp.Matrix(rows).inv()


def from_address(a: Sequence[int]) -> tuple:
    """the vector of E8 (coordinates on the simple roots) with this address; whole for every whole address that
    keeps the sum rule"""
    import sympy as sp
    if sum(a[4:]) != 2 * (a[0] + a[1] + a[2]) + 3 * a[3]:
        raise ValueError("the address breaks the sum rule")
    v = sp.Matrix([list(a[:8])]) * _address_inverse()
    return tuple(int(e) if e == int(e) else Fraction(int(e.p), int(e.q)) for e in v)


def address_length_squared(a: Sequence[int]) -> Fraction:
    """|v|^2 from the nine numbers"""
    x, c = a[:3], a[4:]
    mean = Fraction(sum(x), 3)
    return (sum(k * k for k in c) - Fraction(sum(c) ** 2, 6) + Fraction(a[3] ** 2, 2)
            + sum((k - mean) ** 2 for k in x))


# ---- the map's four sections (run 2832) -------------------------------------------------------------------------------

def section(v: Sequence) -> tuple[str, str]:
    """two questions to an address: colourless (x_1 = x_2 = x_3) or coloured; a time part (the corners do not add to
    nothing: a hypercharge) or none"""
    a = address(v)
    return ("colourless" if a[0] == a[1] == a[2] else "coloured", "time" if sum(a[4:]) else "no time")


# ---- the corners' total (run 2833) ------------------------------------------------------------------------------------

def corner_thirds(v: Sequence) -> int:
    """the corners' total modulo three as 0, +1 or -1, signed as the count of frames on colour links
    (still_five.threes): the baryon count read on the pentagon"""
    return {0: 0, 1: 1, 2: -1}[(-sum(address(v)[4:])) % 3]


# ---- a ring root passed from one body to another (run 2835) -----------------------------------------------------------

def passed(a: Sequence[int], b: Sequence[int], h: Sequence[int]) -> tuple[tuple, tuple, Fraction]:
    """h leaves a and joins b: (a - h, b + h, the change of the two's energy by the clocks)"""
    after_a = tuple(x - y for x, y in zip(a, h))
    after_b = tuple(x + y for x, y in zip(b, h))
    before = 6 * (e8.inner(a, a) + e8.inner(b, b))
    after = 6 * (e8.inner(after_a, after_a) + e8.inner(after_b, after_b))
    if not on_no_link(h):
        raise ValueError("only a vector on no link leaves the links' part of the energy alone")
    return after_a, after_b, Fraction(after - before)


# ---- the address as the day read through its clocks (run 2836) --------------------------------------------------------

def day_sums(day: Sequence[int], period: int) -> tuple[int, ...]:
    """the thirty bits of a day summed over the ticks t = k modulo the period"""
    return tuple(sum(day[t] for t in range(len(day)) if t % period == k) for k in range(period))


def address_from_day(day: Sequence[int]) -> tuple[int, ...]:
    """the nine numbers from thirty bits: the corners from the carrier of five and the total, the colour links
    from the carrier of three, the fourth link from the carrier of two; the sum rule gives the links' own total"""
    total = sum(day)
    five, three, two = day_sums(day, 5), day_sums(day, 3), day_sums(day, 2)
    corners = [Fraction(five[(1 - j) % 5] + total, 6) for j in range(5)]
    x4 = Fraction(two[1] - two[0], counts.DAY // 2)
    link_total = (total - 3 * x4) / 2                     # the sum rule: corners' total = 2 (x1 + x2 + x3) + 3 x4
    spread = {i: Fraction(total - 3 * three[k], counts.DAY) for k, i in enumerate((1, 0, 2))}    # x_i - mean
    links = [spread[i] + link_total / 3 for i in range(3)]
    out = links + [x4] + corners
    if any(v.denominator != 1 for v in out):
        raise ValueError("not the day of a whole address")
    return tuple(int(v) for v in out)
