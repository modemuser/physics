"""The 2s of the laws and the readings, and their sources (run 2784; the owner, 17 Dec: "It's the only 2. It's weird.
... Or did it just dissolve in the modem?").

The test of one source. Scale E8's form so that <theta, theta> = N:

    <x, y>_N = (N/2) <x, y>,     the Cartan integers 2 <a_i, a_j>_N / <a_i, a_i>_N do not see N,

so the reflections, the tick and every count are the same for every N; what moves is the raw product. Then

    raw bit           <w^t alpha, theta>_N = (N/2) g        largest N = <theta, theta>_N, on +-theta only
    weight            2 <x, theta>_N / <theta, theta>_N = g  the reflection's integer, the stack's jump; 2 at theta
    spin              <x, theta>_N / <theta, theta>_N = g/2  the cosine reading; theta's su(2) projection m
    the One           <alpha, alpha>_N / <theta, theta>_N = 1; the half-norm <alpha, alpha>_N / 2 is 1 at N = 2 only

The whole bit is the weight 2m of theta's su(2) (e_theta, f_theta, theta^vee), the cosine its spin m; every root is the
top or bottom of its theta-string, j = |m| (1/2 on 112 roots, 1 on +-theta, 0 on 126). The 2 between them is
<theta, theta^vee> = 2, the Cartan matrix's diagonal: a reflection moves a point twice its distance to the mirror,
s(x) = x - 2 (<x, v>/<v, v>) v, for every N; the package's norm N = 2 makes that 2 equal to <theta, theta>.

A second probe: the number of space directions d (physics.math.cube's newton_constant(d)). The 2s that ride on G move
with d: they are d - 1, the dimension of a horizon.

    census()            every 2 with its value (N = 2, d = 3), whether it moves with N or with d, its source, its test
    sources_left(r)     the families of the 2s still a 2 under the bit's reading r (whole, cosine, sign)

Nothing here names: the sources are the probes' verdicts, the laws' coefficients cube.LAWS' (borrowed).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Callable

import numpy as np

from physics import config
from physics.machine import tick
from physics.math import alphabet
from physics.math import cube as C
from physics.math.counts import DAY
from physics.math.e8 import CARTAN, ROOTS, THETA, Root
from physics.modem import readout
from physics.modem.stack import bit_readings as BR

BORROWED_LAWS: tuple[str, ...] = ("law_the_bit_is_twice_spin",)

SOURCES = ("<theta, theta>", "the reflection's 2", "d - 1", "a borrowed coefficient", "the full turn",
           "the count of two")
# the reflection's 2 is <theta, theta> written free of the norm: one family
FAMILY = {"<theta, theta>": "<theta, theta>", "the reflection's 2": "<theta, theta>", "d - 1": "d - 1",
          "a borrowed coefficient": "a borrowed coefficient", "the full turn": "the full turn",
          "the count of two": "the count of two"}

_D = 3          # number: the space directions where the census is read (observer.spacetime.higher.space_dim(12), a target)
_N = 2          # number: the package's root norm, <theta, theta> (e8.CARTAN's diagonal)


# ---------------------------------------------------------------- E8's form at the norm N

def inner_at(u, v, n) -> Fraction:
    """<u, v>_N = (N/2) u^T C v in simple-root coordinates"""
    return Fraction(n, 2) * int(np.asarray(u, dtype=np.int64) @ CARTAN @ np.asarray(v, dtype=np.int64))


def cartan_integers(n) -> tuple[tuple[int, ...], ...]:
    """2 <a_i, a_j>_N / <a_i, a_i>_N for the simple roots a_i"""
    e = np.eye(8, dtype=np.int64)
    out = []
    for i in range(8):
        row = []
        for j in range(8):
            x = 2 * inner_at(e[i], e[j], n) / inner_at(e[i], e[i], n)
            assert x.denominator == 1
            row.append(int(x))
        out.append(tuple(row))
    return tuple(out)


def reflection_at(v, n) -> np.ndarray:
    """x -> x - 2 (<x, v>_N / <v, v>_N) v as a matrix on simple-root coordinates"""
    vec = np.asarray(v, dtype=np.int64)
    cols = []
    for k in range(8):
        x = np.eye(8, dtype=np.int64)[k]
        c = 2 * inner_at(x, vec, n) / inner_at(vec, vec, n)
        assert c.denominator == 1
        cols.append(x - int(c) * vec)
    return np.array(cols, dtype=np.int64).T


def _day(root: Root) -> list[np.ndarray]:
    """w^t alpha for t = 0..29"""
    w = tick.tick_matrix()
    x, out = np.array(root, dtype=np.int64), []
    for _ in range(DAY):
        out.append(x)
        x = w @ x
    return out


def raw_bits(root: Root, n) -> tuple[Fraction, ...]:
    """<w^t alpha, theta>_N over the day"""
    return tuple(inner_at(x, THETA, n) for x in _day(root))


def weight_bits(root: Root, n) -> tuple[int, ...]:
    """2 <w^t alpha, theta>_N / <theta, theta>_N: the reflection's integer, theta^vee's weight"""
    th = inner_at(THETA, THETA, n)
    out = []
    for g in raw_bits(root, n):
        x = 2 * g / th
        assert x.denominator == 1
        out.append(int(x))
    return tuple(out)


def spin_bits_of(root: Root, n) -> Fraction:
    """<alpha, theta>_N / <theta, theta>_N for the root itself: the cosine, theta's su(2) projection m"""
    return inner_at(root, THETA, n) / inner_at(THETA, THETA, n)


@lru_cache(maxsize=None)
def size_two_raw(n) -> Fraction:
    """the largest |<w^t alpha, theta>_N| over every root and tick"""
    return max(abs(inner_at(r, THETA, n)) for r in ROOTS)        # w^t permutes the roots


@lru_cache(maxsize=None)
def size_two_weight(n) -> int:
    """the largest |2 <x, theta>_N / <theta, theta>_N| over every root"""
    return max(abs(int(2 * inner_at(r, THETA, n) / inner_at(THETA, THETA, n))) for r in ROOTS)


def half_norm(root: Root, n) -> Fraction:
    """<alpha, alpha>_N / 2"""
    return inner_at(root, root, n) / 2


def norm_in_thetas_unit(root: Root, n) -> Fraction:
    """<alpha, alpha>_N / <theta, theta>_N"""
    return inner_at(root, root, n) / inner_at(THETA, THETA, n)


def along_and_across_at(root: Root, n) -> tuple[Fraction, Fraction]:
    """(h, tau^2) at the norm N: h = <x, theta>_N / <theta, theta>_N, tau^2 = <x_perp, x_perp>_N / <theta, theta>_N"""
    th = inner_at(THETA, THETA, n)
    h = inner_at(root, THETA, n) / th
    perp = [Fraction(int(a)) - h * b for a, b in zip(root, THETA)]
    q = sum((perp[i] * int(CARTAN[i, j]) * perp[j] for i in range(8) for j in range(8)), Fraction(0))
    return h, Fraction(n, 2) * q / th


@lru_cache(maxsize=None)
def _root_set() -> frozenset:
    return frozenset(tuple(int(x) for x in r) for r in ROOTS)


def theta_string_spin(root: Root) -> Fraction:
    """j of the theta-string through the root: p + q + 1 = 2j + 1 roots x - p theta .. x + q theta; +-theta lie in the
    triplet with theta^vee, j = 1"""
    x, th = np.array(root, dtype=np.int64), np.array(THETA, dtype=np.int64)
    if (x == th).all() or (x == -th).all():
        return Fraction(1)
    p = q = 0
    while tuple(int(a) for a in x - (p + 1) * th) in _root_set():
        p += 1
    while tuple(int(a) for a in x + (q + 1) * th) in _root_set():
        q += 1
    return Fraction(p + q, 2)


# ---------------------------------------------------------------- the 2s outside E8's form

def u_slope() -> Fraction:
    """du/domega of the projection's u = omega - alpha with alpha = 1 - omega: one over domega/du, omega = (1 + u)/2"""
    return 1 / (alphabet.alpha_omega_from_u(Fraction(1))[1] - alphabet.alpha_omega_from_u(Fraction(0))[1])


def tick_values() -> int:
    """how many values a tick takes for the counts: empty (g = 0) or carrying a bit"""
    return len({g != 0 for r in ROOTS for g in readout.bits(r)})


def carriers_a_tick() -> int:
    """the roots that carry the size-two bit at one tick (theta and -theta)"""
    return sum(1 for r in ROOTS if abs(readout.bits(r)[0]) == 2)


def _law_two(name: str) -> Fraction:
    """the 2 of a law's one coefficient as the textbook writes it (cube.LAWS): c or 1/c"""
    ((_, (c, _)),) = C.LAWS[name]
    return c if c >= 1 else 1 / c


def _places_size_two(n) -> Fraction:
    """the size-two step as the places read it: the largest |v| over the weights, v the ledger's reading"""
    return abs(Fraction(BR.velocity(size_two_weight(n))))


def _whole_over_cosine(n) -> Fraction:
    """the weight 2 <x, theta>_N / <theta, theta>_N over the cosine <x, theta>_N / <theta, theta>_N, for a root with a
    bit"""
    r = next(r for r in ROOTS if inner_at(r, THETA, n))
    th = inner_at(THETA, THETA, n)
    return (2 * inner_at(r, THETA, n) / th) / (inner_at(r, THETA, n) / th)


# ---------------------------------------------------------------- the census

@dataclass(frozen=True)
class Two:
    name: str
    value: Fraction | float          # the 2 (a 1/2 is read as its 2; a 2 squared as 4) at N = 2, d = 3
    moves_with_norm: bool
    moves_with_directions: bool
    source: str
    where: str                       # the code that holds it
    test: str                        # the test of tests/modem/test_twos.py that traces it


# (name, probe(N, d), declared source for a 2 that moves with neither, where, test)
_ROWS: tuple[tuple[str, Callable, str, str, str], ...] = (
    ("size-two bit, raw", lambda n, d: size_two_raw(n), "", "modem.readout.bits; modem.stack.size_two",
     "test_the_raw_size_two_bit_is_theta_theta"),
    ("the half-norm One", lambda n, d: inner_at(THETA, THETA, n), "",
     "modem.stack.bit_readings (1 = <alpha, alpha>/2)", "test_the_one_is_the_norm_in_thetas_unit"),
    ("the mirror level", lambda n, d: inner_at(THETA, THETA, n), "",
     "modem.stack.size_two.mirror_level_steps (l = n + <alpha, theta>/2)", "test_where_the_modem_absorbs_the_two"),
    ("the stack's jump at the size-two tick", lambda n, d: size_two_weight(n), "the reflection's 2",
     "modem.stack.levels.stack_level_after (s_0 adds <alpha, theta> to n)", "test_the_stacks_jump_keeps_its_two_for_every_norm"),
    ("the size-two step as the places read it", lambda n, d: _places_size_two(n), "the reflection's 2",
     "modem.stack.bit_readings.velocity; modem.screen.places", "test_where_the_modem_absorbs_the_two"),
    ("whole over cosine", lambda n, d: _whole_over_cosine(n), "the reflection's 2",
     "modem.stack.bit_readings ('whole' g, 'cosine' g/<theta, theta>)", "test_the_cosine_reading_is_spin_under_thetas_su2"),
    ("spin 1/2 under theta's su(2)", lambda n, d: 1 / min(theta_string_spin(r) for r in ROOTS if theta_string_spin(r)),
     "the reflection's 2", "modem.translation.walk_spin (j = 1/2 on the 112 odd roots)",
     "test_the_cosine_reading_is_spin_under_thetas_su2"),
    ("det(c, hbar, G)", lambda n, d: abs(C.determinant_in(d)), "", "math.cube.determinant",
     "test_the_cubes_two_is_the_horizons_dimension"),
    ("G's tick exponent", lambda n, d: C.tick_exponent_of_newton(d), "", "math.cube.over_the_tick",
     "test_the_cubes_two_is_the_horizons_dimension"),
    ("Gram determinant of hbar and G", lambda n, d: C.gram_determinant_in(d), "", "math.cube.gram",
     "test_the_cubes_two_is_the_horizons_dimension"),
    ("Smarr's 1/2", lambda n, d: 1 / C.smarr_ratio(d), "", "math.cube.product (T_H S_BH = M c^2/2)",
     "test_smarrs_half_is_the_horizons_dimension"),
    ("the mass scale's 1/2", lambda n, d: C.mass_power_in_alpha_G(d), "",
     "modem.modulation.mass_scale (m/m_P = sqrt(alpha_G), 127/2)", "test_the_mass_scales_half_is_the_horizons_dimension"),
    ("lambda_C r_s = 2 l_P^2", lambda n, d: Fraction(C.two_lengths_coefficient()).limit_denominator(1),
     "a borrowed coefficient", "math.cube.two_lengths_coefficient (Schwarzschild's 2)",
     "test_the_borrowed_coefficients_do_not_read_the_bit"),
    ("S = A/(4 l_P^2)", lambda n, d: C.horizon_area_per_nat(), "a borrowed coefficient",
     "math.cube.horizon_area_per_nat (Schwarzschild's 2 squared)", "test_the_borrowed_coefficients_do_not_read_the_bit"),
    ("Heisenberg's 1/2", lambda n, d: _law_two("Heisenberg"), "a borrowed coefficient", "math.cube.LAWS",
     "test_the_borrowed_coefficients_do_not_read_the_bit"),
    ("equipartition's 1/2", lambda n, d: _law_two("equipartition"), "a borrowed coefficient", "math.cube.LAWS",
     "test_the_borrowed_coefficients_do_not_read_the_bit"),
    ("hbar = h/(2 pi)", lambda n, d: alphabet.turn() / alphabet.half_turn(), "the full turn", "math.alphabet.turn",
     "test_the_two_of_hbar_is_the_full_turn"),
    ("Landauer's ln 2", lambda n, d: tick_values(), "the count of two",
     "observer.matter.thermo.bits (Landauer's energy of a bit)", "test_the_two_of_u_is_the_two_shares"),
    ("u = 2 omega - 1", lambda n, d: u_slope(), "the count of two", "math.alphabet.u_from_shares",
     "test_the_two_of_u_is_the_two_shares"),
    ("two carriers of the size-two bit a tick", lambda n, d: carriers_a_tick(), "the count of two",
     "modem.stack.size_two.size_two", "test_the_raw_size_two_bit_is_theta_theta"),
)


def census(n: int = _N, d: int = _D) -> tuple[Two, ...]:
    """every 2, probed at (N, d), (2N, d) and (N, d + 1): a 2 that moves with N is <theta, theta>, one that moves with
    d is d - 1; the rest carry their declared source. Read under the ledger's bit_reading."""
    out = []
    for name, probe, declared, where, test in _ROWS:
        v = probe(n, d)
        by_norm, by_dirs = probe(2 * n, d) != v, probe(n, d + 1) != v
        source = "<theta, theta>" if by_norm else "d - 1" if by_dirs else declared
        out.append(Two(name, v, by_norm, by_dirs, source, where, test))
    return tuple(out)


def families(rows=None) -> frozenset:
    """the distinct sources, the reflection's 2 counted with <theta, theta>"""
    return frozenset(FAMILY[r.source] for r in (rows if rows is not None else census()))


def sources_left(reading: str) -> frozenset:
    """the families of the 2s that stay a 2 (or 4) when the bit is read by `reading`"""
    with config.override(bit_reading=reading):
        rows = census()
    return families(tuple(r for r in rows if r.value in (2, 4)))
