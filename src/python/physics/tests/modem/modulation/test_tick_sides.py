"""The two sides of the tick: E8's Coxeter element and E9's, bits and waves (run 2740, CRY-NEW-536).

The tick w = s_0 s_1 ... s_8 (config tick_element 'nine reflections', the default) is E9's Coxeter element read on E8:
(x - 1)(x + 1) Phi_3 Phi_5, a still line and the clocks of two, three and five side by side. E8's own Coxeter element in
the tick's order, c' = s_theta w ('eight reflections'), is Phi_30: one turn of order 30. They differ by one reflection,
s_theta, the finite part of E9's node s_0 (run 2597, CRY-NEW-416). The reading tested here: c' is the machine's side of
the tick (one clean 30-cycle, the bits), w the modem's side (the same thirty ticks as a steady part and carriers of
period 2, 3, 5, the waves), and the modem's modulation is the passage from c' to w.

The targets, each with its source (checked at Crossref):
    1. Humphreys, Reflection Groups and Coxeter Groups (CUP 1990), doi 10.1017/CBO9780511623646, sec. 4.2-4.3: the
       affine Weyl group is the translations by the coroot lattice times W, and its extra generator is
       s_0 = t(theta-check) s_theta: s_0's finite part is s_theta. So w = s_theta c', both of order h = 30.
    2. Kostant 1959, Amer. J. Math. 81, 973, doi 10.2307/2372999; Steinberg 1959, Trans. Amer. Math. Soc. 91, 493,
       doi 10.1090/S0002-9947-1959-0106428-2; Humphreys sec. 3.16-3.19: a Coxeter element of E8 has order 30,
       eigenvalues zeta^m for E8's exponents m = 1, 7, 11, 13, 17, 19, 23, 29, and its orbits on the 240 roots all have
       30 elements: eight of them; no root is orthogonal to an eigenvector (the eigenvectors are regular).
    3. Carter 1972, Compositio Math. 25, 1-59: an element of class A4 + A2 + A1 of W(E8) has characteristic polynomial
       (x - 1)(x + 1) Phi_3 Phi_5; its eigenspaces have dimensions 1, 1, 2, 4.
    4. Ramanujan 1918, Trans. Cambridge Philos. Soc. 22, 259: c_d(t), the sum of the t-th powers of the primitive d-th
       roots of unity; (1/30) sum_s c_d(s) z^s is the projector onto the frequencies of order d. The modem's modulation
       of a root's thirty bits (steady part, carriers of period 2, 3, 5) equals the root's projections onto w's
       eigenspaces read through theta.
    5. The two sides' spectra: c''s word on E8's exponents (gcd(k, 30) = 1), w's on the carriers' frequencies 0; 15;
       10, 20; 6, 12, 18, 24; demodulation (waves -> bits -> root) inverts both exactly.
    6. The reading: the modem's modulation carries each root's bits under c' to its waves under w.
    7. Mixing (radio modulation, the product of carriers): the product of a root's three carriers is a root's bits.
    8. The two screens: run 2737's (c''s plane P_1) and run 2729's layered screen (w's five-fold plane) as Fourier bins
       of the two words; target: s_theta carries the one plane onto the other.
    9. CPT: Steinberg 1959, Humphreys 3.17-3.19: a Coxeter element is A B with A, B involutions (the two colours of the
       tree), so it is carried to its inverse by an involution of the Weyl group; for the tick that involution is one
       of the raster's sixty inverters (run 2718, the reversal of test_cpt).

Run:  PYTHONPATH=src/python python -m physics.tests.modem.modulation.test_tick_sides
"""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction

import numpy as np

from physics import config
from physics.math.e8 import CARTAN, I8, ROOTS, S, THETA, matrix_order, orbits
from physics.tests.targets import expected_failure, run_module

try:
    from physics.modem.modulation import tick_sides as T
except ImportError:                                   # red before the module exists
    T = None  # type: ignore[assignment]

DAY = 30
EXPONENTS = (1, 7, 11, 13, 17, 19, 23, 29)
CARRIER_FREQUENCIES = {1: (0,), 2: (15,), 3: (10, 20), 5: (6, 12, 18, 24)}
NINE = "nine reflections"


# ---- 1. the affine node ---------------------------------------------------------------------------------------------

def test_the_tick_is_e8s_coxeter_element_times_the_finite_part_of_e9s_node() -> None:
    """Humphreys 4.2-4.3: s_0 = t(theta-check) s_theta, so s_0's finite part is s_theta; w = s_theta c'. On the affine
    space s_0(x) = s_theta(x) + theta (theta-check = theta, E8 simply laced) fixes the hyperplane <x, theta> = 1. On
    E9's own root lattice (affine Cartan matrix, delta = alpha_0 + theta spanning its kernel) s_0 and E9's Coxeter
    element keep delta, and their finite parts (mod delta) are s_theta and w. Both w and c' have order 30."""
    w, c = T.tick_w(), T.c_prime()
    assert (w == S[0] @ c).all() and (T.s_theta() == S[0]).all()
    assert matrix_order(w) == matrix_order(c) == DAY
    x = [Fraction(k, 7) for k in (1, -2, 3, 0, 5, -1, 2, 4)]
    y = T.affine_s0(x)
    th = np.array(THETA)
    sx = [sum(Fraction(int(S[0][i, j])) * x[j] for j in range(8)) for i in range(8)]
    assert y == tuple(sx[i] + int(th[i]) for i in range(8))
    assert T.affine_s0(T.affine_s0(x)) == tuple(x)
    on_wall = [Fraction(0)] * 7 + [Fraction(1)]                 # alpha_8: <alpha_8, theta> = 1, on the affine wall, kept
    assert T.pairing_with_theta(on_wall) == 1 and T.affine_s0(on_wall) == tuple(on_wall)
    E9 = T.E9_CARTAN
    assert E9.shape == (9, 9) and round(np.linalg.det(E9.astype(float))) == 0
    assert (E9 @ np.array(T.DELTA9) == 0).all()
    s0 = T.e9_reflection(0)
    assert (s0 @ np.array(T.DELTA9) == np.array(T.DELTA9)).all()
    assert (T.finite_part(s0) == S[0]).all()
    w9 = T.e9_tick()
    assert (w9 @ np.array(T.DELTA9) == np.array(T.DELTA9)).all()
    assert (T.finite_part(w9) == w).all()


# ---- 2. and 3. the two elements on the roots ------------------------------------------------------------------------

def test_c_prime_has_e8s_exponents_and_eight_rings_of_thirty() -> None:
    """Kostant 1959, Steinberg 1959, Humphreys 3.16-3.19: c' has characteristic polynomial Phi_30, eigenvalues zeta^m
    for the exponents 1, 7, 11, 13, 17, 19, 23, 29, and its orbits on the 240 roots are eight of thirty."""
    c = T.c_prime()
    assert T.cyclotomic_parts(c) == {DAY: 1}
    assert T.exponents(c) == EXPONENTS
    assert sorted(len(o) for o in orbits(c)) == [DAY] * 8


def test_the_tick_has_class_a4_a2_a1_and_its_rings() -> None:
    """Carter 1972: class A4 + A2 + A1, polynomial (x - 1)(x + 1) Phi_3 Phi_5, eigenspaces of dimension 1, 1, 2, 4
    (the still line, the clock of two, of three, of five). Its rings on the 240 roots (stated): one of 2, two of 3,
    six of 5, two of 6, four of 10, six of 15, two of 30: 23 rings."""
    w = T.tick_w()
    assert T.cyclotomic_parts(w) == {1: 1, 2: 1, 3: 1, 5: 1}
    assert T.eigenspace_dimensions(w) == {1: 1, 2: 1, 3: 2, 5: 4}
    assert sorted(Counter(len(o) for o in orbits(w)).items()) == [(2, 1), (3, 2), (5, 6), (6, 2), (10, 4), (15, 6),
                                                                  (30, 2)]


# ---- 4. the modulation of the word is the projection ----------------------------------------------------------------

def test_the_modems_four_waves_are_the_ticks_eigenspace_projections() -> None:
    """For every root a, its thirty bits g_t = <w^t a, theta> filtered by Ramanujan's sums, (1/30) sum_s c_d(s)
    g_(t+s), equal <w^t P_d a, theta> with P_d a the modem's piece of a on carrier d (modulation.piece): d = 1 the
    still line, 2 the -1 line, 3 Phi_3's plane, 5 Phi_5's four directions; exactly, in fractions. The four add to the
    bits; the filters of the other divisors of 30 (6, 10, 15, 30) give nought."""
    with config.override(tick_element=NINE):
        for a in ROOTS:
            g = T.bits(T.tick_w(), a)
            waves = {d: T.word_carrier(g, d) for d in (1, 2, 3, 5)}
            for d, p in waves.items():
                assert p == T.carrier_reading(a, d), (a, d)
            assert tuple(sum(p[t] for p in waves.values()) for t in range(DAY)) == tuple(Fraction(x) for x in g)
            for d in (6, 10, 15, 30):
                assert not any(T.word_carrier(g, d))


# ---- 5. the two spectra, and demodulation ---------------------------------------------------------------------------

def test_the_bits_side_is_one_cycle_on_e8s_exponents() -> None:
    """Under c' every root's word has period 30 (one ring, read once a tick) and its discrete Fourier transform over
    the thirty ticks is nonzero exactly on the frequencies k with gcd(k, 30) = 1, all eight lit on every root (no root
    is orthogonal to a Coxeter eigenvector, nor is theta)."""
    c = T.c_prime()
    for a in ROOTS:
        h = T.bits(c, a)
        assert T.word_period(h) == DAY
        assert T.spectrum(h) == EXPONENTS


def test_the_waves_side_sits_on_the_carriers() -> None:
    """Under w every root's word has its spectrum among 0; 15; 10, 20; 6, 12, 18, 24 (the steady part and the
    carriers of 2, 3, 5), each carrier lit whole or not at all, and its period is the root's ring length under w and
    the lcm of the carriers it lights (modulation.period). The patterns over the 240 roots (stated): all four lit 60,
    steady + 3 + 5: 90, steady + 2 + 5: 40, steady + 2 + 3: 12, steady + 5: 10, 5 alone: 20, 3 alone: 6, 2 alone: 2."""
    w = T.tick_w()
    allowed = {k for ks in CARRIER_FREQUENCIES.values() for k in ks}
    ring = {tuple(r): len(o) for o in orbits(w) for r in o}
    patterns: Counter = Counter()
    with config.override(tick_element=NINE):
        for a in ROOTS:
            g = T.bits(w, a)
            sp = set(T.spectrum(g))
            assert sp <= allowed
            lit = tuple(d for d, ks in CARRIER_FREQUENCIES.items() if set(ks) & sp)
            assert all(set(CARRIER_FREQUENCIES[d]) <= sp for d in lit)
            assert T.word_period(g) == ring[tuple(a)] == T.modem_period(a) == math.lcm(*lit)
            patterns[lit] += 1
    assert patterns == Counter({(1, 2, 3, 5): 60, (1, 3, 5): 90, (1, 2, 5): 40, (1, 2, 3): 12, (1, 5): 10, (5,): 20,
                                (3,): 6, (2,): 2})


def test_demodulation_inverts_both_sides_from_any_eight_ticks() -> None:
    """Any eight consecutive ticks of a root's word fix the root, under c' and under w (the rows theta^T G g^t have
    rank 8 over every window of eight): waves -> bits -> root, exactly, on all 240 roots and all 30 windows."""
    for g in (T.c_prime(), T.tick_w()):
        for t0 in range(DAY):
            assert T.window_rank(g, t0) == 8
        for a in ROOTS:
            word = T.bits(g, a)
            for t0 in range(DAY):
                assert T.demodulate(g, word, t0) == tuple(a)


# ---- 6. and 7. the passage ------------------------------------------------------------------------------------------

def test_the_two_spectra_are_the_clocks_multiplied_and_side_by_side() -> None:
    """The Chinese remainder theorem on the thirty ticks, t <-> (t mod 2, t mod 3, t mod 5): c''s frequencies are the
    sums of one nonzero frequency of each of w's three clocks (15 + {10, 20} + {6, 12, 18, 24}: the clocks multiplied),
    w's are their union with 0 (side by side); the two share no frequency, and with the fourteen of 6, 10 and 15 they
    are the thirty. On the words: every c' word turns sign after half a day (c'^15 = -1, the clock of two factors out
    as (-1)^t), and the modem's four carriers of it are nought; w's words are a sum of a constant and waves of period
    2, 3, 5 (test above)."""
    sums = {(15 + b + c) % DAY for b in CARRIER_FREQUENCIES[3] for c in CARRIER_FREQUENCIES[5]}
    union = {k for ks in CARRIER_FREQUENCIES.values() for k in ks}
    assert sums == set(EXPONENTS) and not sums & union
    rest = {k for k in range(DAY) if math.gcd(k, DAY) in (2, 3, 5, 6, 10, 15) and k not in union}
    assert len(rest) == 14 and len(sums | union | rest) == DAY
    c = T.c_prime()
    for a in ROOTS:
        h = T.bits(c, a)
        assert all(h[t + 15] == -h[t] for t in range(15))
        assert not any(T.modulate(h))                   # the modem's four carriers read nothing of a c' word


@expected_failure("the two spectra share no frequency (c' on the eight units mod 30, w on 0, 15, 10, 20, 6, 12, 18, 24), "
                  "so every map that commutes with the tick, the modem's carriers among them, takes the bits side to "
                  "nought: the modem's four carriers of every c' word are nought; the passage is the reflection s_theta "
                  "at every tick (w^t = (s_theta c')^t), not a filter")
def test_target_the_modulation_carries_the_bits_side_to_the_waves_side() -> None:
    """The reading as a target: the modem's modulation (its steady part and carriers of period 2, 3, 5 summed) of a
    root's thirty bits under c' gives the root's thirty bits under w, on all 240 roots."""
    c, w = T.c_prime(), T.tick_w()
    for a in ROOTS:
        assert T.modulate(T.bits(c, a)) == tuple(Fraction(x) for x in T.bits(w, a))


def test_mixing_lands_on_the_bits_side() -> None:
    """The product p_2 p_3 p_5 of a root's three carriers under w (mixing, as a radio mixes) lies in the span of the c'
    words on every root: its spectrum is the sums of the clocks' frequencies. Nought on the 180 roots that leave a
    carrier dark; on the 60 that light all three it is (1/30) h(v) with v in E8 of norm 60 (h(v) the c' word of v)."""
    norms: Counter = Counter()
    for a in ROOTS:
        v = T.mixed_as_bits(a)                  # x with p_2 p_3 p_5 = h(x), x exact
        assert v is not None
        if any(v):
            v30 = [30 * x for x in v]
            assert all(x.denominator == 1 for x in v30)
            norms[T.norm(v30)] += 1
        else:
            norms[0] += 1
    assert norms == Counter({0: 180, 60: 60})


@expected_failure("the product of a root's three carriers is (1/30) times the c' word of a lattice vector of norm 60; "
                  "a multiple lambda h(b) of a root's word would need 2 lambda^2 = 60/900, lambda = 1/sqrt30, not a "
                  "fraction: mixing the waves does not give a root's bits")
def test_target_mixing_a_roots_carriers_gives_a_roots_bits() -> None:
    """Modulation in the radio sense: for every root that lights all three carriers, the product of its carriers is a
    rational multiple of some root's word under c'."""
    for a in ROOTS:
        v = T.mixed_as_bits(a)
        if v is None or not any(v):
            continue
        assert T.multiple_of_a_root(v) is not None, a


# ---- 8. the two screens ---------------------------------------------------------------------------------------------

def test_each_screen_is_one_fourier_bin_of_its_word() -> None:
    """Run 2737's screen point of a root (its shadow on c''s plane P_1, tick_screen.shadow) is, up to one complex
    factor for all 240 roots, the Fourier bin k = 1 of its c' word; run 2729's layered screen point (w's five-fold
    plane P_(5,1)) is, up to one similarity, the bin k = 6 of its w word (zeta_5 itself; k = 12 is the other plane of
    the clock of five). The screens are the words already demodulated at one frequency."""
    assert T.bin_is_screen_point(T.c_prime(), 1, "tick screen")
    assert T.bin_is_screen_point(T.tick_w(), 6, "layered screen")
    assert not T.bin_is_screen_point(T.tick_w(), 12, "layered screen")


@expected_failure(lambda: "s_theta keeps E8 and E8's shadow on c''s plane P_1 has rank 8, on the layered plane rank 4: "
                  "no element of W(E8) carries one plane onto the other; the principal angles between s_theta P_1 "
                  "and the layered plane are " + T.angles_text())
def test_target_s_theta_carries_the_tick_screen_onto_the_layered_screen() -> None:
    """One screen the other's demodulation through E9's node: s_theta maps c''s screen plane P_1 onto w's five-fold
    plane (principal angles nought)."""
    assert max(T.principal_angles_s_theta_screen_to_layered()) < 1e-9


# ---- 9. CPT ---------------------------------------------------------------------------------------------------------

def test_both_sides_run_backwards_under_an_involution() -> None:
    """Steinberg 1959, Humphreys 3.17-3.19: J c' J = c'^-1 and J_w w J_w = w^-1 with J, J_w involutions of the Weyl
    group (the bipartite halves of E8's tree and of E9's, carried to the tick's order); J_w is one of the raster's
    sixty inverters (run 2718). The half day: c'^15 = -1 (every root to its opposite), w^15 negates two roots."""
    for g, J in ((T.c_prime(), T.reversal(T.c_prime())), (T.tick_w(), T.reversal(T.tick_w()))):
        assert (J @ J == I8).all() and not (J == I8).all()
        ginv = np.linalg.matrix_power(g, DAY - 1)
        assert (J @ g @ J == ginv).all()
    with config.override(tick_element=NINE):
        from physics.modem.screen import raster as raster
        Jw = T.reversal(T.tick_w())
        assert any((Jw == m).all() for m in raster.inverters())
    assert (np.linalg.matrix_power(T.c_prime(), 15) == -I8).all()
    w15 = np.linalg.matrix_power(T.tick_w(), 15)
    assert sum(1 for r in ROOTS if tuple(w15 @ np.array(r)) == tuple(-np.array(r))) == 2


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
