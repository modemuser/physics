"""How closely the icosian counts reach a phase (run 2714): the published theorems on integer points of quaternion
orders in SU(2), and the best single-ion clock, as targets for the package's own ring (physics.math.e8.icosian).

The points: S(m), every icosian of norm m (m = pi^l, pi a prime of Z[phi]), read on the screen half (the Galois half
where Phi acts as phi) and normalised, x~ = sigma_1(x)/sqrt(sigma_1(m)), a point of SU(2) = S^3 (PU(2) after +-).
The letters: the event of two, 1 + u (u a unit of trace zero), of norm 2 (q = N(2) = 4); and Parzanchevski and
Sarnak's icosahedral golden gate T60 = (2 + phi) i + j + k, of norm 7 + 5 phi (q = 59).

Targets (each a test that states it):
  PS (1.1)     Parzanchevski and Sarnak, Adv. Math. 327, 869 (2018), doi:10.1016/j.aim.2017.06.022: the circuits
               c0 T c1 ... T ct of the golden gates are distinct elements, N(t) = |C|^2 (|C| - 1)^(t - 1)
  Ramanujan    LPS, Comm. Pure Appl. Math. 39, S149 (1986) and 40, 401 (1987); PS section 3 (Deligne, [HT01]): the
               Hecke operator of the q + 1 classes of norm pi has eigenvalue q + 1 on the constants and at most
               2 sqrt(q) in size on every other harmonic
  PS (3.9)     almost all balls of volume mu(B) with mu(B) |S| / d((m)) large hold a point: the almost-covering
               volume exponent is -1, a radius ~ |S|^(-1/3)
  PS Cor. 3.2  every ball of radius 2 r, mu(B_r) > W, holds a point (W the spectral norm, bounded by Ramanujan)
  PS sec. 3    a length l = log_q(number of points), so l ~ 3 log_q(1/eps) for almost every target
  Brewer 2019  Phys. Rev. Lett. 123, 033201: the 27Al+ clock's systematic uncertainty 9.4e-19 (physics.data.clocks)
"""
from __future__ import annotations

import math

import numpy as np

from physics import config
from physics.math.e8 import reach
from physics.tests.targets import expected_failure, run_module

LEVELS = range(2, 7)           # l = 2 .. 6 letters of the event of two (|S(2^6)| = 655 320 icosians)


def test_target_PS_1_1_the_golden_gates_lie_in_the_ring_and_their_circuits_are_distinct() -> None:
    """PS (1.1): with C the 60 units of the ring modulo +-1 and T60 = (2 + phi) i + j + k, an icosian of norm 7 + 5 phi
    (prime, N = 59), the circuits c0 T c1 T ... T ct (interior c_j != 1) are N(t) = |C|^2 (|C| - 1)^(t - 1) distinct
    elements of PU(2), t = 1, 2 (3600 and 212 400); the frame (1, i, j, k) is one of the package's units in which
    (1 + i + j + k)/2 and (i + j/phi + phi k)/2 are units, as in the paper's icosians."""
    ring, frame = reach.ring(), reach.frame()
    T = reach.golden_gate()
    assert ring.norm(T) == (7, 5) and ring.trace_norm(T)[0] == (0, 0)
    assert 7 * 7 + 7 * 5 - 5 * 5 == 59
    units = reach.units()
    one, i, j, k = (np.array(v) for v in frame)
    h1, h2 = one + i + j + k, i + reach.zphi(-1, 1, tuple(j)) + reach.zphi(0, 1, tuple(k))     # 1/phi = phi - 1
    assert (h1 % 2 == 0).all() and (h2 % 2 == 0).all()
    assert tuple(int(c) for c in h1 // 2) in set(units) and tuple(int(c) for c in h2 // 2) in set(units)
    assert ring.mul(tuple(i), tuple(j)) == tuple(k) and ring.mul(tuple(i), tuple(i)) == tuple(-one)
    C = len(units) // 2
    for t in (1, 2):
        assert reach.golden_circuits(t) == C ** 2 * (C - 1) ** (t - 1)


def test_target_ramanujan_the_hecke_eigenvalues_are_at_most_two_root_q() -> None:
    """LPS 1986/87, PS section 3: on the harmonics of degree d of SU(2) invariant under the 120 units, the Hecke operator
    of the q + 1 classes of elements of norm pi has eigenvalue q + 1 at d = 0 and |mu_d| <= 2 sqrt(q) for every
    d >= 1 (here d <= 60): q = 4 (the event of two) and q = 59 (T60). The first invariant degrees are 12, 20, 24, 30."""
    for letters, q in ((reach.event_of_two_letters(), 4), (reach.golden_letters(), 59)):
        assert len(letters) == q + 1
        mus = {d: reach.hecke_eigenvalues(letters, d) for d in range(0, 61)}
        assert np.allclose(mus[0], [q + 1], atol=1e-9)
        assert [d for d in range(1, 31) if len(mus[d])] == [12, 20, 24, 30]
        assert all(abs(m) <= 2 * math.sqrt(q) + 1e-9 for d in range(1, 61) for m in mus[d])


@expected_failure("predicted before computing and failed (run 2714): mu(B_1/2) |S~| = 0.25, 0.30, 0.31, 0.34, 0.36 "
                  "over l = 2 .. 6, below 0.3 at l = 2 and still rising, so the slope is -0.94, not -1 within 0.05; "
                  "the theorem itself allows the divisor factor l + 1 (next test)")
def test_target_PS_3_9_the_points_almost_cover_at_the_optimal_volume() -> None:
    """PS (3.9), Proposition 3.1, read without its divisor factor (the prediction of run 2714): the points of S(2^l) almost cover PU(2) at the optimal volume: the ball holding the
    median random target has mu(B_1/2) |S~| bounded (between 0.3 and 3; Poisson's would be ln 2) and the slope of
    log mu(B_1/2) against log |S~| over l = 2 .. 6 is -1 within 0.05 (a radius falling as |S~|^(-1/3))."""
    n, v = [], []
    for l in LEVELS:
        r = reach.distances(l, reach.random_targets())
        n.append(reach.points_in_pu2(l))
        v.append(reach.haar_volume(float(np.median(r))))
    prod = [a * b for a, b in zip(n, v)]
    assert all(0.3 < p < 3 for p in prod), prod
    slope = np.polyfit(np.log(n), np.log(v), 1)[0]
    assert abs(slope + 1) < 0.05, slope


@expected_failure("written after the median's miss, failed on its first run (run 2714): at s = 9/10 the values are 0.215, "
                  "0.211, 0.239, 0.208, 0.181 over l = 2 .. 6, bounded and falling overall but up 13 per cent at l = 4, "
                  "beyond the 5 per cent allowed for the sample of 1000 targets")
def test_target_PS_3_9_with_its_divisor_factor_almost_all_targets_are_reached() -> None:
    """PS (3.9) as printed: almost all balls of volume mu(B) with mu(B) |S(m)| / d((m)) -> infinity hold a point
    (d((m)) = l + 1 divisors of 2^l). So for every share s of the targets, the volume v_s within which that share is
    reached obeys v_s |S~| / (l + 1) = O(1): over l = 2 .. 6 it does not grow (each level at most the one before, with
    a 5 per cent allowance for the sample), for s = 1/2 and s = 9/10."""
    for s in (0.5, 0.9):
        vals = []
        for l in LEVELS:
            r = reach.distances(l, reach.random_targets())
            vals.append(reach.haar_volume(float(np.quantile(r, s))) * reach.points_in_pu2(l) / (l + 1))
        assert all(b <= 1.05 * a for a, b in zip(vals, vals[1:])), (s, vals)


def test_target_PS_corollary_3_2_every_ball_of_twice_the_spectral_radius_holds_a_point() -> None:
    """PS Corollary 3.2 with Ramanujan's bound W <= |units| d((m)) N((m))^(1/2) / |S(m)|: with mu(B_r) = W, every
    target (random ones, and the neighbourhoods of the units, where points are repelled) lies within 2 r of a point."""
    for l in LEVELS:
        W = reach.ramanujan_w(l)
        rW = reach.haar_radius(W)
        worst = max(reach.distances(l, reach.random_targets()).max(), reach.distances(l, reach.unit_targets()).max())
        assert worst <= 2 * rW, (l, worst, 2 * rW)


def test_target_PS_the_length_is_three_log_q_of_one_over_eps() -> None:
    """PS section 3: the number of points of length <= L grows as q^L and almost all balls of volume V with V q^L / L
    large hold one, so the length reaching almost every target to eps is l(eps) = 3 log_q(1/eps) (1 + o(1)): with the
    measured median constant, l(eps)/(3 log_4(1/eps)) is within 5 per cent of 1 at eps = 1e-18 of a turn, and the
    law l(eps) reproduces the measured median at l = 2 .. 6 to one letter."""
    c = reach.median_constant()
    eps = reach.turn() * 1e-18
    l = reach.letters_needed(eps, c)
    assert abs(l / (3 * math.log(1 / eps, 4)) - 1) < 0.05, l
    for lv in LEVELS:
        med = float(np.median(reach.distances(lv, reach.random_targets())))
        assert abs(reach.letters_needed(med, c) - lv) <= 1


def test_a_phase_is_reached_at_the_same_exponent() -> None:
    """The package's own phases (targets cos theta + i sin theta, i a unit of the ring): the median distance falls with
    the same volume exponent -1 (within 0.1) as for random targets."""
    n, v = [], []
    for l in LEVELS:
        r = reach.distances(l, reach.phase_targets())
        n.append(reach.points_in_pu2(l))
        v.append(reach.haar_volume(float(np.median(r))))
    slope = np.polyfit(np.log(n), np.log(v), 1)[0]
    assert abs(slope + 1) < 0.1, slope


@expected_failure("predicted before computing and failed (run 2714): the ratio is 6.4 at l = 1 and 7.0 to 7.4 after; "
                  "the prediction forgot that the units' own simple-root coordinates reach 6 (the highest root)")
def test_the_counts_grow_as_the_square_root_of_the_norm() -> None:
    """The size of the counts: the E8 coordinates of S(2^l) are whole numbers of size 2^(l/2) (|sigma_1(x)| =
    |sigma_2(x)| = 2^(l/2), 2 being rational); max |coordinate| / 2^(l/2) stays between 1 and 4 for l = 1 .. 6, and the
    counts are |S(2^l)| = 120 (4^(l+1) - 1)/3."""
    for l in range(1, 7):
        X = reach.shell(l)
        assert len(X) == 120 * (4 ** (l + 1) - 1) // 3
        ratio = np.abs(X).max() / 2 ** (l / 2)
        assert 1 <= ratio <= 4, (l, ratio)


def test_the_counts_are_whole_numbers_of_size_root_of_the_norm_times_the_units_own() -> None:
    """The package's numbers (measured in run 2714, after the prediction above failed): |S(2^l)| = 120 (4^(l+1) - 1)/3,
    and max |E8 coordinate| / 2^(l/2) lies between 6 (the largest simple-root coordinate of a unit, the highest root's)
    and 8 for l = 1 .. 6: the counts grow as the square root of the norm."""
    for l in range(1, 7):
        X = reach.shell(l)
        assert len(X) == 120 * (4 ** (l + 1) - 1) // 3
        assert 6 <= np.abs(X).max() / 2 ** (l / 2) <= 8


@expected_failure("the package fixes no ticks per second: no Setting says how long a tick is (needed: tick_seconds, "
                  "an interpretation; with one letter a tick, nine ticks would do)")
def test_target_brewer_2019_one_ion_in_one_second_reaches_the_aluminium_clock() -> None:
    """Brewer et al. 2019: the 27Al+ clock's fractional systematic uncertainty 9.4e-19. Target: the phase the package's
    counts reach for one ion in one second (as many letters as ticks in a second, the median target) divided by the
    turns of the clock line in that second (nu = c/lambda, lambda ~ 267 nm) is at most the clock's 9.4e-19."""
    from physics.observer import si
    from physics.data import clocks
    frac, lam = clocks.value("al27_systematic"), clocks.value("al27_wavelength")
    nu = si.value("c") / lam
    assert "tick_seconds" in config.SETTINGS, "no ticks per second in the package"
    ticks = int(1.0 / config.get("tick_seconds"))
    eps_turns = reach.reached(ticks, reach.median_constant()) / reach.turn()
    assert eps_turns / nu <= frac


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
