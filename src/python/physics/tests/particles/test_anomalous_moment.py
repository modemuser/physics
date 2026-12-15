"""The anomalous magnetic moment on the signed histories (run 2591; physics.particles.anomalous_moment).

The constructions were fixed here and in the run's lab notes before any comparison with Schwinger's alpha/(2 pi): the
line a charged lepton root ticking with the lifted tick; an external field inserted at one tick, as the charge Q or as
the turn J (the screen's turn, or E9's theta); g = g_Dirac x the loop's change of the turn's coupling over the charge's;
the photon either as its Cartan element (keeps the root) or as its twelve roots (six chronon pairs) standing as corners.
Exploring: a match is a guide; misses stay as tests."""
from __future__ import annotations

import math
import sys
from fractions import Fraction
from functools import lru_cache

import numpy as np

from physics import codata
from physics.e8 import INDEX, ROOTS
from physics.light import light_charge
from physics.machine.tick import DAY
from physics.particles import anomalous_moment as A
from physics.particles import feynman


# ------------------------------------------------------------------------------------------------ the constructions

def test_the_dirac_table_gives_g_two() -> None:
    """At zero corners: the walk's Gordon split, sum x x j = 2 S / tan m, is g = 2 (modem.walk_spin, run 2573)."""
    for m in (0.1, 0.3, 0.6):
        assert abs(A.dirac_g(m) - 2) < 10 ** -5


def test_the_lines_are_the_charged_leptons_and_return_after_a_day() -> None:
    """Five right singlets e and ten L of charge -1; each comes back to itself after a day with no corner, sign +1
    (the lifted tick has order 30)."""
    lines = A.lines()
    assert len(lines["e"]) == 5 and len(lines["L"]) == 10
    for a in lines["e"] + lines["L"]:
        assert light_charge(a) == -1
        assert feynman.returns(a, A.photon_corners(), DAY, 0)[DAY, 0] == 1


def test_the_photon_is_six_chronon_pairs_closed_under_the_tick() -> None:
    """Twelve roots, +-chi_1..+-chi_5 and +-u2; the tick maps the set to itself; their Cartan weights give the charge
    on all 240 roots."""
    ph = A.photon_roots()
    assert len(ph) == 12 and len(set(ph)) == 12
    assert {tuple(-x for x in b) for b in ph} == set(ph)
    perm = feynman.tick_perm()
    assert {ROOTS[perm[INDEX[b]]] for b in ph} == set(ph)
    for a in ROOTS:
        assert sum(w * A.inner_frac(b, a) for b, w in A.photon_weights().items()) == light_charge(a)


def test_the_insertion_with_one_is_the_return_times_the_day() -> None:
    """With X = 1 the insertion amplitude is N times feynman's return amplitude, order by order (the matrix power and
    the histories agree)."""
    a = A.lines()["e"][0]
    M = A.photon_corners()
    one = {r: Fraction(1) for r in ROOTS}
    ins = A.insertion(a, M, DAY, 4, one)
    ret = feynman.returns(a, M, DAY, 4)[DAY]
    assert [ins[k] for k in range(5)] == [DAY * int(ret[k]) for k in range(5)]


def test_the_turn_is_the_same_on_every_tick_of_a_line() -> None:
    """The screen's turn of a lepton root is a property of its orbit: -1/10 on every e, -1/8 on five L(-1) and -17/40
    on the other five."""
    perm = feynman.tick_perm()
    for name, js in (("e", {Fraction(-1, 10): 5}), ("L", {Fraction(-1, 8): 5, Fraction(-17, 40): 5})):
        found: dict[Fraction, int] = {}
        for a in A.lines()[name]:
            i, seen = INDEX[a], set()
            for _ in range(DAY):
                seen.add(A.turn(ROOTS[i]))
                i = perm[i]
            assert len(seen) == 1
            j = seen.pop()
            found[j] = found.get(j, 0) + 1
        assert found == js


def test_a_photon_that_keeps_the_root_gives_no_anomaly() -> None:
    """(P1) The Cartan photon multiplies the line by its charge and keeps the root: its corners factor out of both
    insertions, so a = 0 at every order, exactly, for both turns."""
    M = A.cartan_corners()
    for name in ("e", "L"):
        a = A.lines()[name][0]
        for turn in (A.turn, A.theta_turn):
            s = A.anomaly_series(a, M, DAY, 4, turn)
            if s is None:
                continue
            assert all(s[k] == 0 for k in range(1, 5))


# ------------------------------------------------------------------- what was found (written after computing)

@lru_cache(maxsize=None)
def _series(name: str, n_ticks: int, turn, k_max: int = 4) -> list[list[Fraction]]:
    return A.anomaly_by_line(A.photon_corners(), n_ticks, k_max, turn)[name]


def test_odd_orders_vanish_and_one_loop_does_not_depend_on_the_window() -> None:
    """(P2) Every photon root moves the charge by one: odd orders are zero. The one-loop term a_2 is the same for a
    window of an hour, two hours, a day and two days: the loop is a constant, not a rate (prediction 5 failed)."""
    e = A.lines()["e"][0]
    for n in (10, 20, DAY, 2 * DAY):
        s = A.anomaly_series(e, A.photon_corners(), n, 3, A.theta_turn)
        assert s == [0, 0, Fraction(8, 5), 0]
    for n in (DAY, 2 * DAY):
        for turn in (A.turn, A.theta_turn):
            for name in ("e", "L"):
                assert all(s[1] == 0 and s[3] == 0 for s in _series(name, n, turn))


def test_one_loop_with_thetas_turn_is_the_same_for_every_family() -> None:
    """With E9's theta as the turn, a_2 = 8/5 on all five e and -18/5 on all ten L(-1): the one-loop moment is the
    same for every family, as Schwinger's term is the same for the electron and the muon. With the screen's turn it is
    not: 17, 9, 17, 11, 11 on the five e."""
    for n in (DAY, 2 * DAY):
        assert [s[2] for s in _series("e", n, A.theta_turn)] == [Fraction(8, 5)] * 5
        assert [s[2] for s in _series("L", n, A.theta_turn)] == [Fraction(-18, 5)] * 10
        assert [s[2] for s in _series("e", n, A.turn)] == [17, 9, 17, 11, 11]


def test_two_loops() -> None:
    """a_4 with theta's turn on the five e: -196/25, -227/50, -17/50, -246/25, -296/25, the same over one, two and four
    days (converged), all negative; on L(-1) it grows by -72 a day (a rate); with the screen's turn on e it changes
    with the window too."""
    e4 = [Fraction(-196, 25), Fraction(-227, 50), Fraction(-17, 50), Fraction(-246, 25), Fraction(-296, 25)]
    for n in (DAY, 2 * DAY):
        assert [s[4] for s in _series("e", n, A.theta_turn)] == e4
    assert A.anomaly_series(A.lines()["e"][0], A.photon_corners(), 4 * DAY, 4, A.theta_turn)[4] == e4[0]
    L = A.lines()["L"][0]
    l4 = [A.anomaly_series(L, A.photon_corners(), n * DAY, 4, A.theta_turn)[4] for n in (1, 2, 3, 4)]
    assert [b - a for a, b in zip(l4, l4[1:])] == [-72] * 3
    assert _series("e", DAY, A.turn)[0][4] != _series("e", 2 * DAY, A.turn)[0][4]


def test_against_schwinger_a_miss_by_ten() -> None:
    """With alpha = g_c^2 the one-loop coefficient is 8/5 (theta's turn, e) against Schwinger's 1/(2 pi): 16 pi/5 =
    10.05 times too large; the screen's turn (mean 13 over the five e) 82 times. The 8/5 is rational: the sum over a
    finite day supplies no pi. Through two loops, with the measured alpha (CODATA 2022), a_e comes out 9.52 to 10.05
    times the measured anomaly (9.47 to 10.00 times the muon's); with the hinge's alpha = 1/128, 10.16 to 10.76 times."""
    assert math.isclose(float(Fraction(8, 5)) * 2 * math.pi, 10.05, abs_tol=10 ** -2)
    assert math.isclose(np.mean([float(s[2]) for s in _series("e", DAY, A.turn)]) * 2 * math.pi, 81.7, abs_tol=10 ** -1)
    alpha = codata.value("fine-structure constant")[0]
    a_e = codata.value("electron mag. mom. anomaly")[0]
    from physics.modem.tick_laws import fine_structure
    hinge = float(fine_structure(Fraction(-1, 4)))
    ratios = [A.anomaly(alpha, s) / a_e for s in _series("e", DAY, A.theta_turn)]
    assert all(9.52 < r < 10.06 for r in ratios)
    ratios_h = [A.anomaly(hinge, s) / a_e for s in _series("e", DAY, A.theta_turn)]
    assert all(10.15 < r < 10.77 for r in ratios_h)
    a_mu = codata.value("muon mag. mom. anomaly")[0]
    assert all(9.47 < A.anomaly(alpha, s) / a_mu < 10.0 for s in _series("e", DAY, A.theta_turn))


def test_against_petermann_the_sign_holds() -> None:
    """The second coefficient, of alpha^2, is -0.328479/pi^2 = -0.033282 (Petermann, Sommerfield 1957, closed form
    197/144 + pi^2/12 - (pi^2/2) ln 2 + (3/4) zeta(3)); the machine's a_4 with theta's turn on e is negative on all five
    families (the sign holds) and 10 to 356 times larger."""
    zeta3 = sum(1 / n ** 3 for n in range(1, 10 ** 5))
    c2 = (Fraction(197, 144) + math.pi ** 2 / 12 - math.pi ** 2 / 2 * math.log(2) + 0.75 * zeta3) / math.pi ** 2
    assert math.isclose(c2, -0.033282, abs_tol=10 ** -6)
    r = [float(s[4]) / c2 for s in _series("e", DAY, A.theta_turn)]
    assert all(x > 0 for x in r) and 10 < min(r) < 11 and 355 < max(r) < 357


def test_what_the_matrix_power_collapses() -> None:
    """Single histories over a day with k corners of the photon's roots, k = 0..6: returning to the electron root
    1, 0, 1740, 0, 548100, 0, 66502800; ending anywhere 1, 120, 3480, 129920, 1753920, 36481536, 304012800 (times the
    day's 30 insertion ticks for the vertex). The matrix power does it in 2 x 30 x (k + 1) products of a 240-vector:
    300 through k = 4."""
    ret, every = A.history_counts(A.lines()["e"][0], DAY, 6)
    assert ret == [1, 0, 1740, 0, 548100, 0, 66502800]
    assert every == [1, 120, 3480, 129920, 1753920, 36481536, 304012800]
    retL, _ = A.history_counts(A.lines()["L"][0], DAY, 6)
    assert retL == [1, 0, 1740, 0, 931770, 0, 219696750]
    assert A.matrix_products(DAY, 4) == 300


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
