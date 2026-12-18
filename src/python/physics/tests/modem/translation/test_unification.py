"""Where the three couplings meet: one-loop coefficients counted on E8's roots, run from the hinge (run 2543)."""
from __future__ import annotations

import itertools
from fractions import Fraction

from physics.observer import si
from physics.math import kind as particles
from physics.modem.translation import unification as U
from physics.data import pdg as M
from physics.observer import dictionary
from physics.tests.targets import expected_failure, run_module


def test_the_normalisation_of_hypercharge_is_counted_on_the_roots() -> None:
    """k = sum T3^2 / sum Y^2 over the 240 roots = 30/50 = 3/5: G_1 = sqrt(3/5) Y, a coupling its length in E8's form."""
    assert U.hypercharge_normalisation() == Fraction(3, 5)


def test_the_light_fields_on_the_roots() -> None:
    """Each family: 15 left-handed roots (Q 6, u^c 3, d^c 3, L 2, e^c 1); the Higgs: two roots, T3 = +-1/2, Y = -1/2."""
    for j in (1, 2, 3, 4):
        names = sorted(dictionary.name(p) for p in U.family(j))
        assert names == sorted(["Q"] * 6 + ["u^c"] * 3 + ["d^c"] * 3 + ["L"] * 2 + ["e^c"]), (j, names)
    h = U.higgs_doublet()
    assert sorted(p.T3 for p in h) == [Fraction(-1, 2), Fraction(1, 2)] and {p.Y for p in h} == {Fraction(-1, 2)}


def test_the_coefficients_from_the_roots_are_the_textbooks() -> None:
    """b_i = sum c(s) Tr G_i^2 over the gluon and W roots, three families of Weyl roots and one complex doublet:
    (41/10, -19/6, -7), for any three of the four families and any Higgs-shaped pair (both places other than k0)."""
    want = (Fraction(41, 10), Fraction(-19, 6), Fraction(-7))
    assert U.coefficients() == want
    pairs = [pl for pl in sorted({p.places for p in dictionary.of("L")}) if 0 not in pl]
    assert len(pairs) == 6
    for fams in itertools.combinations((1, 2, 3, 4), 3):
        for pl in pairs:
            assert U.coefficients(families=fams, higgs_places=pl) == want, (fams, pl)


def test_the_hinge_couplings() -> None:
    """At the hinge: 1/alpha_2 = 30, 1/alpha_em = 128, so sin^2 = 15/64 and 1/alpha_1 = (3/5)(128 - 30) = 294/5;
    1/alpha_3 = 10."""
    assert U.hinge_inverse_couplings() == (Fraction(294, 5), Fraction(30), Fraction(10))
    assert U.hinge_weak_angle() == Fraction(15, 64)


def test_alpha_one_and_two_meet_at_four_hundred_thirty_two_over_one_hundred_nine_turns() -> None:
    """ln(M_X/M_Z) = 2 pi t, t = (1/alpha_1 - 1/alpha_2)/(b_1 - b_2) = (144/5)/(109/15) = 432/109; there
    1/alpha_X = 4638/109; the X roots' mass M_X = M_Z e^(2 pi 432/109), about 6e12 GeV."""
    m = U.meeting(1, 2)
    assert m.turns == Fraction(432, 109) and m.inverse_coupling == Fraction(4638, 109)
    mx = U.mass_at(m, si.convert(M.mass("S044").value, "MeV", "GeV"))
    assert 5e12 < mx < 7e12, mx


def test_with_the_light_content_the_three_couplings_do_not_meet() -> None:
    """H-139: with the light content the three do not meet. Where alpha_1 = alpha_2, 1/alpha_3 = 4114/109 against
    4638/109: a miss of 524/109 = 4.81 in 1/alpha. The other two meetings at 120/23 and 488/111 turns."""
    assert U.miss_at(U.meeting(1, 2), 3) == Fraction(-524, 109)
    assert U.meeting(2, 3).turns == Fraction(120, 23) and U.meeting(1, 3).turns == Fraction(488, 111)
    m4 = U.meeting(1, 2, families=(1, 2, 3, 4))
    assert m4.turns == Fraction(432, 109), "a whole family shifts all three slopes alike"


def test_alpha_s_from_the_alpha_1_alpha_2_meeting_differs_from_the_hinges() -> None:
    """alpha_3(M_Z) from the alpha_1 = alpha_2 meeting: 1/alpha_3 = 4638/109 - 7 (432/109) = 1614/109 = 14.81,
    against the hinge's 10. (Compared against PDG alpha_s(M_Z) in test_target_alpha_s_at_mz_from_the_alpha_1_alpha_2_meeting.)"""
    assert U.predicted_inverse_coupling(U.meeting(1, 2), 3) == Fraction(1614, 109)
    assert U.hinge_inverse_couplings()[2] == 10


@expected_failure("one-loop running from the alpha_1 = alpha_2 meeting gives 1/alpha_3(M_Z) = 1614/109, so "
                  "alpha_s(M_Z) = 109/1614 = 0.0675, against the PDG's 0.1180(9) (56 sigmas below)")
def test_target_alpha_s_at_mz_from_the_alpha_1_alpha_2_meeting() -> None:
    """Target (PDG 2024, review 9, eq. 9.25; physics.data.pdg row alpha_s_mz): alpha_s(M_Z) from running down from
    the alpha_1 = alpha_2 meeting with the package's one-loop coefficients.
    tolerance: 3 sigma of the PDG error (0.0675 vs 0.1180(9), -56 sigma)."""
    meas = M.review("alpha_s_mz")
    alpha_s = 1 / float(U.predicted_inverse_coupling(U.meeting(1, 2), 3))
    assert abs(alpha_s - meas.value) <= 3 * meas.error_positive, (alpha_s, meas)


def test_sin2_from_the_hinges_alpha_em_and_alpha_s_differs_from_the_hinges() -> None:
    """With all three meeting, alpha_em = 1/128 and alpha_s = 1/10 give t = 304/67 and
    sin^2 = 2753/12864 = 0.2140, against the hinge's 15/64 = 0.2344."""
    t, s2 = U.weak_angle_from_three_meeting()
    assert (t, s2) == (Fraction(304, 67), Fraction(2753, 12864))


def test_the_proton_outlives_the_pdgs_limit_where_alpha_2_and_alpha_3_meet() -> None:
    """Target (PDG, S016T, mode-independent lower limit > 9e29 years), reached: tau ~ M_X^4/(alpha_X^2 m_p^5) with the
    X roots at the alpha_2 = alpha_3 meeting (about 1.6e16 GeV) lies above the limit (row proton_lifetime_x23)."""
    from physics.observer.particles import pdg_views
    x23 = pdg_views.row("proton_lifetime_x23")
    assert x23.is_limit and x23.unit == "years" and x23.pdg == ("S016T",)
    assert x23.within and x23.status == "within limit"


def test_where_alpha_1_and_alpha_2_meet_the_x_roots_give_the_proton_about_ten_to_the_23_years() -> None:
    """H-140, a fact of the package's number: tau ~ M_X^4/(alpha_X^2 m_p^5) with the X roots at the alpha_1 = alpha_2
    meeting (about 6e12 GeV) is about 7e22 years. Its comparison with S016T is the target row proton_lifetime_x12,
    declared a target in the list; its agreement is the expected failure
    observer/particles/test_pdg_views.py::test_target_every_target_row_is_the_pdgs."""
    from physics.observer.particles import pdg_views
    x12 = pdg_views.row("proton_lifetime_x12")
    assert x12.is_limit and x12.unit == "years" and x12.pdg == ("S016T",)
    assert 1e22 < x12.predicted < 1e24, x12.predicted
    assert x12.tolerance.startswith("a target"), x12.tolerance


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
