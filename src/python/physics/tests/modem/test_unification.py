"""Where the three couplings meet: one-loop coefficients counted on E8's roots, run from the hinge (run 2543)."""
from __future__ import annotations

import itertools
import math
from fractions import Fraction

from physics import codata, links, particles
from physics.modem import unification as U
from physics.particles import measured as M


def test_the_normalisation_of_hypercharge_is_counted_on_the_roots() -> None:
    """k = sum T3^2 / sum Y^2 over the 240 roots = 30/50 = 3/5: G_1 = sqrt(3/5) Y, a coupling its length in E8's form."""
    assert U.hypercharge_normalisation() == Fraction(3, 5)


def test_the_light_fields_on_the_roots() -> None:
    """Each family: 15 left-handed roots (Q 6, u^c 3, d^c 3, L 2, e^c 1); the Higgs: two roots, T3 = +-1/2, Y = -1/2."""
    for j in (1, 2, 3, 4):
        names = sorted(p.name for p in U.family(j))
        assert names == sorted(["Q"] * 6 + ["u^c"] * 3 + ["d^c"] * 3 + ["L"] * 2 + ["e^c"]), (j, names)
    h = U.higgs_doublet()
    assert sorted(p.T3 for p in h) == [Fraction(-1, 2), Fraction(1, 2)] and {p.Y for p in h} == {Fraction(-1, 2)}


def test_the_coefficients_from_the_roots_are_the_textbooks() -> None:
    """b_i = sum c(s) Tr G_i^2 over the gluon and W roots, three families of Weyl roots and one complex doublet:
    (41/10, -19/6, -7), for any three of the four families and any Higgs-shaped pair (both places other than k0)."""
    want = (Fraction(41, 10), Fraction(-19, 6), Fraction(-7))
    assert U.coefficients() == want
    pairs = [pl for pl in sorted({p.places for p in particles.of("L")}) if 0 not in pl]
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
    mx = U.mass_at(m, links.convert(M.mass("S044").value, "MeV", "GeV"))
    assert 5e12 < mx < 7e12, mx


def test_owed_the_three_meet_at_one_scale() -> None:
    """OWED (H-139): with the light content the three do not meet. Where alpha_1 = alpha_2, 1/alpha_3 = 4114/109
    against 4638/109: a miss of 524/109 = 4.81 in 1/alpha. The other two meetings at 120/23 and 488/111 turns."""
    assert U.miss_at(U.meeting(1, 2), 3) == Fraction(-524, 109)
    assert U.meeting(2, 3).turns == Fraction(120, 23) and U.meeting(1, 3).turns == Fraction(488, 111)
    m4 = U.meeting(1, 2, families=(1, 2, 3, 4))
    assert m4.turns == Fraction(432, 109), "a whole family shifts all three slopes alike"


def test_owed_alpha_s_from_the_meeting_is_the_hinges() -> None:
    """OWED: alpha_3(M_Z) from the alpha_1 = alpha_2 meeting: 1/alpha_3 = 4638/109 - 7 (432/109) = 1614/109 = 14.81,
    against the hinge's 10. (No measured alpha_s(M_Z) in particles.measured to compare with.)"""
    assert U.predicted_inverse_coupling(U.meeting(1, 2), 3) == Fraction(1614, 109)
    assert U.hinge_inverse_couplings()[2] == 10


def test_owed_sin2_from_the_hinges_alpha_em_and_alpha_s_is_the_hinges() -> None:
    """OWED: with all three meeting, alpha_em = 1/128 and alpha_s = 1/10 give t = 304/67 and
    sin^2 = 2753/12864 = 0.2140, against the hinge's 15/64 = 0.2344."""
    t, s2 = U.weak_angle_from_three_meeting()
    assert (t, s2) == (Fraction(304, 67), Fraction(2753, 12864))


def test_owed_the_proton_outlives_the_measured_limit() -> None:
    """OWED (H-140): tau ~ M_X^4/(alpha_X^2 m_p^5) with the X roots at the alpha_1 = alpha_2 meeting: about 7e22 years,
    below the PDG's mode-independent limit (S016T, > 9e29 years) by about seven orders. The X roots there are
    excluded; at the alpha_2 = alpha_3 meeting (about 1.6e16 GeV) the estimate clears it."""
    limit = M.value("S016T")
    assert limit.is_limit and limit.unit == "years"
    m_z, m_p = (links.convert(M.mass(i).value, "MeV", "GeV") for i in ("S044", "S016"))
    hbar = links.convert(codata.value("reduced Planck constant in eV s")[0], "eV", "GeV")    # GeV s
    m12 = U.meeting(1, 2)
    tau = U.proton_lifetime_years(U.mass_at(m12, m_z), m12.inverse_coupling, m_p, hbar)
    assert 1e22 < tau < 1e24, tau
    assert 6 < math.log10(limit.value / tau) < 8, limit.value / tau
    m23 = U.meeting(2, 3)
    assert U.proton_lifetime_years(U.mass_at(m23, m_z), m23.inverse_coupling, m_p, hbar) > limit.value


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
