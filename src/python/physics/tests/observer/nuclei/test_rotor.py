"""The measured levels (data.iaea.levels, first_level) and E(4+)/E(2+) of the even-even nuclides against the three
textbook laws and the chart's closures (observer.nuclei.rotor, run 2572). Experiments: each test asserts what holds; a measured
target the package does not reach is an expected failure (rule 14), its reason giving today's distance.

Run:  cd src/python && python -m physics.tests.observer.nuclei.test_rotor
"""
from __future__ import annotations

import sys
from fractions import Fraction

from physics import config
from physics.data import iaea
from physics.observer.nuclei import rotor as R
from physics.tests.targets import expected_failure, run_module


# ---------------------------------------------------------------- the readers

def test_levels_reads_energy_spin_parity_and_order() -> None:
    """Holds. Er-166: the ground state is 0+ at zero; levels come in rising energy, in MeV; the yrast band 2+, 4+, 6+
    is the first of each J-pi (order 1), firm assignments."""
    lv = iaea.levels(68, 98)
    assert lv[0].energy == 0 and lv[0].J == 0 and lv[0].parity == +1 and lv[0].firm
    assert all(a.energy <= b.energy for a, b in zip(lv, lv[1:]))
    yrast = [iaea.first_level(68, 98, J, +1) for J in (2, 4, 6)]
    assert all(lvl is not None and lvl.order == 1 and lvl.firm for lvl in yrast)
    assert 0 < yrast[0].energy < yrast[1].energy < yrast[2].energy < 1      # MeV, a deformed rotor's band
    assert iaea.first_level(68, 98, Fraction(1, 2), +1) is None          # an even-even nuclide has no half-whole level here


def test_ambiguous_spin_parity_is_parsed_as_stated() -> None:
    """Holds. '2+' firm; '(2+)' and '(2)+' tentative, J = 2, parity +; a list of candidates has J = None and keeps a
    parity only when all agree; '+' alone has no J; '1' alone has no parity; 'GE 9/2' and blanks have neither."""
    P = iaea.parse_jp
    assert P("2+") == (Fraction(2), +1, True)
    assert P("(2+)") == (Fraction(2), +1, False)
    assert P("(2)+") == (Fraction(2), +1, False)
    assert P("3/2-") == (Fraction(3, 2), -1, True)
    assert P("2+ 3+") == (None, +1, False)
    assert P("(1 2)+") == (None, +1, False)
    assert P("(3/2 5/2 7/2)+") == (None, +1, False)
    assert P("3/2- (9/2-)") == (None, -1, False)
    assert P("2-&4-") == (None, -1, False)
    assert P("(2+ 3-)") == (None, None, False)
    assert P("+") == (None, +1, False)
    assert P("1") == (Fraction(1), None, True)
    assert P("GE 9/2") == (None, None, False)
    assert P("(3/2 TO 7/2)") == (None, None, False)
    assert P("") == (None, None, False)


def test_shifted_levels_are_left_out_and_tentative_ones_are_optional() -> None:
    """Holds. No level with an unknown offset is read; first_level(firm=True) skips tentative assignments, so its
    energy is never below the default's."""
    import csv
    import os
    shifted, plain = set(), {}
    with open(os.path.join(iaea.DATA, "iaea_levels.csv")) as f_in:
        for r in csv.DictReader(f_in):
            k = (int(r["z"]), int(r["n"]))
            if r["energy_shift"].strip():
                shifted.add(k)
            elif r["energy"].strip():
                plain[k] = plain.get(k, 0) + 1
    for k in sorted(shifted)[::50]:
        assert len(iaea.levels(*k)) == plain.get(k, 0)
    n_both = n_firm_higher = 0
    for (Z, N) in R.even_even():
        a, b = iaea.first_level(Z, N, 2, +1), iaea.first_level(Z, N, 2, +1, firm=True)
        if a and b:
            n_both += 1
            assert b.energy >= a.energy
            n_firm_higher += b.energy > a.energy
    assert n_both > 400 and n_firm_higher > 0


def test_the_levels_readers_are_there() -> None:
    """Holds. The levels reader that run 2571 owed is there."""
    assert all(hasattr(iaea, n) for n in ("levels", "first_level", "parse_jp"))


# ---------------------------------------------------------------- the three laws

def test_the_three_textbook_ratios_from_their_laws() -> None:
    """Holds (the laws). Rigid rotor J(J+1): 10/3; harmonic vibrator, E = phonons x hbar w with J = 2 x phonons on the
    yrast line: 2; gamma-soft rotor tau(tau + 3) with tau = J/2: 5/2."""
    assert R.law_ratio("rotor") == Fraction(10, 3)
    assert R.law_ratio("vibrator") == 2
    assert R.law_ratio("gamma-soft") == Fraction(5, 2)
    assert R.nearest_law(3.29) == "rotor" and R.nearest_law(2.05) == "vibrator" and R.nearest_law(2.48) == "gamma-soft"


# ---------------------------------------------------------------- R42 across the chart

def test_r42_over_the_even_even_nuclides() -> None:
    """Holds (computed). About six hundred even-even nuclides with a 0+ ground state and measured first 2+ and 4+;
    the rotor's 10/3 is the upper edge: almost none above it, and those light or tentative."""
    r = R.r42_table()
    assert 600 <= len(r) <= 650
    assert R.r42(68, 98) is not None and 3.2 < R.r42(68, 98) < R.law_ratio("rotor")
    assert R.r42(82, 126) is not None and R.r42(82, 126) < R.law_ratio("vibrator")
    s = R.r42_summary()
    assert s["n"] == len(r) and len(R.r42_table(firm=True)) > 400
    above = s["above_rotor"]
    assert len(above) <= len(r) // 50
    heavy = [(k, v) for k, v in above if sum(k) > 200]
    assert all(v < R.law_ratio("rotor") * 1.02 for _, v in heavy)      # the actinides pass the rotor by under 2 per cent
    assert all(sum(k) <= 50 for k, v in above if v >= R.law_ratio("rotor") * 1.02)   # the far ones are light
    # two humps: more between 2.2 and 2.4 and between 3.2 and 3.4 than between 2.6 and 3.0 a tenth wide
    def per_tenth(lo, hi):
        return sum(1 for v in r.values() if lo <= v < hi) / ((hi - lo) * 10)
    assert per_tenth(2.2, 2.4) > 2 * per_tenth(2.7, 2.9) and per_tenth(3.2, 3.4) > 2 * per_tenth(2.7, 2.9)


ABOVE_THE_ROTOR = [(92, 148), (94, 150), (94, 152), (104, 152)]


def test_four_actinides_lie_above_the_rotors_ten_thirds() -> None:
    """A fact of the measured table (it was a slip of run 2572's prediction): a rigid rotor's 10/3 is the edge only to
    within two per cent: U-240, Pu-244 (firm), Pu-246 and Rf-256 lie above it, and a J(J+1) law with no stretching
    term cannot give that. The package's R42 there is the target below."""
    heavy = [k for k, v in R.r42_summary()["above_rotor"] if sum(k) > 200]
    assert heavy == ABOVE_THE_ROTOR


def _above_the_rotor_today() -> str:
    from physics.observer.nuclei import deformation as D
    rows = D.table("c")
    return ("the package's R42 = 2 + (4/3) X (deformation (c)) never exceeds 10/3: "
            + ", ".join(f"{k} {rows[k].r_pred:.3f} against {rows[k].r_meas:.3f}" for k in ABOVE_THE_ROTOR))


@expected_failure(_above_the_rotor_today)
def test_target_the_package_gives_the_actinides_above_the_rotor_their_r42() -> None:
    """Target (data.iaea levels): at U-240, Pu-244, Pu-246 and Rf-256 the package's E(4+)/E(2+) (deformation (c))
    is the measured, above the rigid rotor's 10/3, to one per cent."""
    from physics.observer.nuclei import deformation as D
    rows = D.table("c")
    # tolerance: 0.01 (1%), matching R.EDGE_TOL and Pu-244's ~1% IAEA level uncertainty (E(2+) = 44.2 +- 0.4 keV)
    assert all(abs(rows[k].r_pred / rows[k].r_meas - 1) < 0.01 for k in ABOVE_THE_ROTOR)


def test_closure_chains_the_textbook_closures_hold_and_6_and_14_do_not() -> None:
    """Holds and owed. Along a chain the member at a closure of config.chart_closures against its neighbours two
    away: at 8, 20, 28, 50, 82, 126 the closure has the lower R42 in 174 of 187 pairs (CRY-1943's count, the same
    numbers); at the chart's closures 6 and 14 in 15 of 30, chance: the chart's 6 and 14 have no sign in R42, and
    C-12 (Z = N = 6, doubly closed in the chart) has R42 near the rotor."""
    ch = R.closure_chains()
    held = [ch[c] for c in (8, 20, 28, 50, 82, 126)]
    assert sum(a for a, _ in held) == 174 and sum(b for _, b in held) == 187
    miss = [ch[c] for c in (6, 14)]
    assert sum(a for a, _ in miss) == 15 and sum(b for _, b in miss) == 30
    assert R.nearest_law(R.r42(6, 6)) == "rotor"


def test_r42_against_the_charts_closures() -> None:
    """Holds (computed). With a kind at a closure of config.chart_closures the median R42 is below the vibrator's 2;
    with both layers open and at least half impure (x(Z) x(N) >= 1/2) it is near the rotor; R42 rises with the distance
    from the closures (Spearman's rho of R42 against d(Z) + d(N) and against x(Z) x(N), both positive)."""
    st = R.closure_statistics()
    assert st["median_at_closure"] < R.law_ratio("vibrator")
    assert st["median_mid"] > R.law_ratio("gamma-soft")
    assert st["rho_distance"] > 0.5 and st["rho_impurity"] > 0.5
    assert st["near_rotor_at_closure"] <= st["near_rotor"] // 20


def test_the_closures_used_are_the_charts() -> None:
    """Holds. The measure reads the closures from config (the chart's put-in), not a list of its own."""
    cl = config.get("chart_closures")
    assert all(R.closure_distance(c) == 0 for c in cl)
    assert R.closure_distance(cl[-1] + 1) == 1


# ---------------------------------------------------------------- the moment of inertia

def test_the_pile_gives_a_rigid_moment_of_inertia_as_a_guide() -> None:
    """Guide. The pile of the chart (two nucleons a pixel at the A/2 pixels of the raster nearest a centre) with the
    raster's unit u = 3 sqrt5 hbar/(m c) (modem.modulation.tick_laws) gives a rigid moment of inertia I = m sum (x^2 + y^2) and
    E(2+) = 3 hbar^2 / I. Against the measured E(2+) of the nuclides whose R42 is nearest the rotor, measured /
    pile-rigid has median 1.10 and quartiles 0.94, 1.34 (147 nuclides); for the 96 with R42 > 3.2 median 1.03,
    quartiles 0.89, 1.16; Er-166 0.99, U-238 1.01. A guide: a sphere has no collective rotation, and the pile is
    denser than nuclear matter while the measured rotors' I is below the rigid sphere's; the two nearly cancel, and
    why is open."""
    g = R.rigid_guide()
    assert g["n"] > 100
    assert 0 < g["ratio_q1"] <= g["ratio_median"] <= g["ratio_q3"]
    assert g["ratio_q3"] / g["ratio_q1"] < 1.5                   # one scale for the deformed nuclides
    assert 0.9 < g["ratio_median"] < 1.2
    import statistics
    t = R.r42_table()
    v = [iaea.first_level(Z, N, 2, +1).energy / R.rigid_two_plus(Z + N) for (Z, N), r in t.items() if r > 3.2]
    q1, med, q3 = statistics.quantiles(v, n=4)
    assert len(v) > 90 and 0.95 < med < 1.1 and q3 / q1 < 1.35
    assert abs(iaea.first_level(68, 98, 2, +1).energy / R.rigid_two_plus(166) - 1) < 0.02


def test_the_deformation_is_in_the_package() -> None:
    """Holds (owed until run 2577). The share of the pile that rotates is the chart's open-layer impurity: E(2+) =
    E_rig(A)/X~ and R42 = 2 + (4/3)X, in observer.nuclei.deformation (tests/observer/nuclei/test_deformation.py)."""
    from physics.observer.nuclei import deformation
    for Z, N in ((68, 98), (92, 146), (82, 126)):
        X = deformation.impurity(Z, N)
        Xl = deformation.lifted(Z, N)
        assert abs(deformation.two_plus(Z, N, "c") - R.rigid_two_plus(Z + N) / Xl) < 1e-12
        assert deformation.r42(Z, N, "c") == 2 + Fraction(4, 3) * Fraction(X).limit_denominator()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
