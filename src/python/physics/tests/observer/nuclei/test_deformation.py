"""A deformation from the package's own pieces and the first 2+ energy of every even-even nuclide (observer.nuclei.deformation,
run 2577). Experiments: each test asserts what holds or, named 'owed', what the package lacks today; a measured target
not reached is an expected failure (tests/targets.py). The bands round the measured comparisons were written after the
run saw them, so that a change shows.

Run:  cd src/python && PYTHONPATH=. python -m physics.tests.observer.nuclei.test_deformation
"""
from __future__ import annotations

import math
import statistics
import sys
from fractions import Fraction

from physics import config
from physics.observer.nuclei import deformation as D
from physics.data import iaea
from physics.observer.nuclei import rotor as R
from physics.tests.targets import expected_failure, run_module

FACTORS = (1.5, 2.0)                       # within a factor of the measured E(2+)


# ---------------------------------------------------------------- regions (the comparison's bins, by A and the layers)

def region(Z: int, N: int) -> str:
    """light: A below 40; closure: a kind at a closure of the chart (X = 0), A from 40; rare earths: A 150 to 190 and
    actinides: A from 222, both with X > 0; between: the rest."""
    A = Z + N
    if A < 40:
        return "light"
    if D.impurity(Z, N) == 0:
        return "closure"
    if 150 <= A < 190:
        return "rare earths"
    if A >= 222:
        return "actinides"
    return "between"


def by_region(candidate: str) -> dict[str, dict]:
    rows = D.table(candidate)
    out = {"all": D.score(rows.values(), FACTORS)}
    names = sorted({region(Z, N) for Z, N in rows})
    for name in names:
        out[name] = D.score([v for k, v in rows.items() if region(*k) == name], FACTORS)
    return out


# ---------------------------------------------------------------- the pieces

def test_the_closure_rule_lifts_one_pair_across() -> None:
    """Holds. x~(n) = x(n) in an open layer; at a closure c, x~(c) = x(c + 2), the impurity of the next layer with one
    pair in it: 8 (s - 2)/s^2 for a layer of s seats."""
    closures = config.get("chart_closures")
    for c, nxt in zip(closures[2:], closures[3:]):
        s = nxt - c
        assert R.layer_impurity(c) == 0
        assert D.lifted_impurity(c) == R.layer_impurity(c + 2)
        assert math.isclose(D.lifted_impurity(c), 8 * (s - 2) / s ** 2)
    for n in (10, 66, 100):
        assert D.lifted_impurity(n) == R.layer_impurity(n)


def test_the_repacked_pile_is_round_when_its_layers_are_closed_and_prolate_between() -> None:
    """Holds. With both kinds at a closure the re-packed pile is the compact pile (no valence pixel to place): its
    quadrupole beyond the compact pile's is nought. With a layer partly filled the valence pixels sit at the poles:
    the pile is prolate (delta, beta > 0) and its open shell's pixels number (s_Z + s_N)/2."""
    for Z, N in ((8, 8), (20, 20), (50, 82), (82, 126)):
        sh = D.shape(Z, N)
        assert sh["valence"] == 0 and sh["delta"] == 0 and sh["beta"] == 0, (Z, N, sh)
    for Z, N in ((68, 98), (92, 146), (64, 92)):
        sh = D.shape(Z, N)
        assert sh["valence"] > 0 and sh["delta"] > 0 and sh["beta"] > 0, (Z, N, sh)
        assert sh["shell"] == (D.open_layer(Z)[1] - D.open_layer(Z)[0] + D.open_layer(N)[1] - D.open_layer(N)[0]) // 2


def test_the_rotor_end_is_the_piles_rigid_rotor() -> None:
    """Holds. At X = 1 (both layers half full) candidates (b) and (c) give the pile's rigid E(2+) = 3 hbar^2/I_pile
    (rotor.rigid_two_plus), and R42 = 10/3; at X = 0 the interpolation gives the vibrator's 2."""
    assert D.r42_interpolated(1) == R.law_ratio("rotor") and D.r42_interpolated(0) == R.law_ratio("vibrator")
    Z, N = 66, 104                                                          # half of 50..82 and of 82..126
    assert D.impurity(Z, N) == 1
    assert math.isclose(D.two_plus(Z, N, "c"), R.rigid_two_plus(Z + N))
    b = D.two_plus(Z, N, "b")
    assert math.isclose(b, R.rigid_two_plus(Z + N), rel_tol=1e-12)


def test_candidates_are_counted() -> None:
    """Holds. Four candidates, each from structure; none carries a constant taken from the data."""
    assert D.CANDIDATES == ("a_rigid", "a_irrotational", "b", "c")


# ---------------------------------------------------------------- against the measured first 2+ (IAEA levels)

def _close(v: float, seen: float, band: float) -> bool:
    return abs(v - seen) <= band


def test_a_rigid_the_repacked_pile_turns_at_the_piles_rigid_rotor() -> None:
    """Candidate a, rigid (a fact of the package). The re-packed pile's rigid rotor is the pile's E_rig to within its
    small deformation everywhere: finite on all 675 even-even nuclides, E(2+) = 0.056 MeV at Pb-208, 0.075 at Er-166,
    0.041 at U-238, R42 = 10/3 throughout. A rigid pile has no closures. The measured E(2+) are the targets of
    candidate (c) below (test_c_gives_...)."""
    rows = D.table("a_rigid")
    assert len(rows) == 675 and all(math.isfinite(r.e_pred) for r in rows.values())
    for k, e in (((82, 126), 0.0560), ((68, 98), 0.0751), ((92, 146), 0.0410)):
        assert _close(rows[k].e_pred, e, 0.0005), (k, rows[k].e_pred)
    assert all(r.r_pred == Fraction(10, 3) or math.isclose(r.r_pred, 10 / 3) for r in rows.values())


def test_a_irrotational_flow_from_the_piles_delta() -> None:
    """Candidate a, irrotational (a fact of the package). The re-packed pile's delta is about 0.15 at mid-shell (Er-166
    0.151, U-238 0.141; beta 0.168 and 0.157), so delta^2 I_perp is about a fortieth of the rigid moment: E(2+) = 3.31
    MeV at Er-166 and 2.06 at U-238, forty to fifty times the rigid rotor's; infinite where both kinds close (59). The
    measured E(2+) are the targets of candidate (c) below (test_c_gives_...)."""
    rows, rigid = D.table("a_irrotational"), D.table("a_rigid")
    assert sum(1 for r in rows.values() if not math.isfinite(r.e_pred)) == 59
    for k, e in (((68, 98), 3.312), ((92, 146), 2.055)):
        assert _close(rows[k].e_pred, e, 0.002), (k, rows[k].e_pred)
        assert 40 < rows[k].e_pred / rigid[k].e_pred < 51, k
    er, u = D.shape(68, 98), D.shape(92, 146)
    assert _close(er["delta"], 0.151, 0.002) and _close(u["delta"], 0.141, 0.002)
    assert _close(er["beta"], 0.168, 0.002) and _close(u["beta"], 0.157, 0.002)


def test_b_is_c_to_within_four_per_cent() -> None:
    """Holds. The irrotational part delta_b^2 = (X~ delta_1)^2 is at most a few hundredths of the share X~, so (b)
    and (c) differ by at most 3.5 per cent at any nuclide: the deformation's size does not enter E(2+) in (b)."""
    b, c = D.table("b"), D.table("c")
    worst = max(abs(math.log(b[k].e_pred / c[k].e_pred)) for k in b if math.isfinite(c[k].e_pred))
    assert 0.03 < worst < 0.04, worst


def test_c_the_impure_share_rotates() -> None:
    """Holds in part (the step for H-119). E(2+) = E_rig(A)/X~ with X~ = x~(Z) x~(N), R42 = 2 + (10/3 - 2) X, no
    constant from the data. Over the 675 even-even nuclides with a measured 2+: rms of ln(E_pred/E_meas) 0.526,
    median -0.047, 57 per cent within a factor 1.5, 82 within 2; Spearman's rho of E_pred against E_meas +0.906.
    By region (within 1.5, within 2): rare earths 0.66, 0.97; between 0.63, 0.87; actinides 0.60, 0.84; closures (with
    the lifted pair) 0.35, 0.65; light 0.37, 0.51. With X > 0 (532): rms 0.466, 63 and 88 per cent. R42: rms 0.454
    over 619 (rare earths 0.250); Spearman +0.727, as run 2572's X."""
    from scipy import stats
    s = by_region("c")
    a = s["all"]
    assert a["n"] == 675 and a["infinite"] == 11
    assert _close(a["rms_log"], 0.526, 0.01) and _close(a["median_log"], -0.047, 0.01)
    assert _close(a["within"][1.5], 0.569, 0.01) and _close(a["within"][2.0], 0.819, 0.01)
    assert s["rare earths"]["within"][2.0] > 0.95 and s["between"]["within"][2.0] > 0.85
    assert _close(s["closure"]["within"][2.0], 0.65, 0.02) and _close(s["light"]["within"][2.0], 0.51, 0.02)
    assert _close(a["r42_rms"], 0.454, 0.01) and _close(s["rare earths"]["r42_rms"], 0.250, 0.01)
    rows = D.table("c")
    fin = [v for v in rows.values() if math.isfinite(v.e_pred)]
    rho = stats.spearmanr([v.e_pred for v in fin], [v.e_meas for v in fin])[0]
    assert _close(rho, 0.906, 0.01), rho
    open_rows = [v for k, v in rows.items() if D.impurity(*k) > 0]
    o = D.score(open_rows, FACTORS)
    assert o["n"] == 532 and _close(o["within"][2.0], 0.880, 0.01) and _close(o["rms_log"], 0.466, 0.01)


LIGHT_AT_SIX = [(2, 6), (4, 6), (6, 4), (6, 6), (6, 8), (6, 10), (6, 12), (6, 14), (8, 6), (10, 6), (12, 6)]


def test_c_reads_the_two_seat_layer_as_closed_and_counts_the_near_closures() -> None:
    """Holds (the package's own numbers). The chart's layer 6 to 8 has two seats: one lifted pair closes it again,
    x~(6) = 0, so (c) gives no E(2+) to the eleven nuclides with a kind at 6 (He-8, Be-10, C-10 to C-20, O-14, Ne-16,
    Mg-18), and to no other. 26 nuclides with a measured 2+ have one kind two from a closure (0 < X <= 1/10). The
    measured E(2+) of these and of the other groups (c) leaves open are the targets below, each within the tighter of
    FACTORS."""
    rows = D.table("c")
    assert sorted(k for k, v in rows.items() if not math.isfinite(v.e_pred)) == LIGHT_AT_SIX
    assert D.lifted_impurity(6) == 0
    assert len([k for k in rows if 0 < D.impurity(*k) <= 0.1]) == 26


def _within(keys: list[tuple[int, int]], factor: float = FACTORS[0]) -> list[tuple[int, int]]:
    """the nuclides among `keys` whose E(2+) from (c) is NOT within `factor` of the measured (infinite counts as out)"""
    rows = D.table("c")
    return [k for k in keys if not (math.isfinite(rows[k].e_pred)
                                    and abs(math.log(rows[k].e_pred / rows[k].e_meas)) <= math.log(factor))]


@expected_failure("the layer 6 to 8 has two seats: one lifted pair closes it again, x~(6) = 0, and the eleven light "
                  "nuclides with a kind at 6 get no E(2+) (run 2577)")
def test_c_gives_the_light_nuclides_with_a_kind_at_six_their_two_plus() -> None:
    """Target (IAEA levels): (c) gives the eleven light nuclides with a kind at 6 their measured first 2+ within a
    factor 1.5."""
    assert _within(LIGHT_AT_SIX) == []


@expected_failure("with one kind two from a closure (0 < X <= 1/10, 26 nuclides) (c) is too high by a median e^0.61 "
                  "= 1.8 (run 2577)")
def test_c_gives_the_nuclides_beside_a_closure_their_two_plus() -> None:
    """Target (IAEA levels): (c) gives every nuclide with one kind two from a closure its measured first 2+ within a
    factor 1.5."""
    rows = D.table("c")
    assert _within([k for k in rows if 0 < D.impurity(*k) <= 0.1]) == []


@expected_failure("(c) is too high on the actinides by a median e^0.35 = 1.4: their layers 82..126 and 126..184 are "
                  "filled below half (X median 0.68) while the measured sit at E_rig x 1.1 (run 2577)")
def test_c_gives_the_actinides_their_two_plus() -> None:
    """Target (IAEA levels): (c) gives every actinide (A from 222, X > 0) its measured first 2+ within a factor 1.5."""
    rows = D.table("c")
    assert _within([k for k in rows if region(*k) == "actinides"]) == []


@expected_failure("the doubly closed come out low: Ca-40 1.55 against 3.90 MeV, Pb-208 2.40 against 4.09, O-16 5.06 "
                  "against 6.92; He-6 and Be-6 come out 14 times too high (run 2577)")
def test_c_gives_the_doubly_closed_and_the_lightest_their_two_plus() -> None:
    """Target (IAEA levels): (c) gives Ca-40, Pb-208, O-16, He-6 and Be-6 their measured first 2+ within a factor
    1.5."""
    assert _within([(20, 20), (82, 126), (8, 8), (2, 4), (4, 2)]) == []


@expected_failure("Zr-96 and Zr-98 come out 4.6 to 5.2 times too low: the textbook subshell at 40 is not a closure of "
                  "the chart (run 2577)")
def test_c_gives_zirconium_96_and_98_their_two_plus() -> None:
    """Target (IAEA levels): (c) gives Zr-96 and Zr-98 their measured first 2+ within a factor 1.5."""
    assert _within([(40, 56), (40, 58)]) == []


def test_owed_r42_at_the_closures_is_below_the_vibrator() -> None:
    """Owed. The interpolation puts every nuclide with a kind at a closure at the vibrator's 2; measured there the
    median is 1.68 (run 2572): the closures' R42 below 2 (Pb-208 1.06, Ca-40 1.35) is a seniority-like spectrum no
    candidate here has."""
    rows = D.table("c")
    at = [v.r_meas for k, v in rows.items() if D.impurity(*k) == 0 and v.r_meas is not None]
    assert all(v.r_pred == 2 for k, v in rows.items() if D.impurity(*k) == 0)
    assert sorted(at)[len(at) // 2] < 1.75


def test_owed_the_light_piles_are_too_coarse_to_deform() -> None:
    """Owed. Mg-24 (R42 3.01, a rotor) re-packs into a pile with no quadrupole beyond the compact one: four valence
    pixels in a shell of six, the axis-first choice is the compact pile's own. The raster's light piles do not carry
    the deformation (CRY-2024 found the same for the most-touching piles)."""
    sh = D.shape(12, 12)
    assert sh["valence"] == 4 and sh["shell"] == 6 and sh["D"] == 0


def test_owed_no_b_e2_or_quadrupole_reader() -> None:
    """Owed. The IAEA files hold B(E2) (iaea_gammas.csv, column b_e2, Weisskopf units) and spectroscopic quadrupole
    moments (iaea_levels.csv, column electric_quadrupole), but data.iaea has no reader for either, so the
    deformation's beta is not compared with them in the package (sims/run2577/lab_notes.md has the comparison done
    outside it, as a guide)."""
    assert not any(hasattr(iaea, n) for n in ("b_e2", "transitions", "gammas", "quadrupole"))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
