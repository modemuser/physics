"""The gluons put in, two ways, on the quarks' Koide angle (run 2579; physics.observer.particles.quark_colour).

(1) The running: the six quarks run with the package's one-loop QCD (b0 = 11 - (2/3) n_f on E8's gluon roots,
gamma0 = 6 C_F, alpha_s = strong_per_day/day read at m_Z) and delta(mu), r(mu) read from 2 GeV to the Planck mass,
all six at one scale and with each heavy quark held at its own mass below it; the crossings of the Dirac table's
angles against the package's own scales. (2) Colour: SU(3)'s invariant ratios on the Dirac table's angle, counted,
at three schemes. A target the package does not reach is a test that states it, marked an expected failure
(rule 14)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.data import codata
from physics.modem.translation import unification as U
from physics.observer.particles import hand_pairing as H
from physics.data import pdg as M
from physics.observer.particles import quark_angle as K
from physics.observer.particles import quark_colour as C
from physics.tests.targets import expected_failure, run_module

QUARK_BRANCHES = ("up", "minus_up", "down", "minus_down")


def test_a_common_factor_leaves_the_angle() -> None:
    """r and delta are functions of the mass ratios: m -> lambda m leaves them for any lambda."""
    for branch in QUARK_BRANCHES:
        ms = C.masses_at(M.mass("S044").value, "common")
        r, d = C.branch_angle(branch, ms)
        for lam in (10 ** -3, 0.37, 10 ** 5):
            r2, d2 = C.branch_angle(branch, {q: lam * m for q, m in ms.items()})
            assert math.isclose(r, r2, rel_tol=1e-12) and math.isclose(d, d2, rel_tol=1e-12), (branch, lam)


def test_the_package_scales() -> None:
    """The package's own scales: the Z mass (its couplings' reading), the thresholds c, b and m_t(m_t), the three
    meetings of the couplings run from the hinge (modem.translation.unification) and the Planck mass (CODATA), lowest first."""
    s = C.package_scales()
    assert list(s.values()) == sorted(s.values()), s
    mz = M.mass("S044").value
    assert s["m_Z"] == mz
    for (i, j) in ((1, 2), (1, 3), (2, 3)):
        assert math.isclose(s[f"alpha_{i} = alpha_{j}"], U.mass_at(U.meeting(i, j), mz), rel_tol=1e-12)
    assert math.isclose(s["Planck"], codata.value("Planck mass energy equivalent in GeV")[0] * M.TO_MEV["GeV"])
    assert 10 ** 15 < s["alpha_1 = alpha_2"] < 10 ** 16 < s["alpha_2 = alpha_3"] < 10 ** 20 < s["Planck"]


def test_all_six_at_one_scale_the_angle_does_not_run() -> None:
    """P1: with all six at one scale, delta(mu) and r(mu) are one pair of numbers from 2 GeV to the Planck mass, the
    one-scale values of run 2570 (QCD's running is the same factor for every flavour)."""
    for branch in QUARK_BRANCHES:
        t = K.triple(branch, "common")
        for mu, r, d in C.curve(branch, "common"):
            assert abs(d - t.delta) < 1e-9 and abs(r - t.r) < 1e-9, (branch, mu, d, t.delta)
        for name, mu in C.package_scales().items():
            r, d = C.angle_at(branch, mu, "common")
            assert abs(d - t.delta) < 1e-9, (branch, name)


def test_held_at_their_own_mass_the_angle_moves_below_the_top_only() -> None:
    """P2: each heavy quark held at its own mass below it: the angle moves between 2 GeV and its heaviest's own mass,
    monotonically, and is the one-scale angle above. Up: 0.0737 at 2 GeV to 0.0610; down: the quoted 0.1096 at
    2 GeV to 0.1048 at m_b(m_b)."""
    own = C.own_masses()
    for branch, heaviest in (("up", "t"), ("minus_up", "t"), ("down", "b"), ("minus_down", "b")):
        t = K.triple(branch, "common")
        pts = C.curve(branch, "decoupled")
        below = [d for mu, r, d in pts if mu < own[heaviest][0]]
        above = [d for mu, r, d in pts if mu >= own[heaviest][0]]
        assert all(a > b for a, b in zip(below, below[1:])), branch
        assert all(abs(d - t.delta) < 1e-9 for d in above), branch
    assert abs(C.angle_at("down", K.LIGHT_SCALE, "decoupled")[1] - K.triple("down", "quoted").delta) < 1e-12
    assert abs(C.angle_at("up", K.LIGHT_SCALE, "decoupled")[1] - 0.07367) < 1e-4


def test_above_the_top_the_running_angle_is_the_one_scale_angle() -> None:
    """Held at their own masses, the six quarks above the top run together: at every scale of the package from m_t(m_t)
    to the Planck mass each branch's angle is its one-scale angle (a fact of the running; whether the running reaches
    the Dirac table's angle is the target below)."""
    for branch in C.BRANCHES:
        one_scale = K.triple(branch, "common").delta
        for name, mu in C.package_scales().items():
            if mu >= C.own_masses()["t"][0]:
                assert math.isclose(C.angle_at(branch, mu, "decoupled")[1], one_scale, rel_tol=10 ** -12), (branch, name)


def _running_today() -> str:
    v = C.run_verdict()
    found = sum(len(h) for (_, _, t), h in v.items() if t != "floor")
    ratios = ", ".join(f"{s} {float(next(iter(H.rule_delta(s)))) / K.triple(s, 'common').delta:.2f}" for s in ("up", "down"))
    return (f"{found} crossings of the Dirac table's angle, the colour-summed angle, a quarter or the leptons' 2/9 in "
            f"either convention from 2 GeV to the Planck mass; above the top the angle is the one-scale angle, the "
            f"Dirac table's angle over it: {ratios}")


@expected_failure(_running_today)
def test_target_the_running_quark_angle_reaches_the_dirac_tables_angle() -> None:
    """Target (PDG, the quark masses run with the package's one-loop QCD; prediction (1) of run 2579): at some scale
    from 2 GeV to the Planck mass, in one of the two conventions, each quark branch's angle crosses its sector's
    Dirac-table angle (546/2209 up, 650/2601 down), its colour-summed angle, a quarter or the leptons' 2/9."""
    v = C.run_verdict()
    assert all(any(v[branch, conv, t] for conv in C.CONVENTIONS for t in C.targets(sector) if t != "floor")
               for branch, sector in C.BRANCHES.items())


def test_the_minus_down_branch_crosses_the_floor_just_below_the_bottom() -> None:
    """P2's guide, and a slip of its prediction: (-d, s, b), held at their own masses, crosses 4/25 (the floor of any
    fused pair) once, at 3.8 GeV, 0.09 e-folds below m_b(m_b). The scale is not chosen by the crossing: the curve ends
    at m_b(m_b) on the one-scale angle, so any crossing falls next to m_b (whether the one-scale angle reaches the floor
    is the target below)."""
    v = C.run_verdict()
    (mu, name, dist), = v["minus_down", "decoupled", "floor"]
    assert K.LIGHT_SCALE < mu < C.own_masses()["b"][0] and name == "m_b" and -0.1 < dist < -0.08, (mu, name, dist)


def _floor_pull(branch: str) -> float:
    t = K.triple(branch, "common")
    return (t.delta - float(C.targets(C.BRANCHES[branch])["floor"])) / t.delta_err


def _floor_today() -> str:
    v = C.run_verdict()
    pulls = ", ".join(f"{b} {_floor_pull(b):+.1f}" for b in QUARK_BRANCHES)
    crossing = ", ".join(f"{b} {d:+.2f} e-folds from {n}" for b in QUARK_BRANCHES
                         for _, n, d in v[b, "decoupled", "floor"]) or "none"
    common = sum(len(v[b, "common", "floor"]) for b in QUARK_BRANCHES)
    return (f"at one scale {common} crossings of the floor 4/25; the one-scale angles in PDG errors from it: {pulls}; "
            f"held at their own masses the crossings are: {crossing}")


@expected_failure(_floor_today)
def test_target_the_one_scale_quark_angle_reaches_the_fused_pairs_floor() -> None:
    """Target (PDG, the quark masses run with the package's one-loop QCD): with all six at one scale, the angle of some
    quark branch reaches 4/25, the floor of a fused pair of roots, within one PDG error, where a pairing of two hands
    can carry it."""
    v = C.run_verdict()
    assert any(v[b, "common", "floor"] or abs(_floor_pull(b)) <= 1 for b in QUARK_BRANCHES)


def test_the_one_loop_spread_is_under_two_thousandths() -> None:
    """The one-scale angle moves by under 0.002 when every conversion to one scale is scaled by (1 +- alpha_s(2 GeV)/pi)
    (the size of the next loop), a fact of the package's running: far below the distance from the one-scale angle to
    the Dirac table's (0.19 up, 0.15 down)."""
    for branch in QUARK_BRANCHES:
        s = C.one_loop_spread(branch)
        assert 0 < s < 0.002, (branch, s)


def test_what_the_running_would_need() -> None:
    """P5: the one-scale angle reaches the Dirac table's angle only if m_2/m_3 grows by a factor 14 (up) or 4.5 (down):
    flavour-blind running gives a factor 1 exactly."""
    k_up = C.needed_factor("up")
    k_down = C.needed_factor("down")
    assert 12 < k_up < 16 and 4 < k_down < 5, (k_up, k_down)
    r, d = C.branch_angle("up", C.scaled_heaviest("up", k_up))
    assert abs(d - float(next(iter(H.rule_delta("up"))))) < 1e-9


def test_pole_masses_of_charm_and_bottom() -> None:
    """P3: c and b at their one-loop pole masses (M = m(m)(1 + C_F alpha_s(m)/pi)), the top's direct mass, u, d, s at
    2 GeV: the angle moves by under 0.01 from the quoted one."""
    pole = C.pole_masses()
    q = {q: M.mass(pid).value for pid, q in K.QUARK.items()}
    assert pole["c"] > q["c"] and pole["b"] > q["b"] and pole["t"] == q["t"]
    for branch in QUARK_BRANCHES:
        d_pole = C.scheme_angle(branch, "pole")[1]
        assert abs(d_pole - K.triple(branch, "quoted").delta) < 0.01, branch


def test_colour_factors_of_su3() -> None:
    """The ratios below one of SU(3)'s invariants 1, T_F = 1/2, C_F = 4/3, C_A = 3, d_A = 8 (counted on E8's colour
    and gluon roots): eight values."""
    inv = C.colour_invariants()
    assert inv == {"1": 1, "T_F": Fraction(1, 2), "C_F": Fraction(4, 3), "C_A": 3, "d_A": 8}, inv
    f = sorted(C.colour_factors().values())
    assert f == sorted({Fraction(1, 2), Fraction(3, 4), Fraction(1, 3), Fraction(1, 8), Fraction(3, 8), Fraction(1, 6),
                        Fraction(1, 16), Fraction(4, 9)}), f
    for sector in ("up", "down"):
        assert len(C.colour_candidates(sector)) == 16, sector


def test_colour_verdict_and_the_count() -> None:
    """(2): every colour candidate against every quark branch at the quoted scales, one scale and the pole masses of c
    and b. Wide window (the larger of 2 PDG errors and the scheme spread): 6 of 12 entries hit, chance gives 1.47, the
    entries are not independent (the minus branches, the schemes). Narrow window (the larger of 2 PDG errors and the
    next loop's size in that scheme): 1 hit, (u, c, t) with pole c and b at 1.1 PDG errors below
    (1/C_A) sigma_e sigma_o(15/61); chance gives 0.20. The one-scale narrow and shared-factor targets are below."""
    v = C.colour_verdict()
    assert len(v) == len(QUARK_BRANCHES) * len(C.SCHEMES)
    for key, e in v.items():
        assert 0 < e["chance"] < 1 and 0 < e["narrow"] <= e["window"], key
    n = C.colour_count()
    assert n["entries"] == len(v) and n["candidates"] == 16
    assert n["hits"] == sum(len(e["hits"]) for e in v.values()) == 16 and n["entries_hit"] == 6
    assert abs(n["expected"] - 1.47) < 0.01
    assert n["narrow_hits"] == n["narrow_entries_hit"] == 1 and abs(n["narrow_expected"] - 0.20) < 0.01
    assert v["up", "pole"]["narrow_hits"] == ["1/C_A x colour sum"]
    assert abs(v["up", "pole"]["nearest"][2] + 1.14) < 0.01
    third_of_colour_sum = float(C.colour_factors()["1/C_A"] * C.targets("up")["colour sum"])
    assert abs(v["up", "pole"]["delta"] - third_of_colour_sum) < C.pole_spread("up")
    assert v["down", "quoted"]["hits"] == ["C_F/C_A x Dirac table", "C_F/C_A x colour sum"]


def _colour_today() -> str:
    v = C.colour_verdict()
    n = C.colour_count()
    best_common = min((abs(v[b, "common"]["nearest"][2]), v[b, "common"]["nearest"][0], b) for b in QUARK_BRANCHES)
    return (f"0 of {n['candidates']} colour candidates hit any quark branch at one scale in the narrow window "
            f"(nearest {best_common[1]} on {best_common[2]} at {best_common[0]:.1f} PDG errors); "
            f"0 shared colour factors hit both up and down in any scheme (wide window: 6 of 12 entries hit, "
            f"chance {n['expected']:.2f}; narrow: 1 hit up/pole, chance {n['narrow_expected']:.2f})")


@expected_failure(_colour_today)
def test_target_a_colour_candidate_hits_at_one_scale_and_both_sectors() -> None:
    """Target (PDG, quark masses run to one scale and compared across schemes): at one scale a colour candidate
    hits a quark branch within max(2 PDG errors, next loop), and some colour factor hits both an up and a down
    branch in one scheme within max(2 PDG errors, scheme spread)."""
    v = C.colour_verdict()
    assert any(v[b, "common"]["narrow_hits"] for b in QUARK_BRANCHES) and any(C.shared_factor().values())


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
