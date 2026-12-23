"""Koide's angle for the quarks against the holon's ladder of u (run 2570; physics.observer.particles.quark_angle).

The form sqrt(m_k) = A (1 + r sqrt2 cos(delta + 2 pi k/3)) read off each triple of PDG masses (r = 1 is Q = 2/3), the
candidates computed from the holon's sides of its 240 roots, the hits stated, the chance of a hit counted, the quarks
also run to one scale, and the Higgs guides. A target not reached is an expected failure (tests/targets.py)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.math import alphabet
from physics.data import pdg as M
from physics.observer.particles import quark_angle as K
from physics.tests.targets import expected_failure, run_module


def test_the_form_round_trips() -> None:
    """koide_parameters inverts koide_sqrt: any (r, delta) with delta in [0, pi/3] comes back, whatever the order of
    the three and whatever the common factor A."""
    for r, d in ((1.0, 2 / 9), (1.6, 0.05), (1.2, 0.17), (0.3, 1.0)):
        s = K.koide_sqrt(1.7, r, d)
        for order in ((0, 1, 2), (2, 0, 1), (1, 2, 0), (2, 1, 0)):
            A, r2, d2 = K.koide_parameters([s[i] for i in order])
            assert math.isclose(A, 1.7, rel_tol=1e-12) and math.isclose(r2, r, rel_tol=1e-12), (order, A, r2)
            assert math.isclose(d2, d, abs_tol=1e-12), (order, d2, d)
    assert math.isclose(K.q_of_r(1.0), 2 / 3)


def test_the_holon_ladder_of_u_and_its_side_products() -> None:
    """|u| = |E_e - E_o|/(E_e + E_o) over the 240 roots takes four values, 0, 1/19, 1/5, 1/3, and the side product
    sigma_e sigma_o = E_e E_o/(E_e + E_o)^2 = (1 - u^2)/4 of every root is the ladder's at its |u|: 1/4, 90/361,
    6/25, 2/9."""
    from physics.math import e8
    from physics.modem.screen import reflect
    us = K.holon_u_values()
    assert us == (Fraction(0), Fraction(1, 19), Fraction(1, 5), Fraction(1, 3)), us
    for r in e8.ROOTS:
        ev, od = reflect.sides(r)
        assert K.side_product(abs(Fraction(ev - od, ev + od))) == Fraction(ev * od, (ev + od) ** 2)
    assert [K.side_product(u) for u in us] == [Fraction(1, 4), Fraction(90, 361), Fraction(6, 25), Fraction(2, 9)]


def test_u_is_fixed_by_the_kind_of_root() -> None:
    """A law of the package picks u by kind: every root of a kind has the same sides up to their exchange. Quark
    doublet Q at |u| = 1/19, lepton doublet L at 1/5, the leptoquark gauge roots X at 1/3; every singlet (u^c, d^c,
    e^c and their conjugates), the gluons, the W and the ring at 0. So the leptons' 2/9 is NOT their own doublet's u
    (that would give 6/25): it is the X's."""
    k = K.u_by_kind()
    assert k["Q"] == k["Qbar"] == {Fraction(1, 19)}
    assert k["L"] == k["Lbar"] == {Fraction(1, 5)}
    assert k["X"] == {Fraction(1, 3)}
    for name in ("u^c", "d^c", "e^c", "u", "d", "e", "gluon", "W", "ring"):
        assert k[name] == {Fraction(0)}, name
    law = K.kind_law_delta()
    assert law == {"leptons": Fraction(6, 25), "up": Fraction(90, 361), "down": Fraction(90, 361)}, law


def test_measured_triples() -> None:
    """r and delta of each triple from the PDG table, errors propagated from the PDG errors. The leptons are the
    control: r = 1 within 1e-5, delta = 2/9 within one standard deviation."""
    t = K.triple("leptons")
    assert abs(t.r - 1) < 1e-5 and t.r_err < 1e-5, t
    assert abs(t.delta - 2 / 9) < t.delta_err, t
    for name in K.TRIPLES:
        t = K.triple(name)
        assert 0 <= t.delta <= alphabet.turn() / 6 and t.delta_err > 0 and t.r_err > 0, t
        assert math.isclose(t.Q, (1 + t.r ** 2) / 3, rel_tol=1e-12)


def test_schemes_are_named() -> None:
    """Every quoted mass says its scheme; the quark triples are mixed (2 GeV, m(m), direct top)."""
    for name, ids in K.TRIPLES.items():
        for pid in ids:
            assert pid in K.SCHEME, pid


def test_one_scale_running_keeps_ratios_for_a_common_scale() -> None:
    """The quarks run to one scale at one loop (b0 counted on E8's gluon roots as in the modem's screening, the
    mass's anomalous dimension 6 C_F borrowed). Two common scales above the top give the same ratios; the package's
    own b0 agrees with modem.translation.screening's."""
    from physics.modem.translation import screening
    for nf in range(3, 7):
        assert K.strong_b0(nf) == screening.strong_b0_from_roots(nf), nf
    assert K.mass_exponent_numerator() == 8
    a = K.common_scale_masses(scale=M.mass("Q007").value)
    b = K.common_scale_masses(scale=2 * M.mass("Q007").value)
    for q in ("u", "d", "s", "c", "b"):
        assert math.isclose(a[q] / a["t"], b[q] / b["t"], rel_tol=1e-12), q


def test_target_measured_quarks_run_with_the_measured_strong_coupling() -> None:
    """Target (PDG 2024, review 9, eq. 9.25, data.pdg.review('alpha_s_mz')): a measured mass is taken to another scale
    with the measured alpha_s(M_Z), not with the package's own 1/10 (run 2935)"""
    from physics.observer.particles import quark_colour as C
    mz, pdg = M.mass("S044").value, M.review("alpha_s_mz")
    assert math.isclose(1 / K.inverse_alpha_s(mz, C.thresholds()), pdg.value, rel_tol=1e-12)
    assert C.masses_at(mz) == K.common_scale_masses()
    assert float(1 / C.strong_anchor()[1]) != pdg.value                     # the package's own is still a prediction


def test_candidates_counted() -> None:
    """12 delta candidates (four u, each times 1/3, 1 and 3: the hop, the tick, the ring of nine) and 7 r candidates
    (r^2 = 2p with p = (1 +- u)/2, a hop share equal to a share of the holon)."""
    assert len(K.delta_candidates()) == 12
    assert len(K.r_squared_candidates()) == 7
    assert min(K.r_squared_candidates().values()) == Fraction(2, 3)
    assert max(K.r_squared_candidates().values()) == Fraction(4, 3)


def test_the_hits_at_two_standard_deviations() -> None:
    """The verdict at two standard deviations (errors from the PDG errors only), every triple and both scales: 15
    verdicts. The leptons hit sigma_e sigma_o(1/3) and r = 1 (the control). The waterfall (-s, c, b) at one scale
    had r at r^2 = 1 + 1/19 with the package's own alpha_s = 1/10, before run 2935. The ladder's
    nearest candidates: sigma_e sigma_o(1/3)/3 = 2/27 for the up triple's delta, r(+1/5) (r^2 = 6/5, Q = 11/15, the lepton
    doublet's u) for the down triple's r. The up and down triples on the ladder are the targets
    test_the_quark_angles_come_from_the_ladder and test_the_quark_radii_come_from_the_ladder."""
    v = K.verdicts(n_sigma=2)
    assert len(v) == 15
    assert v["leptons", "quoted"]["delta"] == ["sigma_e sigma_o(1/3)"], v["leptons", "quoted"]
    assert v["leptons", "quoted"]["r"] == ["r(0)"]
    for scale in ("quoted", "common"):
        assert v["up", scale]["nearest_delta"][0] == "sigma_e sigma_o(1/3)/3"
        assert v["down", scale]["nearest_r"][0] == "r(+1/5)"


def _family_triples_hit(what: str) -> dict[str, bool]:
    """for the up and the down triple: does some branch (all roots positive, or the lightest negative) at some scale
    have a ladder candidate for `what` ('delta' or 'r') within two standard deviations"""
    v = K.verdicts(n_sigma=2)
    return {name: any(v[key][what] for key in v if key[0] in (name, "minus_" + name)) for name in ("up", "down")}


@expected_failure("no quark triple's delta is within 2 sigma of a ladder candidate on any branch or scale; nearest, "
                  "the up triple at the quoted scales 2.7 sigma from (2/9)/3 = 2/27, and 114 sigma at one scale "
                  "(runs 2570, 2935)")
def test_the_quark_angles_come_from_the_ladder() -> None:
    """Target (PDG masses): the up triple's and the down triple's Koide angle delta is a candidate of the holon's
    ladder within two standard deviations, on one branch at one scale, as the leptons' is sigma_e sigma_o(1/3)."""
    hit = _family_triples_hit("delta")
    assert hit["up"] and hit["down"], hit


@expected_failure("no up or down r within 2 sigma of the ladder: the down triple's Q is 2.2 sigma from 11/15 "
                  "(r^2 = 6/5) at the quoted scales and 14 sigma at one scale; the waterfall (-s, c, b) is 4 sigma from "
                  "r^2 = 20/19 at one scale (runs 2570, 2935)")
def test_the_quark_radii_come_from_the_ladder() -> None:
    """Target (PDG masses): the up triple's and the down triple's Koide radius r is a candidate of the holon's ladder
    within two standard deviations, on one branch at one scale, as the leptons' is r = 1."""
    hit = _family_triples_hit("r")
    assert hit["up"] and hit["down"], hit


def test_the_earlier_down_fit_is_the_negative_branch() -> None:
    """CRY-1112's (d, s, b) fit, delta = 0.1662 +- 0.0006 with A^2 = 2r^2 = 2.93, is the branch with the down quark's
    root negative: (-d, s, b) gives the same delta and r here; the all-positive branch has delta = 0.110, r = 1.093."""
    t = K.triple("minus_down")
    assert abs(t.delta - 0.1662) < 0.0006 and abs(2 * t.r ** 2 - 2.93) < 0.01, t
    t = K.triple("down")
    assert abs(t.delta - 0.110) < 0.001 and abs(t.r - 1.093) < 0.001, t


def test_no_law_picks_the_x_for_the_leptons() -> None:
    """The leptons' delta = 2/9 sits at u = 1/3, the X roots. Neither the lepton doublet's own law (delta 6/25) nor the
    Dirac pair's (doublet plus singlet on summed sides: u = 1/7, delta 12/49) gives it, and the quark doublets' pairs
    (1/31, 1/33) give angles within 0.001 of 1/4: a fact of the package's laws. The measured leptons sit on 2/9 within
    one PDG error by the day's joined pairs (hand_pairing's test_lepton_rule_against_measured, reached)."""
    assert K.yukawa_pair_u() == {"leptons": Fraction(1, 7), "up": Fraction(1, 31), "down": Fraction(1, 33)}
    x = K.side_product(Fraction(1, 3))
    assert x == Fraction(2, 9)
    laws = (K.kind_law_delta()["leptons"], K.side_product(K.yukawa_pair_u()["leptons"]))
    assert laws == (Fraction(6, 25), Fraction(12, 49)) and x not in laws
    for q in ("up", "down"):
        assert abs(K.side_product(K.yukawa_pair_u()[q]) - Fraction(1, 4)) < Fraction(1, 1000)


def test_chance_is_counted() -> None:
    """The chance that a random delta (uniform on [0, pi/3]) or r (uniform on [0, sqrt2]) falls within the window of
    some candidate at the triple's error."""
    v2 = K.verdicts(n_sigma=2)
    v4 = K.verdicts(n_sigma=4)
    sixth = alphabet.turn() / 6
    n_delta = len(K.delta_candidates())
    n_r = len(K.r_squared_candidates())
    for key, c in v2.items():
        t = c["triple"]
        assert 0 < c["delta_chance"] < 1 and 0 < c["r_chance"] < 1
        assert c["delta_chance"] <= n_delta * 4 * t.delta_err / sixth + 1e-15
        assert c["r_chance"] <= n_r * 4 * t.r_err / math.sqrt(2) + 1e-15
        assert v4[key]["delta_chance"] >= c["delta_chance"]
        assert v4[key]["r_chance"] >= c["r_chance"]
    assert v2["leptons", "quoted"]["delta_chance"] < 1e-3
    assert v2["leptons", "quoted"]["r_chance"] < 1e-3
    assert v2["strange_charm_bottom", "quoted"]["delta_chance"] > 1e-2


def test_third_mass_from_two() -> None:
    """Koide's law with r given, one mass from the other two. r = 1 gives the package's tau (quantum.koide_tau_from),
    0.4 sigma from the PDG's. The waterfall quark triples are the target below."""
    from physics.observer import quantum
    me, mmu = M.mass("S003").value, M.mass("S004").value
    assert math.isclose(K.heaviest_from_two(me, mmu, 1.0), quantum.koide_tau_from(me, mmu), rel_tol=1e-12)
    p = K.koide_predictions()
    assert abs(p["leptons"][2]) < 1


def _waterfall_today() -> str:
    p = K.koide_predictions()
    t_pred, t_meas, t_pull = p["charm_bottom_top"]
    s_pred, s_meas, s_pull = p["minus_strange_charm_bottom"]
    no_b = K.member_from_two(M.mass("Q003").value, M.mass("Q004").value, 1.0, (-1, 1)) is None
    return (f"from PDG (c, b) at Q = 2/3 (r = 1): top is {t_pred / 1e3:.1f} GeV against {t_meas / 1e3:.2f} GeV "
            f"({t_pull:+.1f} sigma), minus-strange is {s_pred:.1f} MeV against {s_meas:.1f} MeV "
            f"({s_pull:+.1f} sigma); (-s, c) gives no real b at Q = 2/3: {no_b}")


@expected_failure(_waterfall_today)
def test_target_koides_rule_predicts_the_waterfall_quark_masses() -> None:
    """Target (PDG, data.pdg quoted quark masses): Koide's Q = 2/3 (r = 1) predicts the top mass from (c, b) and
    the strange mass from (-s, c, b) within three PDG errors (as it predicts the tau from (e, mu) within one)."""
    p = K.koide_predictions()
    assert abs(p["charm_bottom_top"][2]) <= 3 and abs(p["minus_strange_charm_bottom"][2]) <= 3


def test_higgs_guides() -> None:
    """Guides only: v from Fermi's constant (CODATA); m_W^2 + m_Z^2 + m_H^2 = v^2/2 agrees within 1 per cent.
    The Higgs mass targets stand in test_mass_law_guesses.py."""
    from physics.data import codata
    v = K.fermi_vev(codata.value("Fermi coupling constant")[0]) * 1e3      # MeV
    g = K.higgs_guides(v)
    assert abs(g["m_W^2 + m_Z^2 + m_H^2 = v^2/2"]["rel"]) < 0.01


def test_no_single_root_exceeds_the_w_root() -> None:
    """Result: enumerating all thirteen root kinds in K.u_by_kind(), on the root mass law m = 2 sqrt(E_e E_o),
    the W root (m = 30) is the heaviest of all kinds (L has m^2 = 216), so no single root stands above the W.
    The Higgs-to-W mass target stands in test_mass_law_guesses.py::test_target_the_higgs_pair_gives_the_measured_higgs_mass."""
    assert K.root_mass("W") == 30 and K.root_mass("L") ** 2 == 216
    assert max(K.root_mass(k) for k in K.u_by_kind()) == K.root_mass("W")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
