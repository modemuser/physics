"""The photon, the W3-B mix (run 2742): light is the Cartan direction the condensate does not see.

The targets, each a test with its source (written first, seen red; tests/targets.py marks what is not reached):

1. Weinberg 1967; Georgi and Glashow 1974: in the plane of W3 and B the one direction a condensed neutral Higgs root does
   not see is the photon A = sin(theta_W) W3 + cos(theta_W) B, with sin^2 theta_W = 3/8 in E8's trace form, coupling
   as the PDG's charges (e -1, u 2/3, d -1/3, nu 0, W+ +1).
2. The gauge bosons' masses from the condensate, M^2 = (v^2/4) (g^2, -g g'; -g g', g'^2) on (W3, B): one zero
   eigenvalue (the photon), one m_Z^2 = (g^2 + g'^2) v^2/4, m_W^2 = g^2 v^2/4, so m_W = m_Z cos(theta_W) and the
   tree-level rho = 1 (Veltman 1977); the gluons stay massless. m_W/m_Z against the PDG's masses (S043, S044).
3. One Higgs doublet (the PDG's one H, 25): the structure picks the root that condenses.
4. e+ e- -> gamma, Z (PDG): the meeting [E_a, E_-a] = H_a reaches A with amplitude e Q(a) and Z with
   (g/cos theta_W)(T3 - sin^2 theta_W Q), and nothing else. The machine's light today, H_(u2), is 3/8 photon, 5/8 Z.
5. sin^2 theta_W(M_Z) = 0.23122 (PDG 2022 MS-bar, the GUT review's eq. 93.5) from 3/8 by one-loop running with the
   Standard Model's b = (41/10, -19/6, -7) (Georgi, Quinn and Weinberg 1974); the scale where 3/8 holds a target.
6. The photon is massless spin 1 with two helicities, +-1 (Wigner 1939).
7. Q is kept at every vertex with the condensate and at every meeting; C (the conjugate condensate) gives the same
   masses and the same light.

The machine (physics.modem.translation.condensate) names nothing: it reads the tick's carrier spaces on the Cartan, a root that
condenses and the bracket. The names (photon, W3, B, Z, Higgs) are the dictionary's.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.observer import dictionary as D
from physics.observer import properties
from physics.math import e8
from physics.data import pdg, pdg_mc
from physics.math.e8 import Root
from physics.tests.targets import expected_failure, run_module

F = Fraction


def _pdg_charge(mcid: int) -> Fraction:
    return next(s.charge for s in pdg_mc.states() if s.mcid == mcid)


def _neutral_higgs() -> list[Root]:
    """the Higgs doublets' neutral members (the dictionary's Higgs roots with Q = 0)"""
    return [r for r in properties.higgs_roots() if properties.reading(r).charge == 0]


def _charged_higgs() -> list[Root]:
    return [r for r in properties.higgs_roots() if properties.reading(r).charge != 0]


def _w_plus() -> Root:
    from physics.math import kind as particles
    return next(r for r in e8.ROOTS if D.name(r) == "W" and properties.reading(r).charge == 1 and particles.particle(r))


def _plane():
    from physics.modem.translation import condensate as C
    return C.carrier_space(1) + C.carrier_space(2)


def _n2(v) -> Fraction:
    return properties._form(v, v)


# ---------------------------------------------------------------- 1. the massless direction

def test_the_ticks_plane_is_w3_and_b() -> None:
    """the tick w on the Cartan has (x - 1)(x + 1) Phi_3 Phi_5: its fixed line is B's (hypercharge, the steady carrier)
    and its -1 line W3's (weak isospin, the clock of two), so span(W3, B) = ker(w^2 - 1)"""
    from physics.modem.translation import condensate as C
    n = properties.neutral()
    (one,), (two,) = C.carrier_space(1), C.carrier_space(2)
    assert properties.parallel(one, n["B"]) and properties.parallel(two, n["W3"])
    assert [len(C.carrier_space(d)) for d in (1, 2, 3, 5)] == [1, 1, 2, 4]


def test_the_direction_the_condensate_does_not_see_is_the_photon() -> None:
    """Weinberg 1967, Georgi-Glashow 1974: for every neutral Higgs root v the direction h in span(W3, B) with <h, v> = 0
    is unique; it is A, at sin^2 theta_W = 3/8 from W3, and couples as the PDG's charges"""
    from physics.modem.translation import condensate as C
    n, s2 = properties.neutral(), properties.weinberg_angle()
    vs = _neutral_higgs()
    assert len(vs) == 6
    for v in vs:
        hs = C.unseen(v, _plane())
        assert len(hs) == 1
        (h,) = hs
        assert properties.parallel(h, n["photon"])
        assert properties._form(h, n["W3"]) ** 2 / (_n2(h) * _n2(n["W3"])) == s2 == F(3, 8)
        scale = properties._form(h, _w_plus()) / _pdg_charge(24)
        for f, mc in (("u", 2), ("d", 1), ("e", 11), ("nu(e)", 12)):
            assert {properties._form(h, r) / scale for r in properties.fermion_roots(f)} == {_pdg_charge(mc)}, f


def test_the_charged_member_would_leave_the_doublets_mirror() -> None:
    """the condensate's other member (Q = 1) leaves W3 - B: the image of A under the reflection in the W root, which
    swaps each doublet's two members (u with d, nu with e); the charges it gives are the PDG's set, named the other way"""
    from physics.modem.translation import condensate as C
    n = properties.neutral()
    u2 = _w_plus()
    s = lambda x: tuple(F(xi) - properties._form(x, u2) * F(ui) for xi, ui in zip(x, u2))   # the reflection, <u2, u2> = 2
    for v in _charged_higgs():
        (h,) = C.unseen(v, _plane())
        assert properties.parallel(h, tuple(a - b for a, b in zip(n["W3"], n["B"])))
        assert properties.parallel(s(h), n["photon"])
        assert {properties._form(h, r) / properties._form(h, _w_plus()) for r in e8.ROOTS} == \
               {properties._form(n["photon"], r) for r in e8.ROOTS}


def test_no_root_is_parallel_to_the_photon() -> None:
    """|A|^2 / |a|^2 = (4/3)/2 is not a square: no single meeting [E_a, E_-a] = H_a is pure light (run 2275 wrote the
    photon as six meetings)"""
    A = properties.neutral()["photon"]
    assert not [r for r in e8.ROOTS if properties.parallel(r, A)]


# ---------------------------------------------------------------- 2. the masses

def test_the_condensate_gives_the_textbooks_mass_matrix() -> None:
    """on (W3, B), unit-normalised in E8's one form (one coupling, g^2 = 1/|W3|^2 = 2, g'^2 = 1/|B|^2 = 6/5,
    g'^2/g^2 = tan^2 theta_W = 3/5), the condensate's mass matrix is (g^2, -g g'; -g g', g'^2)/4 (|phi| = 1): one zero
    eigenvalue along A, one (g^2 + g'^2)/4 = m_Z^2"""
    from physics.modem.translation import condensate as C
    n = properties.neutral()
    g2, gp2 = 1 / _n2(n["W3"]), 1 / _n2(n["B"])
    assert (g2, gp2) == (2, F(6, 5)) and gp2 / g2 == properties.weinberg_angle() / (1 - properties.weinberg_angle())
    for v in _neutral_higgs():
        M, G = C.cartan_mass_matrix(v, [n["W3"], n["B"]])             # fields along W3 and B, kinetic Gram G
        assert G[0][1] == 0
        m = [[M[i][j] ** 2 / (G[i][i] * G[j][j]) for j in range(2)] for i in range(2)]   # the canonical entries squared
        assert m[0][0] == (g2 / 4) ** 2 and m[1][1] == (gp2 / 4) ** 2 and m[0][1] == g2 * gp2 / 16 and M[0][1] < 0
        assert M[0][0] * M[1][1] - M[0][1] ** 2 == 0 and M[0][0] / G[0][0] + M[1][1] / G[1][1] == (g2 + gp2) / 4


def test_the_w_is_the_z_times_cos_theta_w_rho_is_one() -> None:
    """Veltman 1977: a doublet's condensate gives rho = m_W^2/(m_Z^2 cos^2 theta_W) = 1 at tree level; on the Standard
    Model's twelve generators (the roots in the tick's period-2 and period-3 spaces, the Cartan of periods 1, 2, 3)
    the spectrum is nine massless (eight gluons, the photon), the W pair at g^2/4 = 1/2, the Z at 4/5"""
    from physics.modem.translation import condensate as C
    roots, cartan = C.gauge_roots(), C.gauge_cartan()
    assert len(roots) == 8 and len(cartan) == 4                       # the gluons' six and the W pair; rank 4
    s2 = properties.weinberg_angle()
    for v in _neutral_higgs():
        spec = C.mass_spectrum(v, roots, cartan)
        assert spec == {F(0): 9, F(1, 2): 2, F(4, 5): 1}, spec
        assert F(1, 2) / F(4, 5) == 1 - s2                             # rho = 1


def _full_cartan_spectrum() -> dict:
    from physics.modem.translation import condensate as C
    full = C.gauge_cartan() + C.carrier_space(5)
    return C.mass_spectrum(_neutral_higgs()[0], C.gauge_roots(), full)


@expected_failure(lambda: "with the ring's four Cartan directions light too, the condensed root (6/5 of its |v|^2 = 2 "
                  f"on the ring) gives the spectrum { {str(k): n for k, n in _full_cartan_spectrum().items()} }: the massive neutral direction is v itself, "
                  "m_W^2/m_Z^2 = 1/4, rho = 2/5; rho = 1 needs the ring's directions heavy or unseen by the condensate")
def test_rho_is_one_with_every_cartan_direction_light() -> None:
    """Veltman 1977, PDG (rho_0 = 1 within 1e-3): no neutral boson beyond the Z mixes with it; with all eight Cartan
    directions of E8 as light gauge fields the spectrum keeps m_W^2/m_Z^2 = cos^2 theta_W"""
    spec = _full_cartan_spectrum()
    masses = sorted(m for m in spec if m)
    assert masses[0] / masses[-1] == 1 - properties.weinberg_angle()


@expected_failure("the package's angle is unrun: m_W/m_Z = cos theta_W = sqrt(5/8) = 0.7906 at 3/8, the PDG's "
                  "80.3625/91.1879 = 0.8813 (the running is test 5)")
def test_the_w_over_z_mass_ratio_is_pdgs() -> None:
    """PDG: m_W = 80.3625(77) GeV, m_Z = 91.1879(20) GeV: m_W/m_Z = cos theta_W of the package's own angle"""
    mw, mz = pdg.mass("S043"), pdg.mass("S044")
    r = mw.value / mz.value
    err = r * math.hypot(mw.error_positive / mw.value, mz.error_positive / mz.value)
    assert abs(math.sqrt(1 - properties.weinberg_angle()) - r) < 3 * err


# ---------------------------------------------------------------- 3. which doublet

def _candidates() -> list[Root]:
    """the roots whose condensate breaks the plane once, leaves colour whole, and leaves A massless"""
    from physics.modem.translation import condensate as C
    A = properties.neutral()["photon"]
    out = []
    for r in e8.ROOTS:
        if C.piece_norm(r, 3) == 0 and C.piece_norm(r, 1) and C.piece_norm(r, 2):
            hs = C.unseen(r, _plane())
            if len(hs) == 1 and properties.parallel(hs[0], A):
                out.append(r)
    return out


def test_every_candidate_gives_the_same_light_and_masses() -> None:
    """whichever colourless neutral doublet root condenses (a Higgs one or a lepton-shaped one) the light is A and the
    masses are the same: the photon does not depend on the choice"""
    from physics.modem.translation import condensate as C
    roots, cartan = C.gauge_roots(), C.gauge_cartan()
    cs = _candidates()
    assert set(map(tuple, _neutral_higgs())) <= set(map(tuple, cs))
    assert {tuple(sorted(C.mass_spectrum(r, roots, cartan).items())) for r in cs} == \
           {((F(0), 9), (F(1, 2), 2), (F(4, 5), 1))}


@expected_failure(lambda: f"the structure leaves {len(_candidates())} roots (the neutral members of the colourless "
                  "doublets on the ten pairs of ring places, and their opposites) that condense to the same light; "
                  "nothing picks the PDG's one doublet")
def test_the_structure_picks_one_doublet() -> None:
    """the Standard Model has one Higgs doublet, the PDG one H (25): the roots the structure lets condense are one
    doublet's neutral member and its opposite"""
    assert [s.mcid for s in pdg_mc.states() if s.name == "H"] == [25]
    assert len(_candidates()) == 2


# ---------------------------------------------------------------- 4. the meeting e+ e-

def _unit_shares(a) -> tuple[Fraction, Fraction]:
    """(<a, A>^2/|A|^2, <a, Z>^2/|Z|^2): the squared amplitudes of H_a on the unit A and Z"""
    n = properties.neutral()
    A, Z = n["photon"], tuple(c - s for c, s in zip(n["W3"], [properties.weinberg_angle() * x for x in n["photon"]]))
    return properties._form(a, A) ** 2 / _n2(A), properties._form(a, Z) ** 2 / _n2(Z)


def test_the_meeting_reaches_the_photon_by_charge_and_the_z_by_the_neutral_current() -> None:
    """e+ e- -> gamma*, Z*: [E_a, E_-a] = H_a reaches A with amplitude e Q(a), e^2 = g^2 sin^2 theta_W = 3/4, and Z with
    (g/cos theta_W)(T3 - sin^2 theta_W Q), (g/cos)^2 = 16/5: on every electron and quark root"""
    s2 = properties.weinberg_angle()
    e2, gz2 = 2 * s2, 2 / (1 - s2)
    for f in ("e", "u", "d", "nu(e)"):
        for a in properties.fermion_roots(f):
            x = properties.reading(a)
            pa, pz = _unit_shares(a)
            assert pa == e2 * x.charge ** 2 and pz == gz2 * (x.weak_isospin - s2 * x.charge) ** 2, (f, a)


def _outside(a) -> Fraction:
    """|H_a|^2 left after A, Z and the two neutral gluons"""
    n = properties.neutral()
    pa, pz = _unit_shares(a)
    gl = sum((properties._form(a, n[k]) ** 2 / _n2(n[k]) for k in ("neutral gluon 3", "neutral gluon 8")), F(0))
    return _n2(a) - pa - pz - gl


@expected_failure(lambda: "an electron's meeting H_a leaves " + ", ".join(sorted({str(_outside(a)) for a in
                  properties.fermion_roots("e")})) + " of |a|^2 = 2 on the ring's four Cartan directions (beyond SU(5)): "
                  "a neutral boson the PDG does not list")
def test_e_plus_e_minus_meet_in_the_photon_and_the_z_only() -> None:
    """PDG: e+ e- annihilate through the photon and the Z (no Z', its limits above 4 TeV): H_a of an electron root lies
    in span(A, Z)"""
    assert all(_outside(a) == 0 for a in properties.fermion_roots("e"))


def test_the_machines_light_is_three_eighths_photon_five_eighths_z() -> None:
    """the machine's light today (the W pair +-u2 met, H_(u2) = 2 W3): W3 = sin theta_W A + cos theta_W Z, shares
    3/8 and 5/8, nothing outside the plane; what the condensate does not see of it is its photon part"""
    u2 = _w_plus()
    pa, pz = _unit_shares(u2)
    assert (pa / 2, pz / 2) == (F(3, 8), F(5, 8)) and _outside(u2) == 0


# ---------------------------------------------------------------- 5. the running

def test_the_one_loop_coefficients_are_gqws() -> None:
    """Georgi, Quinn and Weinberg 1974 (SU(5) normalisation, one Higgs doublet, three families): b = (41/10, -19/6, -7),
    counted on E8's roots (modem.translation.unification)"""
    from physics.modem.translation import unification as U
    assert U.coefficients() == (F(41, 10), F(-19, 6), F(-7))


def _sin2_from_measured() -> float:
    from physics.modem.translation import unification as U
    inv_em = float(pdg.review("inverse_alpha_msbar_mz_2022").value)
    inv_s = 1 / float(pdg.review("alpha_s_mz").value)
    return float(U.weak_angle_from_three_meeting_at(inv_em, inv_s)[1])


@expected_failure(lambda: f"3/8 where alpha_s and alpha_em (PDG) say the three couplings meet, run down by one loop "
                  f"with the Standard Model's b: sin^2 theta_W(M_Z) = {_sin2_from_measured():.4f}, the PDG's 0.23122 "
                  "(the couplings do not meet in the Standard Model); the scale from sin^2 alone is a fit")
def test_sin2_theta_w_at_mz_from_three_eighths() -> None:
    """PDG (review 93, eq. 93.5): sin^2 theta_W(M_Z) = 0.23122(4) in MS-bar, from 3/8 at the scale where the couplings
    meet by one-loop running"""
    m = pdg.review("sin2_theta_w_msbar_mz_2022")
    assert abs(_sin2_from_measured() - m.value) < 3 * m.error_positive


# ---------------------------------------------------------------- 6. two helicities

@expected_failure("the machine's light carries a Cartan direction (its polarisation in the algebra) and a move; no "
                  "rotation about the move acts on it yet, so its helicity is not read")
def test_the_photon_has_two_helicities() -> None:
    """Wigner 1939: a massless spin-1 particle has two states, helicity +1 and -1 (the photon's two polarisations)"""
    from physics.modem.translation import condensate as C
    assert sorted(C.helicities(properties.neutral()["photon"])) == [-1, 1]


# ---------------------------------------------------------------- 7. Q kept; C

def test_charge_is_kept_at_every_vertex_with_the_condensate() -> None:
    """the vacuum carries no charge: [E_v, E_a] = N E_(a+v) keeps Q on every root a, and the charge every such vertex
    keeps in the plane is exactly the direction the condensate does not see"""
    from physics.modem.translation import condensate as C
    from physics.math.e8 import bracket
    A = properties.neutral()["photon"]
    for v in _neutral_higgs():
        hits = [a for a in e8.ROOTS if bracket.bracket_of_roots(v, a) is not None]
        assert hits and all(properties.reading(Root(tuple(x + y for x, y in zip(a, v)))).charge == properties.reading(a).charge
                            for a in hits)
        assert C.kept_by_every_vertex(v, _plane()) == C.unseen(v, _plane())
        assert properties.parallel(C.unseen(v, _plane())[0], A)


def test_charge_is_kept_at_every_meeting() -> None:
    """the found meeting (modem.screen.meeting_rule.meet) on all 120 opposite pairs: the charge before (nought) is the charge
    after"""
    from physics.modem.screen import meetings as M, meeting_rule as photon
    from physics.modem.screen import raster as E
    for a in range(len(e8.ROOTS)):
        s1, s2 = photon.meet(M.root_state(a), M.root_state(int(E.NEG[a])))
        assert photon.charge(s1) + photon.charge(s2) == 0


def test_c_the_conjugate_condensate_gives_the_same_masses_and_light() -> None:
    """C: E_-v condensed gives the same spectrum and the same massless direction"""
    from physics.modem.translation import condensate as C
    roots, cartan = C.gauge_roots(), C.gauge_cartan()
    for v in _neutral_higgs():
        w = tuple(-x for x in v)
        assert C.mass_spectrum(w, roots, cartan) == C.mass_spectrum(v, roots, cartan)
        assert properties.parallel(C.unseen(w, _plane())[0], C.unseen(v, _plane())[0])


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
