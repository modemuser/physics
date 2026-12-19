"""Tests for physics.modem.modulation: the tick's steady part and three sub-screens (run 2297).
Run: .venv/bin/python -m physics.tests.modem.test_modem
"""
from __future__ import annotations

from fractions import Fraction
import sys

import numpy as np

from physics.modem.screen import feynman
from physics.modem.projection import lens
from physics.modem import modulation
from physics.math import alphabet, kind as particles
from physics.observer import si
from physics.data import codata
from physics.math.e8 import ROOTS
from physics.machine.tick import tick_matrix
from physics.math.e8 import orbits
from physics.modem.day_sums import day_sum
from physics.tests.targets import expected_failure, run_module
from physics.modem.projection.reading_point import reading_point
from physics.observer import dictionary

SLOW: list[str] = []          # carrier days, observer and focus limits: 2 to 6 s, back in the default run (run 2445)


def test_ramanujan_sums() -> None:
    assert [modulation.ramanujan(3, t) for t in range(6)] == [2, -1, -1, 2, -1, -1]
    assert [modulation.ramanujan(5, t) for t in range(6)] == [4, -1, -1, -1, -1, 4]
    assert all(sum(modulation.ramanujan(d, t) for d in modulation.DIVISORS_30) == (30 if t % 30 == 0 else 0) for t in range(60))


def test_ranks() -> None:
    assert [modulation.rank(d) for d in modulation.CARRIERS] == [1, 1, 2, 4]


def test_brightness_adds_to_two_and_steady_is_day_sum() -> None:
    for a in ROOTS:
        b = modulation.brightness(a)
        assert sum(b.values()) == 2
        assert b[1] == Fraction(day_sum(a) ** 2, 30)


def test_period_is_ring_length() -> None:
    length = {r: len(ring) for ring in orbits(tick_matrix()) for r in ring}
    assert all(modulation.period(a) == length[a] for a in ROOTS)


def test_a_carriers_brightness_is_one_integer_quadratic_form() -> None:
    """|P_d a|^2 = a^T F_d a / 30 with F_d = 30 G P_d an integer matrix (run 2445): symmetric, the four add to 30 G, the
    steady one has rank 1 (f^2 / 30); on all 240 roots it equals the norm of the built piece."""
    import numpy as np
    from physics.math.e8 import CARTAN
    F = {d: modulation.form(d) for d in modulation.CARRIERS}
    assert all((F[d] == F[d].T).all() for d in F)
    assert (sum(F.values()) == 30 * np.array(CARTAN)).all()
    assert [int(np.linalg.matrix_rank(F[d])) for d in modulation.CARRIERS] == [1, 1, 2, 4]
    for r in ROOTS:
        for d in modulation.CARRIERS:
            assert modulation.brightness_of(r, d) == modulation.norm(modulation.piece(r, d))


def test_carrier_days_add_up() -> None:
    standing = [p.root for p in particles.all_particles() if dictionary.name(p) in ("L", "Lbar") and p.charge == 0]
    M = feynman.standing_corners(standing)
    perm = feynman.tick()
    total = sum((modulation.carrier_day(M, perm, d) for d in modulation.DIVISORS_30), np.zeros_like(M))
    assert np.array_equal(total, 30 * M)



def test_fisheye_rest_and_edge() -> None:
    """At rest on a carrier (brightness 0) fisheye is 4; at the edge (all norm 2 on that carrier) it is
    4 / (1 + 8 / rank_d)^2 (4/9 at d = 5)."""
    for d in modulation.CARRIERS[1:]:
        rest = next(r for r in ROOTS if modulation.brightness(r)[d] == 0)
        edge = next(r for r in ROOTS if modulation.brightness(r)[d] == 2)
        assert lens.fisheye(rest, d) == 4
        assert lens.fisheye(edge, d) == 4 / (1 + Fraction(8, modulation.rank(d))) ** 2
    assert lens.fisheye(next(r for r in ROOTS if modulation.brightness(r)[5] == 2), 5) == Fraction(4, 9)


def test_observer_limits() -> None:
    standing = [p.root for p in particles.all_particles() if dictionary.name(p) in ("L", "Lbar") and p.charge == 0]
    _c = feynman.standing_amplitudes(standing, 30, 6)
    corners = {h: _c[h] * feynman.corner_matrix([h], True) for h in standing}
    perm = feynman.tick()
    M = sum((m for m in corners.values()), np.zeros((240, 240), dtype=np.int64))
    assert np.allclose(lens.observed_day(corners, perm, lambda h, p: 1.0), 30 * M)
    D1 = modulation.carrier_day(M, perm, 1)
    assert np.allclose(lens.observed_day(corners, perm, lambda h, p: 0.0), D1)
    assert np.allclose(modulation.carrier_day_float(M.astype(float), perm, 5), modulation.carrier_day(M, perm, 5))



def test_lowest_harmonics_are_twice_the_carrier() -> None:
    assert {d: modulation.lowest_harmonic(d) for d in (2, 3, 5)} == {2: 2, 3: 6, 5: 10}


def test_focus_limits() -> None:
    standing = [p.root for p in particles.all_particles() if dictionary.name(p) in ("L", "Lbar") and p.charge == 0]
    M = feynman.standing_corners(standing)
    perm = feynman.tick()
    days = {d: modulation.carrier_day(M, perm, d) for d in modulation.DIVISORS_30}
    m = {2: 2, 3: 6, 5: 10}
    assert np.allclose(lens.focused_day(days, 0.0, m), 30 * M)
    assert np.allclose(lens.focused_day(days, 40.0, m), days[1])



def test_the_observers_masses_are_the_focused_days_singular_values() -> None:
    """run 2300 (CRY-NEW-91): the masses an observer at depth y sees are the singular values of the focused day,
    heaviest first; at the configured depth (observer_depth) by default, and deep in (y = 40) those of the day D_1."""
    standing = [p.root for p in particles.all_particles() if dictionary.name(p) in ("L", "Lbar") and p.charge == 0]
    M = feynman.standing_corners(standing)
    perm = feynman.tick()
    days = {d: modulation.carrier_day(M, perm, d) for d in modulation.DIVISORS_30}
    seen = lens.observer_masses(days)
    assert np.all(np.diff(seen) <= 1e-12) and seen[0] > 0
    assert np.allclose(lens.observer_masses(days, 40.0), np.linalg.svd(days[1].astype(float), compute_uv=False))


def test_the_light_state_is_read_off_the_days_zero_modes() -> None:
    """run 2301 (CRY-NEW-92): light_state reads the day's right and left zero modes exactly (Fractions) and
    c^2 = (w^T D_2 v)^2 / (|w|^2 |v|^2); on D_1 = [[1, 1], [1, 1]], D_2 = diag(2, 0) the zero modes are (1, -1) up to
    scale and c^2 = 1. A day with no single zero mode is refused."""
    v, w, c2 = lens.light_state(np.array([[1, 1], [1, 1]]), np.array([[2, 0], [0, 0]]))
    assert v[0] == -v[1] != 0 and w[0] == -w[1] != 0
    assert c2 == 1
    try:
        lens.light_state(np.eye(2, dtype=np.int64), np.eye(2, dtype=np.int64))
        raise RuntimeError("a day with no zero mode passed")
    except ValueError:
        pass


def test_observer_depth_is_a_given_setting() -> None:
    from physics import config
    s = config.setting("observer_depth")
    assert s.kind == "given" and abs(1 / np.cosh(s.value) ** 2 - 8 / 9) < 1e-12


def test_interval_law_tools() -> None:
    from fractions import Fraction as Fr
    from physics.modem.projection import alpha_omega_from_u, clock, ruler
    c2 = Fr(7, 3)                                                # any c: the law, not a constant
    for u in (Fr(1, 3), Fr(3, 5), Fr(99, 101)):                  # interval = 4 alpha omega = N psi^2
        a, o = alpha_omega_from_u(u)
        assert 1 - u * u == 4 * a * o == clock(u) * ruler(u)
        assert lens.light_mass_squared_from_shares(a, o, c2) == c2 * (1 - u * u) ** 2
    assert abs(lens.light_mass_from_counts(1, 2, c2) - lens.light_mass(Fr(1, 3), c2)) < 1e-12


def test_zero_modes_in_the_one_label_set() -> None:
    """Runs 2310, 2314 (the lifted tick, amplitudes it carries): the charge -1 leptons (10 L + 5 e) as one table.
    With the ring's roots standing (alone or with the neutral L, Lbar) the table has full rank (under the unlifted tick
    run 2310 found one zero mode with both); run 2315: that rank comes from the ring's family hops (L to L, e to e at
    another place), not from masses: the ring alone gives the e x L block nothing. With the neutral L, Lbar alone: five
    zero modes on each side (the five L without an e), which no carrier lifts."""
    from physics.math import kind as P
    from physics.math.e8 import INDEX
    ps = P.all_particles()
    S = [INDEX[p.root] for p in ps if (dictionary.name(p) == "L" and p.charge == -1) or dictionary.name(p) == "e"]
    perm = feynman.tick()
    higgs = [p.root for p in ps if dictionary.name(p) in ("L", "Lbar") and p.charge == 0]
    ring = [p.root for p in ps if dictionary.name(p) == "ring"]
    for standing in (ring, higgs + ring):
        M = feynman.standing_corners(standing)
        z = lens.zero_modes({d: modulation.carrier_day(M, perm, d)[np.ix_(S, S)] for d in (1, 2, 3, 5)})
        assert (z["rank"], z["left"], z["right"]) == (15, 0, 0)
    M = feynman.standing_corners(higgs)
    z = lens.zero_modes({d: modulation.carrier_day(M, perm, d)[np.ix_(S, S)] for d in (1, 2, 3, 5)})
    assert (z["rank"], z["left"], z["right"]) == (10, 5, 5)
    assert all(np.allclose(s, 0) for s in z["lift"].values())


def test_the_nexus_fisheye_centred_on_the_aim() -> None:
    """Run 2312: the fish-eye centred on an aim is 4 at the aim and the plain fish-eye without one."""
    from physics.observer.particles import masses as MS
    from physics.modem.projection import lens as LN
    H = MS.standing_higgs()
    assert LN.fisheye_at(H[0], 5, H[0]) == 4 and LN.fisheye_at(H[0], 5, None) == LN.fisheye(H[0], 5)


def test_the_nexus_with_the_lifted_tick() -> None:
    """Run 2313: with the tick lifted to the signs and the amplitudes it carries, aims one ring step apart give the
    same masses with signed corners, and aimed at a neutral L the two lightest electron states sit on the aimed places."""
    from physics.math.e8 import INDEX
    from physics.observer.particles import masses as MS
    from physics.modem.projection import lens as LN
    S = feynman.signed_tick(30)
    H = MS.standing_higgs()
    c = feynman.standing_amplitudes(H, 30, 6)
    corners = {h: (c[h] * feynman.corner_matrix([h], True)).astype(float) for h in H}
    e = MS.select(lambda p: dictionary.name(p) == "e")
    L = MS.select(lambda p: dictionary.name(p) == "L" and p.charge == -1)
    place = [p.places[0] for p in e]
    h0 = [h for h in H if dictionary.name(particles.particle(h)) == "L"][0]
    h1 = ROOTS[int(np.flatnonzero(np.linalg.matrix_power(S, 6)[:, INDEX[h0]])[0])]
    out = []
    for h in (h0, h1):
        U, s, _ = np.linalg.svd(MS.block(LN.observed_day(corners, S, LN.aimed(h, (5,))), e, L))
        out.append(s)
        assert {place[int(np.argmax(abs(U[:, i])))] for i in (3, 4)} == set(particles.particle(h).places)
    assert np.allclose(out[0], out[1])


def test_the_fine_structure_constant_through_the_modem() -> None:
    """runs 2372, 2373: alpha_em = alpha_W sin^2 theta_W with sin^2 theta_W = alpha omega and alpha_W = 1/30 is
    (1 - u^2)/120 = cos^2 theta/120 = 1/(120 cosh^2 phi); the hinge u = -1/4 gives 1/128, the thirds 1/135, u = 0 gives
    1/120, and hinge_of_fine_structure inverts alpha_em(u). Measured read-back (CRY-NEW-158): the MS-bar 1/alpha(M_Z)
    of the 2022 edition (PDG 2024 GUT review, (93.4)) and CODATA alpha(0) sit at u^2 = 0.062141 and 0.124318. Target
    for 1/alpha(M_Z) and 1/alpha(0) lives in tests/modem/projection/test_reading_point.py."""
    import math
    from fractions import Fraction as F
    from physics.modem import projection as P
    assert P.weak_mixing(reading_point()) == F(15, 64) and P.weak_coupling() == F(1, 30) and P.body() == 120
    assert P.fine_structure(reading_point()) == F(1, 128)
    assert P.fine_structure(F(-1, 3)) == F(1, 135) and P.weak_mixing(F(-1, 3)) == F(2, 9)
    assert 1 / P.fine_structure(F(0)) == 120
    h = P.from_counts(15, 9)                      # the hinge (5/8, 3/8) as counts of a day of 24
    assert P.fine_structure(h.u) == F(1, 128)
    assert abs(1 / float(P.fine_structure(reading_point())) - 120 * math.cosh(h.phi) ** 2) < 1e-9  # tolerance: float rounding on exact identity
    z = P.hinge_of_fine_structure(P.fine_structure(reading_point()))
    assert abs(z.u2 - float(reading_point() ** 2)) < 1e-12  # tolerance: float rounding on exact inverse
    alpha_0 = codata.value("fine-structure constant")[0]
    from physics.data import pdg
    inverse_alpha_z = pdg.review("inverse_alpha_msbar_mz_2022").value
    z_meas = P.hinge_of_fine_structure(1 / inverse_alpha_z)
    zero_meas = P.hinge_of_fine_structure(alpha_0)
    assert abs(z_meas.u2 - (1 - 120 / inverse_alpha_z)) < 1e-12 and abs(z_meas.u2 - 0.062141) < 1e-6
    assert abs(zero_meas.u2 - (1 - 120 * alpha_0)) < 1e-12 and abs(zero_meas.u2 - 0.124318) < 1e-6


def test_the_screening_of_the_charge_by_pairs() -> None:
    """run 2374: one charged pair's screening vanishes at zero energy, is continuous at its threshold, tends to
    (alpha/3pi) N_c Q^2 (2 Mercator distance - 5/3) far above it; with the leptons, the top and the hadrons' part at M_Z
    (masses, M_Z and delta_alpha_had5_mz from physics.data.pdg, and alpha(0) from CODATA) the on-shell coupling seen at
    M_Z meets PDG's inverse_alpha_onshell_mz_lep within its uncertainty."""
    import math
    from physics.modem.translation import screening as S
    from physics.data import pdg as M
    gev = lambda i: si.convert(M.mass(i).value, "MeV", "GeV")          # the PDG table's MeV, in GeV
    a0 = codata.value("fine-structure constant")[0]
    assert abs(S.pair_screening(1e-12, 1.0, 1.0, a0)) < 1e-12  # tolerance: below-threshold asymptotic zero
    assert abs(S.pair_screening(4 * (1 - 1e-9), 1.0, 1.0, a0) - S.pair_screening(4 * (1 + 1e-9), 1.0, 1.0, a0)) < 1e-6  # tolerance: square-root cusp continuity at 1e-9 off threshold
    E, m = 1e4, 1.0
    far = a0 / (3 * alphabet.half_turn()) * (2 * S.mercator_distance(E, m) - 5 / 3)
    assert abs(S.pair_screening(E * E, m, 1.0, a0) - far) < 1e-9  # tolerance: O(m^2/E^2) = 1e-8 * alpha far-limit residual
    leptons = [(gev("S003"), 1.0), (gev("S004"), 1.0), (gev("S035"), 1.0), (gev("Q007"), 4 / 3)]
    had = M.review("delta_alpha_had5_mz").value
    seen = S.coupling_seen(gev("S044"), a0, leptons, had)
    lep = M.review("inverse_alpha_onshell_mz_lep")
    assert abs(seen - 128.925) < 0.001
    assert abs(seen - lep.value) <= lep.error_positive


def _where_the_machines_coupling_is_seen() -> tuple[float, float, float]:
    """run 2374 (CRY-NEW-160): the energy at which the coupling seen is the machine's 1/128 (modem.projection at the
    hinge u = -1/4), on-shell at one loop: the leptons and the top screened in full (the PDG table's masses), the
    hadrons' delta_alpha_had5_mz at M_Z (data.pdg) run on as free quarks u d s c b (sum N_c Q^2 = 11/3) with the PDG's
    alpha_s(M_Z). Returns (the machine's 1/alpha, the energy in GeV, the 1/alpha seen there)."""
    from physics.modem import projection as P
    from physics.modem.translation import screening as S
    from physics.data import pdg as M
    gev = lambda i: si.convert(M.mass(i).value, "MeV", "GeV")
    a0 = codata.value("fine-structure constant")[0]
    mz, alpha_s = gev("S044"), M.review("alpha_s_mz").value
    had_mz = M.review("delta_alpha_had5_mz").value
    pairs = [(gev("S003"), 1.0), (gev("S004"), 1.0), (gev("S035"), 1.0), (gev("Q007"), 4 / 3)]
    had = lambda E: had_mz + S.free_quark_running(E, mz, 11 / 3, a0, alpha_s)
    machine = float(1 / P.fine_structure(reading_point()))
    E = S.energy_where(machine, a0, pairs, had, 50.0, 2000.0)
    return machine, E, S.coupling_seen(E, a0, pairs, had(E))


def test_the_coupling_seen_is_the_machines_at_one_energy() -> None:
    """run 2374: the coupling seen falls from 1/137 as the energy grows and passes the machine's 1/128 once, between
    50 GeV and 2 TeV; energy_where finds that energy (the coupling seen there is 1/128 to 1e-9)."""
    machine, E, seen = _where_the_machines_coupling_is_seen()
    assert machine == 128
    assert 50.0 < E < 2000.0
    assert abs(seen - machine) < 1e-9


def _higgs_scale_today() -> str:
    import math
    _, E, _ = _where_the_machines_coupling_is_seen()
    gf, _, _ = codata.value("Fermi coupling constant")
    v_half = (2 * math.sqrt(2) * gf) ** -0.5
    pct = 100 * (E / v_half - 1)
    return (f"run 2374 (CRY-NEW-160, CRY-NEW-591): on-shell with PDG's delta_alpha_had5_mz the coupling seen is "
            f"1/128 at {E:.1f} GeV at one loop, {pct:.1f} per cent above v/sqrt2 = {v_half:.1f} GeV, and at 88 GeV "
            "in MS-bar: the scale is scheme-bound")


@expected_failure(_higgs_scale_today)
def test_the_machines_coupling_is_seen_at_the_higgs_scale() -> None:
    """Target: the Higgs field's scale v/sqrt2 = (2 sqrt2 G_F)^(-1/2) (G_F from CODATA), where the machine's coupling
    1/128 is predicted to be the one seen, within CODATA's propagated G_F uncertainty."""
    import math
    _, E, _ = _where_the_machines_coupling_is_seen()
    gf, s_gf, _ = codata.value("Fermi coupling constant")
    v_half = (2 * math.sqrt(2) * gf) ** -0.5
    s_v = v_half * (s_gf / (2 * gf))
    assert abs(E - v_half) <= s_v, (E, v_half)


def test_the_screenings_weights_and_the_leptons_places() -> None:
    """run 2375: every family of sixteen left-handed roots carries sum Q^2 = 16/3 (8/3 a Dirac family); Koide's form at
    koide_table.phase('leptons') puts the charged leptons at ln(m_mu/m_e) = 5.3316, ln(m_tau/m_mu) = 2.8225 (the PDG
    table's masses)"""
    import math
    from fractions import Fraction
    from physics.modem.translation import screening as S
    from physics.observer.particles import koide_table, pdg_views
    assert set(S.charges_squared_per_family().values()) == {Fraction(16, 3)}
    L = S.lepton_places(float(koide_table.phase("leptons")))
    mu_e, tau_mu = pdg_views.row("muon_electron_ratio"), pdg_views.row("tau_muon_ratio")    # the PDG comparisons
    assert abs(L[1] - math.log(mu_e.predicted)) < 1e-12 and abs(L[2] - L[1] - math.log(tau_mu.predicted)) < 1e-12
    assert mu_e.within and tau_mu.within


def _hadrons_one_place_today() -> str:
    from physics.modem.translation import screening as S
    from physics.data import pdg as M
    a0, MZ = codata.value("fine-structure constant")[0], si.convert(M.mass("S044").value, "MeV", "GeV")
    had_row = M.review("delta_alpha_had5_mz")
    m_one = S.place_for_screening(had_row.value, MZ, 11 / 3, a0)
    m_n = (codata.value("proton mass energy equivalent in MeV")[0] + codata.value("neutron mass energy equivalent in MeV")[0]) / 2
    m_n_3 = si.convert(m_n, "MeV", "GeV") / 3
    scr_mn3 = S.pair_screening(MZ ** 2, m_n_3, 11 / 3, a0)
    sigma = (scr_mn3 - had_row.value) / had_row.error_positive
    return (f"run 2376 (CRY-NEW-162, CRY-NEW-590): with PDG delta_alpha_had5_mz = {had_row.value:.5f}"
            f"({had_row.error_positive * 1e5:.0f}), all five quarks screen from {m_one * 1000:.1f} MeV "
            f"({100 * (m_one / m_n_3 - 1):+.1f}% from m_N/3 = {m_n_3 * 1000:.1f} MeV); m_N/3 screens "
            f"{scr_mn3:.6f}, {sigma:.1f} sigma from PDG")


def test_the_hadrons_screening_read_backwards() -> None:
    """run 2376 (CRY-NEW-162, CRY-NEW-590): the hadrons' screening at M_Z (delta_alpha_had5_mz, physics.data.pdg) read
    backwards with the quark weights counted on the roots (sum N_c Q^2 = 11/3): all five quarks screen from one place
    294.7 MeV (vs m_N/3 = 313.0 MeV, -5.8%; m_N/3 screens 0.027488, -5.7 sigma vs PDG 0.02783(6)); with c and b at
    their PDG masses (Q004, Q005) the light three screen from 71.3 MeV (vs m_pi/2 = 69.8 MeV, +2.2%)."""
    from physics.modem.translation import screening as S
    from physics.data import pdg as M
    a0, MZ = codata.value("fine-structure constant")[0], si.convert(M.mass("S044").value, "MeV", "GeV")
    had = M.review("delta_alpha_had5_mz").value
    m_one = S.place_for_screening(had, MZ, 11 / 3, a0)
    assert abs(S.pair_screening(MZ ** 2, m_one, 11 / 3, a0) - had) < 1e-12  # tolerance: root-solver inversion precision
    mc = si.convert(M.mass("Q004").value, "MeV", "GeV")
    mb = si.convert(M.mass("Q005").value, "MeV", "GeV")
    m_light = S.place_for_screening(had, MZ, 2.0, a0, fixed=[(mc, 4 / 3), (mb, 1 / 3)])
    seen_light = (S.pair_screening(MZ ** 2, m_light, 2.0, a0)
                  + S.pair_screening(MZ ** 2, mc, 4 / 3, a0)
                  + S.pair_screening(MZ ** 2, mb, 1 / 3, a0))
    assert abs(seen_light - had) < 1e-12  # tolerance: root-solver inversion precision
    m_n = (codata.value("proton mass energy equivalent in MeV")[0] + codata.value("neutron mass energy equivalent in MeV")[0]) / 2
    m_n_3 = si.convert(m_n, "MeV", "GeV") / 3
    assert abs(m_one - 0.29470) < 1e-4, m_one
    assert abs(m_light - 0.07130) < 1e-4, m_light
    assert abs(S.pair_screening(MZ ** 2, m_n_3, 11 / 3, a0) - 0.027488) < 2e-6


@expected_failure(_hadrons_one_place_today)
def test_target_the_hadrons_one_place_is_a_third_of_the_nucleon() -> None:
    """Target (PDG delta_alpha_had5_mz): all five quarks (sum N_c Q^2 = 11/3) placed at a third of the nucleon,
    m_N/3, reproduce PDG's hadronic vacuum polarisation at M_Z within PDG's error."""
    from physics.modem.translation import screening as S
    from physics.data import pdg as M
    a0, MZ = codata.value("fine-structure constant")[0], si.convert(M.mass("S044").value, "MeV", "GeV")
    had_row = M.review("delta_alpha_had5_mz")
    m_n = (codata.value("proton mass energy equivalent in MeV")[0] + codata.value("neutron mass energy equivalent in MeV")[0]) / 2
    m_n_3 = si.convert(m_n, "MeV", "GeV") / 3
    assert abs(S.pair_screening(MZ ** 2, m_n_3, 11 / 3, a0) - had_row.value) <= had_row.error_positive


def test_the_modems_numbers_and_their_chance() -> None:
    """run 2378: in the declared alphabet (structure's integers times pi, phi, e, sqrt2, sqrt3, size <= 8) the smallest
    expression within 2e-5 of m_p/m_e (measured, passed in here) is 6 pi^5, size 5, and N.chance matches the union of
    2e-5 windows around size <= 5 hits on [ln(m_p/m_e) - 1, ln(m_p/m_e) + 1] (> 1 per cent); 1/alpha(0) has no hit
    within 1e-6"""
    import math
    from physics.modem.demodulation import numbers as N
    mp_me = codata.value("proton-electron mass ratio")[0]
    tol = 2e-5
    h = N.hits(mp_me, tol)[0]
    assert (h.a, h.b, h.powers, h.size) == (6, 1, (5, 0, 0, 0, 0), 5) and abs(h.value - 6 * alphabet.half_turn() ** 5) < 1e-9
    lv, sz, _ = N.table(8)
    a, b = math.log(mp_me) - 1, math.log(mp_me) + 1
    merged: list[tuple[float, float]] = []
    for x in lv[sz <= 5]:
        l, r = max(a, float(x) - tol), min(b, float(x) + tol)
        if r > l:
            if merged and l <= merged[-1][1]:
                merged[-1] = (merged[-1][0], max(merged[-1][1], r))
            else:
                merged.append((l, r))
    p_exact = sum(r - l for l, r in merged) / (b - a)
    se = math.sqrt(p_exact * (1 - p_exact) / 20000)
    assert abs(p_exact - 0.015776) < 1e-5 and abs(N.chance(mp_me, tol, 5) - p_exact) <= 3 * se
    assert N.hits(1 / codata.value("fine-structure constant")[0], 1e-6) == []


def test_the_proton_is_a_ball_over_the_ten_slots() -> None:
    """run 2379: (places + 1) pi^places on the ring of five is 6 pi^5 = 6! V_10, the unit ball over the C(5, 2) = 10
    slots; within twice the proton match's log-gap the ball grammar has no hit for the muon or the charged pion
    (measured, passed in here)"""
    import math
    from physics.modem.demodulation import numbers as N
    from physics.observer.nuclei import seesaws
    assert len(seesaws.all_slots()) == math.comb(5, 2) == 10
    r = N.proton_electron_ratio(5)
    assert abs(r - 6 * alphabet.half_turn() ** 5) < 1e-9 and abs(r - math.factorial(6) * N.ball_volume(10)) < 1e-9
    from physics.data import pdg as M
    me, mmu, mpi = (M.mass(i).value for i in ("S003", "S004", "S008"))
    tol = 2 * abs(math.log(r / codata.value("proton-electron mass ratio")[0]))
    assert N.ball_hits(mmu / me, tol) == [] and N.ball_hits(mpi / me, tol) == []
    assert N.ball_hits(r, 1e-9)[0][:3] == (720, 1, 10)          # 6 pi^5 = 6! V_10 is a hit of the ten-ball itself


def test_the_strong_reads_a_third_of_a_day() -> None:
    """alpha_s = 3/ℸ = 3 alpha_W = 1/10 at the machine: the hour (CRY-NEW-182)"""
    from fractions import Fraction
    from physics.machine.tick import DAY
    from physics.math.counts import HOUR
    from physics.modem import projection as P
    assert HOUR == 10 and 3 * HOUR == DAY
    assert P.strong_coupling() == Fraction(1, HOUR) == 3 * P.weak_coupling()


def test_the_strong_running_is_straight_on_the_mercator() -> None:
    """1/alpha_s runs by b0/(2 pi) per e-fold, b0 = 11 - 2 n_f/3 for colour 3; up and back down returns; each threshold
    bends the line by 2/(3 2 pi) per e-fold (run 2392)"""
    import math
    from physics.modem.translation import screening as Sc
    T = alphabet.turn()
    assert abs(Sc.strong_inverse_coupling(math.e, 1.0, 5.0, [], light=0) - (5 + 11 / T)) < 1e-12
    assert abs(Sc.strong_inverse_coupling(math.e, 1.0, 5.0, []) - (5 + 9 / T)) < 1e-12   # u, d, s on
    assert abs(Sc.strong_inverse_coupling(math.e, 1.0, 5.0, [0.5, 0.7]) - (5 + (9 - 4 / 3) / T)) < 1e-12
    up = Sc.strong_inverse_coupling(100.0, 0.3, 2.0, [1.27, 4.18])
    assert abs(Sc.strong_inverse_coupling(0.3, 100.0, up, [1.27, 4.18]) - 2.0) < 1e-12



def test_CRY_NEW_322_time_of_two_holons() -> None:
    """Holds. Two holons keep one clock: they are both back after k ticks exactly when k is a multiple of
    lcm(period a, period b), the pair's period (a divisor of the day, 30), and for a bonded pair a + b = c, a root, c is
    back whenever both are, so its period divides the pair's. Opposites share a period. Checked over all 240 x 240
    pairs (using cached periods; pair_period itself checked on roots[::8] x roots[::8] since it recomputes period)."""
    import math
    from physics.math.e8 import Root
    from physics.machine import tick
    roots = [Root(r) for r in ROOTS]
    inside = set(roots)
    w = tick.tick_matrix()
    powers = [np.linalg.matrix_power(w, k) for k in range(31)]
    per = {a: modulation.period(a) for a in roots}
    orb = {a: [tuple(powers[k] @ np.array(a)) for k in range(31)] for a in roots}
    bonded = 0
    for a in roots:
        pa, oa = per[a], orb[a]
        for b in roots:
            n = math.lcm(pa, per[b])
            assert 30 % n == 0
            ob = orb[b]
            for k in range(1, 31):
                back = oa[k] == a and ob[k] == b
                assert back == (k % n == 0)
            c = a + b
            if c in inside:
                bonded += 1
                assert n % per[c] == 0
        assert modulation.pair_period(a, -a) == pa
    for a in roots[::8]:
        for b in roots[::8]:
            assert modulation.pair_period(a, b) == math.lcm(per[a], per[b])
    assert bonded == 13440


def test_gravity_is_the_charge_halved_once_per_tick_of_the_year() -> None:
    """Run 2530 (CRY-NEW-346). Facts of the machine's gravitational coupling alpha_G(u) = alpha(u) 2^-beth
    (beth = 4 x 30 = 120, projection.body): at the hinge 2^-7 x 2^-120 = 2^-127, M_P/m_p = 2^63.5 = 1.3044e19
    (CODATA's 1.3012e19), and alpha_G / alpha_em = 2^-120 (measured targets in test_reading_point and
    test_layers_sheet)."""
    from physics.modem import projection as P
    hinge = reading_point()
    aG = P.gravitational_coupling(hinge)
    assert aG == P.fine_structure(hinge) / 2 ** P.body() == Fraction(1, 2 ** 127)
    planck_over_proton = codata.value("Planck mass")[0] / codata.value("proton mass")[0]
    assert abs(float(aG) ** -0.5 / 1.3044e19 - 1) < 1e-4 and abs(planck_over_proton / 1.3012e19 - 1) < 1e-4
    ratio_machine = aG / P.fine_structure(hinge)
    assert ratio_machine == Fraction(1, 2 ** 120)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
