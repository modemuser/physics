"""Area, information, c and k_B across the holon, the modem and the views (run 2700)."""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from physics.math import alphabet, e8
from physics import config, observer
from physics.math.alphabet import DALETH, clock, turn
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import day_sums
from physics.modem import readout
from physics.modem.translation import momentum as Mm
from physics.observer.quantum import gravity_entangles as GE
from physics.observer.spacetime import gravity, higher as H, horizons, net
from physics.observer.matter.thermo import (entropy as Ent, information, modem_information as MI, surface_bits as SB,
                                            temperature as Temp)
from physics.tests.targets import expected_failure, run_module

ROOTS = [e8.Root(r) for r in e8.ROOTS]


def test_area_cannot_be_in_one_holon() -> None:
    """One holon cannot hold an area: E8 has Cartan signature (8, 0) (all eight eigenvalues positive, no space-time
    complement; a 2-sphere needs d = n - 9 >= 3, first at E12), every root spans a 1D line, and N = E_o/E_e >= 1/2
    on all 240 roots (no horizon)."""
    info = SB.holon_area_obstruction()
    assert info["e8_signature"] == (8, 0)
    assert info["e8_root_span_dim"] == 1
    assert info["first_sphere_storey"] == 12
    assert info["min_clock"] == Fraction(1, 2)
    assert info["has_horizon"] is False
    eigs = np.linalg.eigvalsh(np.asarray(e8.CARTAN, dtype=float))
    assert int((eigs > 0).sum()) == 8 and int((eigs < 0).sum()) == 0
    for a in ROOTS:
        assert np.linalg.matrix_rank(np.asarray([list(a)], dtype=float)) == 1
        ev, od = F.sides(a)
        assert Fraction(od, ev) >= Fraction(1, 2)


def test_area_in_the_waves_carrier_cells_and_ruler_squared() -> None:
    """In the waves, carrier lattices L_d have Gram determinants 30, 2, 3, 5 with index DALETH, and on every root the
    ruler squared psi^2 = (1 + u)^2 with u = f s_2 / (15 E) matches holon_ruler_squared and N psi^2 = 1 - u^2."""
    cells = {d: MI.carrier_cell(d) for d in (1, 2, 3, 5)}
    assert cells == {1: DALETH, 2: 2, 3: 3, 5: 5}
    assert MI.carrier_index() == DALETH
    for a in ROOTS:
        psi2_w = SB.wave_ruler_squared(a)
        psi2_h = MI.holon_ruler_squared(a)
        u = Mm.wave_velocity(a)
        assert psi2_w == psi2_h == (1 + u) ** 2
        assert clock(u) * psi2_w == 1 - u * u


def test_area_on_the_screen_links_crossing_shells_and_spheres() -> None:
    """On the four-link BCC screen, the Chebyshev r-step shell holds 6 r^2 + 2 places (r >= 1) and 8((r+1)^3 - r^3) =
    24 r^2 + 24 r + 8 directed links cross from dist <= r to r + 1. On Euclidean spheres of radius R, the crossing
    link density L_sph/(4 pi R^2) approaches sqrt(3)/2 (and 3 sqrt(3)/2 per link area ell^2 = 3). Higher storeys
    give A_d = Omega_{d-1} r^{d-1} in d = n - 9 space directions."""
    lat = net.box(32)
    dist = MI.step_distances(lat)
    for r in range(8):
        places_r = int((dist == r).sum())
        if r >= 1:
            assert places_r == MI.shell_places(r) == 6 * r * r + 2
        links_r = SB.shell_crossing_links(r, box_size=32)
        assert links_r == SB.shell_crossing_links_exact(r) == 8 * ((r + 1) ** 3 - r ** 3)
        assert links_r == 24 * r * r + 24 * r + 8

    densities = []
    for R in (10.0, 20.0, 30.0):
        cross, _ = SB.sphere_crossing_links(R)
        rho_area = cross / (2.0 * turn() * R * R)   # the sphere: two turns times R^2
        densities.append(rho_area)
    lim = SB.sphere_link_density_limit()
    assert abs(lim - math.sqrt(3.0) / 2.0) < 1e-15
    assert abs(SB.sphere_link_density_per_link_area() - 3.0 * math.sqrt(3.0) / 2.0) < 1e-15
    assert abs(densities[-1] / lim - 1.0) < 0.02  # tolerance: 2% covers O(1/R) BCC lattice sphere-boundary discretization error at R = 30 (+1.04%)

    assert H.sphere_area_coeff(12 - 9) == (Fraction(4), 1)
    assert H.sphere_area_coeff(16 - 9) == (Fraction(16, 15), 3)


def test_information_of_holons_frame_bits_and_hole_crossing() -> None:
    """A frame of DALETH ticks holds DALETH * H_2(omega) bits (DALETH at rest, <= DALETH across all 240 roots); N
    holons hold N log2 240 bits (N ln 240 nats), and a dark sphere of N protons' mass overtakes past N* = ln 240/(4 pi alpha_G)
    with alpha_G = 2^-127 put in."""
    for a in ROOTS:
        ev, od = F.sides(a)
        B = ev + od
        se, so = Fraction(ev, B), Fraction(od, B)           # the side shares sigma_e, sigma_o
        bits = SB.frame_bits_from_shares(so, se, unit="bit")
        nats = SB.frame_bits_from_shares(so, se, unit="nat")
        assert abs(bits - DALETH * information.binary_entropy(float(se), "bit")) < 1e-12
        assert abs(nats - math.log(2.0) * bits) < 1e-12
        if ev == od:
            assert abs(bits - DALETH) < 1e-12
        else:
            assert 0.0 < bits < DALETH

    n_star = MI.holons_hole_crossing()
    assert abs(MI.holons_nats(10.0) - 10.0 * math.log(2.0) * math.log2(len(ROOTS))) < 1e-12
    assert abs(MI.hole_nats(n_star) / MI.holons_nats(n_star) - 1.0) < 1e-12


def test_information_on_the_screen_surface_bits_against_area_over_four() -> None:
    """Counting surface bits on the four-link screen (facts of the package's counts):
    - Chebyshev r-step shell: places / crossing_links = (6 r^2 + 2)/(24 r^2 + 24 r + 8) -> 1/4 exactly; thus 1 bit per
      boundary place gives 1/4 bit/link = (ln 2)/4 ~ 0.1733 nat/link, 1 nat/place gives 1/4 nat/link, and 1 bit per
      crossing link gives ln 2 ~ 0.6931 nat/link.
    - Euclidean sphere of radius R: 1 bit (ln 2 nats) per crossing link gives (sqrt(3)/2) ln 2 ~ 0.6003 nat per unit
      coordinate area and (3 sqrt(3)/2) ln 2 ~ 1.8008 nat per link area ell^2 = 3 (ratio 6 sqrt(3) ln 2 ~ 7.2034 to
      eta = 1/4 from horizons.area_coefficient, matching eta = 1/4 at ell/l_P = sqrt(6 sqrt(3) ln 2) ~ 2.6839).
    - Local unknown-phase fibre on the screen holds log2 5 (electron/proton) and log2 21 (neutral) bits."""
    import sympy as sp

    r_sym = sp.Symbol("r", positive=True)
    cheb_ratio_sym = sp.limit((6 * r_sym ** 2 + 2) / (24 * r_sym ** 2 + 24 * r_sym + 8), r_sym, sp.oo)
    assert cheb_ratio_sym == sp.Rational(1, 4)

    for r in (1, 5, 20, 100):
        ratio = Fraction(MI.shell_places(r), SB.shell_crossing_links_exact(r))
        assert ratio < Fraction(1, 4) if r >= 2 else ratio == Fraction(8, 56)
        assert abs(float(ratio) - 0.25) < 1.0 / (r + 1)

    ratios = SB.surface_entropy_ratios()
    eta = horizons.area_coefficient(Fraction(1))
    assert abs(eta - 0.25) < 1e-12
    assert abs(ratios["cheb_places_per_link_limit"] - 0.25) < 1e-15
    assert abs(ratios["cheb_nats_per_link_at_1bit_per_place"] - math.log(2.0) / 4.0) < 1e-15
    assert abs(ratios["cheb_nats_per_link_at_1bit_per_link"] - math.log(2.0)) < 1e-15
    assert abs(ratios["sphere_nats_per_coord_area_at_1bit_per_link"] - (math.sqrt(3.0) / 2.0) * math.log(2.0)) < 1e-15
    assert abs(ratios["sphere_nats_per_link_area_at_1bit_per_link"] - (3.0 * math.sqrt(3.0) / 2.0) * math.log(2.0)) < 1e-15
    assert abs(ratios["sphere_ratio_to_quarter"] - 6.0 * math.sqrt(3.0) * math.log(2.0)) < 1e-14
    assert abs(ratios["link_over_planck_length_for_quarter"] - math.sqrt(6.0 * math.sqrt(3.0) * math.log(2.0))) < 1e-14

    cross_30, _ = SB.sphere_crossing_links(30.0)
    num_nats_per_link_area = cross_30 * math.log(2.0) / (2.0 * turn() * 30.0 ** 2 / 3.0)
    assert abs(num_nats_per_link_area / ratios["sphere_nats_per_link_area_at_1bit_per_link"] - 1.0) < 0.02  # tolerance: 2% covers O(1/R) BCC lattice sphere-boundary discretization error at R = 30 (+1.04%)

    assert abs(information.phase_bits((-1, -1, -1, 0)) - math.log2(5.0)) < 1e-12
    assert abs(information.phase_bits((0, 0, 0, 0)) - math.log2(21.0)) < 1e-12


def _sphere_surface_bits_quarter_reason() -> str:
    """Compute the Euclidean sphere surface-bits discrepancy against Bekenstein-Hawking S = A/4."""
    ratios = SB.surface_entropy_ratios()
    eta = horizons.area_coefficient(Fraction(1))
    s_per_link_area = ratios["sphere_nats_per_link_area_at_1bit_per_link"]
    return (
        f"on a Euclidean sphere of the BCC screen, 1 bit (ln 2 nats) per crossing link gives "
        f"(3 sqrt(3)/2) ln 2 = {s_per_link_area:.4f} nat per link area ell^2 = 3 against Bekenstein-Hawking "
        f"eta = {eta:.4f} (ratio {ratios['sphere_ratio_to_quarter']:.4f} = 6 sqrt(3) ln 2, requiring "
        f"ell/l_P = {ratios['link_over_planck_length_for_quarter']:.4f} rather than 1)"
    )


@expected_failure(_sphere_surface_bits_quarter_reason)
def test_target_sphere_surface_bits_match_bekenstein_hawking_quarter() -> None:
    """Target (Bekenstein 1973, Phys. Rev. D 7, 2333; Hawking 1975, Commun. Math. Phys. 43, 199): Bekenstein-Hawking
    entropy per unit area S/A = eta = 1/4 (horizons.area_coefficient) from 1 bit (ln 2 nats) per crossing link per
    link-squared area ell^2 = 3 on a Euclidean sphere of the BCC four-link screen, without tuning ell/l_P."""
    ratios = SB.surface_entropy_ratios()
    eta = horizons.area_coefficient(Fraction(1))
    assert abs(ratios["sphere_nats_per_link_area_at_1bit_per_link"] - eta) < 1e-12


def test_information_in_quantum_von_neumann_entropy_of_reduced_state() -> None:
    """In the quantum view, a pure state on two subsystems (two possibilities in the observer's grid) has zero joint
    von Neumann entropy and reduced-state entropy S_vN(rho_A) = -Tr(rho_A log2 rho_A) <= 1 bit:
    - for shares (alpha, omega), |psi> = sqrt(omega)|00> + sqrt(alpha)|11> gives S_vN = H_2(omega);
    - on gravity_entangles.turns_at_rest, 'as read' gives Delta = 0 and S_vN = 0, while 'each possibility' gives
      S_vN = H_2((1 + |cos(Delta/2)|)/2) <= 1 bit, reaching 1 bit at Delta = turn()/2."""
    for omega in (0.1, 0.25, 0.5, 0.8):
        psi = np.array([[math.sqrt(omega), 0.0], [0.0, math.sqrt(1.0 - omega)]], dtype=np.complex128)
        rho_a = SB.reduced_density_matrix(psi)
        s_vn = SB.von_neumann_entropy(rho_a, unit="bit")
        assert abs(s_vn - information.binary_entropy(omega, "bit")) < 1e-12
        assert s_vn <= 1.0 + 1e-12

    places_a, places_b = (Fraction(0), Fraction(1)), (Fraction(10), Fraction(12))
    phi_read = GE.turns_at_rest(Fraction(1), Fraction(1), Fraction(1), 50, places_a, places_b, rule="as read")
    assert GE.yardstick(phi_read) == 0
    assert abs(SB.two_body_reduced_entropy(phi_read, unit="bit")) < 1e-12

    phi_each = GE.turns_at_rest(Fraction(1), Fraction(1), Fraction(1), 50, places_a, places_b, rule="each possibility")
    delta = float(GE.yardstick(phi_each))
    assert abs(delta) > 0.0
    p_plus = 0.5 * (1.0 + abs(math.cos(delta / 2.0)))
    assert abs(SB.two_body_reduced_entropy(phi_each, unit="bit") - information.binary_entropy(p_plus, "bit")) < 1e-12

    psi_max = 0.5 * np.array([[1.0, 1.0], [1.0, alphabet.spiral(Fraction(1, 2))]], dtype=np.complex128)
    assert abs(GE.concurrence_of_table(psi_max) - 1.0) < 1e-12
    assert abs(SB.von_neumann_entropy(SB.reduced_density_matrix(psi_max), unit="bit") - 1.0) < 1e-12


def test_information_in_newton_classical_shannon_and_slow_limit() -> None:
    """In Newton's view: classical Hartley/Shannon count H = log2 W is additive over independent parts (W = C(30, Q)),
    the binary share entropy expands as H_2((1+u)/2) = 1 - u^2/(2 ln 2) + O(u^4) bits, Landauer gives dE = T dS,
    and the Bekenstein bound 2 pi R E / (hbar c) diverges as hbar -> 0."""
    import sympy as sp

    w1, w2 = math.comb(DALETH, 10), math.comb(DALETH, 15)
    assert abs(SB.classical_hartley_bits(w1 * w2) - (SB.classical_hartley_bits(w1) + SB.classical_hartley_bits(w2))) < 1e-12

    u = sp.Symbol("u", real=True)
    w = (1 + u) / 2
    a = (1 - u) / 2
    h_bit = (-w * sp.log(w) - a * sp.log(a)) / sp.log(2)
    series_4 = sp.series(h_bit, u, 0, 4).removeO()
    assert sp.simplify(series_4 - (1 - u ** 2 / (2 * sp.log(2)))) == 0

    for u_val in (0.001, 0.01, -0.02):
        exact = information.binary_entropy(0.5 * (1.0 + u_val), "bit")
        assert abs(exact - SB.slow_limit_bits(u_val)) < u_val ** 4
        assert abs(SB.bits_to_nats(SB.slow_limit_bits(u_val)) - Ent.weak_binary_entropy(u_val)) < u_val ** 4

    t_imp = information.implied_temperature(eps=1.5, k_B=1.0)
    assert abs(information.first_law(2.0, eps=1.5) - t_imp * SB.bits_to_nats(2.0)) < 1e-12

    R, E, c = 1.0, 1.0, 1.0
    bounds = [turn() * R * E / (hbar * c) for hbar in (1.0, 1e-3, 1e-6)]
    assert bounds[0] < bounds[1] < bounds[2] and bounds[2] > 1e6


def test_c_at_the_lens_keeps_null_cone_and_local_speed_one() -> None:
    """At the lens of depth y: screen boosts keep the null cone dt^2 - |dx|^2 = 0 for single-link moves (c = 1),
    local proper light speed d ell / d tau = 1, while coordinate light speed is N/psi^2 = e^{-4y} cosh^2 y."""
    eta = np.diag([-1.0, 1.0, 1.0, 1.0])
    for a in ROOTS:
        c_null = Mm.move([a], 1)
        for y in (0.0, 0.35, -0.8):
            d2 = observer.seen_displacement(c_null, y)
            assert abs(float(d2 @ eta @ d2)) < 1e-9

    M_f = Fraction(1)
    for rho_f in (Fraction(2), Fraction(5), Fraction(20)):
        u = float(gravity.u_of(M_f, rho_f))
        y = math.atanh(u)
        assert abs(SB.lens_coord_light_speed(y) - float(gravity.light_speed(M_f, rho_f))) < 1e-12
        assert abs(SB.lens_coord_light_speed(y) - math.exp(-4.0 * y) * math.cosh(y) ** 2) < 1e-12
        assert abs(SB.lens_proper_light_speed(y) - 1.0) < 1e-12


def test_k_B_in_holons_is_one_with_ln2_per_bit() -> None:
    """In holons: k_B = 1 (from config), 1/T = ln((E_o^a + E_o^b)/(E_e^a + E_e^b)), pair entropy S = E ln(2) H_2(E_e/E),
    and ln(C(30, Q_a) C(30, Q_b)) = ln W_a + ln W_b."""
    assert SB.boltzmann_unit() == config.get("k_B") == 1.0
    for a in ROOTS[::15]:
        for b in ROOTS[::17]:
            ea, eb = F.sides(a), F.sides(b)
            e_tot, o_tot = ea[0] + eb[0], ea[1] + eb[1]
            B = e_tot + o_tot
            assert abs(Temp.pair_inv_temperature(a, b) - math.log(o_tot / e_tot)) < 1e-13
            bits_pair = B * information.binary_entropy(e_tot / B, "bit")
            assert abs(Ent.pair_side_entropy(a, b) - SB.boltzmann_unit() * SB.bits_to_nats(bits_pair)) < 1e-11
            qa, qb = readout.counts(a)[1], readout.counts(b)[1]
            assert abs(math.log(Ent.pair_ways(a, b)) - (math.log(math.comb(DALETH, qa)) + math.log(math.comb(DALETH, qb)))) < 1e-11


def test_k_B_in_waves_is_one_with_ln2_per_bit() -> None:
    """In the waves: k_B = 1, 1/T = ln((15 E - f s_2)/(15 E + f s_2)), and seesaw wave entropy equals k_B ln 2 times
    binary Shannon entropy H_2((1 + u)/2)."""
    assert SB.boltzmann_unit() == 1.0
    for a in ROOTS:
        ev, od = F.sides(a)
        E = ev + od
        f, s2 = day_sums.day_sum(a), day_sums.alternating_sum(a)
        u = float(Mm.wave_velocity(a))
        assert abs(Temp.wave_inv_temperature(a) - math.log((15 * E - f * s2) / (15 * E + f * s2))) < 1e-13
        h_bit = information.binary_entropy(0.5 * (1.0 + u), "bit")
        assert abs(Ent.seesaw_wave_entropy(a) - SB.boltzmann_unit() * SB.bits_to_nats(h_bit)) < 1e-13


def test_k_B_at_the_projection_converts_bits_to_nats() -> None:
    """At the projection: k_B = 1, 1/T = dh_nat/domega = ln(alpha/omega) = -2 phi, h_nat = k_B ln 2 * H_2(omega),
    independent of the observer's eps."""
    import sympy as sp

    w = sp.Symbol("omega", positive=True)
    h_nat = -w * sp.log(w) - (1 - w) * sp.log(1 - w)
    assert sp.simplify(sp.diff(h_nat, w) - sp.log((1 - w) / w)) == 0
    for u_val in (-0.3, 0.0, 0.2, 0.5):
        om = 0.5 * (1.0 + u_val)
        al = 1.0 - om
        assert abs(information.binary_entropy(om, "nat") - SB.boltzmann_unit() * SB.bits_to_nats(information.binary_entropy(om, "bit"))) < 1e-14
        with config.override(eps=1.0, base_field={"profile": "flat", "alpha": al, "omega": om, "source_strength": 0.2, "window_ticks": DALETH}):
            t_inv_1 = information.stream_inv_temperature()
        with config.override(eps=3.7, base_field={"profile": "flat", "alpha": al, "omega": om, "source_strength": 0.2, "window_ticks": DALETH}):
            t_inv_2 = information.stream_inv_temperature()
            assert abs(t_inv_1 - math.log(al / om)) < 1e-14
            assert abs(t_inv_1 - (-2.0 * math.atanh(u_val))) < 1e-14
            assert t_inv_1 == t_inv_2


def test_k_B_on_the_screen_landauer_and_link_temperature() -> None:
    """On the screen: Landauer eps = k_B T ln 2 (implied_temperature scales as 1/k_B under config.override), and
    't mod 4' link counts give 1/T = ln((c_0 + c_2)/(c_1 + c_3)) with k_B = 1."""
    t1 = information.implied_temperature(eps=2.0)
    with config.override(k_B=2.0):
        assert SB.boltzmann_unit() == 2.0
        t2 = information.implied_temperature(eps=2.0)
        assert abs(t2 - t1 / 2.0) < 1e-14
        assert abs(information.heat(3.0, eps=2.0) - config.get("k_B") * t2 * math.log(2.0) * 3.0) < 1e-13
    assert SB.boltzmann_unit() == 1.0

    for a in ROOTS[::12]:
        ev, od = F.sides(a)
        assert abs(Temp.screen_inv_temperature(a, order="t mod 4", ticks=2 * DALETH) - math.log(od / ev)) < 1e-13


def test_k_B_at_the_lens_is_one_with_tolman_scaling() -> None:
    """At the lens of depth y: k_B = 1, h_nat(y) = k_B ln 2 * H_2(omega(y)), 1/T = dh/domega = -2 y, and Tolman
    scaling k_B T_loc = k_B T_inf e^{2y} matches local_eps."""
    assert SB.boltzmann_unit() == 1.0
    t_inf = 2.5
    for yv in (0.0, 0.25, math.log(2.0) / 2.0, 1.1):
        obs = observer.Observer(yv)
        h_bit = information.binary_entropy(obs.omega, "bit")
        assert abs(Ent.lens_entropy(yv) - SB.boltzmann_unit() * SB.bits_to_nats(h_bit)) < 1e-13
        inv_t, t_loc = Temp.lens_temperature(yv, t_inf=t_inf)
        assert abs(inv_t - (-2.0 * yv)) < 1e-14
        assert abs(SB.boltzmann_unit() * t_loc - SB.boltzmann_unit() * t_inf * math.exp(2.0 * yv)) < 1e-13
        assert abs(t_loc - information.local_eps(eps=t_inf) * (obs.omega / obs.alpha)) < 1e-13


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
