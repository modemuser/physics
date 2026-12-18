"""Gravity across the holon, the waves, the four-link screen, the lens, and the views (runs 2462, 2465, 2466)."""
from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction

import numpy as np

from physics.math import alphabet, e8, kind as P
from physics import observer
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import day_sums
from physics.modem import readout
from physics.modem.projection import lens
from physics.modem import modulation as M
from physics.modem.translation import momentum as Mm
from physics.modem.screen.places import Places
from physics.observer.spacetime import gravity, net
from physics.modem.projection.reading_point import reading_point
from physics.observer import dictionary
from physics.tests.targets import expected_failure, run_module

ROOTS = [e8.Root(r) for r in e8.ROOTS]


def test_holon_excesses_do_not_source_clock_mass() -> None:
    """Result (CRY-NEW-265): over all 240 E8 roots, (Q - E_0)/30 is negative on 120 roots, zero on 52, and positive on
    68 (sum -12); (E_e - E_o)/E vanishes on 128 rest roots and flips sign every tick w. Root energies
    {6, 12, 14, 15, 19, 20, 30} do not enter gravity.clock(M, rho), where M is a free parameter."""
    import inspect
    signs = Counter()
    tot_diff = 0
    rest = 0
    energies = set()
    w = tick.tick_matrix()
    for a in ROOTS:
        e0, q = readout.counts(a)
        tot_diff += q - e0
        signs[(q > e0) - (q < e0)] += 1
        ev, od = F.sides(a)
        energies.add(ev + od)
        if ev == od:
            rest += 1
        ew, ow = F.sides(e8.act(w, a))
        assert Fraction(ew - ow, ew + ow) == -Fraction(ev - od, ev + od)
    assert signs == Counter({-1: 120, 0: 52, 1: 68})
    assert Fraction(tot_diff, 30) == -12
    assert rest == 128
    assert energies == {6, 12, 14, 15, 19, 20, 30}
    assert list(inspect.signature(gravity.clock).parameters) == ["M", "rho"]
    for e in sorted(energies):
        assert gravity.clock(Fraction(e), Fraction(30)) == Fraction(60 - e, 60 + e)


def test_no_spatial_source_in_the_four_wave_clocks() -> None:
    """Result (CRY-NEW-265): over all four carriers (1, 2, 3, 5) and all 240 E8 roots, the four clocks exhaust E8's
    rank (1 + 1 + 2 + 4 = 8), vanish on massive root classes (28, 126, 72, 20), and sum to sum_d b_d = 2 identically;
    tick_forms(+1) has dimension 5 (clock planes only, no spatial source u(x))."""
    assert sum(M.rank(d) for d in M.CARRIERS) == 8
    zeros = {d: 0 for d in M.CARRIERS}
    for a in ROOTS:
        b = M.brightness(a)
        assert sum(b.values()) == 2
        for d in M.CARRIERS:
            if b[d] == 0:
                zeros[d] += 1
    assert zeros == {1: 28, 2: 126, 3: 72, 5: 20}
    assert len(Mm.tick_forms(+1)) == 5


def test_CRY_NEW_280_gravity_in_the_holon() -> None:
    """Holds (with M in gravity.clock left free as checked in test_holon_excesses_do_not_source_clock_mass): root seesaw energy
    E = E_e + E_o is rank-2 quadratic on E8 (coupling_rank == 2), positive and even (E(a) = E(-a) in {6,12,14,15,19,20,30}),
    so on E12's four null links exchange_factor(2) = -9/8 gives universal attraction (sign(2) = -1) between every pair."""
    from physics.observer.light import exchange, views as LV

    audit = LV.gravity_charge_audit()
    assert audit["coupling_rank"] == 2
    assert audit["exchange_factor_2"] == Fraction(-9, 8)
    assert audit["sign_2"] == Fraction(-1)
    assert audit["all_positive_and_even"] is True
    assert audit["energies"] == {6, 12, 14, 15, 19, 20, 30}
    assert exchange.interaction(15.0, 15.0, k=2) < 0.0
    assert exchange.interaction(6.0, 30.0, k=2) < 0.0


def test_CRY_NEW_281_gravity_in_the_waves() -> None:
    """Holds (with spatial u(x) left external as checked in test_no_spatial_source_in_the_four_wave_clocks): over all 240 roots,
    E = b_1 + 15 b_2 + 10 b_3 + 6 b_5 > 0 while sum_d b_d = 2, and every single clock vanishes on at least 20 roots
    (zeros == {1: 28, 2: 126, 3: 72, 5: 20}), so gravity couples to all four clocks weighted by their turns a day."""
    from physics.observer.light import views as LV

    audit = LV.gravity_charge_audit()
    assert audit["brightness_sum_two"] is True
    assert audit["wave_energy_identity"] is True
    assert audit["clock_zeros"] == {1: 28, 2: 126, 3: 72, 5: 20}
    assert audit["min_energy"] == 6


def test_CRY_NEW_263_gravity_on_the_four_link_screen() -> None:
    """Holds (with put-in mass M and harmonic rule): on the BCC box of four null links, G_box obeys
    (1 - P) G_box = (pi/2)(delta_0 - 1/n); on the infinite net u(x) = (M/2) G(x) tends to M/(2r), matching
    gravity.clock and gravity.ruler."""
    lat = net.box(32)
    g_box = gravity.net_green_box(32)
    residual = g_box - lat.hop @ g_box
    quarter = alphabet.turn() / 4                        # pi/2, the quarter turn
    expected = quarter * (-1.0 / lat.n) * np.ones(lat.n)
    expected[lat.origin] += quarter
    assert np.max(np.abs(residual - expected)) < 1e-12

    M_val = 0.2
    u_grid, n_half = gravity.net_excess(M_val, L_ref=128)
    assert n_half == 64
    checked = 0
    for x in range(12, 28, 2):
        for y in range(0, 12, 2):
            for z in range(0, 12, 2):
                r = math.sqrt(x * x + y * y + z * z)
                if 12.0 <= r <= 28.0:
                    u_net = float(u_grid[x, y, z])
                    u_cont = M_val / (2.0 * r)
                    assert abs(u_net / u_cont - 1.0) < 1.0 / (r * r)
                    n_net = (1.0 - u_net) / (1.0 + u_net)
                    psi2_net = (1.0 + u_net) ** 2
                    n_ref = (1.0 - u_cont) / (1.0 + u_cont)
                    psi2_ref = (1.0 + u_cont) ** 2
                    assert abs(n_net - n_ref) < 1e-4 and abs(psi2_net - psi2_ref) < 1e-4
                    checked += 1
    assert checked > 20


def _places_backreaction_miss() -> str:
    """Compute the Places gravitational backreaction miss reason directly from modem.screen.places.Places."""
    e_root = next(p.root for p in P.all_particles() if dictionary.name(p) == "e")
    q_root = next(p.root for p in P.all_particles() if dictionary.name(p) == "Q")
    m = Places()
    pe = m.add([e_root], at=(0, 0, 0, 0))
    pq = m.add([q_root], at=(20, 20, 20, 20))
    m.step(120)
    return (
        f"two bodies in Places (e at (0,0,0,0), Q at (20,20,20,20)) return after 120 ticks with zero deflection "
        f"from free drift (c_e = {tuple(m.places[pe].c)}, c_q = {tuple(m.places[pq].c)}) and isotropic energy moves "
        f"(e: {tuple(m.places[pe].energy)}, Q: {tuple(m.places[pq].energy)}): Places has no gravitational backreaction"
    )


@expected_failure(_places_backreaction_miss)
def test_two_bodies_in_places_deflect_gravitationally() -> None:
    """Target (Newton 1687, Principia; Einstein 1916): two separated massive bodies in modem.screen.places.Places
    (an electron at (0, 0, 0, 0) and a quark at (20, 20, 20, 20)) attract each other over a year (120 ticks),
    deviating from free unperturbed drift start + day_sum."""
    e_root = next(p.root for p in P.all_particles() if dictionary.name(p) == "e")
    q_root = next(p.root for p in P.all_particles() if dictionary.name(p) == "Q")
    m = Places()
    pe = m.add([e_root], at=(0, 0, 0, 0))
    pq = m.add([q_root], at=(20, 20, 20, 20))
    m.step(120)
    free_e = tuple(day_sums.day_sum(e_root) for _ in range(4))
    free_q = tuple(20 + day_sums.day_sum(q_root) for _ in range(4))
    assert tuple(m.places[pe].c) != free_e and tuple(m.places[pq].c) != free_q


def test_CRY_NEW_264_gravity_at_the_lens() -> None:
    """Holds: at radius rho, the observer's depth is y = artanh(M/(2 rho)) = -(1/2) ln N, so N = e^{-2y},
    psi^2 = (1 + tanh y)^2, and every carrier d > 1 fades as w_d = (1 - u^2)^(m_d/2) -> 0 at the horizon rho -> M/2,
    leaving only the steady backlight w_1 = 1."""
    import sympy as sp

    M_sym, rho_sym = sp.symbols("M rho", positive=True)
    y_expr = sp.Rational(1, 2) * sp.log((2 * rho_sym + M_sym) / (2 * rho_sym - M_sym))
    assert sp.simplify(sp.tanh(y_expr).rewrite(sp.exp) - M_sym / (2 * rho_sym)) == 0
    assert sp.simplify(sp.exp(-2 * y_expr) - (2 * rho_sym - M_sym) / (2 * rho_sym + M_sym)) == 0
    assert sp.simplify((1 + sp.tanh(y_expr).rewrite(sp.exp)) ** 2 - (1 + M_sym / (2 * rho_sym)) ** 2) == 0
    assert sp.simplify(1 / sp.cosh(y_expr).rewrite(sp.exp) ** 2 - (1 - M_sym ** 2 / (4 * rho_sym ** 2))) == 0

    M_f = Fraction(1)
    for rho_f in (Fraction(3), Fraction(5), Fraction(20)):
        y_val = gravity.depth_of_field(M_f, rho_f)
        u_f = gravity.u_of(M_f, rho_f)
        assert abs(y_val - observer.from_u(u_f).y) < 1e-14
        assert abs(y_val - (-0.5 * math.log(float(gravity.clock(M_f, rho_f))))) < 1e-14
        for d in M.DIVISORS_30:
            w_exact = gravity.carrier_weight_in_field(d, M_f, rho_f)
            assert abs(float(w_exact) - lens.focus_weight(d, y_val, {2: 2, 3: 6, 5: 10})) < 1e-14
        assert gravity.carrier_weight_in_field(1, M_f, rho_f) == 1
        assert gravity.carrier_weight_in_field(2, M_f, rho_f) == 1 - u_f * u_f
        assert abs(lens.light_mass_in_field(M_f, rho_f, Fraction(7, 3))
                   - math.sqrt(7 / 3) * float(gravity.carrier_weight_in_field(2, M_f, rho_f))) < 1e-14

    rho_near = Fraction(1, 2) + Fraction(1, 1000)
    assert gravity.carrier_weight_in_field(1, M_f, rho_near) == 1
    for d in M.DIVISORS_30:
        if d > 1:
            assert gravity.carrier_weight_in_field(d, M_f, rho_near) < Fraction(1, 200)


def test_CRY_NEW_272_light_newtonian() -> None:
    """Holds: with clock alone, n_clk = 1/N = (2 rho + M)/(2 rho - M) = 1 + M/rho + O(M^2) gives deflection 2M/b
    (half of isotropic n = psi^2/N = 1 + 2M/rho + O(M^2), 4M/b)."""
    import sympy as sp

    M_s, rho_s, b_s, x_s = sp.symbols("M rho b x", positive=True)
    n_clk = (2 * rho_s + M_s) / (2 * rho_s - M_s)
    n_iso = (1 + M_s / (2 * rho_s)) ** 2 * n_clk
    assert sp.simplify(sp.series(n_clk, M_s, 0, 2).removeO() - (1 + M_s / rho_s)) == 0
    assert sp.simplify(sp.series(n_iso, M_s, 0, 2).removeO() - (1 + 2 * M_s / rho_s)) == 0
    defl_clk = sp.integrate(M_s * b_s / (x_s ** 2 + b_s ** 2) ** sp.Rational(3, 2), (x_s, -sp.oo, sp.oo))
    assert sp.simplify(defl_clk - 2 * M_s / b_s) == 0

    for M_f, rho_f in ((Fraction(1), Fraction(10)), (Fraction(2), Fraction(50))):
        assert gravity.clock_index(M_f, rho_f) == 1 / gravity.clock(M_f, rho_f)

    d_clk = gravity.bending_clock_only(1.0, 500.0)
    d_iso = gravity.bending_isotropic(1.0, 500.0)
    assert abs(d_clk / (2.0 / 500.0) - 1.0) < 5.0 / 500.0
    assert abs(d_iso / d_clk - 2.0) < 1e-2


def test_CRY_NEW_273_gravity_quantum_walk_fall() -> None:
    """Holds: on the walk (cos w = cos m cos q, q = kx/2), a body falling from rest at N_0 has local speed
    (v/c)^2 = 1 - sin^2 m / sin^2(m N_0/N) = (1 - (N/N_0)^2)(1 - m^2/3) + O(m^4) -> 1 - (N/N_0)^2 as m -> 0,
    and turns back at N/N_0 = m/(pi - m) (u_turn = 1 - 2m/pi < 1, strictly outside the horizon)."""
    import sympy as sp
    from physics.modem import translation as D

    m, r, w, q = sp.symbols("m r w q", positive=True)
    # Implicit differentiation of cos(w) = cos(m) cos(q): sin(w) dw = cos(m) sin(q) dq
    dw_dq_sq = (sp.cos(m) ** 2 * (1 - sp.cos(q) ** 2)) / sp.sin(w) ** 2
    dw_dq_sq = dw_dq_sq.subs(sp.cos(q), sp.cos(w) / sp.cos(m))
    assert sp.simplify(dw_dq_sq - (1 - sp.sin(m) ** 2 / sp.sin(w) ** 2)) == 0
    ser = sp.series((1 - sp.sin(m) ** 2 / sp.sin(m * r) ** 2), m, 0, 4).removeO()
    assert sp.simplify(ser - (1 - 1 / r ** 2) * (1 - m ** 2 / 3)) == 0

    h = 1e-6
    for m_val, n0, n_val in ((0.2, 1.0, 0.8), (0.4, 1.0, 0.6), (0.5, 0.9, 0.5)):
        w_val = m_val * n0 / n_val
        kx = 2.0 * math.acos(math.cos(w_val) / math.cos(m_val))
        v_fd = 2.0 * (D.walk_omega(m_val, kx + h, 0.0, 0.0) - D.walk_omega(m_val, kx - h, 0.0, 0.0)) / (2.0 * h)
        assert abs(v_fd ** 2 - gravity.walk_fall_speed_sq(m_val, n0, n_val)) < 1e-9

    half = alphabet.half_turn()                          # the band edge, a half turn
    for m_val in (0.1, 0.4, 1.0):
        n_turn = gravity.walk_turn_back_clock(m_val, 1.0)
        assert abs(n_turn - m_val / (half - m_val)) < 1e-15
        assert abs(gravity.walk_fall_speed_sq(m_val, 1.0, n_turn)) < 1e-14
        u_turn = gravity.walk_turn_back_u(m_val)
        assert abs(u_turn - (1.0 - 2.0 * m_val / half)) < 1e-15
        assert 0.0 < u_turn < 1.0


def test_only_fierz_pauli_trace_subtraction_cancels_monopole_radiation() -> None:
    """Result (CRY-1371): over all trace-subtraction coefficients c in 2 Tr(eta dPsi eta dPsi) - c (Tr eta dPsi)^2,
    the isotropic quadrupole flux average (7 - c)/30 A:A + (1 - 3c)/30 T^2 on a monopole A = (T/3) I (A:A = T^2/3)
    equals (1 - c)/9 T^2, vanishing iff c = 1 (Fierz-Pauli); 4D trace removal c = 1/2 leaves 1/18 T^2 and Euclidean
    trace fixing c = 0 leaves 1/9 T^2."""
    import sympy as sp

    c, T = sp.symbols("c T")
    avg = (7 - c) / 30 * (T ** 2 / 3) + (1 - 3 * c) / 30 * T ** 2
    assert sp.simplify(avg - (1 - c) / 9 * T ** 2) == 0
    assert avg.subs(c, 1) == 0
    assert sp.simplify(avg.subs(c, sp.Rational(1, 2)) - sp.Rational(1, 18) * T ** 2) == 0
    assert sp.simplify(avg.subs(c, 0) - sp.Rational(1, 9) * T ** 2) == 0


def test_CRY_NEW_274_gravity_statistical_horizon() -> None:
    """Holds (with T_H = kappa/(2 pi) = 1/(8 pi M) from CRY-870): from N^2 = 1 - 2M/R, kappa = 1/(4M) and A = 16 pi M^2;
    integrating dM = T_H dS gives S = 4 pi M^2 = A/4, with Tolman T N = T_inf."""
    import sympy as sp
    from physics.modem import translation as D

    M_s, R_s = sp.symbols("M R", positive=True)
    n2 = 1 - 2 * M_s / R_s
    kappa_s = sp.diff(n2, R_s).subs(R_s, 2 * M_s) / 2
    h = alphabet.half_turn_exact()                       # pi, the half turn
    area_s = 4 * h * (2 * M_s) ** 2
    t_h = kappa_s / (2 * h)
    s_s = sp.integrate(1 / t_h, (M_s, 0, M_s))
    assert sp.simplify(kappa_s - 1 / (4 * M_s)) == 0
    assert sp.simplify(area_s - 16 * h * M_s ** 2) == 0
    assert sp.simplify(t_h - 1 / (8 * h * M_s)) == 0
    assert sp.simplify(s_s - area_s / 4) == 0

    for M_f in (Fraction(1), Fraction(3), Fraction(5, 2)):
        assert D.surface_gravity(M_f) == Fraction(1, 4) / M_f
        assert D.temperature(M_f) == D.surface_gravity(M_f) / 2
        assert gravity.horizon_entropy_over_pi(M_f) == 4 * M_f ** 2 == D.limit_sphere_area_over_pi(M_f) / 4
    t_inf = Fraction(7, 10)
    for rho_f in (Fraction(3), Fraction(10)):
        n_val = gravity.clock(Fraction(1), rho_f)
        assert (t_inf / n_val) * n_val == t_inf


def _entropic_equivalence_miss() -> str:
    """Compute the entropic base-layer equivalence miss reason directly from information.base_layer_potential and CODATA/PDG."""
    from physics.data import codata, pdg
    from physics.observer.matter.thermo import information

    pots = {
        p: float(information.base_layer_potential(r=20.0, particle=p, eps=1.0, profile="harmonic_continuum", source_strength=0.2)["V_free"])
        for p in ("W", "electron", "proton", "neutrino")
    }
    mp_me = codata.value("proton-electron mass ratio")[0]
    mw_me = pdg.mass("S043").value / codata.value("electron mass energy equivalent in MeV")[0]
    return (
        f"base_layer_potential gives V_free = -H_p (eps_loc - eps) scaling with phase entropy H_p "
        f"(W: 0, electron/proton: log2 5, neutrino: log2 20) rather than inertial mass: "
        f"V_free(p)/V_free(e) = {pots['proton'] / pots['electron']:.3f} against m_p/m_e = {mp_me:.2f}, "
        f"V_free(W)/V_free(e) = {pots['W'] / pots['electron']:.1f} against m_W/m_e = {mw_me:.0f}, "
        f"and V_free(nu)/V_free(e) = {pots['neutrino'] / pots['electron']:.4f} (log2 20 / log2 5)"
    )


@expected_failure(_entropic_equivalence_miss)
def test_entropic_base_layer_obeys_weak_equivalence() -> None:
    """Target (Weak Equivalence Principle: Eotvos 1922; Einstein 1916; MICROSCOPE, Touboul et al., PRL 129, 121102,
    2022, |eta| < 1.5e-15): observer.matter.thermo.information.base_layer_potential couples universally to inertial
    mass, so V_free(p)/V_free(e) = m_p/m_e (CODATA) and V_free(W)/V_free(e) = m_W/m_e (PDG/CODATA) to 1e-12."""
    from physics.data import codata, pdg
    from physics.observer.matter.thermo import information

    pots = {
        p: float(information.base_layer_potential(r=20.0, particle=p, eps=1.0, profile="harmonic_continuum", source_strength=0.2)["V_free"])
        for p in ("W", "electron", "proton")
    }
    mp_me = codata.value("proton-electron mass ratio")[0]
    mw_me = pdg.mass("S043").value / codata.value("electron mass energy equivalent in MeV")[0]
    assert abs((pots["proton"] / pots["electron"]) / mp_me - 1.0) < 1e-12
    assert abs((pots["W"] / pots["electron"]) / mw_me - 1.0) < 1e-12


def test_the_horizon_is_where_the_inversion_meets_itself() -> None:
    """Run 2530. The two poles of the projection: the inversion rho -> M^2/(4 rho) sends the smallest isotropic radius
    to the largest, keeps the areal radius R = rho psi^2 and turns the clock N to -N (old map CRY-1284, in Lean): in the
    projection's own u = M/(2 rho) it is u -> 1/u (modem.projection), a mirror of the projection, not a place beyond
    the stop (gravity refuses rho < M/2, run 2710). It
    meets itself at rho = M/2, the horizon: R = 2M is the least areal radius, A = 16 pi M^2, and the surface holds
    S = A/4 = 4 pi M^2 (CRY-NEW-274). For N holons of the proton's mass with the machine's alpha_G = 2^-127 (put in,
    run 2530): S = 4 pi N^2 2^-127, one nat at N = 2^63.5/sqrt(4 pi)."""
    import math
    from physics.modem import projection as P
    for M in (Fraction(1), Fraction(3), Fraction(5, 2)):
        for rho in (M, 4 * M, 50 * M):
            u = gravity.u_of(M, rho)
            inv = M * M / (4 * rho)
            assert inv * P.ruler(1 / u) == gravity.areal_radius(M, rho)
            assert P.clock(1 / u) == -gravity.clock(M, rho)
            assert gravity.areal_radius(M, rho) >= gravity.areal_radius(M, M / 2) == 2 * M
        assert gravity.clock(M, M / 2) == 0
        assert gravity.horizon_entropy_over_pi(M) == (2 * M) ** 2          # S/pi = R^2 = A/(4 pi)
    aG = P.gravitational_coupling(reading_point())
    T = alphabet.turn()                                  # 4 pi, two turns
    S = lambda N: 2 * T * N * N * float(aG)
    assert abs(S(2 ** 63.5 / math.sqrt(2 * T)) - 1) < 1e-12


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
