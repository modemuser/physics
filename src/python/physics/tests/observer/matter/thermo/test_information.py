"""Tests for physics.config and physics.observer.matter.thermo.information (Shannon/Jaynes entropic formulation and consistency audit)."""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics.data import nist as atom
from physics.observer.atoms import targets
from physics.math import alphabet
from physics import config
from physics.observer.spacetime import gravity
from physics.modem import projection
from physics.observer.matter.thermo import information
from physics.modem import screen


SLOW: list[str] = []


def _allclose(a: Any, b: Any, atol: float = 1e-12, rtol: float = 0.0) -> bool:
    aa = np.asarray(a, dtype=np.float64)
    bb = np.asarray(b, dtype=np.float64)
    return bool((np.abs(aa - bb) <= atol + rtol * np.abs(bb)).all())


def _slope(xs: NDArray[np.float64], ys: Any) -> float:
    yf = np.asarray(ys, dtype=np.float64)
    return float(np.polyfit(np.log(xs), np.log(yf), 1)[0])


def test_ONE_016_config_entries_and_cascade():
    """Every put-in/given/interpretation lives in config.SETTINGS and overrides cascade downstream."""
    for req in (
        "eps",
        "k_B",
        "mass_angle",
        "a_B",
        "g",
        "shell_drop",
        "reflection_order",
        "label_reading",
        "electron_screen",
        "proton_screen",
        "neutrino_screen",
        "photon_screen",
        "entropic_constraint",
        "net_potential",
    ):
        s = config.setting(req)
        assert s.kind in ("given", "put in", "interpretation", "numerics")   # a_B, g, shell_drop: numerics since 16 Dec
        assert len(s.meaning) > 5 and len(s.used_by) >= 1

    # Cascade 1: changing eps changes information.heat (of the modem's phase-window bits) and joint_phase_entropy
    h_default = information.heat(2.0)
    pw_default = screen.phase_window_bits((-1, -1, -1, 0))
    v_default = information.joint_phase_entropy([0.1], Z=1)["V_eff"][0]
    with config.override(eps=2.5):
        assert abs(information.heat(2.0) - 2.5 * h_default / 1.0) < 1e-12
        pw_25 = screen.phase_window_bits((-1, -1, -1, 0))
        assert pw_25["bits"] == pw_default["bits"] and "eps" not in pw_25
        assert abs(information.heat(pw_25["bits"]) - 2.5 * pw_default["bits"]) < 1e-12
        v_25 = information.joint_phase_entropy([0.1], Z=1)["V_eff"][0]
        assert abs(v_25 - 2.5 * v_default) < 1e-12

    # Cascade 2: reflection_order -> reversed reverses five_chi cycle
    chi_fwd = screen.five_chi()
    rev_order = tuple(reversed(config.DEFAULTS["reflection_order"].value))
    with config.override(reflection_order=rev_order):
        chi_rev = screen.five_chi()
        assert chi_rev[0] == chi_fwd[0] and chi_rev[1] == chi_fwd[4]

    # Cascade 3: shell_drop threshold moves atom.closed_shells()
    with config.override(shell_drop=0.6):
        assert len(atom.closed_shells()) <= len(targets.MEASURED_CLOSURES)


def test_ONE_016_shannon_and_jaynes_maxent():
    """Shannon bits, first law dE = eps dH, and Jaynes max-entropy strictly beats perturbed distributions."""
    assert abs(information.phase_bits((-1, -1, -1, 0)) - math.log2(5.0)) < 1e-12
    assert abs(information.phase_bits((0, 0, 0, 0)) - math.log2(21.0)) < 1e-12
    assert abs(information.first_law(3.0, eps=0.5) - 1.5) < 1e-12

    energies = [0.0, 1.0, 2.0, 4.0]
    res_eps = information.maxent_at_eps(energies, eps=1.5)
    # Verify exact correspondence with maxent_from_mean at the achieved mean energy
    res_mean = information.maxent_from_mean(energies, res_eps["mean_E"])
    assert abs(res_mean["eps_implied"] - 1.5) < 1e-9
    assert abs(res_mean["H_bits"] - res_eps["H_bits"]) < 1e-11
    assert _allclose(res_mean["probs"], res_eps["probs"], atol=1e-9)

    # Any mean-preserving perturbation p + delta with sum delta = 0, sum delta * E = 0 strictly lowers H
    p0 = np.array(res_mean["probs"], dtype=np.float64)
    # Solve sum d=0, d[3]=0.01 -> d[2]=-0.03, d[0]+d[1]=0.02, d[1]+2*(-0.03)+4*(0.01)=0 -> d[1]=0.02, d[0]=0.0
    delta = np.array([0.0, 0.02, -0.03, 0.01], dtype=np.float64)
    e_arr = np.array(energies, dtype=np.float64)
    assert abs(float(delta.sum())) < 1e-15 and abs(float((delta * e_arr).sum())) < 1e-15
    assert information.shannon_entropy(p0 + delta) < res_mean["H_bits"] - 1e-5


def test_ONE_016_screen_particles_and_entropic_1_over_r():
    """Electron = -chi, proton = 3 quarks (ground 5 = +chi phases), and e8_inner_K gives 1/r force."""
    e_data = information.particle_phases("electron")
    p_data = information.particle_phases("proton")
    nu_data = information.particle_phases("neutrino")
    assert e_data["m"] == (1, 1, 1, 0) and len(e_data["phases"]) == 5
    assert p_data["m"] == (-1, -1, -1, 0) and len(p_data["phases"]) == 5
    assert p_data["triples_count"] == 750
    assert nu_data["m"] == (0, 0, 0, 0) and len(nu_data["phases"]) == 20

    rs = np.array([6.0, 8.0, 10.0, 14.0, 20.0, 28.0])
    ks = 1.0 / (alphabet.half_turn() * rs)              # 1/(pi r), pi the half turn

    r_e8 = information.joint_phase_entropy(ks, Z=1, constraint="e8_inner_K", eps=1.0)
    slope_e8 = _slope(rs, -np.asarray(r_e8["V_eff"], dtype=np.float64))
    assert -1.02 < slope_e8 < -0.98  # tolerance: ±0.02 covers subleading O(1/r^2) corrections in log Z over r = 6..28
    assert abs(r_e8["leading_g_eff"] - 1.2) < 1e-12

    r_ph = information.joint_phase_entropy(ks, Z=1, constraint="phase_only_K", eps=1.0)
    slope_ph = _slope(rs, -np.asarray(r_ph["V_eff"], dtype=np.float64))
    assert -2.02 < slope_ph < -1.98  # tolerance: ±0.02 covers subleading O(1/r^2) corrections in log Z over r = 6..28
    assert r_ph["leading_g_eff"] == 0.0

    r_loc = information.joint_phase_entropy(ks, Z=1, constraint="local_fibre", eps=1.0)
    assert _allclose(r_loc["V_eff"], 0.0)


def test_ONE_016_exchange_rate_consistency_audit():
    """Consistency table flags compatible vs incompatible exchange rates across H-027, H-028, hinge, Boltzmann weights."""
    tbl = {row["id"]: row for row in information.consistency_table(eps=1.0, M_horizon=1.0, alpha=Fraction(2, 3), omega=Fraction(1, 3))}
    assert len(tbl) == 7
    assert tbl["H-027"]["serves_single_eps"] is True
    assert tbl["ONE-016"]["serves_single_eps"] is True
    assert tbl["WAL-015/H-100"]["serves_single_eps"] is True
    assert tbl["WAL-013/Hinge"]["serves_single_eps"] is True
    assert tbl["H-028"]["serves_single_eps"] is False
    assert tbl["WAL-015/CRY-870"]["serves_single_eps"] is False


def test_ONE_017_base_layer_field_and_gradient():
    """Base-layer field (alpha, omega) satisfies alpha+omega=1, matches gravity.clock, and yields 1/r eps_loc gradient."""
    # Flat default
    a0, o0 = information.base_shares()
    assert abs(a0 + o0 - 1.0) < 1e-13 and abs(information.base_clock() - 1.0) < 1e-13
    assert abs(information.local_eps() - config.get("eps")) < 1e-13

    # Config cascade on flat base_field and eps
    with config.override(eps=2.5, base_field={"profile": "flat", "alpha": 0.75, "omega": 0.25, "source_strength": 0.2}):
        assert abs(information.base_clock() - 3.0) < 1e-12
        assert abs(information.local_eps() - (2.5 / 3.0)) < 1e-12

    # Continuum harmonic comparison against gravity.clock
    rs = np.array([6.0, 8.0, 10.0, 14.0, 20.0, 28.0])
    M = 0.2
    for r in rs:
        n_info = information.base_clock(r=float(r), profile="harmonic_continuum", source_strength=M)
        n_grav = float(gravity.clock(Fraction(1, 5), Fraction(int(r))))
        assert abs(n_info - n_grav) < 1e-13
        assert abs(information.local_eps(r=float(r), eps=1.0, profile="harmonic_continuum", source_strength=M) - 1.0 / n_info) < 1e-13

    # Radial 1/r scaling for both continuum and BCC harmonic base layer
    pot_cont = information.base_layer_potential(r=rs, particle="electron", eps=1.0, profile="harmonic_continuum", source_strength=M)
    slope_eps_c = _slope(rs, pot_cont["delta_eps_loc"])
    assert -1.02 < slope_eps_c < -0.98  # tolerance: ±0.02 covers O(M/r) subleading deviation in 1/N - 1 = 2u/(1 - u) over r = 6..28
    v_free_c = np.asarray(pot_cont["V_free"], dtype=np.float64)
    v_write_c = np.asarray(pot_cont["V_write"], dtype=np.float64)
    h_bits_c = np.asarray(pot_cont["H_bits"], dtype=np.float64)
    v_grav_c = np.asarray(pot_cont["V_gravity_unit"], dtype=np.float64)
    assert bool((v_free_c < 0.0).all()) and bool((v_write_c > 0.0).all())
    assert bool((np.abs(v_free_c) / h_bits_c > np.abs(v_grav_c)).all())

    ks = 1.0 / (alphabet.half_turn() * rs)              # 1/(pi r), pi the half turn
    pot_bcc = information.base_layer_potential(K_val=ks, particle="electron", eps=1.0, profile="harmonic_bcc", source_strength=0.2)
    slope_v_b = _slope(rs, -np.asarray(pot_bcc["V_free"], dtype=np.float64))
    assert -1.02 < slope_v_b < -0.98  # tolerance: ±0.02 covers O(M K) subleading deviation in BCC base-layer potential over r = 6..28

    pot_nu = information.base_layer_potential(K_val=ks, particle="neutrino", eps=1.0, profile="harmonic_bcc", source_strength=0.2)
    assert abs(float(pot_nu["V_free"][0] / pot_bcc["V_free"][0]) - math.log2(20.0) / math.log2(5.0)) < 1e-12


def test_ONE_018_two_sides_stream_temperature_exact():
    """Verify exact 1/T_stream = dh_nat/domega = ln(alpha/omega) = ln N = -2 phi and strict separation from eps."""
    # 1. Config holds both sides explicitly and consistency_table distinguishes them
    assert config.get("stream_temperature_side")["side"] == "machine"
    assert config.get("observer_price_side")["side"] == "observer"
    assert config.get("base_field")["window_ticks"] == 30
    rows = {row["id"]: row for row in information.consistency_table(alpha=6, omega=9)}
    assert rows["WAL-015/CRY-870"]["side"] == "machine"
    assert rows["WAL-015/CRY-870"]["serves_single_eps"] is False
    for obs_id in ("H-027", "ONE-016", "WAL-015/H-100", "WAL-013/Hinge"):
        assert rows[obs_id]["side"] == "observer"

    # 2. Exact identity 1/T_stream = dh_nat/domega = ln(alpha/omega) = ln N = -2 phi across u and projection.from_counts
    h_step = 1e-7
    for u_val in (-0.3, 0.0, 0.02, 0.1, 0.25, 0.6):
        omega = 0.5 * (1.0 + u_val)
        alpha = 0.5 * (1.0 - u_val)
        n_val = alpha / omega
        phi_val = math.atanh(u_val)
        dh_domega = (information.binary_entropy(omega + h_step, "nat") - information.binary_entropy(omega - h_step, "nat")) / (2.0 * h_step)
        with config.override(base_field={"profile": "flat", "alpha": alpha, "omega": omega, "source_strength": 0.2, "window_ticks": 30}):
            stats = information.base_layer_statistics()
            m = stats["machine"]
            assert abs(m["inv_T_stream"] - math.log(alpha / omega)) < 1e-15
            assert abs(m["inv_T_stream"] - math.log(n_val)) < 1e-15
            assert abs(m["inv_T_stream"] - (-2.0 * phi_val)) < 1e-14
            assert abs(m["inv_T_stream"] - (-2.0 * m["phi"])) < 1e-14
            assert abs(m["inv_T_stream"] - dh_domega) < 1e-9
            assert abs(m["spread"] - alpha * omega) < 1e-15

    # Match against projection.from_counts (6 even, 9 odd => alpha=6/15, omega=9/15, N=2/3 < 1, T_stream < 0)
    hg = projection.from_counts(6, 9)
    assert hg.N is not None and hg.phi is not None
    with config.override(base_field={"profile": "flat", "alpha": float(hg.alpha), "omega": float(hg.omega), "source_strength": 0.2, "window_ticks": 30}):
        inv_t_hg = information.stream_inv_temperature()
        t_hg = information.stream_temperature()
        assert abs(inv_t_hg - math.log(float(hg.N))) < 1e-15
        assert abs(inv_t_hg - (-2.0 * hg.phi)) < 1e-14
        assert t_hg < 0.0
        assert abs(t_hg - 1.0 / inv_t_hg) < 1e-14

    # 3. Flat space gives T_stream = inf; near a body N < 1 gives omega > alpha and T_stream < 0
    assert information.stream_inv_temperature(profile="flat") == 0.0
    assert math.isinf(information.stream_temperature(profile="flat"))

    r_arr = np.arange(8.0, 29.0, 2.0)
    st_cont = information.base_layer_statistics(r=r_arr, eps=1.0, profile="harmonic_continuum", source_strength=0.2)
    mach: dict[str, NDArray[np.float64]] = st_cont["machine"]
    obs: dict[str, NDArray[np.float64]] = st_cont["observer"]
    assert bool((mach["N"] < 1.0).all())
    assert bool((mach["omega"] > mach["alpha"]).all())
    assert bool((mach["phi"] > 0.0).all())
    assert bool((mach["T_stream"] < 0.0).all())
    assert _allclose(mach["inv_T_stream"], -2.0 * mach["phi"], atol=1e-15)
    assert _allclose(obs["eps_loc"], 1.0 / mach["N"], atol=1e-15)

    # 4. Strict separation: changing observer eps moves eps_loc linearly and leaves machine side invariant
    st_scaled = information.base_layer_statistics(r=r_arr, eps=3.7, profile="harmonic_continuum", source_strength=0.2)
    for key in ("alpha", "omega", "u", "N", "phi", "spread", "h_nat", "h_bit", "inv_T_stream", "T_stream"):
        assert _allclose(st_scaled["machine"][key], mach[key], atol=1e-15, rtol=1e-15)
    assert _allclose(st_scaled["observer"]["eps_loc"], 3.7 * obs["eps_loc"], atol=1e-14)

    # 5. Radial scaling: 1-N, phi, -1/T_stream, delta_eps_loc ~ 1/r; |T_stream| ~ r; spread deficit ~ 1/r^2
    slope_one_minus_n = _slope(r_arr, 1.0 - mach["N"])
    slope_phi = _slope(r_arr, mach["phi"])
    slope_inv_t = _slope(r_arr, -mach["inv_T_stream"])
    slope_deps = _slope(r_arr, obs["delta_eps_loc"])
    slope_t = _slope(r_arr, -mach["T_stream"])
    slope_spread_def = _slope(r_arr, 0.25 - mach["spread"])
    assert -1.06 < slope_one_minus_n < -0.95  # tolerance: [-1.06, -0.95] covers O(u) remainder in 1 - N = 2u/(1 + u) over r = 8..28
    assert -1.02 < slope_phi < -0.98  # tolerance: ±0.02 covers O(u^3) remainder in atanh(u) over r = 8..28
    assert -1.02 < slope_inv_t < -0.98  # tolerance: ±0.02 covers O(u^3) remainder in -2 atanh(u) over r = 8..28
    assert -1.06 < slope_deps < -0.95  # tolerance: [-1.06, -0.95] covers O(u) remainder in 1/N - 1 = 2u/(1 - u) over r = 8..28
    assert 0.98 < slope_t < 1.02  # tolerance: ±0.02 covers O(u^3) remainder in 1/(2 atanh(u)) over r = 8..28
    assert -2.02 < slope_spread_def < -1.98  # tolerance: ±0.02 covers O(u^4) remainder in 1/4 - alpha*omega = u^2/4 over r = 8..28

    # 6. Sharp 0/1 stream sampling reproduces mean omega and Bernoulli spread alpha*omega/B
    sim = information.simulate_stream_window(alpha=0.45, omega=0.55, window_ticks=30, n_windows=4000, seed=42)
    assert abs(sim["mean_omega_hat"] - 0.55) < 0.01  # tolerance: ~7 sigma Monte Carlo margin (sigma = 0.00144)
    assert abs(sim["mean_spread_unbiased"] - 0.45 * 0.55) < 0.01  # tolerance: >7 sigma Monte Carlo sampling margin (n_windows = 4000)
    assert abs(sim["empirical_window_var"] - (0.45 * 0.55) / 30.0) < 0.001  # tolerance: ~5.5 sigma sampling error on 4000-window variance (sigma ~ 0.00018)



def test_jaynes_maxent_at_and_above_the_uniform_mean() -> None:
    """Target: Jaynes's maximum-entropy law at its edges. At the uniform mean the distribution is uniform and carries
    log2 n bits (no temperature); with equal energies the same; above the uniform mean the weights 2^(-E/eps) need a
    negative temperature eps < 0 (Purcell and Pound's population inversion), the upper level the more filled."""
    levels = (0.0, 1.0, 2.0, 3.0)
    flat = information.maxent_from_mean(levels, 1.5)
    assert all(abs(p - 0.25) < 1e-12 for p in flat["probs"]) and abs(flat["H_bits"] - 2.0) < 1e-12
    assert math.isinf(flat["eps_implied"])
    same = information.maxent_from_mean((1.0, 1.0, 1.0), 1.0)
    assert abs(same["H_bits"] - math.log2(3)) < 1e-12 and math.isinf(same["eps_implied"])
    inverted = information.maxent_from_mean(levels, 2.5)
    assert abs(inverted["mean_E"] - 2.5) < 1e-9 and inverted["eps_implied"] < 0.0
    assert inverted["probs"][3] > inverted["probs"][0]


if __name__ == "__main__":
    for name in sorted(n for n in globals() if n.startswith("test_")):
        globals()[name]()
        print(f"ok  {name}")
