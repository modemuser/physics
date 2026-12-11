"""Tests for physics.config and physics.info (Shannon/Jaynes entropic formulation and consistency audit)."""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from .. import atom, config, gravity, info, screen


SLOW: list = []


def test_CRY_NEW_16_config_entries_and_cascade():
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
        assert s.kind in ("given", "put in", "interpretation")
        assert len(s.meaning) > 5 and len(s.used_by) >= 1

    # Cascade 1: changing eps changes info.heat, screen.phase_window_bits, and joint_phase_entropy
    h_default = info.heat(2.0)
    pw_default = screen.phase_window_bits((-1, -1, -1, 0))
    v_default = info.joint_phase_entropy([0.1], Z=1)["V_eff"][0]
    with config.override(eps=2.5):
        assert abs(info.heat(2.0) - 2.5 * h_default / 1.0) < 1e-12
        pw_25 = screen.phase_window_bits((-1, -1, -1, 0))
        assert abs(pw_25["heat_eps_units"] - 2.5 * pw_default["bits"]) < 1e-12
        v_25 = info.joint_phase_entropy([0.1], Z=1)["V_eff"][0]
        assert abs(v_25 - 2.5 * v_default) < 1e-12

    # Cascade 2: reflection_order -> reversed reverses five_chi cycle
    chi_fwd = screen.five_chi()
    rev_order = tuple(reversed(config.DEFAULTS["reflection_order"].value))
    with config.override(reflection_order=rev_order):
        chi_rev = screen.five_chi()
        assert chi_rev[0] == chi_fwd[0] and chi_rev[1] == chi_fwd[4]

    # Cascade 3: shell_drop threshold moves atom.closed_shells()
    with config.override(shell_drop=0.6):
        assert len(atom.closed_shells()) <= len(atom.MEASURED_CLOSURES)


def test_CRY_NEW_16_shannon_and_jaynes_maxent():
    """Shannon bits, first law dE = eps dH, and Jaynes max-entropy strictly beats perturbed distributions."""
    assert abs(info.phase_bits((-1, -1, -1, 0)) - math.log2(5.0)) < 1e-12
    assert abs(info.phase_bits((0, 0, 0, 0)) - math.log2(21.0)) < 1e-12
    assert abs(info.first_law(3.0, eps=0.5) - 1.5) < 1e-12

    energies = [0.0, 1.0, 2.0, 4.0]
    res_eps = info.maxent_at_eps(energies, eps=1.5)
    # Verify exact correspondence with maxent_from_mean at the achieved mean energy
    res_mean = info.maxent_from_mean(energies, res_eps["mean_E"])
    assert abs(res_mean["eps_implied"] - 1.5) < 1e-9
    assert abs(res_mean["H_bits"] - res_eps["H_bits"]) < 1e-11
    assert np.allclose(res_mean["probs"], res_eps["probs"], atol=1e-9)

    # Any mean-preserving perturbation p + delta with sum delta = 0, sum delta * E = 0 strictly lowers H
    p0 = np.array(res_mean["probs"])
    v_null = np.array([-2.0, 3.0, -1.0, 0.0])  # sum=0, dot(v, E) = 0 + 3 - 2 + 0 = +1 -> adjust!
    # Solve sum d=0, d[3]=0.01 -> d[2]=-0.03, d[0]+d[1]=0.02, d[1]+2*(-0.03)+4*(0.01)=0 -> d[1]=0.02, d[0]=0.0
    delta = np.array([0.0, 0.02, -0.03, 0.01])
    assert abs(np.sum(delta)) < 1e-15 and abs(np.dot(delta, energies)) < 1e-15
    assert info.shannon_entropy(p0 + delta) < res_mean["H_bits"] - 1e-5


def test_CRY_NEW_16_screen_particles_and_entropic_1_over_r():
    """Electron = -chi, proton = 3 quarks (ground 5 = +chi phases), and e8_inner_K gives 1/r force."""
    e_data = info.particle_phases("electron")
    p_data = info.particle_phases("proton")
    nu_data = info.particle_phases("neutrino")
    assert e_data["m"] == (1, 1, 1, 0) and len(e_data["phases"]) == 5
    assert p_data["m"] == (-1, -1, -1, 0) and len(p_data["phases"]) == 5
    assert p_data["triples_count"] == 750
    assert nu_data["m"] == (0, 0, 0, 0) and len(nu_data["phases"]) == 20

    rs = np.array([6.0, 8.0, 10.0, 14.0, 20.0, 28.0])
    ks = 1.0 / (math.pi * rs)

    r_e8 = info.joint_phase_entropy(ks, Z=1, constraint="e8_inner_K", eps=1.0)
    slope_e8, _ = np.polyfit(np.log(rs), np.log(-r_e8["V_eff"]), 1)
    assert -1.02 < slope_e8 < -0.98
    assert abs(r_e8["leading_g_eff"] - 1.2) < 1e-12

    r_ph = info.joint_phase_entropy(ks, Z=1, constraint="phase_only_K", eps=1.0)
    slope_ph, _ = np.polyfit(np.log(rs), np.log(-r_ph["V_eff"]), 1)
    assert -2.02 < slope_ph < -1.98
    assert r_ph["leading_g_eff"] == 0.0

    r_loc = info.joint_phase_entropy(ks, Z=1, constraint="local_fibre", eps=1.0)
    assert np.allclose(r_loc["V_eff"], 0.0)


def test_CRY_NEW_16_exchange_rate_consistency_audit():
    """Consistency table flags compatible vs incompatible exchange rates across H-027, H-028, hinge, Boltzmann weights."""
    tbl = {row["id"]: row for row in info.consistency_table(eps=1.0, M_horizon=1.0, alpha=Fraction(2, 3), omega=Fraction(1, 3))}
    assert len(tbl) == 7
    assert tbl["H-027"]["serves_single_eps"] is True
    assert tbl["CRY-NEW-16"]["serves_single_eps"] is True
    assert tbl["WAL-015/H-100"]["serves_single_eps"] is True
    assert tbl["WAL-013/Hinge"]["serves_single_eps"] is True
    assert tbl["H-028"]["serves_single_eps"] is False
    assert tbl["WAL-015/CRY-870"]["serves_single_eps"] is False


def test_CRY_NEW_17_base_layer_field_and_gradient():
    """Base-layer field (alpha, omega) satisfies alpha+omega=1, matches gravity.clock, and yields 1/r eps_loc gradient."""
    # Flat default
    a0, o0 = info.base_shares()
    assert abs(a0 + o0 - 1.0) < 1e-13 and abs(info.base_clock() - 1.0) < 1e-13
    assert abs(info.local_eps() - config.get("eps")) < 1e-13

    # Config cascade on flat base_field and eps
    with config.override(eps=2.5, base_field={"profile": "flat", "alpha": 0.75, "omega": 0.25, "source_strength": 0.2}):
        assert abs(info.base_clock() - 3.0) < 1e-12
        assert abs(info.local_eps() - (2.5 / 3.0)) < 1e-12

    # Continuum harmonic comparison against gravity.clock
    rs = np.array([6.0, 8.0, 10.0, 14.0, 20.0, 28.0])
    M = 0.2
    for r in rs:
        n_info = info.base_clock(r=float(r), profile="harmonic_continuum", source_strength=M)
        n_grav = float(gravity.clock(Fraction(1, 5), Fraction(int(r))))
        assert abs(n_info - n_grav) < 1e-13
        assert abs(info.local_eps(r=float(r), eps=1.0, profile="harmonic_continuum", source_strength=M) - 1.0 / n_info) < 1e-13

    # Radial 1/r scaling for both continuum and BCC harmonic base layer
    pot_cont = info.base_layer_potential(r=rs, particle="electron", eps=1.0, profile="harmonic_continuum", source_strength=M)
    slope_eps_c, _ = np.polyfit(np.log(rs), np.log(pot_cont["delta_eps_loc"]), 1)
    assert -1.02 < slope_eps_c < -0.98
    assert np.all(pot_cont["V_free"] < 0.0) and np.all(pot_cont["V_write"] > 0.0)
    assert np.all(np.abs(pot_cont["V_free"]) / pot_cont["H_bits"] > np.abs(pot_cont["V_gravity_unit"]))

    ks = 1.0 / (math.pi * rs)
    pot_bcc = info.base_layer_potential(K_val=ks, particle="electron", eps=1.0, profile="harmonic_bcc", source_strength=0.2)
    slope_v_b, _ = np.polyfit(np.log(rs), np.log(-pot_bcc["V_free"]), 1)
    assert -1.02 < slope_v_b < -0.98

    pot_nu = info.base_layer_potential(K_val=ks, particle="neutrino", eps=1.0, profile="harmonic_bcc", source_strength=0.2)
    assert abs(float(pot_nu["V_free"][0] / pot_bcc["V_free"][0]) - math.log2(20.0) / math.log2(5.0)) < 1e-12
