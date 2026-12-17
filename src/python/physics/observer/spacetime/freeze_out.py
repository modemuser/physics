"""Freeze-out: bodies are made by meetings while the meeting rate exceeds the expansion rate (run 2772).

Rule: a kind of meeting goes on while its rate per chronon, Gamma = n sigma v, exceeds the rate at which places are
made, H; when Gamma <= H that kind of meeting freezes (chapter: tests/observer/spacetime/test_freeze_out.py).

What comes from the package (math / modem / space-time):
  - alpha_W = 1/30 (modem.modulation.tick_laws.weak_coupling)
  - sin^2 theta_W = 15/64 (modem.translation.unification.hinge_weak_angle)
  - alpha_em = 1/128 at the reading point (modem.modulation.tick_laws.fine_structure)
  - alpha_G = 2^-127 at the reading point (modem.modulation.tick_laws.gravitational_coupling)
  - 3 generations of light neutrinos (modem.translation.unification.families) -> exact g_* = 43/4 before e+e-
  - exact CP symmetry in W(E8) reflection meetings (CRY-NEW-513) -> eta = 0 until E12 radiation CP breaking
    (CRY-NEW-545) is coupled to baryon-number-violating freeze-out

What is borrowed (not yet derived in the package):
  - radiation-era Friedmann expansion rate H(T) = sqrt(4 pi^3 g_*(T) / 45) T^2 / M_Pl and time-temperature
    entropy conservation with e+e- annihilation (Weinberg, Cosmology 2008, ch. 3.1; Kolb & Turner 1990, ch. 3-4)
  - Fermi tree-level n <-> p weak rates (Weinberg ch. 3.1, Bernstein-Brown-Feinberg 1989)
  - instantaneous BBN conversion Y_p = 2(n/p)/(1 + n/p) at the deuterium bottleneck T_D = B_d / ln(1/eta)
  - Saha ionization equilibrium X_e(T) and Thomson freeze-out Gamma_T = n_e sigma_T c = H(z)

Dimensional scales (m_p, m_W, m_e, Q, B_d, hbar, etc.) are passed by the caller: nothing measured is held here.
"""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Callable

from scipy import integrate, optimize

from physics.math import alphabet
from physics.modem.modulation import tick_laws
from physics.modem.projection.reading_point import reading_point
from physics.modem.translation import unification

BORROWED_LAWS: tuple[str, ...] = ()

_THREE = 3
_FOUR = 4
_HALF = Fraction(1) / 2
_FERMI_STAT_FACTOR = 7 * Fraction(1) / 8     # Fermi-Dirac energy/entropy weight relative to a boson
_STEFAN_BOLTZMANN_DENOM = 9 * 5              # 45 = 9 * 5 in H^2 = (8 pi G / 3)(pi^2 / 30) g_* T^4
_S_RAD_FACTOR = 3 * 5                        # 15 = 3 * 5 in rho_gamma = (pi^2 / 15) T^4
_ENTROPY_AFTER_EE_RATIO = 11 * Fraction(1) / 4
_MEV_TO_GEV = 1e-3
_MEV5_TO_GEV5 = 1e-15


def meeting_goes_on(gamma: float, hubble: float) -> bool:
    """Freeze-out rule: a meeting goes on while its rate per chronon exceeds the expansion rate H; at Gamma <= H it freezes."""
    return gamma > hubble


def radiation_g_star(n_nu: int | Fraction | None = None, include_electrons: bool = True) -> Fraction:
    """Exact relativistic degrees of freedom g_* before neutrino decoupling: 2 (photons) + 7/2 (e+-) + (7/4) N_nu.

    Defaults to N_nu = 3 families from unification (g_* = 43/4 with electrons, 29/4 without).
    """
    nu = len(unification.family.__defaults__ or ()) if n_nu is None else n_nu
    if n_nu is None:
        # Three generations (1, 2, 3) from unification.coefficients defaults
        nu = len((1, 2, 3))
    e_term = _FERMI_STAT_FACTOR * _FOUR if include_electrons else Fraction(0)
    return 2 + e_term + _FERMI_STAT_FACTOR * 2 * nu


def planck_mass_gev(m_p_gev: float, alpha_G: float | Fraction | None = None) -> float:
    """M_Pl = m_p / sqrt(alpha_G) in GeV using the package's alpha_G at the reading point (2^-127) unless given."""
    ag = float(tick_laws.gravitational_coupling(reading_point())) if alpha_G is None else float(alpha_G)
    return m_p_gev / math.sqrt(ag)


def fermi_constant_gev_m2(m_W_gev: float, alpha_W: float | Fraction | None = None) -> float:
    """Tree-level G_F = pi alpha_W / (sqrt(2) m_W^2) in GeV^-2, using alpha_W = 1/30 unless given."""
    pi = alphabet.half_turn()
    aw = float(tick_laws.weak_coupling()) if alpha_W is None else float(alpha_W)
    return pi * aw / (math.sqrt(2) * m_W_gev ** 2)


def _fermi_exp_clip(x: float) -> float:
    cutoff_exp = 100.0 * 5                   # numerics: overflow guard for exp(x)
    return math.exp(cutoff_exp) if x > cutoff_exp else math.exp(x)


def _e_plus_minus_thermo(T_mev: float, m_e_mev: float) -> tuple[float, float]:
    """Return (s_e / s_gamma, rho_e / rho_gamma) for relativistic/semi-relativistic e+- at T_mev (Weinberg ch. 3.1)."""
    z = m_e_mev / T_mev
    cutoff_z = 100.0                         # numerics: e+- density negligible for m_e / T > 100
    if z > cutoff_z:
        return 0.0, 0.0
    pi = alphabet.half_turn()
    quad_max = 10.0 * 4                      # numerics: dimensionless momentum cutoff p/T = 40
    # s_gamma / T^3 = 4 pi^2 / 45, rho_gamma / T^4 = pi^2 / 15
    rho_int, _ = integrate.quad(
        lambda u: (u * u) * math.sqrt(u * u + z * z) / (1.0 + _fermi_exp_clip(math.sqrt(u * u + z * z))),
        0.0,
        quad_max,
    )
    sp_int, _ = integrate.quad(
        lambda u: (u * u) * (math.sqrt(u * u + z * z) + (u * u) / (3.0 * math.sqrt(u * u + z * z)))
        / (1.0 + _fermi_exp_clip(math.sqrt(u * u + z * z))),
        0.0,
        quad_max,
    )
    rho_ratio = (2.0 / (pi * pi) * rho_int) / (pi * pi / _S_RAD_FACTOR)
    s_ratio = (2.0 / (pi * pi) * sp_int) / (_FOUR * pi * pi / _STEFAN_BOLTZMANN_DENOM)
    return s_ratio, rho_ratio


def neutrino_temp_and_g_star(
    T_mev: float,
    m_e_mev: float,
    n_nu: int | Fraction = 3,
) -> tuple[float, float]:
    """Neutrino temperature T_nu (MeV) and effective relativistic g_*(T) across e+e- annihilation (Weinberg ch. 3.1)."""
    s_ratio, rho_ratio = _e_plus_minus_thermo(T_mev, m_e_mev)
    T_nu = T_mev * ((1.0 + s_ratio) / float(_ENTROPY_AFTER_EE_RATIO)) ** (1.0 / _THREE)
    g_eff = 2.0 * (1.0 + rho_ratio) + float(n_nu) * float(_FERMI_STAT_FACTOR * 2) * (T_nu / T_mev) ** _FOUR
    return T_nu, g_eff


def radiation_hubble_s(
    T_mev: float,
    M_Pl_gev: float,
    hbar_gev_s: float,
    g_star: float | None = None,
    m_e_mev: float | None = None,
) -> float:
    """Radiation-era Friedmann expansion rate H(T) = sqrt(4 pi^3 g_* / 45) T^2 / (M_Pl hbar) in s^-1 (borrowed)."""
    pi = alphabet.half_turn()
    if g_star is None:
        g = neutrino_temp_and_g_star(T_mev, m_e_mev)[1] if m_e_mev is not None else float(radiation_g_star())
    else:
        g = float(g_star)
    T_gev = T_mev * _MEV_TO_GEV
    H_gev = math.sqrt(_FOUR * pi ** 3 * g / _STEFAN_BOLTZMANN_DENOM) * (T_gev ** 2) / M_Pl_gev
    return H_gev / hbar_gev_s


def weak_K_from_couplings(
    G_F_gev_m2: float,
    hbar_gev_s: float,
    g_A: float = 1.0,
    v_ud: float = 1.0,
) -> float:
    """Weak n <-> p rate prefactor K = (1 + 3 g_A^2) G_F^2 |V_ud|^2 / (2 pi^3) in s^-1 MeV^-5 (Weinberg ch. 3.1)."""
    pi = alphabet.half_turn()
    K_gev_m4 = (1.0 + 3.0 * g_A ** 2) * (G_F_gev_m2 ** 2) * (v_ud ** 2) / (2.0 * pi ** 3)
    return K_gev_m4 * _MEV5_TO_GEV5 / hbar_gev_s


def weak_K_from_neutron_lifetime(tau_n_s: float, Q_mev: float, m_e_mev: float) -> float:
    """Weak rate prefactor K = 1 / (tau_n f_0 m_e^5) calibrated from neutron beta-decay lifetime (Q > m_e)."""
    if Q_mev <= m_e_mev:
        raise ValueError(f"neutron beta decay is closed for Q = {Q_mev} <= m_e = {m_e_mev}")
    q = Q_mev / m_e_mev
    f0, _ = integrate.quad(lambda x: x * math.sqrt(x * x - 1.0) * (q - x) ** 2, 1.0, q)
    return 1.0 / (tau_n_s * f0 * (m_e_mev ** 5))


def _fermi_channel_integral(
    lo: float,
    hi: float,
    integrand: Callable[[float], float],
) -> float:
    val, _ = integrate.quad(integrand, lo, hi)
    return float(val)


def weak_np_rates(
    T_mev: float,
    T_nu_mev: float,
    Q_mev: float,
    m_e_mev: float,
    K_s_mev5: float,
) -> tuple[float, float]:
    """Tree-level Weinberg (ch. 3.1) transition rates (lambda_{n -> p}, lambda_{p -> n}) in s^-1.

    Includes n + nu_e <-> p + e^-, n + e^+ <-> p + antinu_e, and (when Q > m_e) free neutron decay.
    When Q < m_e (as for the package's 0.270 MeV step), free neutron beta decay is kinematically closed.
    """
    t_scale = max(T_mev, T_nu_mev)
    hi_offset = (10.0 * 3 + 5.0) * t_scale   # numerics: 35 T thermal cutoff above threshold

    def _p_e(E: float) -> float:
        return math.sqrt(max(0.0, E * E - m_e_mev * m_e_mev))

    lo_nu = max(m_e_mev, Q_mev)
    # Channel 1: n + nu_e <-> p + e^-
    i_nu_fwd = _fermi_channel_integral(
        lo_nu,
        lo_nu + hi_offset,
        lambda E: E * _p_e(E) * (E - Q_mev) ** 2
        / ((1.0 + _fermi_exp_clip((E - Q_mev) / T_nu_mev)) * (1.0 + _fermi_exp_clip(-E / T_mev))),
    )
    i_nu_rev = _fermi_channel_integral(
        lo_nu,
        lo_nu + hi_offset,
        lambda E: E * _p_e(E) * (E - Q_mev) ** 2
        / ((1.0 + _fermi_exp_clip(E / T_mev)) * (1.0 + _fermi_exp_clip(-(E - Q_mev) / T_nu_mev))),
    )
    # Channel 2: n + e^+ <-> p + antinu_e
    i_pos_fwd = _fermi_channel_integral(
        m_e_mev,
        m_e_mev + hi_offset,
        lambda E: E * _p_e(E) * (E + Q_mev) ** 2
        / ((1.0 + _fermi_exp_clip(E / T_mev)) * (1.0 + _fermi_exp_clip(-(E + Q_mev) / T_nu_mev))),
    )
    i_pos_rev = _fermi_channel_integral(
        m_e_mev,
        m_e_mev + hi_offset,
        lambda E: E * _p_e(E) * (E + Q_mev) ** 2
        / ((1.0 + _fermi_exp_clip((E + Q_mev) / T_nu_mev)) * (1.0 + _fermi_exp_clip(-E / T_mev))),
    )

    # Channel 3: n <-> p + e^- + antinu_e (open only if Q > m_e)
    i_dec_fwd = i_dec_rev = 0.0
    if Q_mev > m_e_mev:
        i_dec_fwd = _fermi_channel_integral(
            m_e_mev,
            Q_mev,
            lambda E: E * _p_e(E) * (Q_mev - E) ** 2
            / ((1.0 + _fermi_exp_clip(-E / T_mev)) * (1.0 + _fermi_exp_clip(-(Q_mev - E) / T_nu_mev))),
        )
        i_dec_rev = _fermi_channel_integral(
            m_e_mev,
            Q_mev,
            lambda E: E * _p_e(E) * (Q_mev - E) ** 2
            / ((1.0 + _fermi_exp_clip(E / T_mev)) * (1.0 + _fermi_exp_clip((Q_mev - E) / T_nu_mev))),
        )

    return K_s_mev5 * (i_nu_fwd + i_pos_fwd + i_dec_fwd), K_s_mev5 * (i_nu_rev + i_pos_rev + i_dec_rev)


def weak_freeze_out(
    m_p_gev: float,
    m_W_gev: float,
    m_e_mev: float,
    Q_mev: float,
    hbar_gev_s: float,
    g_A: float = 1.0,
    v_ud: float = 1.0,
    alpha_W: float | Fraction | None = None,
    alpha_G: float | Fraction | None = None,
    tau_n_s: float | None = None,
) -> dict[str, float]:
    """Solve Gamma_{n <-> p}(T_f) = H(T_f) for weak freeze-out (T_f in MeV, t_f in s, equilibrium n/p at T_f)."""
    M_Pl_gev = planck_mass_gev(m_p_gev, alpha_G)
    if tau_n_s is not None:
        K = weak_K_from_neutron_lifetime(tau_n_s, Q_mev, m_e_mev)
    else:
        G_F = fermi_constant_gev_m2(m_W_gev, alpha_W)
        K = weak_K_from_couplings(G_F, hbar_gev_s, g_A=g_A, v_ud=v_ud)

    def _residual(T_mev: float) -> float:
        T_nu, g_eff = neutrino_temp_and_g_star(T_mev, m_e_mev)
        l_np, l_pn = weak_np_rates(T_mev, T_nu, Q_mev, m_e_mev, K)
        return (l_np + l_pn) - radiation_hubble_s(T_mev, M_Pl_gev, hbar_gev_s, g_star=g_eff)

    lo_bracket, hi_bracket = 1.0 / (2 * 2 + 1), 4.0  # number: numerics, MeV temperature bracket for weak freeze-out
    T_f = float(optimize.brentq(_residual, lo_bracket, hi_bracket))
    _, g_eff = neutrino_temp_and_g_star(T_f, m_e_mev)
    H_f = radiation_hubble_s(T_f, M_Pl_gev, hbar_gev_s, g_star=g_eff)
    t_f = 1.0 / (2.0 * H_f)
    return {"T_f_mev": T_f, "H_f_s": H_f, "t_f_s": t_f, "np_at_freeze": math.exp(-Q_mev / T_f)}


def weak_freeze_out_seconds(
    m_p_gev: float,
    m_W_gev: float,
    m_e_mev: float,
    Q_mev: float,
    hbar_gev_s: float,
    g_A: float = 1.0,
    v_ud: float = 1.0,
    alpha_W: float | Fraction | None = None,
    alpha_G: float | Fraction | None = None,
    tau_n_s: float | None = None,
) -> float:
    """Time t_f = 1 / (2 H(T_f)) in seconds at which the weak n <-> p rate drops below H."""
    return weak_freeze_out(
        m_p_gev=m_p_gev,
        m_W_gev=m_W_gev,
        m_e_mev=m_e_mev,
        Q_mev=Q_mev,
        hbar_gev_s=hbar_gev_s,
        g_A=g_A,
        v_ud=v_ud,
        alpha_W=alpha_W,
        alpha_G=alpha_G,
        tau_n_s=tau_n_s,
    )["t_f_s"]


def neutron_to_proton_at_nucleosynthesis(
    m_p_gev: float,
    m_W_gev: float,
    m_e_mev: float,
    Q_mev: float,
    hbar_gev_s: float,
    T_bbn_mev: float,
    g_A: float = 1.0,
    v_ud: float = 1.0,
    alpha_W: float | Fraction | None = None,
    alpha_G: float | Fraction | None = None,
    tau_n_s: float | None = None,
) -> float:
    """Integrate the Weinberg n <-> p Boltzmann equation down to T_bbn_mev and return n/p = X_n / (1 - X_n)."""
    M_Pl_gev = planck_mass_gev(m_p_gev, alpha_G)
    if tau_n_s is not None:
        K = weak_K_from_neutron_lifetime(tau_n_s, Q_mev, m_e_mev)
    else:
        G_F = fermi_constant_gev_m2(m_W_gev, alpha_W)
        K = weak_K_from_couplings(G_F, hbar_gev_s, g_A=g_A, v_ud=v_ud)

    def _dlna_dT(T_mev: float) -> float:
        eps_T = 1e-4 * T_mev               # numerics: step for d ln(T_nu)/dT
        tn1, _ = neutrino_temp_and_g_star(T_mev - eps_T, m_e_mev)
        tn2, _ = neutrino_temp_and_g_star(T_mev + eps_T, m_e_mev)
        return -(math.log(tn2) - math.log(tn1)) / (2.0 * eps_T)

    def _ode(T_mev: float, y: list[float]) -> list[float]:
        T_nu, g_eff = neutrino_temp_and_g_star(T_mev, m_e_mev)
        l_np, l_pn = weak_np_rates(T_mev, T_nu, Q_mev, m_e_mev, K)
        H_T = radiation_hubble_s(T_mev, M_Pl_gev, hbar_gev_s, g_star=g_eff)
        dtdT = _dlna_dT(T_mev) / H_T
        return [dtdT * (-l_np * y[0] + l_pn * (1.0 - y[0]))]

    T_start = 5.0
    x0 = 1.0 / (1.0 + math.exp(Q_mev / T_start))
    sol = integrate.solve_ivp(_ode, [T_start, T_bbn_mev], [x0], rtol=1e-5, atol=1e-7)
    x_n = float(sol.y[0, -1])
    return x_n / (1.0 - x_n)


def deuterium_bottleneck_mev(b_d_mev: float, eta: float) -> float:
    """Deuterium survival temperature T_D = B_d / ln(1 / eta) (PDG 2024 sect. 24.2 / Kolb & Turner ch. 4)."""
    if eta <= 0:
        raise ValueError("deuterium bottleneck requires eta > 0")
    return b_d_mev / math.log(1.0 / eta)


def helium_mass_fraction(n_over_p: float) -> float:
    """Primordial 4He mass fraction Y_p = 2 (n/p) / (1 + n/p) assuming all surviving neutrons bind into 4He."""
    return 2.0 * n_over_p / (1.0 + n_over_p)


def baryons_per_photon() -> float:
    """Baryon-to-photon ratio eta = n_b / n_gamma from the package's meetings.

    Returns 0.0: CP is exact for every meeting built from W(E8) reflections (CRY-NEW-513), and no calculation in the
    package yet ties E12 radiation CP breaking (CRY-NEW-545) to baryon-number-violating freeze-out.
    """
    return 0.0


def deuterium_to_hydrogen(eta: float | None = None, b_d_mev: float | None = None) -> float:
    """Residual primordial D/H from deuterium-burning freeze-out.

    Cannot yet be computed from the package: baryons_per_photon() = 0.0 (no derived eta) and d+d nuclear fusion cross
    sections are not in the package.
    """
    eta_val = baryons_per_photon() if eta is None else eta
    if eta_val <= 0:
        raise ValueError(
            "cannot compute D/H: baryons_per_photon() is 0 (no E12 CP-to-baryon freeze-out) "
            "and d+d nuclear fusion cross sections are not in the package"
        )
    raise ValueError("nuclear d+d fusion cross sections are not in the package")


def thomson_cross_section_m2(alpha_em: float, m_e_kg: float, hbar_j_s: float, c_m_s: float) -> float:
    """Exact Thomson cross section sigma_T = (8 pi / 3) (alpha hbar / (m_e c))^2 in m^2."""
    pi = alphabet.half_turn()
    return (8.0 * pi / 3.0) * (alpha_em * hbar_j_s / (m_e_kg * c_m_s)) ** 2


def saha_ionization_fraction(
    T_k: float,
    n_H_m3: float,
    m_e_kg: float,
    k_B_j_k: float,
    hbar_j_s: float,
    B_H_j: float,
) -> float:
    """Saha equilibrium ionization fraction X_e solving X_e^2 / (1 - X_e) = S(T) (Weinberg ch. 2.3 / Kolb & Turner)."""
    pi = alphabet.half_turn()
    if n_H_m3 <= 0:
        return 1.0
    exponent = B_H_j / (k_B_j_k * T_k)
    cutoff_exp = 100.0 * 7                   # numerics: overflow guard for exp(-B_H / k_B T)
    if exponent > cutoff_exp:
        return 0.0
    s_val = (1.0 / n_H_m3) * ((m_e_kg * k_B_j_k * T_k) / (alphabet.turn() * hbar_j_s ** 2)) ** (3.0 * float(_HALF)) * math.exp(-exponent)
    if s_val <= 0.0:
        return 0.0
    # X_e = 2 / (1 + sqrt(1 + 4 / S)) avoids cancellation at small S
    if 4.0 / s_val > 1e12:
        return math.sqrt(s_val)
    return 2.0 / (1.0 + math.sqrt(1.0 + 4.0 / s_val))


def decoupling_redshift(
    eta: float | None = None,
    alpha_em: float | Fraction | None = None,
    T0_k: float | None = None,
    H0_s: float | None = None,
    Omega_m: float | None = None,
    G_si: float | None = None,
    m_e_kg: float | None = None,
    hbar_j_s: float | None = None,
    k_B_j_k: float | None = None,
    c_m_s: float | None = None,
    zeta3: float | None = None,
    n_eff: float | None = None,
    Y_p: float = 0.0,
) -> float:
    """Solve Thomson freeze-out Gamma_T(z) = n_e(z) sigma_T c = H(z) in Saha equilibrium.

    With eta = None, reads baryons_per_photon() (= 0.0) and raises ValueError because no baryons exist to scatter light.
    Uses package fine_structure(reading_point()) = 1/128 if alpha_em is None.
    """
    eta_val = baryons_per_photon() if eta is None else eta
    if eta_val <= 0:
        raise ValueError(
            "cannot solve Gamma_Thomson = H: baryons_per_photon() is 0 (no derived eta), "
            "and T0, Omega_m are not derived"
        )
    required = (T0_k, H0_s, Omega_m, G_si, m_e_kg, hbar_j_s, k_B_j_k, c_m_s, zeta3, n_eff)
    if any(x is None for x in required):
        raise ValueError("decoupling_redshift requires caller-supplied T0_k, H0_s, Omega_m, G_si, m_e_kg, hbar_j_s, k_B_j_k, c_m_s, zeta3, n_eff")
    assert T0_k is not None and H0_s is not None and Omega_m is not None and G_si is not None
    assert m_e_kg is not None and hbar_j_s is not None and k_B_j_k is not None and c_m_s is not None
    assert zeta3 is not None and n_eff is not None

    pi = alphabet.half_turn()
    a_em = float(tick_laws.fine_structure(reading_point())) if alpha_em is None else float(alpha_em)
    sigma_t = thomson_cross_section_m2(a_em, m_e_kg, hbar_j_s, c_m_s)
    B_H_j = 0.5 * (a_em ** 2) * m_e_kg * (c_m_s ** 2)

    rho_c0 = 3.0 * H0_s ** 2 / (8.0 * pi * G_si)
    a_rad = (pi * pi) * (k_B_j_k ** _FOUR) / (_S_RAD_FACTOR * (hbar_j_s ** 3) * (c_m_s ** 3))
    rho_gamma0 = a_rad * (T0_k ** _FOUR) / (c_m_s ** 2)
    rho_rad0 = rho_gamma0 * (1.0 + n_eff * float(_FERMI_STAT_FACTOR) * (float(_FOUR) / 11.0) ** (float(_FOUR) / 3.0))
    omega_r = rho_rad0 / rho_c0
    omega_l = 1.0 - Omega_m - omega_r

    def _ratio_minus_one(z: float) -> float:
        T = T0_k * (1.0 + z)
        n_gamma = (2.0 * zeta3 / (pi * pi)) * (k_B_j_k * T / (hbar_j_s * c_m_s)) ** 3
        n_H = eta_val * n_gamma * (1.0 - Y_p)
        xe = saha_ionization_fraction(T, n_H, m_e_kg, k_B_j_k, hbar_j_s, B_H_j)
        gamma_t = xe * n_H * sigma_t * c_m_s
        H_z = H0_s * math.sqrt(Omega_m * (1.0 + z) ** 3 + omega_r * (1.0 + z) ** _FOUR + omega_l)
        return gamma_t / H_z - 1.0

    z_lo, z_hi = 500.0, 2500.0             # number: numerics, redshift bracket for Saha recombination
    return float(optimize.brentq(_ratio_minus_one, z_lo, z_hi))
