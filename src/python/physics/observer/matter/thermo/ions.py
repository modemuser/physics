"""Ions and phonons in a metal (run 2773): the atom's nucleus and closed core, Bohm-Staver sound, Ewald lattice
shear, Debye temperatures, jellium coupling, and McMillan / Allen-Dynes critical temperatures.

Provenance of every quantity:
  Package (atoms, nuclei, Ewald, BCS):
    - valence(symbol): Z - core from observer.atoms.valence.occupation(Z) (the Thomas-Fermi screened-field filling
      order of observer.atoms.field.screened; closed inner subshells n < n_max with k == 2 * (2l + 1), or all Z for
      noble gases in data.nist.closed_shells()). Note: for d-shell outliers like Cu (Z=29), the built order gives
      4s^2 3d^9 (Z_v = 11) whereas NIST's measured configuration is 3d^10 4s^1 (Z_v = 1); use_measured=True reads
      valence.measured_configuration(Z).
    - ion_mass(symbol): isotopic abundance-weighted atomic mass (data.iaea / AME, or nuclear binding plus Z m_e) minus
      Z_v * m_e (data.codata).
    - Bohm-Staver longitudinal sound speed c_L = sqrt(Z_v m_e / (3 M)) v_F via superconductivity.bohm_staver_speed.
    - Ewald Coulomb lattice transverse shear speed c_T = sqrt(mu_eff / rho) via observer.matter.star.shear_constants.
    - Thomas-Fermi jellium electron-phonon coupling lambda_jellium = (x/2) ln(1 + 1/x), x = k_s^2 / (4 k_F^2), and
      Morel-Anderson Coulomb pseudopotential mu* = mu / (1 + mu ln(E_F / k_B Theta_D)).
    - Isotope exponent -d ln T_c / d ln M from M entering sound_speed / debye_temperature -> superconductivity.critical_temperature.
  Published tables (physics.data.solids):
    - Atomic number density n_i and crystal structure (Kittel ch. 1 & ch. 6) enter k_F, v_F, and q_D = (6 pi^2 n_i)^(1/3).
    - Published (lambda, omega_ln, omega_2, mu*) in data.solids are NEVER read by the package's own predictions
      (electron_phonon_coupling, debye_temperature, critical_temperature, isotope_exponent); they are used only when
      explicitly testing the standalone formula functions allen_dynes_tc, mcmillan_tc, and mcmillan_isotope_exponent.
"""
from __future__ import annotations

import math

from physics.data import codata, iaea, nist, solids
from physics.math import alphabet
from physics.observer import si
from physics.observer.atoms import valence as atom_valence
from physics.observer.matter import star
from physics.observer.matter.thermo import superconductivity as S

SUBSHELL_LETTERS = "spdfg"
MASS_DERIV_STEP = 1e-4


def _built_subshells(z: int) -> list[tuple[str, int, int]]:
    return atom_valence.occupation(z)


def _measured_subshells(z: int) -> list[tuple[str, int, int]]:
    cfg = atom_valence.measured_configuration(z)
    return [(lvl, 2 * SUBSHELL_LETTERS.index(lvl[-1]) + 1, k) for lvl, k in cfg.items()]


def core_electrons(symbol: str, *, use_measured: bool = False) -> int:
    """Count of closed-core electrons of an atom of `symbol` from observer.atoms.valence."""
    z = iaea.element_z(symbol)
    if z in nist.closed_shells():
        return z
    occ = _measured_subshells(z) if use_measured else _built_subshells(z)
    n_max = max(int(lvl[:-1]) for lvl, _, _ in occ)
    return sum(k for lvl, places, k in occ if int(lvl[:-1]) < n_max and k == 2 * places)


def valence(symbol: str, *, use_measured: bool = False) -> int:
    """Valence charge Z_v = Z - core_electrons(symbol) from the package's atoms."""
    z = iaea.element_z(symbol)
    return z - core_electrons(symbol, use_measured=use_measured)


def ion_mass(symbol: str, mass_number: int | None = None, *, use_measured_valence: bool = False) -> float:
    """Ion mass M in kg: abundance-weighted AME/IAEA atomic mass (or single isotope `mass_number`) less Z_v m_e."""
    z = iaea.element_z(symbol)
    zv = valence(symbol, use_measured=use_measured_valence)
    u_kg = codata.value("atomic mass constant")[0]
    m_e = codata.value("electron mass")[0]
    micro_u = 1e-6

    rows = iaea._first_rows()
    isotopes: list[tuple[float, float]] = []
    for (zs, ns), row in rows.items():
        if not (zs.isdigit() and ns.isdigit() and int(zs) == z):
            continue
        a_num = int(zs) + int(ns)
        am_text = row["atomic_mass"].strip()
        if not am_text:
            continue
        if mass_number is not None:
            if a_num == mass_number:
                return float(am_text) * micro_u * u_kg - zv * m_e
            continue
        ab_text = row["abundance"].strip()
        if ab_text:
            isotopes.append((float(ab_text), float(am_text) * micro_u))

    if mass_number is not None:
        raise KeyError((symbol, mass_number))
    if not isotopes:
        raise KeyError(symbol)
    total_ab = sum(ab for ab, _ in isotopes)
    avg_u = sum(ab * am for ab, am in isotopes) / total_ab
    return avg_u * u_kg - zv * m_e


def electron_density(symbol: str, *, use_measured_valence: bool = False) -> float:
    """Conduction electron density n_e = Z_v * n_i in m^-3 (Z_v from atoms, n_i from data.solids)."""
    return valence(symbol, use_measured=use_measured_valence) * solids.atomic_density(symbol)


def fermi_wavevector(symbol: str, *, use_measured_valence: bool = False) -> float:
    """Free-electron Fermi wavevector k_F = (3 pi^2 n_e)^(1/3) in m^-1."""
    pi = alphabet.half_turn()
    return math.cbrt(3 * pi * pi * electron_density(symbol, use_measured_valence=use_measured_valence))


def fermi_speed(symbol: str, *, use_measured_valence: bool = False) -> float:
    """Free-electron Fermi speed v_F = hbar k_F / m_e in m/s."""
    m_e = codata.value("electron mass")[0]
    return si.value("hbar") * fermi_wavevector(symbol, use_measured_valence=use_measured_valence) / m_e


def fermi_energy(symbol: str, *, use_measured_valence: bool = False) -> float:
    """Free-electron Fermi energy E_F = hbar^2 k_F^2 / (2 m_e) in J."""
    m_e = codata.value("electron mass")[0]
    vf = fermi_speed(symbol, use_measured_valence=use_measured_valence)
    return 0.5 * m_e * vf * vf


def sound_speed(symbol: str, *, mass_kg: float | None = None, use_measured_valence: bool = False) -> float:
    """Bohm-Staver longitudinal sound speed c_L = sqrt(Z_v m_e / (3 M)) v_F via superconductivity.bohm_staver_speed."""
    zv = valence(symbol, use_measured=use_measured_valence)
    m_e = codata.value("electron mass")[0]
    m_ion = ion_mass(symbol, use_measured_valence=use_measured_valence) if mass_kg is None else mass_kg
    vf = fermi_speed(symbol, use_measured_valence=use_measured_valence)
    return S.bohm_staver_speed(zv, m_e / m_ion, vf)


def shear_sound_speed(symbol: str, *, mass_kg: float | None = None, use_measured_valence: bool = False) -> float:
    """Transverse sound speed c_T = sqrt(mu_eff / (n_i M)) from the Ewald Coulomb lattice (matter.star.shear_constants)."""
    zv = valence(symbol, use_measured=use_measured_valence)
    m_ion = ion_mass(symbol, use_measured_valence=use_measured_valence) if mass_kg is None else mass_kg
    ni = solids.atomic_density(symbol)
    pi = alphabet.half_turn()
    a_ws = math.cbrt(3 / (4 * pi * ni))
    lattice = "fcc" if solids.crystal_structure(symbol) == "fcc" else "bcc"
    mu_dimless = float(star.shear_constants(lattice)["mu_eff"])
    e = codata.value("elementary charge")[0]
    eps0 = codata.value("vacuum electric permittivity")[0]
    mu_eff = mu_dimless * ni * (zv * e) ** 2 / (4 * pi * eps0 * a_ws)
    return math.sqrt(mu_eff / (ni * m_ion))


def debye_temperature(symbol: str, *, mass_kg: float | None = None, use_measured_valence: bool = False) -> float:
    """Debye temperature Theta_D = hbar c_D q_D / k_B in K, combining Bohm-Staver c_L and Ewald shear c_T."""
    ni = solids.atomic_density(symbol)
    pi = alphabet.half_turn()
    q_d = math.cbrt(6 * pi * pi * ni)
    c_l = sound_speed(symbol, mass_kg=mass_kg, use_measured_valence=use_measured_valence)
    c_t = shear_sound_speed(symbol, mass_kg=mass_kg, use_measured_valence=use_measured_valence)
    c_d = math.cbrt(3 / (1 / (c_l ** 3) + 2 / (c_t ** 3)))
    return si.value("hbar") * c_d * q_d / si.value("k_B")


def electron_phonon_coupling(symbol: str, *, use_measured_valence: bool = False) -> float:
    """Thomas-Fermi jellium coupling lambda = (x/2) ln(1 + 1/x), x = k_s^2 / (4 k_F^2) = 1 / (pi k_F a_0),
    obtained by averaging V_ph(q, 0) = -4 pi e^2 / (q^2 + k_s^2) over the Fermi sphere (0 <= q <= 2 k_F)."""
    pi = alphabet.half_turn()
    kf = fermi_wavevector(symbol, use_measured_valence=use_measured_valence)
    a0 = codata.value("Bohr radius")[0]
    x = 1 / (pi * kf * a0)
    return 0.5 * x * math.log(1 + 1 / x)


def morel_anderson_mu_star(symbol: str, *, use_measured_valence: bool = False) -> float:
    """Morel-Anderson Coulomb pseudopotential mu* = mu / (1 + mu ln(E_F / (k_B Theta_D))) from the jellium model."""
    mu = electron_phonon_coupling(symbol, use_measured_valence=use_measured_valence)
    ef = fermi_energy(symbol, use_measured_valence=use_measured_valence)
    theta_d = debye_temperature(symbol, use_measured_valence=use_measured_valence)
    return mu / (1 + mu * math.log(ef / (si.value("k_B") * theta_d)))


def mcmillan_tc(lam: float, theta_d: float, mu_star: float) -> float:
    """McMillan (1968, Phys. Rev. 167, 331) critical temperature in K from (lambda, Theta_D, mu*)."""
    denom = lam - mu_star * (1 + 0.62 * lam)  # number: McMillan (1968) denominator coefficient 0.62
    if denom <= 0:
        return 0.0
    return (theta_d / 1.45) * math.exp(-1.04 * (1 + lam) / denom)  # number: McMillan (1968) prefactor 1/1.45 and exponent 1.04


def allen_dynes_tc(lam: float, omega_ln: float, omega_2: float, mu_star: float) -> float:
    """Allen-Dynes (1975, Phys. Rev. B 12, 905) strong-coupling T_c in K from (lambda, omega_ln, omega_2, mu*)."""
    denom = lam - mu_star * (1 + 0.62 * lam)  # number: Allen & Dynes (1975) McMillan exponent denominator 0.62
    if denom <= 0:
        return 0.0
    l1 = 2.46 * (1 + 3.8 * mu_star)  # number: Allen & Dynes (1975) strong-coupling factor Lambda_1
    ratio_w = omega_2 / omega_ln
    l2 = 1.82 * (1 + 6.3 * mu_star) * ratio_w  # number: Allen & Dynes (1975) shape factor Lambda_2
    f1 = math.cbrt(1 + (lam / l1) * math.sqrt(lam / l1))
    f2 = 1 + (ratio_w - 1) * (lam * lam) / (lam * lam + l2 * l2)
    return (f1 * f2 * omega_ln / 1.20) * math.exp(-1.04 * (1 + lam) / denom)  # number: Allen & Dynes (1975) prefactor 1/1.20 and 1.04


def mcmillan_isotope_exponent(lam: float, mu_star: float) -> float:
    """Isotope exponent alpha = -d ln T_c / d ln M from McMillan (1968) with mu* = mu / (1 + mu ln(E_F / omega))."""
    denom = lam - mu_star * (1 + 0.62 * lam)  # number: McMillan (1968) isotope exponent factor 0.62
    if denom <= 0:
        return 0.0
    corr = 1.04 * (1 + lam) * (1 + 0.62 * lam) * (mu_star * mu_star) / (denom * denom)  # number: McMillan (1968) isotope correction 1.04 and 0.62
    return 0.5 * (1 - corr)


def critical_temperature(symbol: str, *, use_measured_valence: bool = False) -> float:
    """Critical temperature T_c in K from the package's own jellium lambda, Debye Theta_D, and Morel-Anderson mu*."""
    lam = electron_phonon_coupling(symbol, use_measured_valence=use_measured_valence)
    theta_d = debye_temperature(symbol, use_measured_valence=use_measured_valence)
    mu_star = morel_anderson_mu_star(symbol, use_measured_valence=use_measured_valence)
    return mcmillan_tc(lam, theta_d, mu_star)


def isotope_exponent(symbol: str, *, use_measured_valence: bool = False) -> float:
    """Isotope exponent alpha = -d ln T_c / d ln M from the package's ions via Bohm-Staver/Ewald Theta_D(M) and BCS T_c."""
    m0 = ion_mass(symbol, use_measured_valence=use_measured_valence)
    lam = electron_phonon_coupling(symbol, use_measured_valence=use_measured_valence)
    eps = MASS_DERIV_STEP
    t_plus = S.critical_temperature(lam, debye_temperature(symbol, mass_kg=m0 * (1 + eps), use_measured_valence=use_measured_valence))
    t_minus = S.critical_temperature(lam, debye_temperature(symbol, mass_kg=m0 * (1 - eps), use_measured_valence=use_measured_valence))
    return -math.log(t_plus / t_minus) / math.log((1 + eps) / (1 - eps))
