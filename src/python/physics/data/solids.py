"""Published solid-state parameters of elemental metals and superconductors, as data.

Read from registry/data/solids.csv:
  - Debye temperatures Theta_D (K): Kittel, Introduction to Solid State Physics, 8th ed. (Wiley 2005), ch. 5, Table 1.
  - Longitudinal sound speeds c_L (m/s): CRC Handbook of Chemistry and Physics ("Elastic constants and sound speeds").
  - Crystal atomic densities n_i (m^-3) and crystal structures: Kittel 8th ed., ch. 1 & ch. 6, Table 1.
  - Electron-phonon coupling lambda, logarithmic average phonon frequency omega_ln (K), rms frequency omega_2 (K),
    and Coulomb pseudopotential mu*: McMillan (1968, Phys. Rev. 167, 331), Allen & Dynes (1975, Phys. Rev. B 12, 905),
    and Carbotte (1990, Rev. Mod. Phys. 62, 1027).
  - Isotope effect exponents alpha and uncertainties: Maxwell (1950), Reynolds et al. (1950), and Kittel 8th ed., ch. 10.
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data', 'solids.csv')
DENSITY_UNIT = 1e28  # atomic_density_1e28_m3 is in 10^28 m^-3 (= 10^22 cm^-3)


@lru_cache(maxsize=None)
def table() -> Mapping[str, Mapping[str, str]]:
    with open(DATA, encoding='utf-8') as f:
        return freeze({r['symbol']: r for r in csv.DictReader(f)})


def symbols() -> tuple[str, ...]:
    """Elements listed in solids.csv, in file order."""
    return tuple(table())


def _req_float(symbol: str, field: str) -> float:
    val = table()[symbol][field].strip()
    if not val:
        raise KeyError((symbol, field))
    return float(val)


def debye_temperature(symbol: str) -> float:
    """Debye temperature Theta_D in K (Kittel 8th ed., ch. 5, Table 1)."""
    return _req_float(symbol, 'debye_temp_K')


def sound_speed(symbol: str) -> float:
    """Longitudinal sound speed in m/s (CRC Handbook)."""
    return _req_float(symbol, 'sound_speed_long_m_s')


def atomic_density(symbol: str) -> float:
    """Atomic (ion) number density n_i in m^-3 (Kittel ch. 1 & ch. 6)."""
    return _req_float(symbol, 'atomic_density_1e28_m3') * DENSITY_UNIT


def crystal_structure(symbol: str) -> str:
    """Crystal structure label ('bcc', 'fcc', 'hcp', etc.)."""
    val = table()[symbol]['crystal_structure'].strip()
    if not val:
        raise KeyError((symbol, 'crystal_structure'))
    return val


def electron_phonon_coupling(symbol: str) -> float:
    """Dimensionless electron-phonon coupling lambda (McMillan 1968; Allen & Dynes 1975)."""
    return _req_float(symbol, 'lambda_ep')


def omega_ln(symbol: str) -> float:
    """Logarithmic average phonon frequency omega_ln in K (Allen & Dynes 1975; Carbotte 1990)."""
    return _req_float(symbol, 'omega_ln_K')


def omega_2(symbol: str) -> float:
    """Second frequency moment sqrt(<omega^2>) in K (Allen & Dynes 1975)."""
    return _req_float(symbol, 'omega_2_K')


def mu_star(symbol: str) -> float:
    """Coulomb pseudopotential mu* (McMillan 1968; Allen & Dynes 1975)."""
    return _req_float(symbol, 'mu_star')


def isotope_exponent(symbol: str) -> tuple[float, float]:
    """(alpha, uncertainty) in T_c ~ M^(-alpha) (Maxwell 1950; Reynolds et al. 1950; Kittel ch. 10)."""
    return _req_float(symbol, 'isotope_alpha'), _req_float(symbol, 'isotope_alpha_err')


def sources(symbol: str) -> str:
    """Full source citation string for `symbol`."""
    return table()[symbol]['sources']
