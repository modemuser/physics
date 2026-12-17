"""The neutron-proton step and its two pieces (run 2787): the quarks' down-up step and the quarks' own light.

    m_n - m_p = (m_d - m_u) - alpha hbar c/(3 sqrt2 u),   u = 3 sqrt5 hbar/(m_N c)       (hadrons.neutron_proton_step)

The quark piece is read on the ring of five (observer.particles.masses): under the standing doublets the day's mass
tables e|L, d|Qd (H_d) and u|Qu (H_u) have one mass per ring mode k = 0, +-1, +-2, the same for e, d and u except
that u has none at k = 0. The light piece is the like quark pairs one raster step apart (CRY-NEW-167).

    mode_masses()                    {'e', 'd', 'u'}: {k: mass in day units}, the largest singular value at each mode
    down_up_step_in_electrons(...)   (m_d(k_d) - m_u(k_u))/m_e(k_e); the package's reading is k = 0 for all three
    mode_readings()                  every (k_e, k_d, k_u) and its step in electrons: the census of mode readings
    light_unit()                     alpha hbar c/u in MeV (alpha(0) from CODATA, m_N CODATA's mean)
    quark_part(), light_part()       the two pieces of m_n - m_p in MeV (light_part is negative: the proton's own
                                     light is the larger)
    step()                           their sum, the package's m_n - m_p in MeV
    beta_q(step)                     Q_beta = m_n - m_p - m_e: the free neutron decays only when it is positive
    running_factor(scale)            m(2 GeV)/m(scale) for a quark mass at the package's one loop (quark_angle.run_mass,
                                     anchored where config 'strong_reading' says); a lepton is taken not to run
    quark_part_run_from(scale)       the machine's down-up step read as an MS-bar mass at a package scale (one of
                                     quark_colour.package_scales()) and run to 2 GeV, in MeV

Measured values are not held here; the tests compare (tests/observer/particles/test_neutron_proton_step.py).
"""
from __future__ import annotations

from collections.abc import Mapping
from functools import lru_cache
from itertools import product

from physics.cache import freeze
from physics.data import codata
from physics.data import pdg as PM
from physics.observer.nuclei import few_body
from physics.observer.particles import hadrons, masses

MODES = (-2, -1, 0, 1, 2)
TABLES = {"e": ("H_d", "e|L"), "d": ("H_d", "d|Qd"), "u": ("H_u", "u|Qu")}   # the doublet that gives each its mass


@lru_cache(maxsize=None)
def mode_masses() -> Mapping[str, Mapping[int, float]]:
    """{kind: {ring mode k: the largest mass at k, in day units}} for e, d (under H_d) and u (under H_u)"""
    dbl, tabs = masses.standing_doublets(), masses.mass_tables()
    days = {h: masses.standing_day(dbl[h]) for h in ("H_d", "H_u")}
    out: dict[str, dict[int, float]] = {}
    for kind, (h, key) in TABLES.items():
        ms = masses.masses_by_mode(days[h], *tabs[key])
        out[kind] = {k: max((m.m for m in ms if m.k_left == k and m.k_right == k), default=0.0) for k in MODES}
    return freeze(out)


def down_up_step_in_electrons(k_e: int = 0, k_d: int = 0, k_u: int = 0) -> float:
    """(m_d - m_u)/m_e with each read at its ring mode; the package's reading is k = 0 for all three (run 2382)"""
    mm = mode_masses()
    return (mm["d"][k_d] - mm["u"][k_u]) / mm["e"][k_e]


def mode_readings() -> dict[tuple[int, int, int], float]:
    """{(k_e, k_d, k_u): the down-up step in electrons} over every mode of each, the electron's mode nonzero"""
    mm = mode_masses()
    return {(ke, kd, ku): down_up_step_in_electrons(ke, kd, ku)
            for ke, kd, ku in product(MODES, repeat=3) if mm["e"][ke] > 0}


def electron_mev() -> float:
    return PM.mass("S003").value


def light_unit() -> float:
    """alpha hbar c/u in MeV: alpha m_N c^2 over u/(hbar/(m_N c)), u the raster's unit (few_body.walk_scale)"""
    m_n = few_body.nucleon_rest_energy()
    _, u_over_compton = few_body.walk_scale(m_n)
    return codata.value("fine-structure constant")[0] * m_n / u_over_compton


def quark_part() -> float:
    """m_d - m_u at ring mode 0 in MeV: one electron mass (the PDG's m_e as the unit)"""
    return down_up_step_in_electrons() * electron_mev()


def light_part() -> float:
    """the light's share of m_n - m_p in MeV: hadrons.neutron_proton_step with no quark step"""
    return hadrons.neutron_proton_step(0.0, light_unit())


def step() -> float:
    """the package's m_n - m_p in MeV"""
    return hadrons.neutron_proton_step(quark_part(), light_unit())


def beta_q(step_mev: float) -> float:
    """Q_beta = m_n - m_p - m_e in MeV"""
    return step_mev - electron_mev()


def running_factor(scale_mev: float) -> float:
    """m(2 GeV)/m(scale) for a quark mass at the package's one loop (quark_angle.run_mass with quark_colour's anchor)"""
    from physics.observer.particles import quark_angle as K, quark_colour as C
    return K.run_mass(1.0, scale_mev, K.LIGHT_SCALE, C.thresholds(), C.strong_anchor())


def quark_part_run_from(scale_name: str) -> float:
    """the machine's down-up step taken as an MS-bar mass difference at the package scale scale_name, run to 2 GeV,
    in MeV (the electron, its unit, taken not to run)"""
    from physics.observer.particles import quark_colour as C
    return quark_part() * running_factor(C.package_scales()[scale_name])
