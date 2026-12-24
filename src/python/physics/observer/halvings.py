"""Every measured ratio as a number of halvings (run 2808).

    halvings(x) = -log2 x          how many times one is halved to reach the pure number x

A mass is read in Planck masses (a chronon straight from the machine flips on half the ticks: a Planck mass; every
measured mass is that rate halved many times, modem.modulation.mass_scale). The numbers come from the data modules
only; the machine's counts are set beside them. A table to look at, not a fit: nothing here is adjusted.
"""
from __future__ import annotations

import math
from typing import NamedTuple

from physics.math import counts
from physics import config
from physics.data import codata, pdg
from physics.data import planck as PL
from physics.machine.tick import DAY
from physics.math import units
from physics.observer import si

LINKS = 4
COUNTS = {"hinge": 7,                                   # 1/alpha = 128 = 2^7 at the hinge
          "rank": 8, "links": LINKS, "day": DAY,
          "frame": int(config.get("gravity_halvings")),  # four chronons' days: 120
          "roots": counts.ROOT_COUNT}
NEAR = 0.05  # number: how near counts as near


class Row(NamedTuple):
    name: str
    value: float
    halvings: float
    source: str


def halvings(x: float) -> float:
    return -math.log2(x)


def _row(name: str, value: float, source: str) -> Row:
    return Row(name, value, halvings(value), source)


def table() -> tuple[Row, ...]:
    m_planck = codata.value("Planck mass energy equivalent in GeV")[0] * 1000            # MeV
    g_over_hbar_c = codata.value("Newtonian constant of gravitation over h-bar c")[0]     # (GeV/c^2)^-2
    fermi = codata.value("Fermi coupling constant")[0]                                    # GeV^-2
    t_planck = si.tick_seconds()                                    # the tick is the Planck time
    m = {name: pdg.mass(i).value for name, i in
         (("electron", "S003"), ("muon", "S004"), ("tau", "S035"), ("proton", "S016"), ("charm", "Q004"),
          ("bottom", "Q005"), ("top", "Q007"), ("W", "S043"), ("Z", "S044"), ("Higgs", "S126"))}
    m_p_gev = m["proton"] / 1000
    rows = [_row(f"{k} mass / Planck mass", v / m_planck, "pdg:mass, codata:Planck mass") for k, v in m.items()]
    rows += [
        _row("alpha_G of the proton", g_over_hbar_c * m_p_gev ** 2, "codata:G over h-bar c, pdg:proton mass"),
        _row("alpha_G of the electron", g_over_hbar_c * (m["electron"] / 1000) ** 2, "codata:G over h-bar c, pdg"),
        _row("fine-structure constant", codata.value("fine-structure constant")[0], "codata"),
        _row("alpha at the Z", 1 / pdg.review("inverse_alpha_msbar_mz").value, "pdg:review"),
        _row("alpha_s at the Z", pdg.review("alpha_s_mz").value, "pdg:review"),
        _row("sin^2 theta_W at the Z", pdg.review("sin2_theta_w_msbar_mz").value, "pdg:review"),
        _row("Fermi's constant times the proton mass squared", fermi * m_p_gev ** 2, "codata:Fermi, pdg"),
        _row("electron / muon", m["electron"] / m["muon"], "pdg:mass"),
        _row("muon / tau", m["muon"] / m["tau"], "pdg:mass"),
        _row("electron / tau", m["electron"] / m["tau"], "pdg:mass"),
        _row("electron / proton", m["electron"] / m["proton"], "pdg:mass"),
        _row("proton / W", m["proton"] / m["W"], "pdg:mass"),
        _row("W / Z", m["W"] / m["Z"], "pdg:mass"),
        _row("W / Higgs", m["W"] / m["Higgs"], "pdg:mass"),
        _row("charm / top", m["charm"] / m["top"], "pdg:mass"),
        _row("bottom / top", m["bottom"] / m["top"], "pdg:mass"),
        _row("ordinary / cold dark matter", PL.table2("omega_b")[0] / PL.table2("omega_c")[0], "planck:Table 2"),
        _row("matter / dark energy", PL.table2("Omega_m")[0] / PL.table2("Omega_Lambda")[0], "planck:Table 2"),
        _row("Planck time / age of the universe",
             t_planck / (PL.table2("age_Gyr")[0] * 1e9 * units.JULIAN_YEAR_S), "planck:Table 2, codata:Planck time"),
        _row("Hubble rate in Planck times", PL.hubble() * t_planck, "planck:H0, codata:Planck time"),
        _row("cosmological constant in Planck lengths squared",
             3 * PL.table2("Omega_Lambda")[0] * (PL.hubble() * t_planck) ** 2, "planck:Table 2, codata:Planck time"),
    ]
    return tuple(rows)


def on_half_steps(rows: tuple[Row, ...], near: float = NEAR) -> tuple[Row, ...]:
    """the rows whose halvings lie within `near` of a whole or half number"""
    return tuple(r for r in rows if abs(2 * r.halvings - round(2 * r.halvings)) <= 2 * near)


def share_by_chance(near: float = NEAR) -> float:
    """the share of evenly spread numbers that lie within `near` of a whole or half number"""
    return 4 * near
