"""Quark and electron in the relativistic and Newtonian views (run 2472)."""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Any

from physics.modem import kind as P
from physics.modem.screen import reflect as F
from physics.math.kind import invariants as Inv
from physics.data import pdg as PM
from physics.observer import dictionary

BORROWED_LAWS: tuple[str, ...] = ()

MATTER_NAMES: tuple[str, ...] = ("e", "e^c", "u", "u^c", "d", "d^c", "L", "Lbar", "Q", "Qbar")


def matter_seesaw_table() -> dict[str, Any]:
    """Exact (E, |p|, |u|, m^2) over all 200 matter roots."""
    by_name: dict[str, list[P.Particle]] = {n: [] for n in MATTER_NAMES}
    for p in P.all_particles():
        if dictionary.name(p) in by_name:
            by_name[dictionary.name(p)].append(p)

    table: dict[str, Any] = {}
    for name, ps in by_name.items():
        es, p_abs, u_abs, m2s = set(), set(), set(), set()
        shell_ok = True
        for pt in ps:
            ev, od = F.sides(pt.root)
            en = ev + od
            mom = ev - od
            m2 = 4 * ev * od
            if en * en - mom * mom != m2:
                shell_ok = False
            es.add(en)
            p_abs.add(abs(mom))
            u_abs.add(Fraction(abs(mom), en))
            m2s.add(m2)
        assert len(m2s) == 1 and len(es) == 1
        table[name] = {
            "count": len(ps),
            "E": next(iter(es)),
            "p_abs": p_abs,
            "u_abs": u_abs,
            "m2": next(iter(m2s)),
            "shell_ok": shell_ok,
        }
    return table


def slow_limit_and_confinement() -> dict[str, Any]:
    """SymPy slow limit of E = m cosh(phi) and walk dispersion, plus colour confinement on quarks vs electrons."""
    import sympy as sp

    m, v, k = sp.symbols("m v k", positive=True)
    e_rel = m / sp.sqrt(1 - v ** 2)
    e_slow = sp.series(e_rel, v, 0, 4).removeO()
    sympy_slow_ok = sp.simplify(e_slow - (m + m * v ** 2 / 2)) == 0

    w_walk = sp.acos(sp.cos(m) * sp.cos(k / 2)) - m
    w_slow = sp.series(w_walk, k, 0, 4).removeO()
    w_slow = w_slow.subs({sp.sqrt(1 - sp.cos(m) ** 2): sp.sin(m), sp.acos(sp.cos(m)): m})
    sympy_walk_ok = sp.simplify(w_slow - k ** 2 / (8 * sp.tan(m))) == 0

    electrons = [p for p in P.all_particles() if dictionary.name(p) in ("e", "e^c")]
    quarks = [p for p in P.all_particles() if dictionary.name(p) in ("Q", "Qbar", "u", "u^c", "d", "d^c")]
    for p in electrons:
        Inv.check_confined([p])

    q_rejected = 0
    for p in quarks:
        try:
            Inv.check_confined([p])
        except AssertionError:
            q_rejected += 1

    return {
        "sympy_slow_limit_ok": sympy_slow_ok,
        "sympy_walk_slow_ok": sympy_walk_ok,
        "electron_confined_count": len(electrons),
        "electron_roots": [p.root for p in electrons],
        "quark_rejected_count": q_rejected,
        "quark_roots": [p.root for p in quarks],
    }


def pdg_matter_ratio_gaps() -> dict[str, tuple[float, float]]:
    """Compare bare holon seesaw mass ratios against PDG (data.pdg) mass ratios."""
    tbl = matter_seesaw_table()
    m_holon = {k: math.sqrt(float(tbl[k]["m2"])) for k in ("e", "u", "d", "L", "Q")}
    me_pdg = PM.mass("S003").value
    mu_pdg = PM.mass("S004").value
    mtau_pdg = PM.mass("S035").value
    muq_pdg = PM.mass("Q002").value
    mdq_pdg = PM.mass("Q001").value
    mtop_pdg = PM.mass("Q007").value
    return {
        "u/e": (m_holon["u"] / m_holon["e"], muq_pdg / me_pdg),
        "d/e": (m_holon["d"] / m_holon["e"], mdq_pdg / me_pdg),
        "Q/e": (m_holon["Q"] / m_holon["e"], mtop_pdg / me_pdg),
        "mu/e": (1.0, mu_pdg / me_pdg),
        "tau/e": (1.0, mtau_pdg / me_pdg),
        "t/e": (m_holon["Q"] / m_holon["e"], mtop_pdg / me_pdg),
    }
