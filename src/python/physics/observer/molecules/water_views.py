"""Water in holons, waves, projection, screen, lens, relativistic, statistical and Newtonian views (run 2477)."""
from __future__ import annotations

import math
from collections.abc import Mapping
from fractions import Fraction
from typing import Any

import numpy as np

from physics import config
from physics.cache import disk_cache, freeze
from physics.observer.atoms.field import hartree_fock as HF
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import day_sums
from physics.modem.projection import lens
from physics.modem import projection as J
from physics.observer.molecules import hydrogen as HM, water as W
from physics.observer.nuclei import seesaws as S
from physics.data import iaea as NM
from physics.data import pdg as PM

BORROWED_LAWS: tuple[str, ...] = ()


def water_waves_and_projection(n_mol: int = 1) -> dict[str, Any]:
    """Exact waves (Q, f, s2) and projection (E_e, E_o, B, Bu, u, m^2) for n_mol water molecules (10p + 8n + 10e)."""
    k0 = S.all_slots()[0]
    p_r, n_r, e_r = S.proton(k0), S.neutron(k0), S.electron(k0)
    z_tot, n_tot, e_tot = 10 * n_mol, 8 * n_mol, 10 * n_mol
    f = z_tot * day_sums.day_sum(p_r) + n_tot * day_sums.day_sum(n_r) + e_tot * day_sums.day_sum(e_r)
    s2 = z_tot * day_sums.alternating_sum(p_r) + n_tot * day_sums.alternating_sum(n_r) + e_tot * day_sums.alternating_sum(e_r)
    q = Fraction(-f, 6) + Fraction(s2, tick.DAY)

    ev = z_tot * F.sides(p_r)[0] + n_tot * F.sides(n_r)[0] + e_tot * F.sides(e_r)[0]
    od = z_tot * F.sides(p_r)[1] + n_tot * F.sides(n_r)[1] + e_tot * F.sides(e_r)[1]
    h = J.from_counts(od, ev)
    y_val = math.atanh(float(h.u))
    return {
        "Q": q,
        "f": f,
        "s2": s2,
        "E_e": ev,
        "E_o": od,
        "B": h.B,
        "Bu": ev - od,
        "u": h.u,
        "m2": h.B * h.B * (1 - h.u * h.u),
        "lens_sech2": float(lens.focus_weight(2, y_val)),
        "has_bent_angle_in_places": False,
        "lens_has_dipole": False,
    }


@disk_cache(maxsize=2)
def _cached_monomer(b1: tuple[int, int, int], b2: tuple[int, int, int], L: int) -> Mapping[str, Any]:
    return freeze(W.water(b1, b2, L=L, return_orb=True))


def water_monomer_dipole(
    b1: tuple[int, int, int] = (3, 3, 1),
    b2: tuple[int, int, int] = (-3, 3, -1),
    L: int = 64,
) -> dict[str, Any]:
    """Compute oxygen-site electron density rho(0) and monomer dipole |d|/a on the coarse L=64, a_B=4 BCC net."""
    res = _cached_monomer(b1, b2, L)
    orb = res["orbitals"]
    rho = 2.0 * np.sum(orb * orb, axis=1)
    nt = HM.net(L)
    ref = HM.atom_reference(L)
    d_elec = np.array([np.sum(rho * nt.places.sx), np.sum(rho * nt.places.sy), np.sum(rho * nt.places.sz)])
    d_nuc = np.array(b1, dtype=np.float64) + np.array(b2, dtype=np.float64)
    d_vec = d_nuc - d_elec
    return {
        "energy_raw": float(res["energy"]),
        "rho_origin": float(rho[nt.places.origin]),
        "dipole_norm_sites": float(np.linalg.norm(d_vec)),
        "dipole_over_a": float(np.linalg.norm(d_vec)) / float(ref["a"]),
        "angle_deg": float(res["angle"]),
    }


def water_relativistic_scales() -> dict[str, Any]:
    """O-16 nuclear mass defect from PDG+IAEA and oxygen 1s Dirac shift from hartree_fock.one_electron_1s(8)."""
    mp = PM.mass("S016").value
    mn = PM.mass("S017").value
    me = PM.mass("S003").value
    b_o16 = NM.ground_states()[(8, 8)]
    m_bare = 10.0 * mp + 8.0 * mn + 10.0 * me

    alpha = float(config.get("alpha_em"))
    _, e_dirac_o = HF.one_electron_1s(8)
    e_nr_o = -0.5 * 64.0
    dirac_shift = (float(e_dirac_o) - e_nr_o) / e_nr_o
    return {
        "o16_binding_mev": b_o16,
        "o16_nuclear_defect_frac": b_o16 / m_bare,
        "o_1s_dirac_ha": float(e_dirac_o),
        "o_1s_dirac_shift_over_Zalpha2_quarter": dirac_shift / (0.25 * (8.0 * alpha) ** 2),
    }


@disk_cache(maxsize=2)
def water_coarse_dimer_audit(L: int = 64) -> Mapping[str, Any]:
    """Audit bent monomer vs repulsive collinear dimer on the coarse L=64, a_B=4 BCC net."""
    ref = HM.atom_reference(L)
    ha = 2.0 * abs(ref["e_1s"])
    r93 = _cached_monomer((3, 3, 1), (-3, 3, -1), L)
    r180 = W.water((3, 3, 1), (-3, -3, -1), L=L)
    dim = W.dimer((9, 9, 3), (3, 3, 1), (-3, 3, -1), (3, 1, 3), (3, -1, -3), L=L)
    return freeze({
        "monomer_bent": bool(r93["energy"] < r180["energy"]),
        "dimer_binding_ha": float(dim["binding"]) / ha,
    })
