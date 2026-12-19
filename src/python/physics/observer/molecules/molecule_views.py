"""Molecule in holons, waves, projection, lens, relativistic and statistical views (run 2476)."""
from __future__ import annotations

import json
import math
import os
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache
from typing import Any

import numpy as np

from physics import config
from physics.cache import freeze
from physics.observer.atoms.field import hartree_fock as HF
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import day_sums
from physics.modem import projection as J
from physics.observer.molecules import hydrogen as HM
from physics.observer.nuclei import seesaws as S
from physics.data import pdg as PM
from physics.observer.quantum import fermions
from physics.observer.matter.thermo import information

BORROWED_LAWS: tuple[str, ...] = ()


def molecule_waves_and_projection(
    Z_total: int,
    N_total: int,
    n_elec: int,
    four_holon_pairs: int = 0,
) -> dict[str, Any]:
    """Exact waves (Q, f, s2) and projection (E_e, E_o, B, Bu, u, m^2) for a molecule made of holon roots."""
    k0 = S.all_slots()[0]
    p_r, n_r, e_r, nu_r = S.proton(k0), S.neutron(k0), S.electron(k0), S.neutrino(k0)
    if four_holon_pairs > 0:
        # Each 4-holon hydrogen quartet adds (p, e, n, nu); remaining protons/neutrons/electrons are as given
        rem_p = max(0, Z_total - four_holon_pairs)
        rem_e = max(0, n_elec - four_holon_pairs)
        rem_n = max(0, N_total)
        roots = (
            [p_r, e_r, n_r, nu_r] * four_holon_pairs
            + [p_r] * rem_p
            + [e_r] * rem_e
            + [n_r] * rem_n
        )
    else:
        roots = [p_r] * Z_total + [n_r] * N_total + [e_r] * n_elec

    f = sum(day_sums.day_sum(r) for r in roots)
    s2 = sum(day_sums.alternating_sum(r) for r in roots)
    q = Fraction(-f, 6) + Fraction(s2, tick.DAY)

    ev = sum(F.sides(r)[0] for r in roots)
    od = sum(F.sides(r)[1] for r in roots)
    h = J.from_counts(od, ev)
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
        "has_bond_length_in_places": False,
        "lens_has_bond_coordinate": False,
    }


@lru_cache(maxsize=1)
def _h2_let_go_data() -> Mapping[str, Any]:
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.abspath(os.path.join(here, "..", "..", "..", "..", "..", "sims", "run2334", "results.json"))
    with open(path, encoding="utf-8") as fh:
        d = json.load(fh)
    rows = sorted((r for r in d["rows"] if r["b"][1] == 0), key=lambda r: r["R_a"])
    return freeze(HM.let_go(np.array([r["R_a"] for r in rows]), np.array([r["singlet"] for r in rows])))


def h2_relativistic_defect() -> dict[str, Any]:
    """Fractional dissociation mass defect D_0 / (2 m_H) and Dirac 1-electron shift for H2."""
    out = _h2_let_go_data()
    mp = PM.mass("S016").value
    me = PM.mass("S003").value
    alpha = float(config.get("alpha_em"))
    mu_h = me / (1.0 + me / mp)
    e1s_mev = 0.5 * (alpha ** 2) * mu_h
    d0_mev = float(out["D_0"]) * e1s_mev
    m_h2_bare = 2.0 * (mp + me)

    _, e_dirac = HF.one_electron_1s(1)
    dirac_shift = (float(e_dirac) - (-0.5)) / (-0.5)
    return {
        "D_0_e1s": float(out["D_0"]),
        "D_0_mev": d0_mev,
        "dissociation_mass_defect_frac": d0_mev / m_h2_bare,
        "dirac_1s_ha": float(e_dirac),
        "dirac_shift_over_alpha2_quarter": dirac_shift / (0.25 * alpha ** 2),
    }


def h2_vibrational_ensemble(temps_ha: tuple[float, ...] = (1e-4, 0.01, 0.02)) -> dict[str, Any]:
    """Jaynes max-entropy ensemble (e^{-E/T} put in) over H2's bound vibrational levels, plus ortho:para 3:1."""
    out = _h2_let_go_data()
    levels = list(out["bound_energies_ha"])
    by_t: dict[float, dict[str, float]] = {}
    for t_val in temps_ha:
        ens = information.maxent_at_eps(levels, eps=float(t_val) * math.log(2.0))
        probs = np.asarray(ens["probs"], dtype=np.float64)
        e_arr = np.asarray(levels, dtype=np.float64)
        mean_e = float(np.sum(probs * e_arr))
        var_e = float(np.sum(probs * ((e_arr - mean_e) ** 2)))
        by_t[float(t_val)] = {
            "p0": float(probs[0]),
            "mean_E": mean_e,
            "H_bits": float(ens["H_bits"]),
            "C_v": var_e / (float(t_val) ** 2),
        }

    # Two spin-1/2 protons: eigenvalues of the 4x4 spin-swap operator P |a, b> = |b, a>
    # paired with fermion antisymmetry (fermions.space_sign): +1 (triplet/ortho, 3 states), -1 (singlet/para, 1 state)
    swap = np.zeros((4, 4), dtype=np.float64)
    for a in range(2):
        for b in range(2):
            swap[2 * b + a, 2 * a + b] = 1.0
    eigs = np.rint(np.linalg.eigvalsh(swap)).astype(int)
    n_ortho = int((eigs == -fermions.space_sign("triplet")).sum())
    n_para = int((eigs == -fermions.space_sign("singlet")).sum())
    return {
        "levels_count": len(levels),
        "by_T": by_t,
        "ortho_para_ratio": (n_ortho, n_para),
    }
