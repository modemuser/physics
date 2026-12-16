"""The elements in holons, waves, projection, lens, statistical and Newtonian views (run 2475)."""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Any

from physics.data import nist as AM
from physics.observer.atoms.field import hartree_fock as HF, screened
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import day_sums
from physics.modem.projection import lens
from physics.modem import projection as J
from physics.observer.nuclei import seesaws as S

BORROWED_LAWS: tuple[str, ...] = ()


def nist_closed_shells() -> list[int]:
    """Measured noble-gas shell closures from NIST ionization energies (data.nist)."""
    return AM.closed_shells()


def element_waves_and_projection(Z: int, N: int) -> dict[str, Any]:
    """Exact waves (f, s2, Q) and projection (E_e, E_o, B, Bu, u) for Z protons, N neutrons, and Z electrons."""
    sl = S.all_slots()
    k0 = sl[0]
    p_r, n_r, e_r = S.proton(k0), S.neutron(k0), S.electron(k0)
    f = Z * (day_sums.day_sum(p_r) + day_sums.day_sum(e_r)) + N * day_sums.day_sum(n_r)
    s2 = Z * (day_sums.alternating_sum(p_r) + day_sums.alternating_sum(e_r)) + N * day_sums.alternating_sum(n_r)
    q = Fraction(-f, 6) + Fraction(s2, tick.DAY)

    pe, po = F.sides(p_r)
    ne, no = F.sides(n_r)
    ee, eo = F.sides(e_r)
    ev = Z * (pe + ee) + N * ne
    od = Z * (po + eo) + N * no
    h = J.from_counts(od, ev)

    y_val = math.atanh(float(h.u))
    w_single = {d: float(lens.focus_weight(d, y_val)) for d in (1, 2, 3, 5)}
    return {
        "slot_count": len(sl),
        "Q": q,
        "f": f,
        "s2": s2,
        "E_e": ev,
        "E_o": od,
        "B": h.B,
        "Bu": ev - od,
        "u": h.u,
        "lens_weights": w_single,
        "lens_sech2_independent_of_shell": bool(abs(w_single[2] - (1.0 - float(h.u) ** 2)) < 1e-14),
    }


def thomas_fermi_energy(Z: int) -> float:
    """Total statistical Thomas-Fermi binding energy E_TF(Z) = (3/(7 B0)) chi'(0) Z^(7/3) in Hartrees."""
    return (3.0 / (7.0 * screened.b0())) * screened.chi_slope_at_zero() * (float(Z) ** (7.0 / 3.0))


def compare_tf_with_hf() -> dict[str, Any]:
    """Compare Thomas-Fermi statistical binding against exact-exchange Hartree-Fock on He, Be, Ne, Ar."""
    configs = {
        2: {"1s": (1, 1)},
        4: {"1s": (1, 1), "2s": (1, 1)},
        10: {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3)},
        18: {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3), "3s": (1, 1), "3p": (3, 3)},
    }
    by_z = {}
    for z, occ in configs.items():
        e_hf = float(HF.solve(z, occ)["E"])
        e_tf = thomas_fermi_energy(z)
        by_z[z] = {"E_HF": e_hf, "E_TF": e_tf, "ratio": e_tf / e_hf}
    return {"closed_shells": nist_closed_shells(), "by_Z": by_z}


def classical_collapse_and_screening() -> dict[str, Any]:
    """SymPy proof that bare classical Coulomb scales as lam^-1 -> -oo, while Thomas-Fermi screens faster than 1/r."""
    import numpy as np
    import sympy as sp

    Z_s, lam = sp.symbols("Z lam", positive=True)
    r1, r2, r12 = sp.symbols("r1 r2 r12", positive=True)
    V = -Z_s / r1 - Z_s / r2 + 1 / r12
    V_scaled = V.subs({r1: lam * r1, r2: lam * r2, r12: lam * r12})
    scaling_ok = sp.simplify(V_scaled - V / lam) == 0

    xs = np.array([0.5, 2.0, 10.0, 50.0, 200.0, 1000.0])
    chis = screened.chi(xs)
    monotone = bool(np.all(np.diff(chis) < 0) and chis[0] < 1.0)
    x3_chi = float((xs[-1] ** 3) * chis[-1])
    return {
        "coulomb_scaling_minus_one": scaling_ok,
        "chi_decaying_monotone": monotone,
        "tf_far_tail_x3_chi": x3_chi,
    }
