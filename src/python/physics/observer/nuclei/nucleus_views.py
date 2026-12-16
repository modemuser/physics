"""Nucleus in the projection, screen, lens, relativistic and Newtonian views (run 2474)."""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Any

import numpy as np

from physics.bus import BondFrame
from physics.modem.screen import reflect as F
from physics.machine import chronon as universe
from physics.modem.modulation.loop import YEAR
from physics.modem.projection import lens
from physics.modem import modulation as M, projection as J, screen
from physics.modem.screen import places as PL
from physics.observer.nuclei import chart, seesaws as S, spin_isospin
from physics.data import iaea as NM
from physics.data import pdg as PM

BORROWED_LAWS: tuple[str, ...] = ()


def nucleus_projection(Z: int, N: int) -> dict[str, Any]:
    """Exact projection from Z proton roots (6, 9) and N neutron roots (9, 6), plus 1-root deuteron place(k, l)."""
    sl = S.all_slots()
    p_e, p_o = F.sides(S.proton(sl[0]))
    n_e, n_o = F.sides(S.neutron(sl[0]))
    ev = Z * p_e + N * n_e
    od = Z * p_o + N * n_o
    h = J.from_counts(od, ev)

    d_sides = {F.sides(S.place(k, l)) for k, l in S.deuterons()}
    d_m2 = {4 * a * b for a, b in d_sides}
    assert len(d_m2) == 1
    return {
        "E_e": ev,
        "E_o": od,
        "B": h.B,
        "Bu": ev - od,
        "u": h.u,
        "m2": h.B * h.B * (1 - h.u * h.u),
        "m_additive": 15 * (Z + N),
        "deuteron_one_root_sides": d_sides,
        "deuteron_one_root_m2": next(iter(d_m2)),
    }


def nucleus_screen() -> dict[str, Any]:
    """Four-frame screen reading and Places motion of 1-root deuterons, He-4 spin on BCC, and Measured.bonds for p+n."""
    deuts = S.deuterons()
    frames = [screen.over_four_frames(S.place(k, l)) for k, l in deuts]
    bodies = sum(1 for f in frames if f["form"] == "body")
    at_rest = sum(1 for f in frames if f["at_rest"] and f["links"] == (-6, -6, -6, -6))

    rest_k, rest_l = next((k, l) for (k, l), f in zip(deuts, frames) if f["at_rest"])
    m = PL.Places()
    m.add([S.place(rest_k, rest_l)], tag="d")
    m.step(YEAR)
    year_c = list(m.places[0].c)

    he4_spin = float(spin_isospin.touching(4, 2)["spin"])

    w = universe.Measured()
    k0, l0 = deuts[0]
    k1, l1 = deuts[1]
    ia = w.add([S.place(k0, l0)])
    ib = w.add([S.place(k1, l1)])
    dd_bonded = bool(w.bonds(BondFrame(0, (tuple(ia), tuple(ib)))))

    return {
        "deuteron_total": len(deuts),
        "deuteron_bodies": bodies,
        "deuteron_at_rest": at_rest,
        "places_year_rest_motion": year_c,
        "he4_touching_spin": he4_spin,
        "measured_bonds_dd": dd_bonded,
    }


def nucleus_lens(Z: int, N: int) -> dict[str, Any]:
    """Depth y = artanh((N - Z)/(5A)), sech^2 y = 1 - u^2, and 1-root deuteron carrier brightnesses."""
    pr = nucleus_projection(Z, N)
    u_val = float(pr["u"])
    y_val = math.atanh(u_val)
    sech2 = 1.0 / (math.cosh(y_val) ** 2)

    b2s, b3s, b1_b5 = set(), set(), []
    for k, l in S.deuterons():
        b = M.brightness(S.place(k, l))
        b2s.add(b[2])
        b3s.add(b[3])
        b1_b5.append((b[1], b[5]))
    return {
        "y": y_val,
        "sech2_y": sech2,
        "focus_weights": {d: lens.focus_weight(d, y_val) for d in M.DIVISORS_30},
        "deuteron_b2": b2s,
        "deuteron_b3": b3s,
        "deuteron_b1_b5": b1_b5,
    }


def nucleus_relativistic_vs_iaea() -> dict[str, Any]:
    """Evaluate relativistic mass defects, peak B/A, and beta/alpha Q-values across IAEA and PDG tables."""
    gs = NM.ground_states()
    mp = PM.mass("S016").value
    mn = PM.mass("S017").value
    me = PM.mass("S003").value
    mn_avg = 0.5 * (mp + mn)

    all_pos = all(b > 0.0 for b in gs.values())
    peak_zn = max(gs, key=lambda zn: gs[zn] / (zn[0] + zn[1]))
    peak_ba = gs[peak_zn] / (peak_zn[0] + peak_zn[1])

    dm_beta = mn - mp - me
    agree = total = 0
    for (Z, N), b_val in gs.items():
        if (Z + 1, N - 1) in gs:
            q_meas = gs[(Z + 1, N - 1)] - b_val + dm_beta
            q_chart = chart.binding(Z + 1, N - 1) - chart.binding(Z, N) + dm_beta
            agree += int((q_meas > 0) == (q_chart > 0))
            total += 1

    b_he4 = gs[(2, 2)]
    q_alpha_u238 = gs[(90, 144)] + b_he4 - gs[(92, 146)]
    q_alpha_fe56 = gs[(24, 28)] + b_he4 - gs[(26, 30)]  # number: iron-56's 30 neutrons

    return {
        "nuclide_count": len(gs),
        "all_positive_binding": all_pos,
        "peak_B_over_A_tuple": peak_zn,
        "peak_B_over_A_fraction_of_mN": peak_ba / mn_avg,
        "beta_minus_sign_agreement": agree / total,
        "alpha_Q_u238_mev": q_alpha_u238,
        "alpha_Q_fe56_mev": q_alpha_fe56,
    }


def nucleus_newtonian_valley() -> dict[str, Any]:
    """Valley of stability along IAEA isobars vs classical raster Coulomb chart.push(Z, N)."""
    gs = NM.ground_states()
    mp = PM.mass("S016").value
    mn = PM.mass("S017").value

    valley_nz: dict[int, float] = {}
    z2_over_a: dict[int, float] = {}
    for A in (16, 40, 208, 238):
        cands = [(Z, A - Z) for (Z, N) in gs if Z + N == A]
        best_z, best_n = min(cands, key=lambda zn: zn[0] * mp + zn[1] * mn - gs[zn])
        valley_nz[A] = best_n / float(best_z)
        z2_over_a[A] = (best_z * best_z) / float(A)

    ks = [(Z, N) for (Z, N) in gs if Z + N >= 16]
    pushes = np.array([chart.push(Z, N) for Z, N in ks], dtype=np.float64)
    ld = np.array([Z * (Z - 1) / ((Z + N) ** (1.0 / 3.0)) for Z, N in ks], dtype=np.float64)
    corr = float(np.corrcoef(pushes, ld)[0, 1])

    return {
        "valley_N_over_Z": valley_nz,
        "Z2_over_A": z2_over_a,
        "push_liquid_drop_corr": corr,
    }
