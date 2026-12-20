#!/usr/bin/env python3
"""Grid scans and exact algebraic relation checks for run 2796 rescuing pairs.

Checks the candidate equations found in Step B directly against `physics` without altering
any default or removing any setting from `physics.config`.
"""
from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
SRC_PYTHON = ROOT / "src" / "python"
if str(SRC_PYTHON) not in sys.path:
    sys.path.insert(0, str(SRC_PYTHON))


def scan_gravity_halvings_weak_per_day() -> dict[str, Any]:
    """Scan (gravity_halvings, weak_per_day) over bare alpha_G and proton-read screening."""
    from physics import config
    from physics.modem import projection
    from physics.modem.projection.reading_point import reading_point
    from physics.modem.translation import screening
    from physics.tests.laws.test_views_of_the_basics import alpha_g_measured
    from physics.tests.observer.atoms.test_alpha_from_the_hinge import _pairs_and_scales

    target_bare = Fraction(1, 2 ** 127)
    meas = alpha_g_measured()
    rows: list[dict[str, Any]] = []
    for gh in (119, 120, 121, 122):
        for w in (1, 2, 3, 4):
            with config.override(gravity_halvings=gh, weak_per_day=w):
                u = reading_point()
                a_bare = projection.gravitational_coupling(u)
                pairs, m = _pairs_and_scales()
                a_read = screening.gravitational_coupling_read_by_the_proton(u, m["Z"], pairs, m["W"])
                tol_ok = abs(a_read / meas - 1.0) < 2.2e-5
                rows.append({
                    "gravity_halvings": gh,
                    "weak_per_day": w,
                    "alpha_G_bare": a_bare,
                    "bare_invariant_holds": a_bare == target_bare,
                    "alpha_G_read": a_read,
                    "proton_read_rel_err": a_read / meas - 1.0,
                    "proton_read_within_tol": tol_ok,
                })
    return {"equation": "weak_per_day * 2**(-gravity_halvings) == 2**(-120)", "rows": rows}


def scan_mass_angle_net_potential() -> dict[str, Any]:
    """Verify net_atom(potential='electric', m) == net_atom(potential='kernel', a_B=pi/(tan(m)*electric_coupling), m)."""
    from physics import config
    from physics.config import OfTurn
    from physics.observer.atoms import on_the_net

    ec = float(config.get("electric_coupling"))
    rows: list[dict[str, Any]] = []
    for frac in (Fraction(1, 12), Fraction(1, 8), Fraction(1, 6)):
        m = OfTurn(frac)
        a_b_eff = math.pi / (math.tan(float(m)) * ec)
        s_el = on_the_net.net_atom(L=32, m=m, k=8, potential="electric")
        s_ke = on_the_net.net_atom(L=32, m=m, k=8, potential="kernel", a_B=a_b_eff)
        max_diff = max(abs(e1 - e2) for (e1, _), (e2, _) in zip(s_el, s_ke))
        rows.append({
            "mass_angle": str(frac),
            "a_B_eff": a_b_eff,
            "n_levels_electric": len(s_el),
            "n_levels_kernel": len(s_ke),
            "max_abs_diff": max_diff,
        })
    return {"equation": "a_B_eff = pi / (tan(mass_angle) * electric_coupling)", "rows": rows}


def scan_reading_share_weak_per_day() -> dict[str, Any]:
    """Scan (reading_share, weak_per_day) over alpha_em and sin^2 theta_W."""
    from physics import config
    from physics.modem import projection
    from physics.modem.projection.reading_point import reading_point
    from physics.modem.translation import unification

    omegas = (Fraction(1, 4), Fraction(3, 10), Fraction(1, 3), Fraction(3, 8), Fraction(1, 2))
    rows: list[dict[str, Any]] = []
    matches: list[tuple[Fraction, int]] = []
    for om in omegas:
        for w in (1, 2, 3, 4):
            rs_val = "unified weak angle" if om == Fraction(3, 8) else str(om)
            with config.override(reading_share=rs_val, weak_per_day=w):
                u = reading_point()
                a_em = projection.fine_structure(u)
                sin2 = unification.hinge_weak_angle(u)
                if a_em == Fraction(1, 128):
                    matches.append((om, w))
                rows.append({
                    "omega": om,
                    "weak_per_day": w,
                    "alpha_em_exact": a_em,
                    "sin2_theta_w": sin2,
                })
    # Demonstrate off-grid rational level-set compensation breaks sin^2 theta_W:
    a_em_def = Fraction(1, 30) * Fraction(3, 8) * Fraction(5, 8)
    a_em_alt = Fraction(15, 16) / 30 * Fraction(1, 2) * Fraction(1, 2)
    sin2_def = Fraction(3, 8) * Fraction(5, 8)
    sin2_alt = Fraction(1, 2) * Fraction(1, 2)
    return {
        "equation": "weak_per_day * reading_share * (1 - reading_share) == 15/64",
        "alpha_em_matches": matches,
        "off_grid_sin2_differs": (a_em_def == a_em_alt == Fraction(1, 128)) and (sin2_def != sin2_alt),
        "rows": rows,
    }


def scan_strong_per_day_weak_per_day() -> dict[str, Any]:
    """Scan (strong_per_day, weak_per_day) on unification.meeting(2, 3) and test_ring_scale criteria."""
    from physics import config
    from physics.data import pdg
    from physics.math import alphabet
    from physics.modem.translation import unification
    from physics.tests.modem.translation.test_ring_scale import _rho_lead, _ring_over_z, _z_prime_floor
    from physics.tests.modem.translation.test_ring_heavy import ACROSS, ALIKE

    floor_sq = _z_prime_floor() ** 2
    rho_m = pdg.review("rho_0")
    rows: list[dict[str, Any]] = []
    for s in (1, 2, 3, 4, 5):
        for w in (1, 2, 3, 4):
            with config.override(strong_per_day=s, weak_per_day=w):
                t_23 = unification.meeting(2, 3).turns
                passes = True
                for i, j in ((1, 2), (1, 3), (2, 3)):
                    t_ij = unification.meeting(i, j).turns
                    ratio = math.exp(alphabet.turn() * float(t_ij))
                    u2 = ratio ** 2 / _ring_over_z(1)
                    if not (_ring_over_z(u2) > floor_sq and all(abs(_rho_lead(u2, q) - rho_m.value) < 2 * rho_m.error_positive
                                                             for q in (ALIKE, ACROSS))):
                        passes = False
                        break
                rows.append({
                    "strong_per_day": s,
                    "weak_per_day": w,
                    "t_23_exact": t_23,
                    "ring_scale_passes": passes,
                })
    return {"equation": "t_23 = (180/23) * (1/weak_per_day - 1/strong_per_day)", "rows": rows}


def main() -> int:
    print("gravity_halvings + weak_per_day:", len(scan_gravity_halvings_weak_per_day()["rows"]), "rows")
    print("mass_angle + net_potential:", scan_mass_angle_net_potential()["rows"])
    print("reading_share + weak_per_day matches:", scan_reading_share_weak_per_day()["alpha_em_matches"])
    print("strong_per_day + weak_per_day passing:", [
        (r["strong_per_day"], r["weak_per_day"])
        for r in scan_strong_per_day_weak_per_day()["rows"]
        if r["ring_scale_passes"]
    ])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
