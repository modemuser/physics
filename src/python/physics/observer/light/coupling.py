"""Exploratory candidate meeting rates for alpha from E8 day counts and physics.observer.light (run 2277).

All three candidate formulas (C1, C2, C3) are evaluated exactly in Fraction arithmetic
(plus E12's Coxeter stretch lambda_12 computed directly from the T(2, 3, 9) Cartan matrix),
with zero fitting and comparison against 1/137.035999084 strictly as an exploratory guide.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any

import numpy as np

from physics import config
from physics.math import e8
from physics.modem import kind as particles
from physics.modem import screen
from physics.machine import tick
from physics.observer import dictionary


def e12_coxeter_stretch() -> float:
    """Largest eigenvalue modulus lambda_12 of E12 = T(2, 3, 9) Coxeter element."""
    n = 12
    a_mat = 2.0 * np.eye(n, dtype=np.float64)
    edges = [(0, 3), (1, 2), (2, 3)] + [(i, i + 1) for i in range(3, n - 1)]
    for i, j in edges:
        a_mat[i, j] = -1.0
        a_mat[j, i] = -1.0
    c_mat = np.eye(n, dtype=np.float64)
    for i in range(n):
        s_mat = np.eye(n, dtype=np.float64)
        s_mat[i, :] -= a_mat[i, :]
        c_mat = c_mat @ s_mat
    ev = np.linalg.eigvals(c_mat)
    return float(max(abs(z) for z in ev))


def _day_orbit(root: e8.Root) -> list[e8.Root]:
    wt = np.asarray(tick.tick_matrix(), dtype=np.int64)
    cur = np.asarray(root, dtype=np.int64)
    out: list[e8.Root] = []
    for _ in range(tick.DAY):
        out.append((int(cur[0]), int(cur[1]), int(cur[2]), int(cur[3]), int(cur[4]), int(cur[5]), int(cur[6]), int(cur[7])))
        cur = wt @ cur
    return out


def evaluate_root_candidates(root: e8.Root, lam12: float | None = None) -> dict[str, Any]:
    """Compute C1, C2, and C3 exactly for one root `root`."""
    lam_val = e12_coxeter_stretch() if lam12 is None else float(lam12)
    chis = screen.five_chi()
    neg_chis = [e8.neg(c) for c in chis]
    u2 = screen.U2
    neg_u2 = e8.neg(u2)
    orb = _day_orbit(root)

    # Counts of ticks with <w^t root, c> == -1
    cnt_pos_chi = [sum(1 for r in orb if e8.inner(r, c) == -1) for c in chis]
    cnt_neg_chi = [sum(1 for r in orb if e8.inner(r, c) == -1) for c in neg_chis]
    cnt_pos_u2 = sum(1 for r in orb if e8.inner(r, u2) == -1)
    cnt_neg_u2 = sum(1 for r in orb if e8.inner(r, neg_u2) == -1)

    # C1: one-day two-end meeting rate weighted by physics.observer.light (1/6 on chi_i, 1/2 on u2)
    p_plus = (Fraction(1, 6) * sum(cnt_pos_chi) + Fraction(1, 2) * cnt_pos_u2) / Fraction(tick.DAY, 1)
    p_minus = (Fraction(1, 6) * sum(cnt_neg_chi) + Fraction(1, 2) * cnt_neg_u2) / Fraction(tick.DAY, 1)
    c1 = p_plus * p_minus

    # C2: per-frame-of-four two-end meeting rate using unweighted five-chronon shares
    f_plus = Fraction(sum(cnt_pos_chi), 150)
    f_minus = Fraction(sum(cnt_neg_chi), 150)
    c2 = (f_plus / Fraction(4, 1)) * (f_minus / Fraction(4, 1))

    # C3: E12 stretch with one-day non-meeting count for chi_0 as exponent
    k_meet_chi0 = cnt_pos_chi[0]
    k_miss_chi0 = tick.DAY - k_meet_chi0
    c3 = lam_val ** (-k_miss_chi0)

    # Diagnostic pair meeting count for {chi_0, -chi_0} (reported only as sub-count, not promoted)
    k_meet_pair0 = sum(1 for r in orb if e8.inner(r, chis[0]) == -1 or e8.inner(r, neg_chis[0]) == -1)

    return {
        "cnt_pos_chi": cnt_pos_chi,
        "cnt_neg_chi": cnt_neg_chi,
        "cnt_pos_u2": cnt_pos_u2,
        "cnt_neg_u2": cnt_neg_u2,
        "p_plus": p_plus,
        "p_minus": p_minus,
        "C1": c1,
        "f_plus": f_plus,
        "f_minus": f_minus,
        "C2": c2,
        "k_meet_chi0": k_meet_chi0,
        "k_miss_chi0": k_miss_chi0,
        "k_meet_pair0": k_meet_pair0,
        "C3": c3,
    }


def run_alpha_candidates() -> dict[str, Any]:
    """Evaluate C1, C2, C3 over all left electrons (e_L) and right electrons (-chi)."""
    lam12 = e12_coxeter_stretch()
    alpha_guide = float(config.get("alpha_em"))
    e_left = [
        r for r in e8.ROOTS
        if dictionary.name(particles.particle(r)) == "L" and particles.particle(r).charge == -1
    ]
    e_right = [e8.neg(c) for c in screen.five_chi()]

    def _summarize(group_name: str, roots: list[e8.Root]) -> dict[str, Any]:
        evals = [evaluate_root_candidates(r, lam12=lam12) for r in roots]
        c1_vals = sorted({str(x["C1"]) for x in evals})
        c2_vals = sorted({str(x["C2"]) for x in evals})
        c3_vals = sorted({round(float(x["C3"]), 12) for x in evals})
        sample = evals[0]
        c1_f = float(sample["C1"])
        c2_f = float(sample["C2"])
        c3_f = float(sample["C3"])
        return {
            "group": group_name,
            "root_count": len(roots),
            "C1_distinct": c1_vals,
            "C2_distinct": c2_vals,
            "C3_distinct": c3_vals,
            "all_equal_C1": len(c1_vals) == 1,
            "all_equal_C2": len(c2_vals) == 1,
            "all_equal_C3": len(c3_vals) == 1,
            "sample": {
                "cnt_pos_chi": sample["cnt_pos_chi"],
                "cnt_neg_chi": sample["cnt_neg_chi"],
                "cnt_pos_u2": sample["cnt_pos_u2"],
                "cnt_neg_u2": sample["cnt_neg_u2"],
                "p_plus": str(sample["p_plus"]),
                "p_minus": str(sample["p_minus"]),
                "C1_exact": str(sample["C1"]),
                "C1_float": c1_f,
                "C1_inv": (1.0 / c1_f) if c1_f > 0.0 else None,
                "C1_over_guide": c1_f / alpha_guide,
                "f_plus": str(sample["f_plus"]),
                "f_minus": str(sample["f_minus"]),
                "C2_exact": str(sample["C2"]),
                "C2_float": c2_f,
                "C2_inv": (1.0 / c2_f) if c2_f > 0.0 else None,
                "C2_over_guide": c2_f / alpha_guide,
                "k_meet_chi0": sample["k_meet_chi0"],
                "k_miss_chi0": sample["k_miss_chi0"],
                "k_meet_pair0": sample["k_meet_pair0"],
                "C3_float": c3_f,
                "C3_inv": (1.0 / c3_f) if c3_f > 0.0 else None,
                "C3_over_guide": c3_f / alpha_guide,
            },
            "per_root": [
                {
                    "C1": str(x["C1"]),
                    "C2": str(x["C2"]),
                    "k_meet_chi0": x["k_meet_chi0"],
                    "k_miss_chi0": x["k_miss_chi0"],
                    "C3_inv": 1.0 / float(x["C3"]),
                }
                for x in evals
            ],
        }

    return {
        "lambda_12": lam12,
        "alpha_guide": alpha_guide,
        "alpha_guide_inv": 1.0 / alpha_guide,
        "left_electron_eL": _summarize("e_L", e_left),
        "right_electron_neg_chi": _summarize("-chi", e_right),
    }
