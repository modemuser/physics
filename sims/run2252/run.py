"""run2252: Dissecting the 4:1:1 cigar under Pi5 and testing Candidates (a), (b), (c).

Tests where the factor 4 in variance (2 in length along u_hat = (1,1,-1)/sqrt(3))
comes from in Pi5 = Phi5^-1 o P_V4, evaluates Candidates (a) clock of two,
(b) two ends of the u2 edge, (c) root-vs-weight norm ratio 3, and scans the
exact g5, gZ, and g_tau intertwiner families for lattice-to-lattice 1:1:1 maps.
"""
from __future__ import annotations

import json
import math
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

import numpy as np
import sympy as sp
from physics import e8, tick


def rat_evals_list(M: sp.Matrix) -> list[sp.Rational]:
    out = []
    for val, mult in M.eigenvals().items():
        r = sp.Rational(sp.nsimplify(val, rational=True))
        out.extend([r] * int(mult))
    return sorted(out)


def fmt_rat_list(lst: list[sp.Rational]) -> list[str]:
    return [str(x) for x in lst]


def write_svg(path: str, bars: list[tuple[str, float, float, float, str]]) -> None:
    """Plot 3D covariance axis breakdown (iso_perp, P1_u, P2_u, note) for cigar and candidates."""
    W, H = 800, 420
    pl, pr, pt, pb = 225, 36, 54, 56
    pw, ph = W - pl - pr, H - pt - pb
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">',
        f'<rect width="{W}" height="{H}" fill="#fcfbf8"/>',
        f'<text x="{W/2}" y="26" text-anchor="middle" font-family="system-ui, sans-serif" font-size="15" font-weight="600" fill="#1a1a1a">Anatomy of the 4:1:1 cigar and lattice-to-lattice 1:1:1 tests (variance along u_hat vs V3)</text>',
        f'<rect x="{pl}" y="{pt}" width="{pw}" height="{ph}" fill="#ffffff" stroke="#d9d4c7"/>',
    ]
    vmax = 4.6
    x_px = lambda v: pl + (v / vmax) * pw
    for xv in [0.0, 1.0, 2.0, 3.0, 4.0]:
        xx = x_px(xv)
        col = "#c92a2a" if xv == 1.0 else "#eee9de"
        dsh = ' stroke-dasharray="4,3"' if xv == 1.0 else ""
        lines.append(f'<line x1="{xx:.1f}" y1="{pt}" x2="{xx:.1f}" y2="{pt+ph}" stroke="{col}" stroke-width="1.2"{dsh}/>')
        lines.append(f'<text x="{xx:.1f}" y="{pt+ph+16}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="10.5" fill="#444">{xv:.1f}x V3</text>')

    n = len(bars)
    row_h = ph / max(n, 1)
    for i, (label, v_p1, v_p2, total, note) in enumerate(bars):
        cy = pt + (i + 0.5) * row_h
        bh = min(22.0, row_h * 0.56)
        y0 = cy - bh / 2.0
        lines.append(f'<text x="{pl-8}" y="{cy+4:.1f}" text-anchor="end" font-family="system-ui, sans-serif" font-size="11" fill="#222">{label}</text>')
        w1 = max(0.0, x_px(v_p1) - pl)
        w2 = max(0.0, x_px(v_p1 + v_p2) - x_px(v_p1))
        if w1 > 0:
            lines.append(f'<rect x="{pl:.1f}" y="{y0:.1f}" width="{w1:.1f}" height="{bh:.1f}" fill="#e76f51"/>')
        if w2 > 0:
            lines.append(f'<rect x="{pl+w1:.1f}" y="{y0:.1f}" width="{w2:.1f}" height="{bh:.1f}" fill="#1d3557"/>')
        xt = x_px(total) + 6
        lines.append(f'<text x="{xt:.1f}" y="{cy+4:.1f}" font-family="system-ui, sans-serif" font-size="10.5" fill="#333">{total:.3f}:1:1  ({note})</text>')

    lx, ly = pl + pw - 210, pt + 10
    lines.append(f'<rect x="{lx}" y="{ly}" width="200" height="44" fill="#ffffff" fill-opacity="0.93" stroke="#ddd"/>')
    lines.append(f'<rect x="{lx+8}" y="{ly+8}" width="12" height="10" fill="#e76f51"/>')
    lines.append(f'<text x="{lx+26}" y="{ly+17}" font-family="system-ui, sans-serif" font-size="10.5" fill="#222">P1 (b boost leakage)</text>')
    lines.append(f'<rect x="{lx+8}" y="{ly+25}" width="12" height="10" fill="#1d3557"/>')
    lines.append(f'<text x="{lx+26}" y="{ly+34}" font-family="system-ui, sans-serif" font-size="10.5" fill="#222">P2 (u2 eigenvalue)</text>')
    lines.append(f'<text x="{pl+pw/2}" y="{H-14}" text-anchor="middle" font-family="system-ui, sans-serif" font-size="12" fill="#333">variance along distinguished axis relative to V3 (= 1.0 dashed line)</text>')
    lines.append("</svg>")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def main() -> None:
    R = np.array(e8.ROOTS, dtype=np.int64)
    C8 = np.array(e8.CARTAN, dtype=np.int64)
    PR = (R @ C8 @ R.T).astype(np.int64)
    WT = np.array(tick.tick_matrix(), dtype=np.int64)
    BDAY = np.array(tick.day_vector(), dtype=np.int64)
    u2_vec = np.array([1, 2, 2, 3, 2, 2, 1, 1], dtype=np.int64)

    Cs = sp.Matrix(C8.tolist())
    C8inv = Cs.inv()
    Ws = sp.Matrix(WT.tolist())
    col = lambda v: sp.Matrix([int(t) for t in v])
    sip = lambda u, v: (u.T * Cs * v)[0, 0]

    POW = [sp.eye(8)]
    for _ in range(30):
        POW.append(Ws * POW[-1])
    poly = lambda fn: sum((sp.Rational(fn(t), 30) * POW[t] for t in range(30)), sp.zeros(8, 8))
    P1 = poly(lambda t: 1)
    P2 = poly(lambda t: (-1) ** t)
    P3 = poly(lambda t: 2 if t % 3 == 0 else -1)
    PV4 = P1 + P2 + P3

    A2_idx = [i for i in range(240) if P3 * col(R[i]) == col(R[i])]
    r1 = col(R[A2_idx[0]])
    r2w = [col(R[i]) for i in A2_idx if sip(col(R[i]), r1) == -1 and Ws * r1 == col(R[i])][0]
    b_s, u2_s = col(BDAY), col(u2_vec)
    BV4 = sp.Matrix.hstack(b_s, u2_s, r1, r2w)
    GV4 = BV4.T * Cs * BV4
    WV4 = sp.Matrix.hstack(*[GV4.inv() * (BV4.T * Cs * (Ws * BV4[:, j])) for j in range(4)])

    w0 = -sp.Matrix([0, 0, sp.Rational(2, 3), sp.Rational(1, 3)])
    w3 = [WV4 ** j * w0 for j in range(3)]
    cfive = [sp.Matrix([sp.Rational(1, 15), 0, 0, 0]) + w for w in w3] + [
        sp.Matrix([-sp.Rational(1, 10), sp.Rational(1, 2), 0, 0]),
        sp.Matrix([-sp.Rational(1, 10), -sp.Rational(1, 2), 0, 0]),
    ]
    Phi5 = sp.Matrix.hstack(cfive[0], cfive[1], cfive[2], -cfive[3])
    Pi5 = Phi5.inv() * GV4.inv() * BV4.T * Cs
    GM = sp.eye(4) - sp.ones(4, 4)

    S2 = sp.Matrix([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    Sp_Pi5 = (S2.T / 2) * Pi5

    # ---- 1. Exact P1, P2, P3 breakdown of G_Pi5 ----
    G_tot = Sp_Pi5 * C8inv * Sp_Pi5.T
    G_P1 = Sp_Pi5 * P1 * C8inv * P1.T * Sp_Pi5.T
    G_P2 = Sp_Pi5 * P2 * C8inv * P2.T * Sp_Pi5.T
    G_P3 = Sp_Pi5 * P3 * C8inv * P3.T * Sp_Pi5.T
    assert G_tot == G_P1 + G_P2 + G_P3
    assert rat_evals_list(G_tot) == [sp.Rational(1), sp.Rational(1), sp.Rational(4)]
    assert rat_evals_list(G_P1) == [sp.Rational(0), sp.Rational(0), sp.Rational(5, 8)]
    assert rat_evals_list(G_P2) == [sp.Rational(0), sp.Rational(0), sp.Rational(27, 8)]
    assert rat_evals_list(G_P3) == [sp.Rational(0), sp.Rational(1), sp.Rational(1)]

    # Verify root norms on b, u2, w0 in V4
    assert sip(b_s, b_s) == 30
    assert sip(u2_s, u2_s) == 2
    w0_e8 = BV4 * w0
    assert sip(w0_e8, w0_e8) == sp.Rational(2, 3)

    # Lorentz boost between Frame (B) [time b_hat] and Frame (T) [time tau_hat = (1,1,1,1)/sqrt(12)]
    tau_M = sp.Matrix([1, 1, 1, 1])
    b_M = Pi5 * b_s  # [5, 5, 5, 0]
    u2_M = Pi5 * u2_s  # [1, 1, 1, -2]
    assert b_M == sp.Matrix([5, 5, 5, 0])
    assert u2_M == sp.Matrix([1, 1, 1, -2])
    tb_dot = (tau_M.T * GM * b_M)[0, 0]
    tt_n2 = (tau_M.T * GM * tau_M)[0, 0]
    bb_n2 = (b_M.T * GM * b_M)[0, 0]
    gamma2_bt = sp.Rational(tb_dot ** 2, tt_n2 * bb_n2)  # (-9*15)^2 / (-12 * -150) = 135^2/1800 -> wait tb = -45 => 2025/1800 = 9/8
    assert gamma2_bt == sp.Rational(9, 8)
    v2_bt = 1 - 1 / gamma2_bt
    assert v2_bt == sp.Rational(1, 9)  # |v| = 1/3

    # ---- 2. Candidate (a): clock of two W u2 = -u2 ----
    # (a1) Average of two consecutive ticks: T_avg = (I + W) / 2 (kills P2!)
    T_avg = (sp.eye(8) + Ws) / 2
    G_cand_a1 = Sp_Pi5 * T_avg * C8inv * T_avg.T * Sp_Pi5.T
    ev_a1 = rat_evals_list(G_cand_a1)
    # Wait: (I+W)/2 on V3 has norm |(1 + omega)/2|^2 = 1/4! Check covariance with P1+P3 vs (I+W)/2:
    G_cand_a1_p1p3 = Sp_Pi5 * (P1 + P3) * C8inv * (P1 + P3).T * Sp_Pi5.T
    ev_a1_p1p3 = rat_evals_list(G_cand_a1_p1p3)
    # (a2) Two ticks W^2: orthogonal, leaves G unchanged (1,1,4)
    G_cand_a2 = Sp_Pi5 * (Ws ** 2) * C8inv * (Ws ** 2).T * Sp_Pi5.T
    assert G_cand_a2 == G_tot
    # (a3) Explicit half-weight on P2: M_a3 = I - P2/2 = P1 + P2/2 + P3 + P5
    M_a3 = sp.eye(8) - P2 / 2
    G_cand_a3 = Sp_Pi5 * M_a3 * C8inv * M_a3.T * Sp_Pi5.T
    ev_a3 = rat_evals_list(G_cand_a3)
    denoms_a3 = sorted(set(x.q for x in (Pi5 * M_a3)))

    # ---- 3. Candidate (b): two ends of the u2 edge ----
    c4_e8 = BV4 * cfive[3]
    c5_e8 = BV4 * cfive[4]
    assert c4_e8 - c5_e8 == u2_s
    pi5_c4 = Pi5 * c4_e8
    pi5_mc5 = Pi5 * (-c5_e8)
    assert pi5_c4 == sp.Matrix([0, 0, 0, -1])
    assert pi5_mc5 == sp.Matrix([1, 1, 1, -1])
    assert pi5_c4 + pi5_mc5 == u2_M
    # Rescale u_hat in 3D tau-space by 1/2: S_half = (I - (1/2) u_hat u_hat^T) * Sp_Pi5
    u_hat_s = sp.Matrix([1, 1, -1]) / sp.sqrt(3)
    H_half_u = sp.eye(3) - sp.Rational(1, 2) * (sp.Matrix([1, 1, -1]) * sp.Matrix([1, 1, -1]).T) / 3
    G_cand_b_half = H_half_u * G_tot * H_half_u.T
    assert rat_evals_list(G_cand_b_half) == [sp.Rational(1), sp.Rational(1), sp.Rational(1)]
    # Check where A3* lattice step s4 = (1,-1,-1)/2 goes under H_half_u:
    s4_3d = S2.T * sp.Matrix([0, 0, 0, 1]) / 2  # = (1, -1, -1)/2
    s4_half = H_half_u * s4_3d
    # Wait: in A3* = Z(1,1,1)/2 + BCC? No, A3* generated by s_i with sum s_i = 0, |s_i|^2 = 3/4, s_i - s_j in A3
    # For vector x in A3*, 2*x has integers all same parity (2x in Z^3, all odd or all even).
    s4_half_2 = [sp.Rational(2 * t) for t in s4_half]  # [-1/2, -1/2, 1/2]: half-integers, leaves A3*!

    # ---- 4. Candidate (c) & CRY-1836 intertwiners Phi_5, Phi_Z, Phi_tau ----
    # Phi_Z (from CRY-1836 / run2155): q_Z = (-1/15, 1, 1)
    GZ = sp.diag(-sp.Rational(1, 15), 1, 1, 1) * GV4
    cZ1 = sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 2), 0, 0])
    cZ2 = sp.Matrix([sp.Rational(1, 2), -sp.Rational(1, 2), 0, 0])
    # In A2 of r1, r2w: r1 has norm^2 2, r1 + r2w has norm^2 2 and <r1, r1+r2w> = 1
    cZ3 = sp.Matrix([1, 0, 1, 0])
    cZ4 = sp.Matrix([1, 0, 1, 1])
    PhiZ = sp.Matrix.hstack(cZ1, cZ2, cZ3, cZ4)
    assert PhiZ.T * GZ * PhiZ == GM
    PiZ = PhiZ.inv() * GV4.inv() * BV4.T * Cs
    denoms_PiZ = sorted(set(x.q for x in PiZ))
    Sp_PiZ = (S2.T / 2) * PiZ
    G_PiZ_T = Sp_PiZ * C8inv * Sp_PiZ.T
    ev_PiZ_T = rat_evals_list(G_PiZ_T)

    # Phi_tau (from CRY-1836 / run2155): tau -> 2b/15, 4n1 - tau -> -6 u2, q_tau = (-45/2, 1/6, 1)
    # Build exact intertwiners of g_tau: n1 -> n1, n2 -> n3 -> n4 -> n2 (3-cycle on links 2,3,4; waits on link 1!)
    # Check: Phi_tau(tau) = 2 b / 15? Wait in run2155: q_tau = (-45/2, 1/6, 1).
    # For Phi_tau: n1 -> theta_{V4} = P_{V4} theta, and g_tau(n1) = n1? Wait if W_V4 fixes n1, n1 -> b/15! Wait let's check run2155 line 270:
    # Phi_tau maps one of links 2,3,4 (g_tau cycles? Wait in run2155, n_1 is fixed by g_tau! Wait g_tau on {1,2,3,4}: fixes tau, 3-cycle on n2,n3,n4 -> n2->n3->n4->n2? Then 4n1 - tau is reversed by what? Wait g_tau maps n1 -> -n1 + ...).
    # Actually solve directly for Phi_tau from CRY-1836:
    # c1 = -45/2, c2 = 1/6, c3 = 1 => in V4, M = Phi_tau^-1 is an isometry q_M(v) = -45/2 |P1|^2 + 1/6 |P2|^2 + |P3|^2!
    # Wait: in Frame (B), b-orthogonal space has q_tau|_B = (1/6) |P2|^2 + |P3|^2, so Frame (B) ratio is 1/6 : 1 : 1!
    # Check Phi_tau construction directly: tau = (1,1,1,1) -> (2/15) b (since q_tau(tau) = -12 = (-45/2)*(2/15)^2 * 30 = -45/2 * 4/225 * 30 = -12!).
    # Wait: 4*n1 - tau = (3,-1,-1,-1) has q_M = 3 + 3 - 6 = 0? No: 9+1+1+1 - (3-1-1-1)^2 = 12 - 0 = +12! And q_tau(6 u2) = (1/6) * 36 * 2 = +12!
    # And projections on links 2,3,4 give theta_V4 = (b/15 + w_k) or wait: w0_scaled has q_M(1/6 * P2 + P3) = 2?
    # Let's construct Phi_tau explicitly matching g_tau (W_V4 * Phi_tau = Phi_tau * g_tau) where tau = (1,1,1,1) -> 2b/15, 4n1-tau -> 6 u2:
    # Actually link n2 + n3 + n4 -> 3*(2b/15)/4 - ... wait: n1 = (tau + (4n1-tau))/4 -> (1/30) b + (3/2) u2! Check q_tau(n1) = (-45/2)*(30/900) + (1/6)*(9/4)*2 = -3/4 + 3/4 = 0!! Exact!!
    # Wait for n2, n3, n4: each has n_k = (3 tau - (4n1-tau))/12 + (A2 root/weight)! Check: (3*(2b/15) - 6 u2)/12 = b/30 - u2/2!
    # q_tau(b/30 - u2/2) = (-45/2)*(30/900) + (1/6)*(2/4) = -3/4 + 1/12 = -2/3! So we need |P3(n_k)|^2 = 2/3, i.e. w_k!!
    # Wait check inner products: <b/30 + 3/2 u2, b/30 - u2/2>_{q_tau} = -3/4 - (1/6)*(3/4)*2 = -3/4 - 1/4 = -1!! EXACT!
    # Check <b/30 - u2/2 + w_j, b/30 - u2/2 + w_k>_{q_tau} = -2/3 + <w_j, w_k> = -2/3 - 1/3 = -1!! EXACT!!
    cT1 = sp.Matrix([sp.Rational(1, 30), sp.Rational(3, 2), 0, 0])
    cT2, cT3, cT4 = [sp.Matrix([sp.Rational(1, 30), -sp.Rational(1, 2), 0, 0]) + w for w in w3]
    PhiT = sp.Matrix.hstack(cT1, cT2, cT3, cT4)
    GT = sp.diag(-sp.Rational(45, 2), sp.Rational(1, 6), 1, 1) * GV4
    assert PhiT.T * GT * PhiT == GM
    PiT = PhiT.inv() * GV4.inv() * BV4.T * Cs
    denoms_PiT = sorted(set(x.q for x in PiT))
    Sp_PiT = (S2.T / 2) * PiT
    G_PiT_T = Sp_PiT * C8inv * Sp_PiT.T
    ev_PiT_T = rat_evals_list(G_PiT_T)

    # ---- 5. Complete exact scan of lattice-to-lattice maps in the g5, gZ, g_tau families ----
    # Basis vectors in M (image of b/5, u2, r1, r2w under Pi5)
    v1 = Pi5 * (b_s / 5)   # (1, 1, 1, 0)
    v2 = Pi5 * u2_s        # (1, 1, 1, -2)
    v3 = Pi5 * r1          # (-1, 1, 0, 0)
    v4 = Pi5 * r2w         # (0, -1, 1, 0)
    BM_g5 = sp.Matrix.hstack(v1, v2, v3, v4)
    g5_M = Pi5 * BV4 * WV4 * BV4.inv() * Pi5.inv() if False else sp.Matrix([[0, 0, 1, 1], [1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 0, -1]])
    assert Pi5 * BV4 * WV4 == g5_M * Pi5 * BV4

    # General A commuting with g5_M:
    # A v1 = k1 v1, A v2 = k2 v2, A v3 = p v3 + q v4, A v4 = -q v3 + (p - q) v4
    def make_A_g5(k1: int | sp.Rational, k2: int | sp.Rational, p: int | sp.Rational, q: int | sp.Rational) -> sp.Matrix:
        W_mat = sp.Matrix.hstack(
            k1 * v1,
            k2 * v2,
            p * v3 + q * v4,
            -q * v3 + (p - q) * v4,
        )
        return W_mat * BM_g5.inv()

    # Verify g5_M commutation symbolically
    sk1, sk2, sp_, sq_ = sp.symbols("k1 k2 p q")
    A_sym = make_A_g5(sk1, sk2, sp_, sq_)
    assert sp.simplify(A_sym * g5_M - g5_M * A_sym) == sp.zeros(4, 4)

    # Check exact integer condition for A_sym in M_4(Z)
    # Also compute exact 3D covariance eigenvalues in Frame (B) and Frame (T)!
    def eval_map_3d(Pi_map: sp.Matrix) -> dict:
        Sp_T = (S2.T / 2) * Pi_map
        GT_map = Sp_T * C8inv * Sp_T.T
        evT = rat_evals_list(GT_map)
        # Frame (B): spatial projections of b^perp = span(u2, r1, r2w) using unit orthogonal basis of V4 cap b^perp?
        # Wait: in Frame (B), M-lattice sits in R^4 with Euclidean norm (or Lorentz form g_M restricted to tau? No: in Frame (B) CRY-1895, space = projection perp to Pi_b in M along Euclidean metric on s_1..s_4? Wait: in CRY-1895 Frame (B) space is Pi(b)^perp in R^4 with Euclidean M-basis n_i? Wait: check!)
        # Actually check induced metric on V_B = span(u2, r1, r2w) from g_M: since g_M(n_i, n_j) = -1 + delta_{ij}, on tau^perp_{Euc} (where sum x_i = 0) g_M = +I_4!
        # What about on b_M^perp in R^4? Wait in Frame (B), b has image k1 * b_M, and u2 has image k2 * u2_M, V3 has (p, q).
        # The induced form on V4 from (M, g_M) via Pi = A Pi5 is:
        # c1 = -5 / k1^2? NO! If Pi = A Pi5, then g_M(Pi x) = q_M(A Pi5 x) ->
        # Check q_M(A v1) = k1^2 q_M(v1) = k1^2 (-6) = c1 * (b/5)^2? Wait: |b/5|_{E8}^2 = 30/25 = 6/5, so c1 = -5 * k1^2!
        # Wait: q_M(A v2) = k2^2 q_M(v2) = k2^2 (+6), while |u2|_{E8}^2 = 2, so c2 = 3 * k2^2!
        # q_M(A v3) = (p^2 - p*q + q^2) q_M(v3) = 2 * (p^2 - p*q + q^2), while |r1|_{E8}^2 = 2, so c3 = p^2 - p*q + q^2!
        return {"evT": evT}

    frameB_111 = []
    frameT_111 = []
    all_int_solutions = []
    bijections = []
    for k1 in range(-6, 7):
        if k1 == 0:
            continue
        for k2 in range(-6, 7):
            if k2 == 0:
                continue
            for p in range(-6, 7):
                for q in range(-6, 7):
                    norm_z = p * p - p * q + q * q
                    if norm_z == 0:
                        continue
                    A = make_A_g5(k1, k2, p, q)
                    if not all(x.q == 1 for x in A):
                        continue
                    det_a = abs(int(A.det()))
                    # In induced M-form q_M o Pi: c1 = -5 k1^2, c2 = 3 k2^2, c3 = norm_z
                    # Frame (B) ratio = c2 / c3 = 3 k2^2 / norm_z
                    fb_ratio = sp.Rational(3 * k2 * k2, norm_z)
                    # Frame (T) covariance eigenvalues of S_tau o Pi:
                    evT = rat_evals_list(((S2.T / 2) * (A * Pi5)) * C8inv * ((S2.T / 2) * (A * Pi5)).T)
                    # Verify analytical formula (27 k2^2 + 5 k1^2) / (8 norm_z)!
                    ft_ratio = sp.Rational(27 * k2 * k2 + 5 * k1 * k1, 8 * norm_z)
                    assert evT == sorted([sp.Rational(norm_z), sp.Rational(norm_z), sp.Rational(norm_z) * ft_ratio])
                    rec = {
                        "k1": k1, "k2": k2, "p": p, "q": q,
                        "norm_z": norm_z, "index_det": det_a,
                        "frameB_ratio": str(fb_ratio),
                        "frameT_ratio": str(ft_ratio),
                        "evT": fmt_rat_list(evT),
                        "A": [[int(A[r, c]) for c in range(4)] for r in range(4)],
                    }
                    all_int_solutions.append(rec)
                    if det_a == 1:
                        bijections.append(rec)
                    if fb_ratio == 1 and k1 > 0 and k2 > 0:
                        frameB_111.append(rec)
                    if ft_ratio == 1 and k1 > 0 and k2 > 0:
                        frameT_111.append(rec)

    frameB_111.sort(key=lambda r: (r["index_det"], abs(r["k1"]) + abs(r["k2"])))
    frameT_111.sort(key=lambda r: (r["index_det"], abs(r["k1"]) + abs(r["k2"])))

    # Also check gZ lattice-to-lattice 1:1:1!
    # Under PhiZ: q_Z has c1 = -1/15, c2 = 1, c3 = 1; PhiZ^-1 maps Z(b/30 + ...) -> M, wait:
    # Let's check integer matrices A in M_4(Z) that make A * PiZ integer on E8 AND give 1:1:1!
    # Remember PiZ has denominators 1, 3, 5, 15, specifically 15 on b!
    # Let's factor gZ = PhiZ^-1 * WV4 * PhiZ and find minimal integer multiplier m_Z such that A PiZ is integer and Frame(T) = 1:1:1!
    # Under any gZ-commuting map PhiZ_new = PhiZ o A^-1:
    # gZ fixes b and u2? No, W sends b -> b, u2 -> -u2, V3 rotation! Wait PhiZ(n1) = (b+u2)/2, PhiZ(n2) = (b-u2)/2!
    # On b, u2, V3: c1 = (-1/15) k1^2, c2 = k2^2, c3 = p^2 - pq + q^2.
    # For Pi = A * PiZ, P_tau has eigenvalues in Frame(T): wait check G_PiZ_T formula as function of (k1, k2, p, q)!
    v1_Z = PiZ * b_s        # (1, 1, 0, 0)
    v2_Z = PiZ * u2_s       # (1, -1, 0, 0)
    v3_Z = PiZ * r1         # (0, 0, 1, 0)? check!
    v4_Z = PiZ * r2w
    BM_gZ = sp.Matrix.hstack(v1_Z, v2_Z, v3_Z, v4_Z)
    BM_gZ_inv = BM_gZ.inv()
    # Express PiZ in terms of exact fractions with denom 15: 15 * PiZ is integer!
    # Also note Frame(T) for gZ: q_Z has c1 = -1/15 k1^2, c2 = k2^2, c3 = norm_z.
    # For PiZ, v1_Z = (1,1,0,0), v2_Z = (1,-1,0,0) -> tau_Z = ... boost in M:
    # Let's check exact Frame(T) isotropy using numpy prefilter on integer matrices!
    P15_Z = np.array((15 * BM_gZ_inv * PiZ).tolist(), dtype=np.int64)  # 4 x 8 exact ints in basis BM_gZ
    BM_gZ_np = np.array(BM_gZ.tolist(), dtype=np.int64)
    gZ_111_T = []
    for k1 in range(1, 16):
        for k2 in range(1, 8):
            for p in range(-6, 7):
                for q in range(-6, 7):
                    norm_z = p * p - p * q + q * q
                    if norm_z == 0:
                        continue
                    W_np = np.array([
                        [k1, 0, 0, 0],
                        [0, k2, 0, 0],
                        [0, 0, p, -q],
                        [0, 0, q, p - q],
                    ], dtype=np.int64)
                    # Scaled 15 * Pi_test = BM_gZ_np @ W_np @ P15_Z
                    num = BM_gZ_np @ W_np @ P15_Z
                    if not np.all(num % 15 == 0):
                        continue
                    Pi_np = num // 15
                    # Check Frame(T) isotropic 3D covariance on Pi_np * C8^-1 * Pi_np^T
                    Pi_test = sp.Matrix(Pi_np.tolist())
                    evT = rat_evals_list(((S2.T / 2) * Pi_test) * C8inv * ((S2.T / 2) * Pi_test).T)
                    if len(set(evT)) == 1:
                        minors = [Pi_test[:, list(cols)].det() for cols in __import__("itertools").combinations(range(8), 4)]
                        idx_M = math.gcd(*[abs(int(m)) for m in minors if m != 0])
                        gZ_111_T.append({"k1": k1, "k2": k2, "p": p, "q": q, "norm_z": norm_z, "index_in_M": idx_M, "evT": fmt_rat_list(evT)})
    gZ_111_T.sort(key=lambda r: (r["index_in_M"], r["evT"][0]))

    # ---- 6. Build output JSON, text, and SVG ----
    bars = [
        ("Pi5 (CRY-1836)", 5/8, 27/8, 4.0, "bijection; Frame B 3:1:1"),
        ("Cand (a) W-pair avg", 5/8, 0.0, 2.5, "kills u2, shrinks V3 4x"),
        ("Cand (a) half P2 only", 5/8, 27/32, 47/32, "1.469:1:1; denom 2 on E8"),
        ("Cand (b) u2=c4-c5 half", 5/16, 27/16, 1.0, "leaves A3* (half-step s4/2)"),
        ("Cand (c) Phi_Z", float(ev_PiZ_T[-1]/ev_PiZ_T[0] - 0.0), 0.0, float(ev_PiZ_T[-1]/ev_PiZ_T[0]), "Frame B 1:1:1; den 15"),
    ]
    # Better stacked bars for Phi_Z and g5 minimal Frame T 1:1:1
    PhiZ_P1 = rat_evals_list(Sp_PiZ * P1 * C8inv * P1.T * Sp_PiZ.T)[-1] / ev_PiZ_T[0]
    PhiZ_P2 = rat_evals_list(Sp_PiZ * P2 * C8inv * P2.T * Sp_PiZ.T)[-1] / ev_PiZ_T[0]
    bars[4] = ("Cand (c) Phi_Z (qZ)", float(PhiZ_P1), float(PhiZ_P2), float(ev_PiZ_T[-1]/ev_PiZ_T[0]), "Frame B 1:1:1; den 15")

    best_fb = frameB_111[0]
    A_fb = sp.Matrix(best_fb["A"])
    Pi_fb = A_fb * Pi5
    Sp_fb = (S2.T / 2) * Pi_fb
    fb_ev0 = rat_evals_list(Sp_fb * C8inv * Sp_fb.T)[0]
    fb_P1 = rat_evals_list(Sp_fb * P1 * C8inv * P1.T * Sp_fb.T)[-1] / fb_ev0
    fb_P2 = rat_evals_list(Sp_fb * P2 * C8inv * P2.T * Sp_fb.T)[-1] / fb_ev0
    bars.append((f"g5 Frame B 1:1:1 (idx {best_fb['index_det']})", float(fb_P1), float(fb_P2), float(fb_P1 + fb_P2), "k1=1,k2=1,z=1-w; Frame T 4/3"))

    best_ft = frameT_111[0]
    A_ft = sp.Matrix(best_ft["A"])
    Pi_ft = A_ft * Pi5
    Sp_ft = (S2.T / 2) * Pi_ft
    ft_ev0 = rat_evals_list(Sp_ft * C8inv * Sp_ft.T)[0]
    ft_P1 = rat_evals_list(Sp_ft * P1 * C8inv * P1.T * Sp_ft.T)[-1] / ft_ev0
    ft_P2 = rat_evals_list(Sp_ft * P2 * C8inv * P2.T * Sp_ft.T)[-1] / ft_ev0
    bars.append((f"g5 Frame T 1:1:1 (idx {best_ft['index_det']})", float(ft_P1), float(ft_P2), float(ft_P1 + ft_P2), f"k1={best_ft['k1']},k2={best_ft['k2']},z={best_ft['p']}+{best_ft['q']}w"))

    write_svg(os.path.join(HERE, "cigar_anatomy.svg"), bars)

    out_data = {
        "decomposition_G_Pi5": {
            "G_tot_evals": fmt_rat_list(rat_evals_list(G_tot)),
            "G_P1_evals": fmt_rat_list(rat_evals_list(G_P1)),
            "G_P2_evals": fmt_rat_list(rat_evals_list(G_P2)),
            "G_P3_evals": fmt_rat_list(rat_evals_list(G_P3)),
            "gamma2_b_tau": str(gamma2_bt),
            "v2_b_tau": str(v2_bt),
            "Pi5_b": [int(x) for x in b_M],
            "Pi5_u2": [int(x) for x in u2_M],
        },
        "candidate_a_clock_of_two": {
            "avg_I_plus_W_half_evals": fmt_rat_list(ev_a1),
            "kill_P2_keep_P1P3_evals": fmt_rat_list(ev_a1_p1p3),
            "half_P2_evals": fmt_rat_list(ev_a3),
            "half_P2_E8_denominators": denoms_a3,
        },
        "candidate_b_two_ends_u2": {
            "Pi5_c4": [int(x) for x in pi5_c4],
            "Pi5_minus_c5": [int(x) for x in pi5_mc5],
            "Pi5_u2_sum": [int(x) for x in (pi5_c4 + pi5_mc5)],
            "s4_half_2x_coords": [str(x) for x in s4_half_2],
        },
        "candidate_c_root_vs_weight": {
            "u2_norm2": 2,
            "w0_norm2": "2/3",
            "PhiZ_FrameT_evals": fmt_rat_list(ev_PiZ_T),
            "PhiZ_FrameT_ratio": str(ev_PiZ_T[-1] / ev_PiZ_T[0]),
            "PhiZ_E8_denominators": denoms_PiZ,
            "PhiT_FrameT_evals": fmt_rat_list(ev_PiT_T),
            "PhiT_FrameT_ratio": str(ev_PiT_T[-1] / ev_PiT_T[0]),
            "PhiT_E8_denominators": denoms_PiT,
        },
        "g5_lattice_scan": {
            "bijections_count": len(bijections),
            "bijections_any_FrameB_111": any(r["frameB_ratio"] == "1" for r in bijections),
            "bijections_any_FrameT_111": any(r["frameT_ratio"] == "1" for r in bijections),
            "frameB_111_top5": frameB_111[:5],
            "frameT_111_top5": frameT_111[:5],
        },
        "gZ_lattice_111_FrameT_top5": gZ_111_T[:5],
    }
    with open(os.path.join(HERE, "results.json"), "w", encoding="utf-8") as f:
        json.dump(out_data, f, indent=2)

    lines = [
        "run2252: Anatomy of the 4:1:1 cigar under Pi5 and tests of Candidates (a), (b), (c)",
        "=" * 84,
        "1. Exact decomposition of G_Pi5 = Sp_Pi5 * C8^-1 * Sp_Pi5^T:",
        f"   G_tot evals = {fmt_rat_list(rat_evals_list(G_tot))}  (4:1:1 cigar; ratio = 4, length = 2 along u_hat = (1,1,-1)/sqrt(3))",
        f"   G_P1 (from b)  evals = {fmt_rat_list(rat_evals_list(G_P1))}",
        f"   G_P2 (from u2) evals = {fmt_rat_list(rat_evals_list(G_P2))}",
        f"   G_P3 (from V3) evals = {fmt_rat_list(rat_evals_list(G_P3))}",
        f"   Check: 5/8 + 27/8 = 32/8 = 4; Lorentz boost b <-> tau has v^2 = {v2_bt} (v = 1/3), gamma^2 = {gamma2_bt}",
        "",
        "2. Candidate (a): clock of two (W u2 = -u2):",
        f"   (I+W)/2 averaging cov evals = {fmt_rat_list(ev_a1)}  (kills u2, shrinks V3 by 1/4 -> 5/2 : 1 : 1)",
        f"   P1 + P3 (kill u2 only) evals = {fmt_rat_list(ev_a1_p1p3)}  (ratio 5/8 : 1 : 1, non-spherical)",
        f"   W^2 (double tick) evals      = {fmt_rat_list(rat_evals_list(G_tot))}  (unchanged)",
        f"   Halving P2 only (I - P2/2)   = {fmt_rat_list(ev_a3)}  (47/32 : 1 : 1; E8 denoms {denoms_a3})",
        "",
        "3. Candidate (b): two ends of the u2 edge (c4 - c5 = u2):",
        f"   Pi5(c4) = {list(pi5_c4)}, Pi5(-c5) = {list(pi5_mc5)}, Pi5(u2) = {list(pi5_c4 + pi5_mc5)}",
        f"   (Yes, Pi5 counts both ends c4 and -c5 to give -2 on n4.)",
        f"   Halving u_hat in 3D space -> 1:1:1, but 2*s4_half = {s4_half_2} (half-integer s4/2, leaves A3*)",
        "",
        "4. Candidate (c): root vs weight norm (|u2|^2 = 2 vs |w0|^2 = 2/3 -> ratio 3):",
        f"   Phi_5: Frame(B) 3:1:1, Frame(T) 4:1:1, E8->M bijection (denoms [1])",
        f"   Phi_Z: Frame(B) 1:1:1, Frame(T) {fmt_rat_list(ev_PiZ_T)} (ratio {ev_PiZ_T[-1]/ev_PiZ_T[0]}), E8->M denoms {denoms_PiZ}",
        f"   Phi_tau: Frame(B) 1/6:1:1, Frame(T) {fmt_rat_list(ev_PiT_T)} (ratio {ev_PiT_T[-1]/ev_PiT_T[0]}), E8->M denoms {denoms_PiT}",
        "",
        "5. Exact scan over g5, gZ lattice-to-lattice maps (Pi(E8) subset M):",
        f"   g5 bijections (|det A|=1): {len(bijections)} found ({bijections[0]['A'][0]}..); any 1:1:1? Frame(B)={out_data['g5_lattice_scan']['bijections_any_FrameB_111']}, Frame(T)={out_data['g5_lattice_scan']['bijections_any_FrameT_111']}",
        f"   Minimal g5 Frame(B) 1:1:1 lattice map: k1={best_fb['k1']}, k2={best_fb['k2']}, z={best_fb['p']}+{best_fb['q']}w, |z|^2={best_fb['norm_z']}, index={best_fb['index_det']}, Frame(T) evals={best_fb['evT']}",
        f"   Minimal g5 Frame(T) 1:1:1 lattice map: k1={best_ft['k1']}, k2={best_ft['k2']}, z={best_ft['p']}+{best_ft['q']}w, |z|^2={best_ft['norm_z']}, index={best_ft['index_det']}, Frame(B) ratio={best_ft['frameB_ratio']}, Frame(T) evals={best_ft['evT']}",
        f"   g5 Frame(T) 1:1:1 matrix A = {best_ft['A']}",
        f"   Minimal gZ Frame(T) 1:1:1 lattice map: {gZ_111_T[0] if gZ_111_T else 'none in range'}",
    ]
    out_txt = "\n".join(lines) + "\n"
    with open(os.path.join(HERE, "out.txt"), "w", encoding="utf-8") as f:
        f.write(out_txt)
    print(out_txt, end="")


if __name__ == "__main__":
    main()
