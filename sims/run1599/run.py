#!/usr/bin/env python3
"""
Trial #27 (Wave 28D / Phase 2I-3E Unified Bridge, sims/run1599):
100% pure clean crystal ONLY (tower/, sims/run1589/1592/1595/1596/1597, stdlib python3).
Zero imports from old-map files, zero comparisons with measured physical constants.
Open Debt #1 (One -> E_8) remains open; all physics labels below mark discrete
representation shapes ("shape, not a result").

Part 27a: Staggered & Wilson-stabilized 3D A_3 (E_ij, B_ij, V_i, W_e) duality (Zero FFT).
Part 27b: Exact +E(k) C_4-symmetrized 16D -> 8D orbits (Zero exp(-i m Phi), Zero FFT).
Part 27c: Non-Abelian E_8 SU(2)_L weak holonomy on all 16 fermions + E_12 l=3 tau ghost audit.
"""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
import json
import math
import cmath
import os
import sys
import time

sys.path.insert(0, "<local-path>")

from tower import charges, e8, stack, standard_model
from sims.run1574.run import build_32d_generators
from sims.run1589.run import A3_POS_ROOTS, build_a3_fcc
from sims.run1595.run import HALF_INV_SQRT2, build_8d_ops, rmul
from sims.run1596.run import (
    build_cartan,
    build_q5_curl_tables,
    finite_weyl_roots,
    fit_loglog_slope,
    inv_frac,
    jacobi_herm_eigs,
    km_pair_int,
    km_roots_peterson,
)
from sims.run1597.run import build_an, e_node


def herm_eigh(A_in, tol=1e-13, max_sweeps=30):
    """Pure-Python Hermitian eigensolver returning (eigenvalues, eigenvector_columns)."""
    n = len(A_in)
    A = [[complex(A_in[i][j]) for j in range(n)] for i in range(n)]
    V = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                r = abs(apq)
                if r > max_off:
                    max_off = r
                if r < 1e-15:
                    continue
                ph = apq / r
                phc = ph.conjugate()
                app = A[p][p].real
                aqq = A[q][q].real
                tau = (aqq - app) / (2.0 * r)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * r + 0j
                A[q][q] = aqq + t * r + 0j
                A[p][q] = 0j
                A[q][p] = 0j
                for k in range(n):
                    if k == p or k == q:
                        continue
                    akp, akq = A[k][p], A[k][q]
                    nkp = c * akp - s * phc * akq
                    nkq = s * ph * akp + c * akq
                    A[k][p] = nkp
                    A[p][k] = nkp.conjugate()
                    A[k][q] = nkq
                    A[q][k] = nkq.conjugate()
                for k in range(n):
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p] = c * vkp - s * phc * vkq
                    V[k][q] = s * ph * vkp + c * vkq
        if max_off < tol:
            break
    return [A[i][i].real for i in range(n)], V


# =============================================================================
# PART 27a: Staggered & Wilson-Stabilized 3D A_3 (E_ij, B_ij, V, W) Duality
# =============================================================================
def run_part_27a():
    t0 = time.time()
    print("\n=== PART 27a: Curing (pi,0,0) & Corner Zeros in 3D A_3 (E_ij, B_ij) (Zero FFT) ===")

    # 1. Exact 5x5 Bloch spectrum H_eb(k) = Curl^dag Curl + Div^dag Div + Wilson(k) across FCC BZ
    E_basis_raw = [
        [[1.0, 0.0, 0.0], [0.0, -1.0, 0.0], [0.0, 0.0, 0.0]],
        [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, -2.0]],
        [[0.0, 1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 0.0]],
        [[0.0, 0.0, 1.0], [0.0, 0.0, 0.0], [1.0, 0.0, 0.0]],
        [[0.0, 0.0, 0.0], [0.0, 0.0, 1.0], [0.0, 1.0, 0.0]],
    ]
    eb = []
    for M in E_basis_raw:
        nrm = math.sqrt(sum(M[i][j] ** 2 for i in range(3) for j in range(3)))
        eb.append([[M[i][j] / nrm for j in range(3)] for i in range(3)])
    eps_list = [((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)]
    TET_SHIFTS = [(-0.5, -0.5, -0.5), (0.5, 0.5, -0.5), (0.5, -0.5, 0.5), (-0.5, 0.5, 0.5)]

    def K_centered(kx, ky, kz):
        return [1j * 0.5 * sum(r[j] * math.sin(kx * r[0] + ky * r[1] + kz * r[2]) for r in A3_POS_ROOTS) for j in range(3)]

    def K_bcc8(kx, ky, kz):
        sx, sy, sz = math.sin(0.5 * kx), math.sin(0.5 * ky), math.sin(0.5 * kz)
        cx, cy, cz = math.cos(0.5 * kx), math.cos(0.5 * ky), math.cos(0.5 * kz)
        return [2j * sx * cy * cz, 2j * sy * cx * cz, 2j * sz * cx * cy]

    def K_tet4(kx, ky, kz):
        K = [0j, 0j, 0j]
        for tx, ty, tz in TET_SHIFTS:
            ph = kx * tx + ky * ty + kz * tz
            ep = complex(math.cos(ph), math.sin(ph))
            K[0] += tx * ep
            K[1] += ty * ep
            K[2] += tz * ep
        return K

    def K_a3pos(kx, ky, kz):
        K = [0j, 0j, 0j]
        for rx, ry, rz in A3_POS_ROOTS:
            ph = kx * rx + ky * ry + kz * rz
            ep = complex(math.cos(ph), math.sin(ph)) - 1.0
            K[0] += 0.25 * rx * ep
            K[1] += 0.25 * ry * ep
            K[2] += 0.25 * rz * ep
        return K

    def wilson_a3(kx, ky, kz, eps_w):
        return eps_w * sum(2.0 * (1.0 - math.cos(kx * r[0] + ky * r[1] + kz * r[2])) for r in A3_POS_ROOTS) * 0.25

    def min_eig_eb(K, w_val=0.0):
        def curl_K(M):
            C = [[0j] * 3 for _ in range(3)]
            for i in range(3):
                for j in range(3):
                    s = 0j
                    for (a, b, c), sg in eps_list:
                        if a == i:
                            s += sg * K[b] * M[c][j]
                        if a == j:
                            s += sg * K[b] * M[c][i]
                    C[i][j] = 0.5 * s
            return C

        def div_K(M):
            return [sum(K[j] * M[j][i] for j in range(3)) for i in range(3)]

        H = [[0j] * 5 for _ in range(5)]
        for p in range(5):
            Cp = curl_K(eb[p])
            Dp = div_K(eb[p])
            for q in range(5):
                Cq = curl_K(eb[q])
                Dq = div_K(eb[q])
                val = sum(Cp[i][j].conjugate() * Cq[i][j] for i in range(3) for j in range(3)) + sum(
                    Dp[i].conjugate() * Dq[i] for i in range(3)
                )
                if p == q:
                    val += w_val
                H[p][q] = val
        return jacobi_herm_eigs(H)

    high_sym = [
        ("Gamma", (0.0, 0.0, 0.0)),
        ("X", (math.pi, 0.0, 0.0)),
        ("W", (math.pi, 0.5 * math.pi, 0.0)),
        ("L", (0.5 * math.pi, 0.5 * math.pi, 0.5 * math.pi)),
        ("K", (0.75 * math.pi, 0.75 * math.pi, 0.0)),
        ("pi_pi_0", (math.pi, math.pi, 0.0)),
    ]
    bz_table = []
    for op_name, Kfn, w_eps, note in [
        ("centered_FCC", K_centered, 0.0, "Trial #24 baseline (73/59 zeros)"),
        ("BCC_8nbr", K_bcc8, 0.0, "Leaves FCC to Z^3; zero at (pi,pi,0)"),
        ("TET_4nbr", K_tet4, 0.0, "Cures X and L; only 12 W zeros"),
        ("A3_pos_fwd", K_a3pos, 0.0, "0 zeros; breaks x<->-x parity"),
        ("TET_4nbr+Wilson", K_tet4, 0.25, "0 zeros; T_d cubic O(ky kz) term"),
        ("centered+Wilson", K_centered, 0.25, "0 zeros; exact curl(grad)=0"),
    ]:
        hs_vals = {}
        for pname, (kx, ky, kz) in high_sym:
            wv = wilson_a3(kx, ky, kz, w_eps) if w_eps > 0 else 0.0
            hs_vals[pname] = round(min_eig_eb(Kfn(kx, ky, kz), wv)[0], 6)
        zeros = 0
        for i in range(16):
            for j in range(16):
                for l in range(16):
                    kx = -math.pi + i * (2.0 * math.pi / 16.0)
                    ky = -math.pi + j * (2.0 * math.pi / 16.0)
                    kz = -math.pi + l * (2.0 * math.pi / 16.0)
                    if abs(kx) < 1e-9 and abs(ky) < 1e-9 and abs(kz) < 1e-9:
                        continue
                    if abs(abs(kx) - math.pi) < 1e-9 and abs(abs(ky) - math.pi) < 1e-9 and abs(abs(kz) - math.pi) < 1e-9:
                        continue
                    if abs(kx) + abs(ky) + abs(kz) > 1.5 * math.pi + 1e-9:
                        continue
                    wv = wilson_a3(kx, ky, kz, w_eps) if w_eps > 0 else 0.0
                    if min_eig_eb(Kfn(kx, ky, kz), wv)[0] < 1e-6:
                        zeros += 1
        bz_table.append({"operator": op_name, "bz_nonzero_k_zeros": zeros, "high_sym_min_eig": hs_vals, "note": note})
        print(
            f"  [BZ {op_name:16s}] zeros={zeros:2d} | X={hs_vals['X']:.3f} W={hs_vals['W']:.3f} "
            f"L={hs_vals['L']:.3f} K={hs_vals['K']:.3f} (pi,pi,0)={hs_vals['pi_pi_0']:.3f}"
        )

    # 2. Helper: Centered_FCC + Wilson 6-component symmetric traceless tensor operators on 3D A_3
    def make_lattice_ops(L):
        h = L // 2
        N, _, _, pos_idx, neg_idx, sites, idx_map, nbrs = build_a3_fcc(L, L, L)
        pos = [[nbrs[x][pos_idx[a]] for x in range(N)] for a in range(6)]
        neg = [[nbrs[x][neg_idx[a]] for x in range(N)] for a in range(6)]

        def D_cen(arr):
            d = [[arr[jp] - arr[jm] for jp, jm in zip(pos[a], neg[a])] for a in range(6)]
            return (
                [0.125 * (d0 + d1 + d2 + d3) for d0, d1, d2, d3 in zip(d[0], d[1], d[2], d[3])],
                [0.125 * (d0 - d1 + d4 + d5) for d0, d1, d4, d5 in zip(d[0], d[1], d[4], d[5])],
                [0.125 * (d2 - d3 + d4 - d5) for d2, d3, d4, d5 in zip(d[2], d[3], d[4], d[5])],
            )

        def sym_curl(F):
            d00, d11, d22, d01, d02, d12 = [D_cen(F[c]) for c in range(6)]
            return (
                [a - b for a, b in zip(d02[1], d01[2])],
                [a - b for a, b in zip(d01[2], d12[0])],
                [a - b for a, b in zip(d12[0], d02[1])],
                [0.5 * (a - b + c - d) for a, b, c, d in zip(d12[1], d11[2], d00[2], d02[0])],
                [0.5 * (a - b + c - d) for a, b, c, d in zip(d22[1], d12[2], d01[0], d00[1])],
                [0.5 * (a - b + c - d) for a, b, c, d in zip(d02[2], d22[0], d11[0], d01[1])],
            )

        def sym_div(E):
            d00, d11, d22, d01, d02, d12 = [D_cen(E[c]) for c in range(6)]
            return (
                [a + b + c for a, b, c in zip(d00[0], d01[1], d02[2])],
                [a + b + c for a, b, c in zip(d01[0], d11[1], d12[2])],
                [a + b + c for a, b, c in zip(d02[0], d12[1], d22[2])],
            )

        def sym_grad_tl(V):
            dv0, dv1, dv2 = [D_cen(V[c]) for c in range(3)]
            tr3 = [(a + b + c) / 3.0 for a, b, c in zip(dv0[0], dv1[1], dv2[2])]
            return (
                [a - t for a, t in zip(dv0[0], tr3)],
                [a - t for a, t in zip(dv1[1], tr3)],
                [a - t for a, t in zip(dv2[2], tr3)],
                [0.5 * (a + b) for a, b in zip(dv0[1], dv1[0])],
                [0.5 * (a + b) for a, b in zip(dv0[2], dv2[0])],
                [0.5 * (a + b) for a, b in zip(dv1[2], dv2[1])],
            )

        return L, h, N, sites, idx_map, pos, neg, D_cen, sym_curl, sym_div, sym_grad_tl

    def frob(A, B):
        if len(A) == 6:
            return sum(sum(a * b for a, b in zip(A[c], B[c])) * (1 if c < 3 else 2) for c in range(6))
        return sum(sum(a * b for a, b in zip(A[c], B[c])) for c in range(len(A)))

    # 3. Vacuum Symplectic Leapfrog (+ and x TT Wave Packets, L = 24, eps_w = 0.35)
    L_w, h_w, N_w, sites_w, idx_w, pos_w, neg_w, D_w, curl_w, div_w, grad_w = make_lattice_ops(24)
    ew_tt = 0.35
    sw_tt = math.sqrt(ew_tt / 2.0)
    dt_tt = 0.25
    kz_w = 2.0 * math.pi / 6.0
    tt_res = {}
    for pol in ("+", "x"):
        E = [[0.0] * N_w for _ in range(6)]
        B = [[0.0] * N_w for _ in range(6)]
        V = [[0.0] * N_w for _ in range(3)]
        W = [[[0.0] * N_w for _ in range(6)] for _ in range(6)]
        for x, (_, _, iz) in enumerate(sites_w):
            z = iz - h_w
            if abs(z) <= 3:
                env = (0.5 * (1.0 + math.cos(math.pi * z / 3.5))) * math.cos(kz_w * z)
                if pol == "+":
                    E[0][x] = env
                    E[1][x] = -env
                    B[3][x] = env
                else:
                    E[3][x] = env
                    B[0][x] = -env
                    B[1][x] = env

        def step_BVW_tt(d):
            cE = curl_w(E)
            dE = div_w(E)
            for c in range(6):
                B[c] = [b - d * ce for b, ce in zip(B[c], cE[c])]
            for c in range(3):
                V[c] = [v - d * de for v, de in zip(V[c], dE[c])]
            for a in range(6):
                ap = pos_w[a]
                wa = W[a]
                for c in range(6):
                    Ec = E[c]
                    wa[c] = [w + d * sw_tt * (Ec[j] - ec) for w, j, ec in zip(wa[c], ap, Ec)]

        def step_E_tt(d):
            cB = curl_w(B)
            gV = grad_w(V)
            for c in range(6):
                E[c] = [e + d * (cb - gv) for e, cb, gv in zip(E[c], cB[c], gV[c])]
            for a in range(6):
                an = neg_w[a]
                wa = W[a]
                for c in range(6):
                    wc = wa[c]
                    E[c] = [e + d * sw_tt * (w - wc[j]) for e, w, j in zip(E[c], wc, an)]

        def z_cent():
            num = den = 0.0
            for x, (_, _, iz) in enumerate(sites_w):
                z = iz - h_w
                if abs(z) > 10:
                    continue
                p = E[0][x] ** 2 + E[1][x] ** 2 + E[2][x] ** 2 + 2.0 * (E[3][x] ** 2 + E[4][x] ** 2 + E[5][x] ** 2)
                num += p * z
                den += p
            return num / den

        step_BVW_tt(0.5 * dt_tt)
        step_E_tt(dt_tt)
        Bp = [list(r) for r in B]
        Vp = [list(r) for r in V]
        Wp = [[list(r) for r in a] for a in W]
        step_BVW_tt(dt_tt)
        H0 = frob(E, E) + frob(Bp, B) + frob(Vp, V) + sum(frob(Wp[a], W[a]) for a in range(6))
        z1 = z_cent()
        for _ in range(2, 9):
            step_E_tt(dt_tt)
            Bp = [list(r) for r in B]
            Vp = [list(r) for r in V]
            Wp = [[list(r) for r in a] for a in W]
            step_BVW_tt(dt_tt)
        H1 = frob(E, E) + frob(Bp, B) + frob(Vp, V) + sum(frob(Wp[a], W[a]) for a in range(6))
        z_end = z_cent()
        c_meas = (z_end - z1) / (7.0 * dt_tt)
        symp_err = abs(H1 - H0) / abs(H0)
        max_tr = max(abs(E[0][x] + E[1][x] + E[2][x]) for x in range(N_w))
        # Exact causal cone bound: initial |z|<=3, 9 staggered steps move max |z|<=12, so |iz-h_w| == h_w (wrap corner) is strictly outside causal support
        edge_leak = sum(
            E[0][x] ** 2 + E[1][x] ** 2 + E[2][x] ** 2 + 2.0 * (E[3][x] ** 2 + E[4][x] ** 2 + E[5][x] ** 2)
            for x, (_, _, iz) in enumerate(sites_w)
            if iz == 0
        )
        tt_res[pol] = {
            "symplectic_H_err": symp_err,
            "max_trace": max_tr,
            "c_meas": round(c_meas, 6),
            "edge_energy": edge_leak,
        }
        print(f"  [TT Wave {pol}] symp_H_err={symp_err:.2e}, max_tr={max_tr:.2e}, c_meas={c_meas:.5f}, edge_E={edge_leak:.2e}")

    # 4. Zero-FFT Driven Point-Source Static Weyl (L = 28, h_s = 14 even, ew = 0.35, 120 steps) & Spinning Loop B_ij (L = 28, 125 steps)
    L_s, h_s, N_s, _, idx_s, pos_s, neg_s, D_s, curl_s, div_s, grad_s = make_lattice_ops(28)
    rho_s = [0.0] * N_s
    rho_s[idx_s[(h_s, h_s, h_s)]] = 1.0
    S_V = D_s(rho_s)

    def run_static_e(ew_val, nsteps=130, dt=0.25):
        E = [[0.0] * N_s for _ in range(6)]
        B = [[0.0] * N_s for _ in range(6)]
        V = [[0.0] * N_s for _ in range(3)]
        W = [[[0.0] * N_s for _ in range(6)] for _ in range(6)]
        sw = math.sqrt(ew_val / 2.0) if ew_val > 0 else 0.0
        dB = math.exp(-1.0 * dt)
        dW = math.exp(-1.0 * dt)
        for _ in range(nsteps):
            cE = curl_s(E)
            dE = div_s(E)
            resV = [[de - sv for de, sv in zip(dE[c], S_V[c])] for c in range(3)]
            for c in range(6):
                B[c] = [(b - dt * ce) * dB for b, ce in zip(B[c], cE[c])]
            for c in range(3):
                V[c] = [v - dt * rv for v, rv in zip(V[c], resV[c])]
            if ew_val > 0:
                for a in range(6):
                    ap = pos_s[a]
                    wa = W[a]
                    for c in range(6):
                        Ec = E[c]
                        wa[c] = [w * dW + dt * sw * (Ec[j] - ec) for w, j, ec in zip(wa[c], ap, Ec)]
            V_eff = [[v + 0.08 * rv for v, rv in zip(V[c], resV[c])] for c in range(3)]
            cB = curl_s(B)
            gV = grad_s(V_eff)
            for c in range(6):
                E[c] = [e + dt * (cb - gv) for e, cb, gv in zip(E[c], cB[c], gV[c])]
            if ew_val > 0:
                for a in range(6):
                    an = neg_s[a]
                    wa = W[a]
                    for c in range(6):
                        wc = wa[c]
                        E[c] = [e + dt * sw * (w - wc[j]) for e, w, j in zip(E[c], wc, an)]
        rx = [2, 4, 6, 8, 10]
        vx = [E[0][idx_s[(h_s + r, h_s, h_s)]] for r in rx]
        vy = [E[1][idx_s[(h_s + r, h_s, h_s)]] for r in rx]
        ratios = [a / b for a, b in zip(vx, vy)]
        same_sgn = all(v < 0 for v in vx) or all(v > 0 for v in vx)
        p4_10, r2_4_10 = fit_loglog_slope([4.0, 6.0, 8.0, 10.0], [abs(v) for v in vx[1:]])
        p2_10, r2_2_10 = fit_loglog_slope([float(r) for r in rx], [abs(v) for v in vx])
        max_tr_s = max(abs(E[0][x] + E[1][x] + E[2][x]) for x in range(N_s))
        return {
            "eps_w": ew_val,
            "r_x": rx,
            "E_xx": [round(v, 7) for v in vx],
            "E_rr_over_E_tt": [round(r, 8) for r in ratios],
            "uniform_sign": same_sgn,
            "slope_4_10": round(p4_10, 4),
            "R2_4_10": round(r2_4_10, 6),
            "slope_2_10": round(p2_10, 4),
            "R2_2_10": round(r2_2_10, 6),
            "max_trace": max_tr_s,
        }

    stat_now = run_static_e(0.0, nsteps=120)
    stat_wilson = run_static_e(0.35, nsteps=120)
    stat_wilson_relaxed = run_static_e(0.30, nsteps=160, dt=0.28)
    print(f"  [Static no-W (Trial24)] x(2..10)={stat_now['E_xx']}, uniform_sign={stat_now['uniform_sign']}")
    print(
        f"  [Static Centered+W0.35 t=30] x(2..10)={stat_wilson['E_xx']}, uniform_sign={stat_wilson['uniform_sign']}, "
        f"slope(4..10)={stat_wilson['slope_4_10']} (R2={stat_wilson['R2_4_10']}), slope(2..10)={stat_wilson['slope_2_10']} (R2={stat_wilson['R2_2_10']}), ratio={stat_wilson['E_rr_over_E_tt']}"
    )
    print(
        f"  [Static Centered+W0.30 t=44.8 follow-up] x(2..10)={stat_wilson_relaxed['E_xx']}, uniform_sign={stat_wilson_relaxed['uniform_sign']}, "
        f"slope(4..10)={stat_wilson_relaxed['slope_4_10']} (R2={stat_wilson_relaxed['R2_4_10']}), ratio={stat_wilson_relaxed['E_rr_over_E_tt']}"
    )

    # 5. Spinning 4-Site Equatorial Loop Magnetic Weyl B_ij (Zero FFT, gB = 0.0 -> zero Yukawa screening)
    Jx = [0.0] * N_s
    Jy = [0.0] * N_s
    Jz = [0.0] * N_s
    Jx[idx_s[(h_s + 1, h_s + 1, h_s)]] = -1.0
    Jy[idx_s[(h_s + 1, h_s + 1, h_s)]] = +1.0
    Jx[idx_s[(h_s - 1, h_s + 1, h_s)]] = -1.0
    Jy[idx_s[(h_s - 1, h_s + 1, h_s)]] = -1.0
    Jx[idx_s[(h_s - 1, h_s - 1, h_s)]] = +1.0
    Jy[idx_s[(h_s - 1, h_s - 1, h_s)]] = -1.0
    Jx[idx_s[(h_s + 1, h_s - 1, h_s)]] = +1.0
    Jy[idx_s[(h_s + 1, h_s - 1, h_s)]] = +1.0
    S_E = grad_s([Jx, Jy, Jz])

    E = [[0.0] * N_s for _ in range(6)]
    B = [[0.0] * N_s for _ in range(6)]
    V = [[0.0] * N_s for _ in range(3)]
    W = [[[0.0] * N_s for _ in range(6)] for _ in range(6)]
    dt_sp = 0.22
    ew_sp = 0.25
    sw_sp = math.sqrt(ew_sp / 2.0)
    dE_sp = math.exp(-0.35 * dt_sp)
    dV_sp = math.exp(-0.35 * dt_sp)
    dW_sp = math.exp(-1.0 * dt_sp)
    for _ in range(125):
        cE = curl_s(E)
        dEf = div_s(E)
        for c in range(6):
            B[c] = [b - dt_sp * ce for b, ce in zip(B[c], cE[c])]
        for c in range(3):
            V[c] = [(v - dt_sp * de) * dV_sp for v, de in zip(V[c], dEf[c])]
        for a in range(6):
            ap = pos_s[a]
            wa = W[a]
            for c in range(6):
                Bc = B[c]
                wa[c] = [w * dW_sp + dt_sp * sw_sp * (Bc[j] - bc) for w, j, bc in zip(wa[c], ap, Bc)]
        cB = curl_s(B)
        gV = grad_s(V)
        for c in range(6):
            E[c] = [(e + dt_sp * (cb - gv - se)) * dE_sp for e, cb, gv, se in zip(E[c], cB[c], gV[c], S_E[c])]
        for a in range(6):
            an = neg_s[a]
            wa = W[a]
            for c in range(6):
                wc = wa[c]
                B[c] = [b + dt_sp * sw_sp * (w - wc[j]) for b, w, j in zip(B[c], wc, an)]

    rz = [4, 6, 8, 10]
    bzz = [B[2][idx_s[(h_s, h_s, h_s + r)]] for r in rz]
    bxx = [B[0][idx_s[(h_s, h_s, h_s + r)]] for r in rz]
    b_ratios = [a / b for a, b in zip(bzz, bxx)]
    sb_4_10, r2b_4_10 = fit_loglog_slope([float(r) for r in rz], [abs(v) for v in bzz])
    sb_6_10, r2b_6_10 = fit_loglog_slope([6.0, 8.0, 10.0], [abs(v) for v in bzz[1:]])
    spin_same = all(v < 0 for v in bzz) or all(v > 0 for v in bzz)
    print(
        f"  [Spin Loop B_zz(4..10)] {['%.6f' % v for v in bzz]}, same_sign={spin_same}, "
        f"slope(4..10)={sb_4_10:.4f} (R2={r2b_4_10:.5f}), slope(6..10)={sb_6_10:.4f} (R2={r2b_6_10:.5f}), Bzz/Bxx={[round(r, 6) for r in b_ratios]}"
    )

    elapsed = round(time.time() - t0, 2)
    print(f"  Part 27a elapsed: {elapsed}s")
    return {
        "timing_s": elapsed,
        "bz_spectrum_comparison": bz_table,
        "tt_vacuum_symplectic": tt_res,
        "static_weyl_no_wilson_L28": stat_now,
        "static_weyl_centered_wilson_L28": stat_wilson,
        "static_weyl_centered_wilson_relaxed_L28": stat_wilson_relaxed,
        "spinning_loop_Bzz_L28": {
            "r_z": rz,
            "B_zz": [round(v, 7) for v in bzz],
            "B_zz_over_B_xx": [round(r, 8) for r in b_ratios],
            "uniform_sign": spin_same,
            "slope_4_10": round(sb_4_10, 4),
            "R2_4_10": round(r2b_4_10, 6),
            "slope_6_10": round(sb_6_10, 4),
            "R2_6_10": round(r2b_6_10, 6),
        },
    }


# =============================================================================
# PART 27b: Exact +E(k) C4-Symmetrized 16D -> 8D Orbits (Zero exp(-i m Phi))
# =============================================================================
def run_part_27b():
    t0 = time.time()
    print("\n=== PART 27b: +E(k) C_4-Symmetrized 16D -> 8D Orbits (Zero ZB, Zero exp(-i m Phi)) ===")
    ops = build_8d_ops()
    G_unit = ops["G_unit_sp"]
    M8, pM, sMr, pGd, sGdi = ops["M8"], ops["pM"], ops["sMr"], ops["pGd"], ops["sGdi"]

    def mat8_step_k(kx, ky, kz, a):
        r0, r1, r2 = A3_POS_ROOTS[a]
        phi = kx * r0 + ky * r1 + kz * r2
        c, s = math.cos(phi), math.sin(phi)
        f = -1j * HALF_INV_SQRT2 * 2.0 * s
        M = [[0j] * 8 for _ in range(8)]
        for r in range(8):
            M[r][r] += c
            for col, gr, gi in G_unit[a][r]:
                M[r][col] += complex(gr, gi) * f
        return M

    def U_fixA(kx, ky, kz, seq, c0, mu):
        cm, sm = math.cos(0.5 * mu), math.sin(0.5 * mu)
        st = math.sqrt(1.0 - c0 * c0)
        Um = [[(cm if r == c else 0j) - 1j * sm * M8[r][c] for c in range(8)] for r in range(8)]
        Dp = [[0j] * 8 for _ in range(8)]
        Dm = [[0j] * 8 for _ in range(8)]
        for r in range(8):
            Dp[r][r] += c0
            Dm[r][r] += c0
            Dp[r][pGd[r]] += 1j * st * sGdi[r]
            Dm[r][pGd[r]] += -1j * st * sGdi[r]
        U = [[1.0 + 0j if r == c else 0j for c in range(8)] for r in range(8)]
        for a in seq:
            Sa = mat8_step_k(kx, ky, kz, a)
            for B in (Um, Sa, Um, Dp, Um, Sa, Um, Dm):
                U = rmul(B, U)
        return U

    def pos_proj_8(U):
        Uh = [[U[c][r].conjugate() for c in range(8)] for r in range(8)]
        Hs = [[0.5j * (U[r][c] - Uh[r][c]) for c in range(8)] for r in range(8)]
        Hc = [[0.5 * (U[r][c] + Uh[r][c]) for c in range(8)] for r in range(8)]
        Hmix = [[Hs[r][c] + 0.137291 * Hc[r][c] for c in range(8)] for r in range(8)]
        _, vecs = herm_eigh(Hmix)
        Pi_plus = [[0j] * 8 for _ in range(8)]
        Es = []
        for j in range(8):
            v = [vecs[r][j] for r in range(8)]
            Uv = [sum(U[r][c] * v[c] for c in range(8)) for r in range(8)]
            lam = sum(v[r].conjugate() * Uv[r] for r in range(8))
            E = -math.atan2(lam.imag, lam.real)
            Es.append(E)
            if E > 0.0:
                for r in range(8):
                    for c in range(8):
                        Pi_plus[r][c] += v[r] * v[c].conjugate()
        return sorted(Es), Pi_plus

    o0 = [0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0]
    o1 = [1, 0, 4, 5, 3, 2, 2, 3, 5, 4, 0, 1]
    o2 = [0, 1, 3, 2, 5, 4, 4, 5, 2, 3, 1, 0]
    o3 = [1, 0, 5, 4, 2, 3, 3, 2, 4, 5, 0, 1]
    seq48 = o0 + o1 + o2 + o3
    s3 = [seq48[3 * k : 3 * k + 3] for k in range(16)]
    c0 = 0.18
    mu0 = 0.22
    st0 = math.sqrt(1.0 - c0 * c0)

    Lxy, Lz = 34, 24
    N, _, _, pos_idx, neg_idx, sites, _, nbrs = build_a3_fcc(Lxy, Lxy, Lz)
    hx, hy, hz = Lxy // 2, Lxy // 2, Lz // 2
    xr = [ix - hx for ix, _, _ in sites]
    yr = [iy - hy for _, iy, _ in sites]
    zr = [iz - hz for _, _, iz in sites]
    pos = [[nbrs[x][pos_idx[a]] for x in range(N)] for a in range(6)]
    neg = [[nbrs[x][neg_idx[a]] for x in range(N)] for a in range(6)]

    def app_M_var(pr, pi, cmx, smx):
        outr, outi = [None] * 8, [None] * 8
        for r in range(8):
            c = pM[r]
            sr_val = sMr[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            if sr_val > 0:
                outr[r] = [cm_v * u + sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qrr, qic)]
                outi[r] = [cm_v * u - sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qir, qrc)]
            else:
                outr[r] = [cm_v * u - sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qrr, qic)]
                outi[r] = [cm_v * u + sm_v * w for cm_v, sm_v, u, w in zip(cmx, smx, qir, qrc)]
        return outr, outi

    def app_D_const(pr, pi, sgn):
        outr, outi = [None] * 8, [None] * 8
        for r in range(8):
            ki = sgn * st0 * sGdi[r]
            qrr, qir = pr[r], pi[r]
            outr[r] = [c0 * a - ki * b for a, b in zip(qrr, qir)]
            outi[r] = [c0 * b + ki * a for a, b in zip(qrr, qir)]
        return outr, outi

    def app_L_var(pr, pi, cmf_x, smf_x, sgn):
        outr, outi = [None] * 8, [None] * 8
        st_c = sgn * st0
        for r in range(8):
            c = pM[r]
            diag_i = st_c * sGdi[r]
            s_m = sMr[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            if s_m > 0:
                outr[r] = [c0 * (cm * a + sm * d) - diag_i * b for cm, sm, a, b, d in zip(cmf_x, smf_x, qrr, qir, qic)]
                outi[r] = [c0 * (cm * b - sm * c2) + diag_i * a for cm, sm, a, b, c2 in zip(cmf_x, smf_x, qrr, qir, qrc)]
            else:
                outr[r] = [c0 * (cm * a - sm * d) - diag_i * b for cm, sm, a, b, d in zip(cmf_x, smf_x, qrr, qir, qic)]
                outi[r] = [c0 * (cm * b + sm * c2) + diag_i * a for cm, sm, a, b, c2 in zip(cmf_x, smf_x, qrr, qir, qrc)]
        return outr, outi

    def step_sr1(pr, pi, a):
        jpl, jml = pos[a], neg[a]
        sr, si, dr, di = [None] * 8, [None] * 8, [None] * 8, [None] * 8
        for c in range(8):
            pcr, pci = pr[c], pi[c]
            prp, prm = [pcr[j] for j in jpl], [pcr[j] for j in jml]
            pip, pim = [pci[j] for j in jpl], [pci[j] for j in jml]
            sr[c] = [0.5 * (u + v) for u, v in zip(prm, prp)]
            si[c] = [0.5 * (u + v) for u, v in zip(pim, pip)]
            dr[c] = [HALF_INV_SQRT2 * (u - v) for u, v in zip(prm, prp)]
            di[c] = [HALF_INV_SQRT2 * (u - v) for u, v in zip(pim, pip)]
        Gr = G_unit[a]
        tr, ti = [None] * 8, [None] * 8
        for r in range(8):
            nz = Gr[r]
            srr, sir = sr[r], si[r]
            if len(nz) == 2:
                (c1, g1r, g1i), (c2, g2r, g2i) = nz
                tr[r] = [s0 + g1r * a1 - g1i * b1 + g2r * a2 - g2i * b2 for s0, a1, b1, a2, b2 in zip(srr, dr[c1], di[c1], dr[c2], di[c2])]
                ti[r] = [s0 + g1r * b1 + g1i * a1 + g2r * b2 + g2i * a2 for s0, a1, b1, a2, b2 in zip(sir, dr[c1], di[c1], dr[c2], di[c2])]
            else:
                (c1, g1r, g1i) = nz[0]
                tr[r] = [s0 + g1r * a1 - g1i * b1 for s0, a1, b1 in zip(srr, dr[c1], di[c1])]
                ti[r] = [s0 + g1r * b1 + g1i * a1 for s0, a1, b1 in zip(sir, dr[c1], di[c1])]
        return tr, ti

    # Exact verification: 4 ticks of fused s3 vs full Bloch U_fixA(o0)
    kx_t, ky_t, kz_t = 2.0 * math.pi / Lxy, 6.0 * math.pi / Lxy, 2.0 * math.pi / Lz
    pr_t = [[0.0] * N for _ in range(8)]
    pi_t = [[0.0] * N for _ in range(8)]
    for x, (ix, iy, iz) in enumerate(sites):
        ph = kx_t * ix + ky_t * iy + kz_t * iz
        pr_t[0][x], pi_t[0][x] = math.cos(ph), math.sin(ph)
    cmhx_t = [math.cos(0.5 * mu0)] * N
    smhx_t = [math.sin(0.5 * mu0)] * N
    cmfx_t = [math.cos(mu0)] * N
    smfx_t = [math.sin(mu0)] * N
    pr_t, pi_t = app_M_var(pr_t, pi_t, cmhx_t, smhx_t)
    for tick in range(4):
        seq = s3[tick]
        for idx, a in enumerate(seq):
            pr_t, pi_t = step_sr1(pr_t, pi_t, a)
            pr_t, pi_t = app_L_var(pr_t, pi_t, cmfx_t, smfx_t, +1)
            pr_t, pi_t = step_sr1(pr_t, pi_t, a)
            if idx + 1 < len(seq) or tick < 3:
                pr_t, pi_t = app_L_var(pr_t, pi_t, cmfx_t, smfx_t, -1)
            else:
                pr_t, pi_t = app_M_var(pr_t, pi_t, cmhx_t, smhx_t)
                pr_t, pi_t = app_D_const(pr_t, pi_t, -1)
    U_o0_chk = U_fixA(kx_t, ky_t, kz_t, o0, c0, mu0)
    bloch_lattice_err = max(abs(complex(pr_t[r][0], pi_t[r][0]) - U_o0_chk[r][0]) for r in range(8))
    assert bloch_lattice_err < 1e-13
    print(f"  [Bloch vs Lattice 4-tick o0 err] {bloch_lattice_err:.2e}")

    x0_p, y0_p, z0_p = 5.0, -3.5, 0.0
    sig_k, sig_kz = 0.44, 0.28

    def make_packet(nky0):
        ky0 = 2.0 * math.pi / Lxy * nky0
        _, P0 = pos_proj_8(U_fixA(0.0, ky0, 0.0, o0, c0, mu0))
        vref = [P0[r][0] for r in range(8)]
        nv = math.sqrt(sum(abs(z) ** 2 for z in vref))
        vref = [z / nv for z in vref]
        dkxy = 2.0 * math.pi / Lxy
        dkz = 2.0 * math.pi / Lz
        kx_list = [nkx * dkxy for nkx in range(-6, 7)]
        ky_list = [(nky0 + nky) * dkxy for nky in range(-6, 7)]
        kz_list = [nkz * dkz for nkz in range(-4, 5)]
        expx = [[complex(math.cos(kx * (ix - hx - x0_p)), math.sin(kx * (ix - hx - x0_p))) for ix in range(Lxy)] for kx in kx_list]
        expy = [[complex(math.cos(ky * (iy - hy - y0_p)), math.sin(ky * (iy - hy - y0_p))) for iy in range(Lxy)] for ky in ky_list]
        expz = [[complex(math.cos(kz * (iz - hz - z0_p)), math.sin(kz * (iz - hz - z0_p))) for iz in range(Lz)] for kz in kz_list]
        coeff_xy_z = [[[[0j] * 8 for _ in range(Lz)] for _ in range(len(ky_list))] for _ in range(len(kx_list))]
        pi_minus_n2 = 0.0
        pi_tot_n2 = 0.0
        for ikx, kx in enumerate(kx_list):
            for iky, ky in enumerate(ky_list):
                for ikz, kz in enumerate(kz_list):
                    d2 = (kx * kx + (ky - ky0) ** 2) / (sig_k * sig_k) + (kz * kz) / (sig_kz * sig_kz)
                    if d2 > 12.5:
                        continue
                    w = math.exp(-0.5 * d2)
                    _, Pk = pos_proj_8(U_fixA(kx, ky, kz, o0, c0, mu0))
                    vk = [w * sum(Pk[r][c] * vref[c] for c in range(8)) for r in range(8)]
                    pm = [vk[r] - sum(Pk[r][c] * vk[c] for c in range(8)) for r in range(8)]
                    pi_minus_n2 += sum(abs(z) ** 2 for z in pm)
                    pi_tot_n2 += sum(abs(z) ** 2 for z in vk)
                    ez = expz[ikz]
                    cz = coeff_xy_z[ikx][iky]
                    for iz in range(Lz):
                        zph = ez[iz]
                        czq = cz[iz]
                        for q in range(8):
                            czq[q] += zph * vk[q]
        tmp = [[[[0j] * 8 for _ in range(Lz)] for _ in range(Lxy)] for _ in range(len(kx_list))]
        for ikx in range(len(kx_list)):
            for iky in range(len(ky_list)):
                ey = expy[iky]
                cz = coeff_xy_z[ikx][iky]
                t_x = tmp[ikx]
                for iy in range(Lxy):
                    eph = ey[iy]
                    t_xy = t_x[iy]
                    for iz in range(Lz):
                        czq = cz[iz]
                        tq = t_xy[iz]
                        for q in range(8):
                            tq[q] += eph * czq[q]
        pr0 = [[0.0] * N for _ in range(8)]
        pi0 = [[0.0] * N for _ in range(8)]
        for x, (ix, iy, iz) in enumerate(sites):
            acc = [0j] * 8
            for ikx in range(len(kx_list)):
                eph = expx[ikx][ix]
                tq = tmp[ikx][iy][iz]
                for q in range(8):
                    acc[q] += eph * tq[q]
            for q in range(8):
                pr0[q][x], pi0[q][x] = acc[q].real, acc[q].imag
        norm = math.sqrt(sum(pr0[q][x] ** 2 + pi0[q][x] ** 2 for q in range(8) for x in range(N)))
        for q in range(8):
            pr0[q] = [v / norm for v in pr0[q]]
            pi0[q] = [v / norm for v in pi0[q]]
        return pr0, pi0, ky0, pi_minus_n2 / pi_tot_n2

    def run_orbit(pr0, pi0, g_m, label):
        t1 = time.time()
        pr = [list(r) for r in pr0]
        pi = [list(r) for r in pi0]
        mux = [max(0.01, mu0 * (1.0 - g_m / math.sqrt(xr[x] ** 2 + yr[x] ** 2 + zr[x] ** 2 + 2.0))) for x in range(N)]
        cmhx = [math.cos(0.5 * m) for m in mux]
        smhx = [math.sin(0.5 * m) for m in mux]
        cmfx = [math.cos(m) for m in mux]
        smfx = [math.sin(m) for m in mux]

        def measure(tick_num, pr_c, pi_c):
            mx = my = mz = tot = leak = 0.0
            for x in range(N):
                p = sum(pr_c[q][x] ** 2 + pi_c[q][x] ** 2 for q in range(8))
                tot += p
                mx += p * xr[x]
                my += p * yr[x]
                mz += p * zr[x]
                if abs(xr[x]) >= hx - 1 or abs(yr[x]) >= hy - 1 or abs(zr[x]) >= hz - 1:
                    leak += p
            return {
                "t": tick_num,
                "x": round(mx, 5),
                "y": round(my, 5),
                "z": round(mz, 5),
                "R": round(math.hypot(mx, my), 5),
                "phi_deg": round(math.degrees(math.atan2(my, mx)), 4),
                "norm_err": abs(tot - 1.0),
                "edge_leak": leak,
            }

        traj = [measure(0, pr, pi)]
        pr, pi = app_M_var(pr, pi, cmhx, smhx)
        for tick in range(1, 25):
            seq = s3[(tick - 1) % 16]
            is_log = (tick % 4 == 0)
            for idx, a in enumerate(seq):
                pr, pi = step_sr1(pr, pi, a)
                pr, pi = app_L_var(pr, pi, cmfx, smfx, +1)
                pr, pi = step_sr1(pr, pi, a)
                if idx + 1 < len(seq) or (not is_log and tick < 24):
                    pr, pi = app_L_var(pr, pi, cmfx, smfx, -1)
                else:
                    pr, pi = app_M_var(pr, pi, cmhx, smhx)
                    pr, pi = app_D_const(pr, pi, -1)
            if is_log:
                traj.append(measure(tick, pr, pi))
                if tick < 24:
                    pr, pi = app_M_var(pr, pi, cmhx, smhx)
        dt_r = round(time.time() - t1, 2)
        print(
            f"  [{label:14s}] ({dt_r:4.1f}s) "
            + " | ".join(f"t{r['t']}:R={r['R']:.3f},phi={r['phi_deg']:+.1f},z={r['z']:+.3f},lk={r['edge_leak']:.0e}" for r in traj[::2])
        )
        return {"label": label, "g_m": g_m, "elapsed_s": dt_r, "trajectory": traj}

    g_well = 6.8
    packets = {}
    for vname, nky in [("sub_circular", 1), ("near_circular", 2), ("escape", 4)]:
        pr0, pi0, ky0, pim = make_packet(nky)
        packets[vname] = (pr0, pi0, ky0, pim)
        print(f"  [Init {vname:13s}] ky0={ky0:.4f}, ||Pi_- psi||^2={pim:.2e}")

    runs = {}
    for vname, nky in [("sub_circular", 1), ("near_circular", 2), ("escape", 4)]:
        pr0, pi0, ky0, pim = packets[vname]
        r_free = run_orbit(pr0, pi0, 0.0, f"free_{vname}")
        r_grav = run_orbit(pr0, pi0, g_well, f"grav_{vname}")
        r_free["ky0"] = round(ky0, 6)
        r_free["pi_minus_frac"] = pim
        r_grav["ky0"] = round(ky0, 6)
        # Compute tick-by-tick comparison
        cmp_ticks = []
        for tf, tg in zip(r_free["trajectory"], r_grav["trajectory"]):
            if tf["t"] > 0:
                cmp_ticks.append({
                    "t": tf["t"],
                    "R_grav_lt_R_free": tg["R"] < tf["R"],
                    "phi_grav_gt_phi_free": tg["phi_deg"] > tf["phi_deg"],
                    "dR": round(tg["R"] - tf["R"], 5),
                    "dphi": round(tg["phi_deg"] - tf["phi_deg"], 4),
                })
        runs[vname] = {"free": r_free, "grav": r_grav, "tick_comparisons": cmp_ticks}

    elapsed = round(time.time() - t0, 2)
    print(f"  Part 27b elapsed: {elapsed}s")
    return {
        "timing_s": elapsed,
        "bloch_lattice_4tick_err": bloch_lattice_err,
        "lattice_dims": [Lxy, Lxy, Lz],
        "params": {"c0": c0, "mu0": mu0, "g_m": g_well, "x0": x0_p, "y0": y0_p, "sig_k": sig_k, "sig_kz": sig_kz},
        "regimes": runs,
    }


# =============================================================================
# PART 27c: Non-Abelian E_8 SU(2)_L Holonomy + E_{12} l=3 tau Ghost Audit
# =============================================================================
def run_part_27c():
    t0 = time.time()
    print("\n=== PART 27c: E_8 SU(2)_L Holonomy (16 Fermions) & E_{12} l=3 tau Ghost Audit ===")

    # 1. Exact 16 x 16 Hermitian SU(2)_L generators from E_8 alpha_2 on C_1 = (1, 0, 0)
    SM = standard_model.build()
    order_mem = {"nu": 0, "e": 1, "u": 2, "d": 3, "nu^c": 4, "e^c": 5, "u^c": 6, "d^c": 7}
    copy1 = sorted(
        [r for r in e8.ROOTS if SM["COPY"].get(r) == (1, 0, 0)],
        key=lambda v: (order_mem[SM["member"](v)], v),
    )
    assert len(copy1) == 16
    a2 = e8.node(1)
    lh_pairs = []
    rh_list = []
    for i, r in enumerate(copy1):
        w = charges.weak(r)
        if w > 0:
            r_dn = e8.sub(r, a2)
            j = copy1.index(r_dn)
            lh_pairs.append((i, j, SM["member"](r), SM["member"](r_dn)))
        elif w == 0:
            assert e8.add(r, a2) not in e8.INDEX and e8.sub(r, a2) not in e8.INDEX
            rh_list.append((i, SM["member"](r)))
    assert len(lh_pairs) == 4 and len(rh_list) == 8

    T1 = [[0j] * 16 for _ in range(16)]
    T2 = [[0j] * 16 for _ in range(16)]
    T3 = [[0j] * 16 for _ in range(16)]
    for up, dn, _, _ in lh_pairs:
        T1[up][dn] = 0.5 + 0j
        T1[dn][up] = 0.5 + 0j
        T2[up][dn] = -0.5j
        T2[dn][up] = 0.5j
        T3[up][up] = 0.5 + 0j
        T3[dn][dn] = -0.5 + 0j

    def mm16(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(16)) for j in range(16)] for i in range(16)]

    c12 = [[sum(T1[i][k] * T2[k][j] - T2[i][k] * T1[k][j] for k in range(16)) for j in range(16)] for i in range(16)]
    c23 = [[sum(T2[i][k] * T3[k][j] - T3[i][k] * T2[k][j] for k in range(16)) for j in range(16)] for i in range(16)]
    c31 = [[sum(T3[i][k] * T1[k][j] - T1[i][k] * T3[k][j] for k in range(16)) for j in range(16)] for i in range(16)]
    alg_err = max(
        max(abs(c12[i][j] - 1j * T3[i][j]) for i in range(16) for j in range(16)),
        max(abs(c23[i][j] - 1j * T1[i][j]) for i in range(16) for j in range(16)),
        max(abs(c31[i][j] - 1j * T2[i][j]) for i in range(16) for j in range(16)),
    )
    Y_vec = [float(charges.hyper_A(r)) for r in copy1]
    comm_Y_err = max(abs(T[i][j] * (Y_vec[j] - Y_vec[i])) for T in (T1, T2, T3) for i in range(16) for j in range(16))
    rh_zero_err = max(abs(T[r_idx][j]) for T in (T1, T2, T3) for r_idx, _ in rh_list for j in range(16))
    assert alg_err < 1e-15 and comm_Y_err < 1e-15 and rh_zero_err == 0.0
    print(f"  [SU(2)_L Algebra] alg_err={alg_err:.1e}, [T^a, Y]_err={comm_Y_err:.1e}, T^a|RH>_err={rh_zero_err:.1e}")

    # 2. Non-Abelian Lattice Plaquette Holonomy (A_3 3-step triangle & 4-step square, W^3 == 0!)
    def exp_su2_neg(t1, t2, t3):
        th = math.sqrt(t1 * t1 + t2 * t2 + t3 * t3)
        U = [[1.0 + 0j if i == j else 0j for j in range(16)] for i in range(16)]
        if th < 1e-18:
            return U
        c = math.cos(0.5 * th)
        k = 2.0 * math.sin(0.5 * th) / th
        for up, dn, _, _ in lh_pairs:
            U[up][up] = c - 1j * k * 0.5 * t3
            U[dn][dn] = c + 1j * k * 0.5 * t3
            U[up][dn] = -1j * k * (0.5 * t1 - 0.5j * t2)
            U[dn][up] = -1j * k * (0.5 * t1 + 0.5j * t2)
        return U

    g_ym = 1e-4
    w1_ym, w2_ym = 0.7, -1.1

    def link_U(dr):
        return exp_su2_neg(g_ym * w1_ym * dr[0], g_ym * w2_ym * dr[1], 0.0)

    ra = (1, 1, 0)
    rb = (0, -1, 1)
    rc = (1, 0, 1)
    U_tri = mm16(link_U((-rc[0], -rc[1], -rc[2])), mm16(link_U(rb), link_U(ra)))
    e1 = (1, 1, 0)
    e2 = (-1, 1, 0)
    U_sq = mm16(
        link_U((-e2[0], -e2[1], -e2[2])),
        mm16(link_U((-e1[0], -e1[1], -e1[2])), mm16(link_U(e2), link_U(e1))),
    )
    plaq_res = {}
    for pname, Up, area in [("triangle_3step", U_tri, 0.5 * (ra[0] * rb[1] - ra[1] * rb[0])), ("square_4step", U_sq, float(e1[0] * e2[1] - e1[1] * e2[0]))]:
        UdU = mm16([[Up[c][r].conjugate() for c in range(16)] for r in range(16)], Up)
        u_err = max(abs(UdU[r][c] - (1.0 if r == c else 0.0)) for r in range(16) for c in range(16))
        rh_id_err = max(abs(Up[ri][rj] - (1.0 if ri == rj else 0.0)) for ri, _ in rh_list for rj, _ in rh_list)
        c1_tr = 0.5 * sum((Up[i][j] - (1.0 if i == j else 0.0)) * T1[j][i] for i in range(16) for j in range(16))
        c2_tr = 0.5 * sum((Up[i][j] - (1.0 if i == j else 0.0)) * T2[j][i] for i in range(16) for j in range(16))
        c3_tr = 0.5 * sum((Up[i][j] - (1.0 if i == j else 0.0)) * T3[j][i] for i in range(16) for j in range(16))
        meas_f3 = (1j * c3_tr / (g_ym * g_ym)).real
        pred_f3 = -area * w1_ym * w2_ym
        rel_f3 = abs(meas_f3 - pred_f3) / abs(pred_f3)
        assert u_err < 1e-14 and rh_id_err == 0.0 and rel_f3 < 1e-8
        plaq_res[pname] = {
            "area_xy": area,
            "unitarity_err": u_err,
            "RH_identity_err": rh_id_err,
            "meas_F3_over_g": round(meas_f3, 10),
            "pred_F3_over_g": round(pred_f3, 10),
            "rel_err": rel_f3,
            "T1_leak": abs(c1_tr),
            "T2_leak": abs(c2_tr),
        }
        print(f"  [Plaquette {pname:14s}] F3/g={meas_f3:.10f} (pred={pred_f3:.10f}, err={rel_f3:.2e}), u_err={u_err:.1e}, RH_err={rh_id_err:.1e}")

    # 3. Simultaneous 32D -> 8D DwellFlip Gravity + Non-Abelian SU(2)_L Dynamics on All 16 Fermion Roots
    T32_list, _ = build_32d_generators()

    def sp_from_mat(M):
        n = len(M)
        perm, sgns = [0] * n, [0] * n
        for r in range(n):
            c = next(k for k in range(n) if M[r][k] != 0)
            perm[r] = c
            sgns[r] = M[r][c]
        return (tuple(perm), tuple(sgns))

    T32_sp = [sp_from_mat(Tk) for Tk in T32_list]
    I32_sp = (tuple(range(32)), (1,) * 32)
    negI32_sp = (tuple(range(32)), (-1,) * 32)

    def sp_mul(A, B):
        return (tuple(B[0][A[0][r]] for r in range(32)), tuple(A[1][r] * B[1][A[0][r]] for r in range(32)))

    def sp_comm(A, B):
        return sp_mul(A, B) == sp_mul(B, A)

    def sp_is_sym(A):
        return all(A[0][A[0][r]] == r and A[1][r] == A[1][A[0][r]] for r in range(32))

    def sp_is_skew(A):
        return all(A[0][A[0][r]] == r and A[1][r] == -A[1][A[0][r]] for r in range(32))

    def word32(wd):
        cur = I32_sp
        for k in wd:
            cur = sp_mul(cur, T32_sp[k])
        return cur

    Z32_sp = word32([1, 4, 6, 8])
    cl3_32 = [word32(w) for w in ([0, 3, 4, 5], [0, 3, 1, 5, 7], [0, 3, 4, 6, 5])]
    cl5_32 = [word32(w) for w in ([0, 1], [0, 0, 0, 3], [1, 2], [1, 2, 0], [0, 4, 3])]
    M32_sp = sp_mul(cl5_32[0], Z32_sp)
    Gs32_sp = sp_mul(cl5_32[1], T32_sp[9])
    Gm32_sp = T32_sp[9]
    P32_sp = Z32_sp

    grp2048 = {I32_sp}
    dq_g = deque([I32_sp])
    while dq_g:
        cur = dq_g.popleft()
        for k in range(10):
            nx = sp_mul(cur, T32_sp[k])
            if nx not in grp2048:
                grp2048.add(nx)
                dq_g.append(nx)
    ops_full = [cl3_32[0], cl3_32[1], M32_sp, Gs32_sp, Gm32_sp, P32_sp]
    comm_8 = [g for g in grp2048 if all(sp_comm(g, op) for op in ops_full)]
    S1_sp = next(g for g in comm_8 if sp_is_sym(g) and g != I32_sp and g != negI32_sp)
    J1_sp = next(g for g in comm_8 if sp_is_skew(g) and sp_comm(S1_sp, g))

    def app_sp_c(A_sp, v, mult):
        p, s = A_sp
        return [mult * s[r] * v[p[r]] for r in range(32)]

    basis_8 = []
    for a in range(32):
        v = [1.0 + 0j if i == a else 0j for i in range(32)]
        v1 = [x + y for x, y in zip(v, app_sp_c(S1_sp, v, 1.0))]
        v2 = [x + y for x, y in zip(v1, app_sp_c(J1_sp, v1, 1j))]
        for u in basis_8:
            dot = sum(x.conjugate() * y for x, y in zip(u, v2))
            v2 = [y - dot * x for x, y in zip(u, v2)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v2))
        if nrm > 1e-8:
            basis_8.append([x / nrm for x in v2])
    V8 = [[basis_8[c][r] for c in range(8)] for r in range(32)]
    V8d = [[V8[j][i].conjugate() for j in range(32)] for i in range(8)]

    def rmat_mul(A, B):
        m, k, n = len(A), len(B), len(B[0])
        BT = [[B[p][j] for p in range(k)] for j in range(n)]
        return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]

    red_ops = []
    for op_sp in [cl3_32[0], M32_sp, Gs32_sp, Gm32_sp, P32_sp]:
        A32 = [[0j] * 32 for _ in range(32)]
        p, s = op_sp
        for r in range(32):
            A32[r][p[r]] = complex(s[r])
        red_ops.append(rmat_mul(V8d, rmat_mul(A32, V8)))
    G0_8, M_8, Gs_8, Gm_8, P_8 = red_ops
    I8_c = [[1.0 + 0j if i == j else 0j for j in range(8)] for i in range(8)]

    def precomp_8(M_d):
        return [(r, [c for c in range(8) if abs(M_d[r][c]) > 1e-12], [M_d[r][c] for c in range(8) if abs(M_d[r][c]) > 1e-12]) for r in range(8)]

    G0_pc, M_pc, Gs_pc, Gm_pc, P_pc = [precomp_8(m) for m in red_ops]

    def cm_add(A, B):
        return [[A[r][c] + B[r][c] for c in range(8)] for r in range(8)]

    def cm_scale(c, A):
        return [[c * A[r][k] for k in range(8)] for r in range(8)]

    def make_rest_spinor(mu_v, th0_v):
        ct0 = math.cos(th0_v)
        st0 = math.sin(th0_v)
        Ds0 = cm_add(cm_scale(ct0, I8_c), cm_scale(st0, Gs_8))
        Dm0 = cm_add(cm_scale(ct0, I8_c), cm_scale(st0, Gm_8))
        Fm2 = cm_add(cm_scale(math.cos(0.5 * mu_v), I8_c), cm_scale(-1j * math.sin(0.5 * mu_v), M_8))
        W0 = rmat_mul(P_8, rmat_mul(Dm0, rmat_mul(Fm2, rmat_mul(Ds0, Fm2))))
        sE = ct0 * math.sin(mu_v)
        lam = cmath.exp(-1j * math.asin(sE))

        def cs_sub(A, z):
            return [[A[r][c] - (z if r == c else 0j) for c in range(8)] for r in range(8)]

        Prj = rmat_mul(cs_sub(W0, -lam), rmat_mul(cs_sub(W0, lam.conjugate()), cs_sub(W0, -lam.conjugate())))
        cols = []
        for c in range(8):
            w = [Prj[r][c] for r in range(8)]
            for u in cols:
                dot = sum(a.conjugate() * b for a, b in zip(u, w))
                w = [w[i] - dot * u[i] for i in range(8)]
            nrm = math.sqrt(sum(abs(z) ** 2 for z in w))
            if nrm > 1e-8:
                cols.append([z / nrm for z in w])
        assert len(cols) == 2
        return [(cols[0][r] + cols[1][r]) / math.sqrt(2.0) for r in range(8)]

    Nx = 160
    x_well = 80
    x_src = 74
    mu_v, th0_v = 0.25, 0.25
    ct0 = math.cos(th0_v)
    sp8 = make_rest_spinor(mu_v, th0_v)
    sig_p = 3.0
    env_1d = [0.0] * Nx
    n2 = 0.0
    for x in range(Nx):
        dx = x - x_src
        if abs(dx) <= 12:
            v = math.exp(-0.5 * (dx / sig_p) ** 2)
            env_1d[x] = v
            n2 += v * v
    invn = 1.0 / math.sqrt(n2)
    env_1d = [v * invn for v in env_1d]

    # Static 1/r gravitational well (S1) h_00, h_sp (zero exp(-i m Phi)) + SU(2)_L weak fields W0^3, W0^1
    h00_1d = [0.16 / math.sqrt((x - x_well) ** 2 + 1.5) for x in range(Nx)]
    hsp_1d = [0.16 / math.sqrt((x - x_well) ** 2 + 1.5) for x in range(Nx)]
    Um_g = [0.5 * h00 for h00 in h00_1d]
    Us_g = [0.5 * (h00 + hsp) for h00, hsp in zip(h00_1d, hsp_1d)]
    ct_s = [max(0.05, min(1.0, ct0 * (1.0 - us))) for us in Us_g]
    st_s = [math.sqrt(1.0 - c * c) for c in ct_s]
    ct_m = [max(0.05, min(1.0, ct0 * (1.0 - um))) for um in Um_g]
    st_m = [math.sqrt(1.0 - c * c) for c in ct_m]
    cm2 = math.cos(0.5 * mu_v)
    sm2 = -1j * math.sin(0.5 * mu_v)

    w0_prof = [1.0 / math.sqrt((x - x_well) ** 2 + 4.0) for x in range(Nx)]
    xp1 = [(x + 1) % Nx for x in range(Nx)]
    xm1 = [(x - 1) % Nx for x in range(Nx)]

    def step_8d_grav(psi):
        # Single-species 8D DwellFlip step in universal (h_00, h_sp)
        # 1) Fm2
        p1 = [[0j] * Nx for _ in range(8)]
        for r, cols, vals in M_pc:
            c0_m = cols[0]
            v0_m = vals[0]
            p1[r] = [cm2 * a + sm2 * v0_m * b for a, b in zip(psi[r], psi[c0_m])]
        # 2) Ds(x)
        p2 = [[0j] * Nx for _ in range(8)]
        for r, cols, vals in Gs_pc:
            c0_g = cols[0]
            v0_g = vals[0]
            p2[r] = [cs * a + ss * v0_g * b for cs, ss, a, b in zip(ct_s, st_s, p1[r], p1[c0_g])]
        # 3) Fm2
        p3 = [[0j] * Nx for _ in range(8)]
        for r, cols, vals in M_pc:
            c0_m = cols[0]
            v0_m = vals[0]
            p3[r] = [cm2 * a + sm2 * v0_m * b for a, b in zip(p2[r], p2[c0_m])]
        # 4) Dm(x)
        p4 = [[0j] * Nx for _ in range(8)]
        for r, cols, vals in Gm_pc:
            c0_m2 = cols[0]
            v0_m2 = vals[0]
            p4[r] = [cm * a + sm * v0_m2 * b for cm, sm, a, b in zip(ct_m, st_m, p3[r], p3[c0_m2])]
        # 5) Spatial step 0.5*(T_+ + T_-) + 0.5*G0*(T_+ - T_-)
        sr = [[0.5 * (psi_r[xp1[x]] + psi_r[xm1[x]]) for x in range(Nx)] for psi_r in p4]
        dr = [[0.5 * (psi_r[xp1[x]] - psi_r[xm1[x]]) for x in range(Nx)] for psi_r in p4]
        p5 = [[0j] * Nx for _ in range(8)]
        for r, cols, vals in G0_pc:
            c0_0 = cols[0]
            v0_0 = vals[0]
            p5[r] = [a + v0_0 * b for a, b in zip(sr[r], dr[c0_0])]
        # 6) Parity P
        out = [[0j] * Nx for _ in range(8)]
        for r, cols, vals in P_pc:
            c0_p = cols[0]
            v0_p = vals[0]
            out[r] = [v0_p * z for z in p5[c0_p]]
        return out

    def run_16_species(g_w1=0.0, g_w3=0.0, init_mode="all_equal", T_steps=34):
        # init_mode = "all_equal": initialize each of the 16 species independently to measure dx and WEP
        # init_mode = "up_only": initialize each doublet in pure up-state (nu_L, u_L) + each RH singlet to test W_0^1 oscillation!
        psi16 = []
        if init_mode == "all_equal":
            for f in range(16):
                psi_f = [[env_1d[x] * sp8[r] for x in range(Nx)] for r in range(8)]
                psi16.append(psi_f)
        else:
            up_set = {up for up, _, _, _ in lh_pairs}
            rh_set = {ri for ri, _ in rh_list}
            for f in range(16):
                if f in up_set or f in rh_set:
                    psi16.append([[env_1d[x] * sp8[r] for x in range(Nx)] for r in range(8)])
                else:
                    psi16.append([[0j] * Nx for _ in range(8)])

        if g_w1 != 0.0 or g_w3 != 0.0:
            u_up_up = []
            u_up_dn = []
            u_dn_up = []
            u_dn_dn = []
            for x in range(Nx):
                t1 = g_w1 * w0_prof[x]
                t3 = g_w3 * w0_prof[x]
                th = math.hypot(t1, t3)
                if th < 1e-18:
                    u_up_up.append(1.0 + 0j)
                    u_dn_dn.append(1.0 + 0j)
                    u_up_dn.append(0j)
                    u_dn_up.append(0j)
                else:
                    c = math.cos(0.5 * th)
                    k = math.sin(0.5 * th) / th
                    u_up_up.append(c - 1j * k * t3)
                    u_dn_dn.append(c + 1j * k * t3)
                    u_up_dn.append(-1j * k * t1)
                    u_dn_up.append(-1j * k * t1)

        for _ in range(T_steps):
            psi16 = [step_8d_grav(psi16[f]) for f in range(16)]
            if g_w1 != 0.0 or g_w3 != 0.0:
                for up, dn, _, _ in lh_pairs:
                    for r in range(8):
                        pu = psi16[up][r]
                        pd = psi16[dn][r]
                        psi16[up][r] = [a * u + b * v for a, b, u, v in zip(u_up_up, u_up_dn, pu, pd)]
                        psi16[dn][r] = [a * u + b * v for a, b, u, v in zip(u_dn_up, u_dn_dn, pu, pd)]

        out_sp = []
        for f in range(16):
            pf = psi16[f]
            nrm = 0.0
            mx = 0.0
            for x in range(Nx):
                px = sum(abs(pf[r][x]) ** 2 for r in range(8))
                nrm += px
                mx += px * (x - x_src)
            dx_val = mx / nrm if nrm > 1e-18 else 0.0
            out_sp.append({"idx": f, "member": SM["member"](copy1[f]), "T3L": str(charges.weak(copy1[f])), "norm": nrm, "dx": dx_val})
        return out_sp

    # 3a: Pure gravity WEP across all 16 species
    res_pure_g = run_16_species(0.0, 0.0, "all_equal")
    dxs_g = [row["dx"] for row in res_pure_g]
    wep_spread = max(dxs_g) - min(dxs_g)
    g_nerr = max(abs(row["norm"] - 1.0) for row in res_pure_g)
    dx_grav_ref = dxs_g[0]
    assert wep_spread < 1e-14 and g_nerr < 1e-14
    print(f"  [16-Fermion Pure Gravity WEP] dx={dx_grav_ref:+.6f}, WEP_spread={wep_spread:.2e}, norm_err={g_nerr:.2e}")

    # 3b: Gravity + W_0^3 (T3L neutral splitting on 8 LH vs 0.0 on 8 RH)
    res_w3 = run_16_species(0.0, 0.12, "all_equal")
    lh_up_dx = [res_w3[up]["dx"] for up, _, _, _ in lh_pairs]
    lh_dn_dx = [res_w3[dn]["dx"] for _, dn, _, _ in lh_pairs]
    rh_shift_w3 = max(abs(res_w3[ri]["dx"] - dx_grav_ref) for ri, _ in rh_list)
    assert rh_shift_w3 == 0.0
    print(f"  [Gravity + W_0^3] LH_up dx={lh_up_dx[0]:+.6f}, LH_dn dx={lh_dn_dx[0]:+.6f}, RH_max_shift={rh_shift_w3:.2e}")

    # 3c: Gravity + W_0^1 (charged alpha_2 ladder u_L <-> d_L / nu_L <-> e_L oscillation vs 0.0 on 8 RH)
    res_w1 = run_16_species(0.65, 0.0, "up_only")
    pair_osc = []
    for up, dn, nm_u, nm_d in lh_pairs:
        pu = res_w1[up]["norm"]
        pd = res_w1[dn]["norm"]
        pair_osc.append({"pair": f"{nm_u}<->{nm_d}", "P_up": round(pu, 6), "P_dn": round(pd, 6), "sum_err": abs(pu + pd - 1.0)})
        assert abs(pu + pd - 1.0) < 1e-14 and pd > 0.01
    rh_shift_w1 = max(abs(res_w1[ri]["dx"] - dx_grav_ref) for ri, _ in rh_list)
    rh_nerr_w1 = max(abs(res_w1[ri]["norm"] - 1.0) for ri, _ in rh_list)
    assert rh_shift_w1 == 0.0 and rh_nerr_w1 < 1e-14
    print(f"  [Gravity + W_0^1] {pair_osc[0]['pair']}: P_up={pair_osc[0]['P_up']}, P_dn={pair_osc[0]['P_dn']}, sum_err={pair_osc[0]['sum_err']:.1e}, RH_shift={rh_shift_w1:.2e}")

    # 4. E_{12} l = 3 (n_9 = 3, 1,300,532 states) Exact tau Kinetic / Ghost Audit under s_9 = +1 vs s_9 = -1
    C8 = build_cartan(8)
    C8_inv = inv_frac(C8)
    _, pos_e8 = finite_weyl_roots(C8)
    C_A3 = build_an(3)
    C_A3_inv = inv_frac(C_A3)
    _, pos_a3 = finite_weyl_roots(C_A3)
    C12 = build_cartan(12)
    mm_e12 = km_roots_peterson(C12, (8,), (2,), max_ht=150, use_g0_sym=True)
    l1_c = {v: F(m) for v, m in mm_e12.items() if v[8] == 1}
    l2_c = {v: F(m) for v, m in mm_e12.items() if v[8] == 2}
    for v1, m1 in l1_c.items():
        v2 = tuple(2 * x for x in v1)
        l2_c[v2] = l2_c.get(v2, F(0)) + F(m1, 2)
    _, pos_e8_sub = finite_weyl_roots(C8)
    _, pos_a3_sub = finite_weyl_roots(C_A3)
    pos_g0 = [tuple(r) + (0, 0, 0, 0) for r in pos_e8_sub] + [(0,) * 9 + tuple(r) for r in pos_a3_sub]
    g0_nodes_12 = [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11]
    nbrs12 = [tuple(j for j in range(12) if j != i and C12[i][j] != 0) for i in range(12)]

    def anti_dom_g0_12(v):
        cur = list(v)
        changed = True
        while changed:
            changed = False
            for j in g0_nodes_12:
                d = 2 * cur[j]
                for nb in nbrs12[j]:
                    d += C12[j][nb] * cur[nb]
                if d > 0:
                    cur[j] -= d
                    changed = True
        return tuple(cur)

    diag_c8inv = [int(C8_inv[i][i]) for i in range(8)]
    e8_dom_sq8 = []

    def bt_e8_sq8(idx, cur_d, cur_x):
        if idx == 8:
            sq = e8.pair(cur_x, cur_x)
            if sq <= 8:
                e8_dom_sq8.append((tuple(cur_x), tuple(cur_d), sq))
            return
        max_v = 8 if diag_c8inv[idx] == 2 else (2 if diag_c8inv[idx] <= 4 else 1)
        for val in range(max_v + 1):
            nx = [cur_x[k] + val * int(C8_inv[k][idx]) for k in range(8)]
            if e8.pair(nx, nx) <= 8:
                bt_e8_sq8(idx + 1, cur_d + [val], nx)
            else:
                break

    bt_e8_sq8(0, [], [0] * 8)
    delta9_12 = tuple(stack.DELTA) + (0, 0, 0)
    a10_12 = e_node(12, 9)
    a11_12 = e_node(12, 10)
    perp_l3 = [
        ((0, 0, 0), tuple(3 * delta9_12[k] for k in range(12)), 0),
        ((1, 0, 0), tuple(3 * delta9_12[k] + a10_12[k] for k in range(12)), -4),
        ((2, 1, 0), tuple(3 * delta9_12[k] + 2 * a10_12[k] + a11_12[k] for k in range(12)), -6),
    ]
    anti_l3_cands = []
    for c_tup, yp, yp_sq in perp_l3:
        for px, pd, px_sq in e8_dom_sq8:
            if px_sq + yp_sq <= 2:
                v = tuple((-px[k] if k < 8 else 0) + yp[k] for k in range(12))
                if all(z >= 0 for z in v):
                    anti_l3_cands.append((sum(v), v, c_tup, pd, px_sq + yp_sq))
    anti_l3_cands.sort(key=lambda it: it[0])

    l1_list = list(l1_c.items())
    mult_anti_l3 = {}
    for ht_b, beta, _, pd, sq_b in anti_l3_cands:
        D = sq_b - 2 * ht_b
        rhs = F(0)
        for b1, c1 in l1_list:
            b2 = tuple(x - y for x, y in zip(beta, b1))
            if b2 in l2_c:
                rhs += 2 * km_pair_int(C12, b1, b2) * c1 * l2_c[b2]
        for r0 in pos_g0:
            hr0 = sum(r0)
            k = 1
            while k * hr0 < ht_b:
                b1 = tuple(k * x for x in r0)
                b2 = tuple(x - y for x, y in zip(beta, b1))
                if all(z >= 0 for z in b2):
                    b2_anti = anti_dom_g0_12(b2)
                    c2_val = F(mult_anti_l3.get(b2_anti, 0))
                    if all(z % 3 == 0 for z in b2):
                        sub3 = tuple(z // 3 for z in b2)
                        if sub3 in l1_c:
                            c2_val += F(l1_c[sub3], 3)
                    if c2_val != 0:
                        rhs += 2 * km_pair_int(C12, b1, b2) * F(1, k) * c2_val
                else:
                    break
                k += 1
        div_sub = F(0)
        if all(z % 3 == 0 for z in beta):
            sub3 = tuple(z // 3 for z in beta)
            if sub3 in l1_c:
                div_sub += F(l1_c[sub3], 3)
        m_exact = (rhs / F(D)) - div_sub
        assert m_exact.denominator == 1 and m_exact >= 0
        if m_exact > 0:
            mult_anti_l3[beta] = int(m_exact)

    def e8_dim_weyl(hw_d):
        num_d = 1
        den_d = 1
        hw_x = tuple(int(sum(C8_inv[i][j] * hw_d[j] for j in range(8))) for i in range(8))
        rho_x = tuple(sum(int(C8_inv[i][j]) for j in range(8)) for i in range(8))
        for a in pos_e8:
            ra = e8.pair(rho_x, a)
            ha = e8.pair(hw_x, a) + ra
            num_d *= ha
            den_d *= ra
        return num_d // den_d

    def e8_dom_mults(hw_d):
        hw_x = tuple(int(sum(C8_inv[i][j] * hw_d[j] for j in range(8))) for i in range(8))
        hw_sq = e8.pair(hw_x, hw_x)
        max_di = [min(hw_x[k] // int(C8_inv[k][i]) for k in range(8)) for i in range(8)]
        dom_cands = []

        def bt(idx, cur_d, cur_x):
            if idx == 8:
                if e8.pair(cur_x, cur_x) <= hw_sq:
                    dom_cands.append((tuple(cur_x), tuple(cur_d)))
                return
            for val in range(max_di[idx] + 1):
                nx = [cur_x[k] + val * int(C8_inv[k][idx]) for k in range(8)]
                if all(nx[k] <= hw_x[k] for k in range(8)):
                    bt(idx + 1, cur_d + [val], nx)
                else:
                    break

        bt(0, [], [0] * 8)
        dom_cands.sort(key=lambda item: sum(hw_x) - sum(item[0]))
        rho_x = tuple(sum(int(C8_inv[i][j]) for j in range(8)) for i in range(8))
        hw_pr_sq = e8.pair(e8.add(hw_x, rho_x), e8.add(hw_x, rho_x))

        def to_dom_e8(x):
            cur = list(x)
            ch = True
            while ch:
                ch = False
                for i in range(8):
                    p = sum(C8[i][k] * cur[k] for k in range(8))
                    if p < 0:
                        cur[i] -= p
                        ch = True
            return tuple(cur)

        mdom = {hw_x: 1}
        for q_x, _ in dom_cands[1:]:
            q_pr = e8.add(q_x, rho_x)
            denom = hw_pr_sq - e8.pair(q_pr, q_pr)
            num = 0
            for alpha in pos_e8:
                k = 1
                while True:
                    up = tuple(q_x[i] + k * alpha[i] for i in range(8))
                    ud = to_dom_e8(up)
                    if e8.pair(ud, ud) > hw_sq or any(ud[i] > hw_x[i] for i in range(8)):
                        break
                    m_up = mdom.get(ud, 0)
                    if m_up > 0:
                        num += e8.pair(up, alpha) * m_up
                    k += 1
            m_q = (2 * num) // denom
            if m_q > 0:
                mdom[q_x] = m_q
        return {tuple(sum(C8[i][j] * x[j] for j in range(8)) for i in range(8)): m for x, m in mdom.items()}

    def a3_weight_system(hw_d):
        hw_d = tuple(hw_d)
        inv_int = [[int(4 * C_A3_inv[i][j]) for j in range(3)] for i in range(3)]

        def norm_s(lam):
            return sum(lam[i] * inv_int[i][j] * lam[j] for i in range(3) for j in range(3))

        pos_dynk = [tuple(sum(C_A3[j][k] * r[k] for k in range(3)) for j in range(3)) for r in pos_a3]
        rho_w = [sum(C_A3_inv[i][j] for i in range(3)) for j in range(3)]
        seen = {hw_d}
        dq = deque([hw_d])
        while dq:
            w = dq.popleft()
            for j in range(3):
                if w[j] > 0:
                    cur = list(w)
                    aj = tuple(C_A3[i][j] for i in range(3))
                    for _ in range(w[j]):
                        cur = [cur[i] - aj[i] for i in range(3)]
                        wt = tuple(cur)
                        if wt not in seen:
                            seen.add(wt)
                            dq.append(wt)
        doms = sorted([w for w in seen if all(c >= 0 for c in w)], key=lambda q: sum(rho_w[j] * F(hw_d[j] - q[j]) for j in range(3)))
        mdom = {hw_d: 1}
        for q in doms[1:]:
            ht_q = sum(rho_w[j] * F(hw_d[j] - q[j]) for j in range(3))
            denom_i = int(norm_s(hw_d) - norm_s(q) + 8 * ht_q)
            num = 0
            for r_s, r_d in zip(pos_a3, pos_dynk):
                k = 1
                while True:
                    up = tuple(q[i] + k * r_d[i] for i in range(3))
                    if up not in seen:
                        break
                    cur = list(up)
                    ch = True
                    while ch:
                        ch = False
                        for j in range(3):
                            if cur[j] < 0:
                                cj = -cur[j]
                                for i in range(3):
                                    cur[i] += cj * C_A3[i][j]
                                ch = True
                    m_up = mdom.get(tuple(cur), 0)
                    if m_up > 0:
                        num += sum(up[i] * r_s[i] for i in range(3)) * m_up
                    k += 1
            m_q = (8 * num) // denom_i
            if m_q > 0:
                mdom[q] = m_q
        all_w = {}
        for q, mq in mdom.items():
            orb = {q}
            dq_o = deque([q])
            while dq_o:
                cur = dq_o.popleft()
                for j in range(3):
                    if cur[j] != 0:
                        nx = tuple(cur[i] - cur[j] * C_A3[i][j] for i in range(3))
                        if nx not in orb:
                            orb.add(nx)
                            dq_o.append(nx)
            for wt in orb:
                all_w[wt] = mq
        return mdom, all_w

    def l3_score(key):
        pd, pa = key
        n8 = sum(pd[i] * int(C8_inv[i][j]) * pd[j] for i in range(8) for j in range(8))
        n3 = sum(pa[i] * int(4 * C_A3_inv[i][j]) * pa[j] for i in range(3) for j in range(3))
        return (n8 + n3, pd, pa)

    n9_3_tau_totals = {"s9_plus": {1: 0, -1: 0}, "s9_minus": {1: 0, -1: 0}}
    irrep_tau_rows = []
    rem_l3_fix = {}
    pa_to_base = {}
    for _, beta, c_tup, pd, sq_b in anti_l3_cands:
        if beta in mult_anti_l3:
            pa_exact = tuple(-sum(C12[9 + i][k] * beta[k] for k in range(12)) for i in range(3))
            rem_l3_fix[(pd, pa_exact)] = [mult_anti_l3[beta], sq_b]
            pa_to_base[pa_exact] = c_tup
    l3_irreps_fix = []
    for key in sorted(list(rem_l3_fix.keys()), key=l3_score, reverse=True):
        cnt, _ = rem_l3_fix[key]
        if cnt == 0:
            continue
        pd, pa = key
        m8_dom = e8_dom_mults(pd)
        d8 = e8_dim_weyl(pd)
        m3_dom, w3_all = a3_weight_system(pa)
        d3 = sum(w3_all.values())
        for q8, c8 in m8_dom.items():
            for q3, c3 in m3_dom.items():
                rem_l3_fix[(q8, q3)][0] -= cnt * c8 * c3
        l3_irreps_fix.append({"E8_labels": list(pd), "E8_dim": d8, "A3_labels": list(pa), "A3_dim": d3, "copies": cnt, "total_states": cnt * d8 * d3, "w3_all": w3_all})
    assert all(v[0] == 0 for v in rem_l3_fix.values())
    assert sum(ir["total_states"] for ir in l3_irreps_fix) == 1300532

    # For anti-dominant positive root beta in g_{+3}, -beta has A_3 highest weight pa = -(C12*beta)[9..11].
    # Raising beta -> b = beta + sum dn_i alpha_{10+i} maps w(-b) = pa - C_A3 * dn, so dn = C_A3^{-1} * (pa - w) >= 0.
    for ir in l3_irreps_fix:
        pa = tuple(ir["A3_labels"])
        base_n = pa_to_base[pa]
        by_n10 = defaultdict(int)
        for w, mw in ir["w3_all"].items():
            dw = [pa[i] - w[i] for i in range(3)]
            dn = [sum(C_A3_inv[k][j] * dw[j] for j in range(3)) for k in range(3)]
            assert all(x.denominator == 1 and x >= 0 for x in dn), (pa, w, dn)
            n10 = base_n[0] + int(dn[0])
            by_n10[n10] += mw
        # Note s_9 = +1 (delta_9): tau sign is (-1)^{n_10}; s_9 = -1: tau sign is (-1)^{n_9 + n_10} = (-1)^{3 + n_10} = -(-1)^{n_10}
        scale_e8 = ir["copies"] * ir["E8_dim"]
        breakdown = {}
        for n10_val, a3_cnt in sorted(by_n10.items()):
            st_cnt = scale_e8 * a3_cnt
            sgn_p = 1 if (n10_val % 2 == 0) else -1
            sgn_m = -sgn_p
            n9_3_tau_totals["s9_plus"][sgn_p] += st_cnt
            n9_3_tau_totals["s9_minus"][sgn_m] += st_cnt
            breakdown[f"n10={n10_val}"] = {"a3_states": a3_cnt, "total_states": st_cnt, "s9_plus_tau": sgn_p, "s9_minus_tau": sgn_m}
        irrep_tau_rows.append({
            "E8_dim": ir["E8_dim"],
            "A3_labels": ir["A3_labels"],
            "A3_dim": ir["A3_dim"],
            "copies": ir["copies"],
            "total_states": ir["total_states"],
            "by_n10": breakdown,
        })
        if ir["E8_dim"] in (147250, 30380, 248):
            print(f"  [E_12 l=3 ({ir['E8_dim']}, {ir['A3_labels']})] copies={ir['copies']}, total={ir['total_states']}, A2 split={breakdown}")

    print(f"  [E_12 l=3 ALL 1,300,532 states] s9=+1: {n9_3_tau_totals['s9_plus']}, s9=-1: {n9_3_tau_totals['s9_minus']}")
    elapsed = round(time.time() - t0, 2)
    print(f"  Part 27c elapsed: {elapsed}s")
    return {
        "timing_s": elapsed,
        "su2_algebra": {"algebra_err": alg_err, "comm_Y_err": comm_Y_err, "RH_annihilation_err": rh_zero_err},
        "su2_plaquettes": plaq_res,
        "simultaneous_16_fermions": {
            "pure_gravity_WEP_spread": wep_spread,
            "pure_gravity_dx": round(dx_grav_ref, 6),
            "pure_gravity_norm_err": g_nerr,
            "W0_3_LH_up_dx": round(lh_up_dx[0], 6),
            "W0_3_LH_dn_dx": round(lh_dn_dx[0], 6),
            "W0_3_RH_max_shift": rh_shift_w3,
            "W0_1_pair_oscillations": pair_osc,
            "W0_1_RH_max_shift": rh_shift_w1,
            "W0_1_RH_norm_err": rh_nerr_w1,
        },
        "e12_l3_tau_ghost_audit": {
            "total_l3_states": 1300532,
            "tau_sign_totals": n9_3_tau_totals,
            "irrep_breakdown": irrep_tau_rows,
        },
    }


def main():
    t_start = time.time()
    print("=== PRE-REGISTERED TRIAL #27 (Wave 28D / Phase 2I-3E Unified Bridge, sims/run1599) ===")
    r27a = run_part_27a()
    r27b = run_part_27b()
    r27c = run_part_27c()
    tot_s = round(time.time() - t_start, 2)
    print(f"\n=== TRIAL #27 COMPLETE in {tot_s}s ===")
    out = {
        "trial": "Trial #27 (Wave 28D / Phase 2I-3E Unified Bridge)",
        "run": "sims/run1599",
        "total_elapsed_s": tot_s,
        "part_27a": r27a,
        "part_27b": r27b,
        "part_27c": r27c,
    }
    os.makedirs("sims/run1599", exist_ok=True)
    with open("sims/run1599/results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("Saved sims/run1599/results.json")


if __name__ == "__main__":
    main()
