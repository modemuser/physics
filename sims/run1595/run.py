#!/usr/bin/env python3
"""
Trial #23 (Wave 27C / Phase 2F, sims/run1595):
Clean Unwrapped 3D A_3 & L = 1 BCC Q(E_8)/Q(D_5) Two-Body Orbits
+ Palindromic Spin-2 Wave Shear & 90-deg Symmetric Frame Dragging.

Clean crystal ONLY: pure Python 3.9 stdlib + tower/ + clean-crystal sims/.
Open Debt #1 notice: One -> E_8 is NOT solid. Everything here works downstream
inside E_8 / 16D 3+5 -> 8D and (S1) stubs. Every physics label denotes
shape, not a result. Zero comparisons with physical constants.
"""

import os
import sys
import json
import math
import cmath
import time
from collections import Counter

sys.path.insert(0, "<local-path>")

from tower import e8
from sims.run1584.run import jacobi_herm_eigs, cmat_mul, cmat_dag, cmat_unitarity_err
from sims.run1589.run import build_16d_3plus5, build_a3_fcc, A3_POS_ROOTS, bond_weights_to_h3x3
from sims.run1591.run import build_a3_d5_projection

INV_SQRT2 = 1.0 / math.sqrt(2.0)
INV_SQRT3 = 1.0 / math.sqrt(3.0)
HALF_INV_SQRT2 = 0.5 * INV_SQRT2


def rmul(A, B):
    BT = [[B[p][j] for p in range(len(B))] for j in range(len(B[0]))]
    return [[sum(a * b for a, b in zip(ra, cb)) for cb in BT] for ra in A]


def rdag(A):
    return [[complex(A[j][i]).conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def cm8(a, b, M):
    return [[(a if i == j else 0j) + b * M[i][j] for j in range(8)] for i in range(8)]


def to_sp(M):
    return [[(c, M[r][c].real, M[r][c].imag) for c in range(8) if abs(M[r][c]) > 1e-12] for r in range(8)]


def to_perm8(M):
    perm, vr, vi = [], [], []
    for r in range(8):
        c = next(k for k in range(8) if abs(M[r][k]) > 1e-12)
        perm.append(c)
        vr.append(M[r][c].real)
        vi.append(M[r][c].imag)
    return perm, vr, vi


def build_8d_ops():
    alg16 = build_16d_3plus5()
    cl3 = alg16["cl3"]
    M35, G35, P35, PF16 = alg16["M_mass"], alg16["G_dwell"], alg16["P_par"], alg16["PF16"]
    pairs = [(0, 2, 1), (1, 3, 1), (4, 6, -1), (5, 7, -1), (8, 10, 1), (9, 11, 1), (12, 14, -1), (13, 15, -1)]
    V8 = [[0j] * 8 for _ in range(16)]
    for col, (a, b, sab) in enumerate(pairs):
        V8[a][col] = INV_SQRT2 + 0j
        V8[b][col] = -1j * sab * INV_SQRT2
    V8d = rdag(V8)

    def proj8(M):
        return rmul(V8d, rmul([[complex(v) for v in r] for r in M], V8))

    G0, G1, G2, M8, Gd8, P8, PF8 = [proj8(x) for x in cl3 + [M35, G35, P35, PF16]]

    # Verify exact 16D -> 8D block isomorphism
    err_iso = cmat_unitarity_err(rmul(V8d, V8))
    for i, A in enumerate((G0, G1, G2)):
        err_iso = max(err_iso, cmat_unitarity_err(A))
        for j, B in enumerate((G0, G1, G2)):
            AB = rmul(A, B)
            BA = rmul(B, A)
            target = 2.0 if i == j else 0.0
            err_iso = max(err_iso, max(abs(AB[r][c] + BA[r][c] - (target if r == c else 0j)) for r in range(8) for c in range(8)))
    for idx_a, A in enumerate((M8, Gd8, P8, PF8)):
        err_iso = max(err_iso, cmat_unitarity_err(A))
        A2 = rmul(A, A)
        tgt = -1.0 if idx_a == 1 else 1.0  # G_dwell is anti-Hermitian (Gd^2 = -I)
        err_iso = max(err_iso, max(abs(A2[r][c] - (tgt if r == c else 0j)) for r in range(8) for c in range(8)))
    assert err_iso < 1e-13, f"8D isomorphism error too large: {err_iso}"

    Ga8 = [
        [[INV_SQRT2 * (rx * G0[i][j] + ry * G1[i][j] + rz * G2[i][j]) for j in range(8)] for i in range(8)]
        for rx, ry, rz in A3_POS_ROOTS
    ]
    # Scaled unit matrices sqrt(2)*Ga8 so Gr loop can reuse pre-scaled dr/di
    Ga8_unit = [
        [[(rx * G0[i][j] + ry * G1[i][j] + rz * G2[i][j]) for j in range(8)] for i in range(8)]
        for rx, ry, rz in A3_POS_ROOTS
    ]
    pM, sMr, sMi = to_perm8(M8)
    pGd, sGdr, sGdi = to_perm8(Gd8)
    pP, sPr, sPi = to_perm8(P8)
    assert max(abs(x) for x in sMi) < 1e-12
    assert max(abs(x) for x in sGdr) < 1e-12
    assert max(abs(x) for x in sPi) < 1e-12

    return {
        "e8_roots": len(e8.ROOTS),
        "err_iso": err_iso,
        "G0": G0, "G1": G1, "G2": G2,
        "M8": M8, "Gd8": Gd8, "P8": P8, "PF8": PF8,
        "Ga8": Ga8, "Ga8_unit": Ga8_unit,
        "G_sp": [to_sp(G) for G in Ga8],
        "G_unit_sp": [to_sp(G) for G in Ga8_unit],
        "pM": pM, "sMr": sMr,
        "pGd": pGd, "sGdi": sGdi,
        "pP": pP, "sPr": sPr,
        "S_inv": rmul(M8, P8),
    }


def verify_s1_equivalences(proj_res):
    # 1. A_3 12-edge (S1) stub vs 2-step direct Uf equivalence on 12^3 FCC
    L = 12
    N, roots, opp, _, _, _, idx, nbrs = build_a3_fcc(L, L, L)
    k_s = 0.15
    omk = 1.0 - k_s
    inv12 = 1.0 / 12.0
    bf = [[0.0] * 12 for _ in range(N)]
    hf = [0.0] * N
    Uf = [0.0] * N
    U_p = [0.0] * N
    U_c = [0.0] * N
    x0 = idx[(6, 6, 6)]
    max_a3_err = 0.0
    for t in range(1, 10):
        src = [1.0 + 0.1 * t if x == x0 else 0.0 for x in range(N)]
        rx = [omk * (sum(bf[x]) * inv12) + k_s * hf[x] for x in range(N)]
        Uf = [u + r for u, r in zip(Uf, rx)]
        max_a3_err = max(max_a3_err, max(abs(a - b) for a, b in zip(Uf, U_c)))
        nb = [[0.0] * 12 for _ in range(N)]
        for x in range(N):
            tr = 2.0 * rx[x]
            row = nbrs[x]
            bx = bf[x]
            for e in range(12):
                nb[row[e]][opp[e]] = tr - bx[e]
        bf = nb
        hf = [2.0 * r - h + (1.0 / k_s) * s for r, h, s in zip(rx, hf, src)]
        U_n = [
            2.0 * omk * (sum(U_c[nbrs[x][e]] for e in range(12)) * inv12) + 2.0 * k_s * U_c[x] - U_p[x] + src[x]
            for x in range(N)
        ]
        U_p, U_c = U_c, U_n

    # 2. L = 1 Q(E_8)/Q(D_5) = A_3^* 240-root (S1) stub (40 self-loops => k_bcc = 40/240 = 1/6, 200 nbrs)
    v3_counts = Counter(tuple(int(round(2 * x)) for x in row["v3"]) for row in proj_res["projected"])
    w_self = v3_counts[(0, 0, 0)] / 240.0
    nbr_shifts = [(dx, dy, dz, c) for (dx, dy, dz), c in v3_counts.items() if (dx, dy, dz) != (0, 0, 0)]
    Lb = 12  # 2*v3 box modulo 12 (all even parity or all odd parity)
    sites_b = [(x, y, z) for x in range(Lb) for y in range(Lb) for z in range(Lb) if x % 2 == y % 2 == z % 2]
    idx_b = {s: i for i, s in enumerate(sites_b)}
    Nb = len(sites_b)
    # Expand the 200 neighbor root edges explicitly
    edge_dst = []
    for x, y, z in sites_b:
        row = []
        for dx, dy, dz, c in nbr_shifts:
            dst = idx_b[((x + dx) % Lb, (y + dy) % Lb, (z + dz) % Lb)]
            for _ in range(c):
                row.append(dst)
        edge_dst.append(row)
    assert len(edge_dst[0]) == 200
    # Map opp edge index
    opp_edge = []
    shift_e = []
    for dx, dy, dz, c in nbr_shifts:
        for _ in range(c):
            shift_e.append((dx, dy, dz))
    # Build inverse shift map grouped by mult
    opp_e_idx = [0] * 200
    used_opp = [False] * 200
    for e1, (dx1, dy1, dz1) in enumerate(shift_e):
        for e2, (dx2, dy2, dz2) in enumerate(shift_e):
            if not used_opp[e2] and dx1 == -dx2 and dy1 == -dy2 and dz1 == -dz2:
                opp_e_idx[e1] = e2
                used_opp[e2] = True
                break

    bf_b = [[0.0] * 200 for _ in range(Nb)]
    hf_b = [0.0] * Nb
    Uf_b = [0.0] * Nb
    U_pb = [0.0] * Nb
    U_cb = [0.0] * Nb
    xb0 = idx_b[(6, 6, 6)]
    max_bcc_err = 0.0
    k_b = w_self  # 40/240 = 1/6
    omkb = 1.0 - k_b
    inv200 = 1.0 / 200.0
    s_shifts_b = [([idx_b[((x + dx) % Lb, (y + dy) % Lb, (z + dz) % Lb)] for x, y, z in sites_b], c / 240.0) for dx, dy, dz, c in nbr_shifts]
    for t in range(1, 9):
        src = [1.0 + 0.05 * t if x == xb0 else 0.0 for x in range(Nb)]
        rx = [omkb * (sum(bf_b[x]) * inv200) + k_b * hf_b[x] for x in range(Nb)]
        Uf_b = [u + r for u, r in zip(Uf_b, rx)]
        max_bcc_err = max(max_bcc_err, max(abs(a - b) for a, b in zip(Uf_b, U_cb)))
        nb_b = [[0.0] * 200 for _ in range(Nb)]
        for x in range(Nb):
            tr = 2.0 * rx[x]
            row = edge_dst[x]
            bx = bf_b[x]
            for e in range(200):
                nb_b[row[e]][opp_e_idx[e]] = tr - bx[e]
        bf_b = nb_b
        hf_b = [2.0 * r - h + (1.0 / k_b) * s for r, h, s in zip(rx, hf_b, src)]
        U_nb = [0.0] * Nb
        tw = 2.0 * w_self
        for x in range(Nb):
            acc = tw * U_cb[x]
            for arr, w in s_shifts_b:
                acc += 2.0 * w * U_cb[arr[x]]
            U_nb[x] = acc - U_pb[x] + src[x]
        U_pb, U_cb = U_cb, U_nb

    assert max_a3_err < 1e-14 and max_bcc_err < 1e-14
    return {"a3_12edge_vs_2step_max_err": max_a3_err, "bcc_240root_vs_2step_max_err": max_bcc_err}


# ==============================================================================
# PART 23a.1: Unwrapped Open-Space 3D A_3 Two-Body Free Fall & Curved Orbits
# ==============================================================================
def run_part_23a1(ops):
    t_sec = time.time()
    print("\n=== PART 23a.1: Unwrapped 3D A_3 Two-Body Free Fall & Longer Curved Orbits ===")
    G0, G1, G2 = ops["G0"], ops["G1"], ops["G2"]
    M8, Gd8, P8 = ops["M8"], ops["Gd8"], ops["P8"]
    Ga8 = ops["Ga8"]
    G_unit_sp = ops["G_unit_sp"]
    pM, sMr = ops["pM"], ops["sMr"]
    pGd, sGdi = ops["pGd"], ops["sGdi"]
    pP, sPr = ops["pP"], ops["sPr"]
    S_inv = ops["S_inv"]
    seq12 = [0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0]
    I8 = [[1.0 + 0j if i == j else 0j for j in range(8)] for i in range(8)]
    k_stub = 0.15
    omk = 1.0 - k_stub
    inv12 = 1.0 / 12.0

    def get_sp_evec(mu_v, th_v, ky0):
        Fh = cm8(math.cos(0.5 * mu_v), -1j * math.sin(0.5 * mu_v), M8)
        Dp0 = cm8(math.cos(th_v), math.sin(th_v), Gd8)
        W = I8
        for ax in seq12:
            rx, ry, rz = A3_POS_ROOTS[ax]
            ka = ky0 * ry
            Sa = [[(math.cos(ka) if i == j else 0j) - 1j * math.sin(ka) * Ga8[ax][i][j] for j in range(8)] for i in range(8)]
            W = rmul(P8, rmul(Dp0, rmul(Fh, rmul(Sa, rmul(Fh, W)))))
        cE = sum(W[i][i].real for i in range(8)) / 8.0
        E12 = math.acos(max(-1.0, min(1.0, cE)))
        Prj = [[W[r][c] - (cmath.exp(+1j * E12) if r == c else 0j) for c in range(8)] for r in range(8)]
        v = [Prj[r][0] for r in range(8)]
        n0 = math.sqrt(sum(abs(z) ** 2 for z in v))
        return [z / n0 for z in v]

    def build_unwrapped_cone(R0, r2_init, T_max, two_body=True):
        bx, by, bz = (R0 // 2 if two_body else 0) + 6 + T_max, 6 + T_max, 6 + T_max
        sy_s, sz_s = 2 * by + 1, 2 * bz + 1

        def key(x, y, z):
            return ((x + bx) * sy_s + (y + by)) * sz_s + (z + bz)

        off_root = [((rx * sy_s + ry) * sz_s + rz) for rx, ry, rz in A3_POS_ROOTS]
        fcc12_off = [o for o in off_root] + [-o for o in off_root]
        ri = int(math.sqrt(r2_init)) + 1
        ball0 = [
            (x, y, z)
            for x in range(-ri, ri + 1)
            for y in range(-ri, ri + 1)
            for z in range(-ri, ri + 1)
            if (x + y + z) % 2 == 0 and x * x + y * y + z * z <= r2_init
        ]
        if two_body:
            seeds = [(x - R0 // 2, y, z) for x, y, z in ball0] + [(x + R0 // 2, y, z) for x, y, z in ball0]
        else:
            seeds = [(x - R0 // 2, y, z) for x, y, z in ball0]
        m_tb = {key(*p): 0 for p in seeds}
        cur_m = list(m_tb.keys())
        for t in range(1, T_max + 1):
            o = off_root[seq12[(t - 1) % 12]]
            add = []
            for k in cur_m:
                for k1 in (k + o, k - o):
                    if k1 not in m_tb:
                        m_tb[k1] = t
                        add.append(k1)
            cur_m.extend(add)
        m_keys = sorted(m_tb.keys(), key=lambda k: m_tb[k])
        Nm = len(m_keys)
        k2m = {k: i for i, k in enumerate(m_keys)}
        xs = [0] * Nm
        ys = [0] * Nm
        zs = [0] * Nm
        for i, k in enumerate(m_keys):
            zz = k % sz_s - bz
            kk = k // sz_s
            yy = kk % sy_s - by
            xx = kk // sy_s - bx
            xs[i], ys[i], zs[i] = xx, yy, zz
        n_m_by_t = [0] * (T_max + 1)
        for tb in m_tb.values():
            n_m_by_t[tb] += 1
        for t in range(1, T_max + 1):
            n_m_by_t[t] += n_m_by_t[t - 1]
        nbr_p = [[k2m.get(k + off_root[a], Nm) for k in m_keys] for a in range(6)]
        nbr_m = [[k2m.get(k - off_root[a], Nm) for k in m_keys] for a in range(6)]

        # Precompute boundary shell count (outermost t = T_max layer vs active interior): strictly open space!
        res = {
            "R0": R0, "r2_init": r2_init, "T_max": T_max, "two_body": two_body,
            "Nm": Nm, "xs": xs, "ys": ys, "zs": zs,
            "n_m_by_t": n_m_by_t, "nbr_p": nbr_p, "nbr_m": nbr_m,
            "ball0": ball0, "k2m": k2m, "key": key,
        }
        if two_body:
            s_df = {key(*p): 0 for p in seeds}
            f_s = list(s_df.keys())
            for t in range(1, T_max + 1):
                nf = []
                for k in f_s:
                    for o12 in fcc12_off:
                        k1 = k + o12
                        if k1 not in s_df:
                            s_df[k1] = t
                            nf.append(k1)
                f_s = nf
            s_db = {k: 0 for k in m_keys}
            b_s = list(m_keys)
            for d in range(1, T_max + 1):
                nb = []
                for k in b_s:
                    for o12 in fcc12_off:
                        k1 = k + o12
                        if (k1 in s_df) and (k1 not in s_db) and (s_df[k1] + d <= T_max):
                            s_db[k1] = d
                            nb.append(k1)
                b_s = nb
            s_keys = sorted(s_db.keys(), key=lambda k: s_df[k])
            Ns = len(s_keys)
            k2s = {k: i for i, k in enumerate(s_keys)}
            nbr_s12 = [[k2s.get(k + o12, Ns) for k in s_keys] for o12 in fcc12_off]
            m2s = [k2s[k] for k in m_keys]
            s_act = [[i for i, k in enumerate(s_keys) if s_df[k] <= t <= T_max - s_db[k]] for t in range(T_max + 1)]
            jpl_all = [None] * (T_max + 1)
            jml_all = [None] * (T_max + 1)
            for t in range(1, T_max + 1):
                ax = seq12[(t - 1) % 12]
                nt = n_m_by_t[t]
                offB = nt + 1
                npa = nbr_p[ax][:nt]
                nma = nbr_m[ax][:nt]
                jpl_all[t] = [j if j < nt else nt for j in npa] + [nt] + [(j + offB if j < nt else 2 * nt + 1) for j in npa] + [2 * nt + 1]
                jml_all[t] = [j if j < nt else nt for j in nma] + [nt] + [(j + offB if j < nt else 2 * nt + 1) for j in nma] + [2 * nt + 1]
            res.update({"Ns": Ns, "nbr_s12": nbr_s12, "m2s": m2s, "s_act": s_act, "jpl_all": jpl_all, "jml_all": jml_all})
        else:
            jpl_1 = [None] * (T_max + 1)
            jml_1 = [None] * (T_max + 1)
            for t in range(1, T_max + 1):
                ax = seq12[(t - 1) % 12]
                nt = n_m_by_t[t]
                jpl_1[t] = [j if j < nt else nt for j in nbr_p[ax][:nt]] + [nt]
                jml_1[t] = [j if j < nt else nt for j in nbr_m[ax][:nt]] + [nt]
            res.update({"jpl_1": jpl_1, "jml_1": jml_1})
        return res

    def run_twobody_cone(dom, mu_v, th_v, ky0, g_couple, T_run, sig, log_ticks, label):
        t1 = time.time()
        Nm, Ns = dom["Nm"], dom["Ns"]
        xs, ys, zs = dom["xs"], dom["ys"], dom["zs"]
        n_m_by_t = dom["n_m_by_t"]
        m2s, nbr_s12, s_act = dom["m2s"], dom["nbr_s12"], dom["s_act"]
        jpl_all, jml_all = dom["jpl_all"], dom["jml_all"]
        ball0, k2m, key = dom["ball0"], dom["k2m"], dom["key"]
        R0, r2_init = dom["R0"], dom["r2_init"]

        prA = [[0.0] * (Nm + 1) for _ in range(8)]
        piA = [[0.0] * (Nm + 1) for _ in range(8)]
        prB = [[0.0] * (Nm + 1) for _ in range(8)]
        piB = [[0.0] * (Nm + 1) for _ in range(8)]
        spA = get_sp_evec(mu_v, th_v, ky0)
        inv2s2 = 1.0 / (2.0 * sig * sig)
        r_max = math.sqrt(r2_init)
        locA = {}
        for dx, dy, dz in ball0:
            r2 = dx * dx + dy * dy + dz * dz
            r = math.sqrt(r2)
            w = math.exp(-r2 * inv2s2) * (0.5 * (1.0 + math.cos(math.pi * r / r_max)) if r < r_max else 0.0) * cmath.exp(1j * ky0 * dy)
            locA[(dx, dy, dz)] = [w * spA[q] for q in range(8)]
        n0 = math.sqrt(sum(abs(z) ** 2 for v in locA.values() for z in v))
        for (dx, dy, dz), v in locA.items():
            iA = k2m[key(dx - R0 // 2, dy, dz)]
            iB = k2m[key(-dx + R0 // 2, -dy, -dz)]
            vB = [sum(S_inv[r][c] * v[c] for c in range(8)) for r in range(8)]
            for q in range(8):
                prA[q][iA], piA[q][iA] = v[q].real / n0, v[q].imag / n0
                prB[q][iB], piB[q][iB] = vB[q].real / n0, vB[q].imag / n0

        cm, sm = math.cos(0.5 * mu_v), math.sin(0.5 * mu_v)
        ct0, st0 = math.cos(th_v), math.sin(th_v)
        U_prev = [0.0] * (Ns + 1)
        U_cur = [0.0] * (Ns + 1)
        U_next = [0.0] * (Ns + 1)
        umax = 0.0
        max_nerr = 0.0
        max_com = 0.0
        max_bndry_amp = 0.0  # Sink index Nm/Ns never receives write; open space => strictly 0.0
        traj = [{"t": 0, "R": float(R0), "xA": -0.5 * R0, "yA": 0.0, "zA": 0.0, "phi_deg": 0.0, "U_max": 0.0, "norm_err": 0.0, "com_err": 0.0}]

        for t in range(1, T_run + 1):
            ax = seq12[(t - 1) % 12]
            nt = n_m_by_t[t]
            offB = nt + 1
            prAB = [prA[q][:nt] + [0.0] + prB[q][:nt] + [0.0] for q in range(8)]
            piAB = [piA[q][:nt] + [0.0] + piB[q][:nt] + [0.0] for q in range(8)]
            jpl, jml = jpl_all[t], jml_all[t]
            f1r, f1i = [None] * 8, [None] * 8
            for r in range(8):
                c = pM[r]
                ki = -sm * sMr[r]
                qrr, qir, qrc, qic = prAB[r], piAB[r], prAB[c], piAB[c]
                f1r[r] = [cm * a - ki * d for a, d in zip(qrr, qic)]
                f1i[r] = [cm * a + ki * d for a, d in zip(qir, qrc)]
            sr, si, dr, di = [None] * 8, [None] * 8, [None] * 8, [None] * 8
            for c in range(8):
                pcr, pci = f1r[c], f1i[c]
                prp, prm = [pcr[j] for j in jpl], [pcr[j] for j in jml]
                pip, pim = [pci[j] for j in jpl], [pci[j] for j in jml]
                sr[c] = [0.5 * (a + b) for a, b in zip(prm, prp)]
                si[c] = [0.5 * (a + b) for a, b in zip(pim, pip)]
                dr[c] = [HALF_INV_SQRT2 * (a - b) for a, b in zip(prm, prp)]
                di[c] = [HALF_INV_SQRT2 * (a - b) for a, b in zip(pim, pip)]
            Gr = G_unit_sp[ax]
            tr, ti = [None] * 8, [None] * 8
            for r in range(8):
                nz = Gr[r]
                srr, sir = sr[r], si[r]
                if len(nz) == 2:
                    (c1, gr1, gi1), (c2, gr2, gi2) = nz
                    tr[r] = [s0 + gr1 * a1 - gi1 * b1 + gr2 * a2 - gi2 * b2 for s0, a1, b1, a2, b2 in zip(srr, dr[c1], di[c1], dr[c2], di[c2])]
                    ti[r] = [s0 + gr1 * b1 + gi1 * a1 + gr2 * b2 + gi2 * a2 for s0, a1, b1, a2, b2 in zip(sir, dr[c1], di[c1], dr[c2], di[c2])]
                else:
                    (c1, gr1, gi1) = nz[0]
                    tr[r] = [s0 + gr1 * a1 - gi1 * b1 for s0, a1, b1 in zip(srr, dr[c1], di[c1])]
                    ti[r] = [s0 + gr1 * b1 + gi1 * a1 for s0, a1, b1 in zip(sir, dr[c1], di[c1])]
            phr, phi = [None] * 8, [None] * 8
            for r in range(8):
                c = pM[r]
                ki = -sm * sMr[r]
                qrr, qir, qrc, qic = tr[r], ti[r], tr[c], ti[c]
                phr[r] = [cm * a - ki * d for a, d in zip(qrr, qic)]
                phi[r] = [cm * a + ki * d for a, d in zip(qir, qrc)]
            if g_couple > 0.0:
                ct_1 = [math.cos(th_v + U_cur[m2s[i]]) for i in range(nt)]
                st_1 = [math.sin(th_v + U_cur[m2s[i]]) for i in range(nt)]
                ct_ab = ct_1 + [ct0] + ct_1 + [ct0]
                st_ab = st_1 + [st0] + st_1 + [st0]
                sAB = [0.0] * len(ct_ab)
                for r_out in range(8):
                    r = pP[r_out]
                    ppr = sPr[r_out]
                    c = pGd[r]
                    gdi = sGdi[r]
                    prr, pir, pcr, pic = phr[r], phi[r], phr[c], phi[c]
                    gd_qr = [-gdi * b for b in pic]
                    gd_qi = [gdi * a for a in pcr]
                    sAB = [sa + (a * bi - ai * br) for sa, a, ai, br, bi in zip(sAB, prr, pir, gd_qr, gd_qi)]
                    drl = [ppr * (ct * a + st * b) for ct, st, a, b in zip(ct_ab, st_ab, prr, gd_qr)]
                    dil = [ppr * (ct * a + st * b) for ct, st, a, b in zip(ct_ab, st_ab, pir, gd_qi)]
                    prA[r_out][:nt] = drl[:nt]
                    piA[r_out][:nt] = dil[:nt]
                    prB[r_out][:nt] = drl[offB : offB + nt]
                    piB[r_out][:nt] = dil[offB : offB + nt]
                s_idx = s_act[t]
                fac2 = 2.0 * omk * inv12
                tk = 2.0 * k_stub
                n0s, n1s, n2s, n3s, n4s, n5s, n6s, n7s, n8s, n9s, n10s, n11s = nbr_s12
                for si_v in s_idx:
                    U_next[si_v] = (
                        fac2
                        * (
                            U_cur[n0s[si_v]] + U_cur[n1s[si_v]] + U_cur[n2s[si_v]] + U_cur[n3s[si_v]]
                            + U_cur[n4s[si_v]] + U_cur[n5s[si_v]] + U_cur[n6s[si_v]] + U_cur[n7s[si_v]]
                            + U_cur[n8s[si_v]] + U_cur[n9s[si_v]] + U_cur[n10s[si_v]] + U_cur[n11s[si_v]]
                        )
                        + tk * U_cur[si_v]
                        - U_prev[si_v]
                    )
                for i in range(nt):
                    U_next[m2s[i]] += g_couple * (sAB[i] + sAB[offB + i])
                umax_t = max((abs(U_next[si_v]) for si_v in s_idx), default=0.0)
                umax = max(umax, umax_t)
                U_prev, U_cur, U_next = U_cur, U_next, U_prev
            else:
                for r_out in range(8):
                    r = pP[r_out]
                    ppr = sPr[r_out]
                    c = pGd[r]
                    st_g = st0 * sGdi[r]
                    prr, pir, pcr, pic = phr[r], phi[r], phr[c], phi[c]
                    drl = [ppr * (ct0 * a - st_g * b) for a, b in zip(prr, pic)]
                    dil = [ppr * (ct0 * a + st_g * b) for a, b in zip(pir, pcr)]
                    prA[r_out][:nt] = drl[:nt]
                    piA[r_out][:nt] = dil[:nt]
                    prB[r_out][:nt] = drl[offB : offB + nt]
                    piB[r_out][:nt] = dil[offB : offB + nt]
                umax_t = 0.0

            # Verify sink stays strictly 0.0 and inactive tail stays 0.0
            max_bndry_amp = max(max_bndry_amp, max(abs(prA[q][Nm]) for q in range(8)), max(abs(prB[q][Nm]) for q in range(8)))
            if t in log_ticks:
                nA = nB = xA = yA = zA = xB = yB = zB = 0.0
                for i in range(nt):
                    wa = sum(prA[q][i] ** 2 + piA[q][i] ** 2 for q in range(8))
                    wb = sum(prB[q][i] ** 2 + piB[q][i] ** 2 for q in range(8))
                    nA += wa
                    nB += wb
                    xi, yi, zi = xs[i], ys[i], zs[i]
                    xA += wa * xi
                    yA += wa * yi
                    zA += wa * zi
                    xB += wb * xi
                    yB += wb * yi
                    zB += wb * zi
                R_cur = math.sqrt((xB - xA) ** 2 + (yB - yA) ** 2 + (zB - zA) ** 2)
                phi_deg = math.degrees(math.atan2(yA, -xA))
                nerr = max(abs(nA - 1.0), abs(nB - 1.0))
                com = max(abs(xA + xB), abs(yA + yB), abs(zA + zB))
                max_nerr = max(max_nerr, nerr)
                max_com = max(max_com, com)
                traj.append({
                    "t": t, "R": round(R_cur, 7), "xA": round(xA, 6), "yA": round(yA, 6), "zA": round(zA, 6),
                    "phi_deg": round(phi_deg, 4), "U_max": round(umax_t, 5), "norm_err": nerr, "com_err": com,
                })
        dt = time.time() - t1
        print(
            f"  [{label:26s}] ({dt:4.1f}s) R={traj[-1]['R']:.5f}, A=({traj[-1]['xA']:+.3f},{traj[-1]['yA']:+.3f},{traj[-1]['zA']:+.3f}), "
            f"phi={traj[-1]['phi_deg']:+.2f}deg, Umax={umax:.3f}, norm={max_nerr:.1e}, com={max_com:.1e}, bndry={max_bndry_amp:.1e}",
            flush=True,
        )
        return {
            "label": label, "R0": R0, "ky0": ky0, "g_couple": g_couple, "T_steps": T_run,
            "elapsed_s": round(dt, 3), "max_boundary_amplitude": max_bndry_amp,
            "max_norm_err": max_nerr, "max_com_err": max_com, "U_max_obs": round(umax, 5),
            "trajectory": traj,
        }

    def run_onebody_free_cone(dom1, mu_v, th_v, ky0, T_run, sig, log_ticks, label):
        t1 = time.time()
        Nm = dom1["Nm"]
        xs, ys, zs = dom1["xs"], dom1["ys"], dom1["zs"]
        n_m_by_t = dom1["n_m_by_t"]
        jpl_1, jml_1 = dom1["jpl_1"], dom1["jml_1"]
        ball0, k2m, key = dom1["ball0"], dom1["k2m"], dom1["key"]
        R0, r2_init = dom1["R0"], dom1["r2_init"]

        prA = [[0.0] * (Nm + 1) for _ in range(8)]
        piA = [[0.0] * (Nm + 1) for _ in range(8)]
        spA = get_sp_evec(mu_v, th_v, ky0)
        inv2s2 = 1.0 / (2.0 * sig * sig)
        r_max = math.sqrt(r2_init)
        locA = {}
        for dx, dy, dz in ball0:
            r2 = dx * dx + dy * dy + dz * dz
            r = math.sqrt(r2)
            w = math.exp(-r2 * inv2s2) * (0.5 * (1.0 + math.cos(math.pi * r / r_max)) if r < r_max else 0.0) * cmath.exp(1j * ky0 * dy)
            locA[(dx, dy, dz)] = [w * spA[q] for q in range(8)]
        n0 = math.sqrt(sum(abs(z) ** 2 for v in locA.values() for z in v))
        for (dx, dy, dz), v in locA.items():
            iA = k2m[key(dx - R0 // 2, dy, dz)]
            for q in range(8):
                prA[q][iA], piA[q][iA] = v[q].real / n0, v[q].imag / n0
        cm, sm = math.cos(0.5 * mu_v), math.sin(0.5 * mu_v)
        ct0, st0 = math.cos(th_v), math.sin(th_v)
        max_nerr = 0.0
        max_bndry = 0.0
        traj = [{"t": 0, "R": float(R0), "xA": -0.5 * R0, "yA": 0.0, "zA": 0.0, "phi_deg": 0.0, "U_max": 0.0, "norm_err": 0.0, "com_err": 0.0}]
        for t in range(1, T_run + 1):
            ax = seq12[(t - 1) % 12]
            nt = n_m_by_t[t]
            pr1 = [prA[q][:nt] + [0.0] for q in range(8)]
            pi1 = [piA[q][:nt] + [0.0] for q in range(8)]
            jpl, jml = jpl_1[t], jml_1[t]
            f1r, f1i = [None] * 8, [None] * 8
            for r in range(8):
                c = pM[r]
                ki = -sm * sMr[r]
                qrr, qir, qrc, qic = pr1[r], pi1[r], pr1[c], pi1[c]
                f1r[r] = [cm * a - ki * d for a, d in zip(qrr, qic)]
                f1i[r] = [cm * a + ki * d for a, d in zip(qir, qrc)]
            sr, si, dr, di = [None] * 8, [None] * 8, [None] * 8, [None] * 8
            for c in range(8):
                pcr, pci = f1r[c], f1i[c]
                prp, prm = [pcr[j] for j in jpl], [pcr[j] for j in jml]
                pip, pim = [pci[j] for j in jpl], [pci[j] for j in jml]
                sr[c] = [0.5 * (a + b) for a, b in zip(prm, prp)]
                si[c] = [0.5 * (a + b) for a, b in zip(pim, pip)]
                dr[c] = [HALF_INV_SQRT2 * (a - b) for a, b in zip(prm, prp)]
                di[c] = [HALF_INV_SQRT2 * (a - b) for a, b in zip(pim, pip)]
            Gr = G_unit_sp[ax]
            tr, ti = [None] * 8, [None] * 8
            for r in range(8):
                nz = Gr[r]
                srr, sir = sr[r], si[r]
                if len(nz) == 2:
                    (c1, gr1, gi1), (c2, gr2, gi2) = nz
                    tr[r] = [s0 + gr1 * a1 - gi1 * b1 + gr2 * a2 - gi2 * b2 for s0, a1, b1, a2, b2 in zip(srr, dr[c1], di[c1], dr[c2], di[c2])]
                    ti[r] = [s0 + gr1 * b1 + gi1 * a1 + gr2 * b2 + gi2 * a2 for s0, a1, b1, a2, b2 in zip(sir, dr[c1], di[c1], dr[c2], di[c2])]
                else:
                    (c1, gr1, gi1) = nz[0]
                    tr[r] = [s0 + gr1 * a1 - gi1 * b1 for s0, a1, b1 in zip(srr, dr[c1], di[c1])]
                    ti[r] = [s0 + gr1 * b1 + gi1 * a1 for s0, a1, b1 in zip(sir, dr[c1], di[c1])]
            phr, phi = [None] * 8, [None] * 8
            for r in range(8):
                c = pM[r]
                ki = -sm * sMr[r]
                qrr, qir, qrc, qic = tr[r], ti[r], tr[c], ti[c]
                phr[r] = [cm * a - ki * d for a, d in zip(qrr, qic)]
                phi[r] = [cm * a + ki * d for a, d in zip(qir, qrc)]
            for r_out in range(8):
                r = pP[r_out]
                ppr = sPr[r_out]
                c = pGd[r]
                st_g = st0 * sGdi[r]
                prr, pir, pcr, pic = phr[r], phi[r], phr[c], phi[c]
                prA[r_out][:nt] = [ppr * (ct0 * a - st_g * b) for a, b in zip(prr[:nt], pic[:nt])]
                piA[r_out][:nt] = [ppr * (ct0 * a + st_g * b) for a, b in zip(pir[:nt], pcr[:nt])]
            max_bndry = max(max_bndry, max(abs(prA[q][Nm]) for q in range(8)))
            if t in log_ticks:
                nA = xA = yA = zA = 0.0
                for i in range(nt):
                    wa = sum(prA[q][i] ** 2 + piA[q][i] ** 2 for q in range(8))
                    nA += wa
                    xA += wa * xs[i]
                    yA += wa * ys[i]
                    zA += wa * zs[i]
                R_cur = 2.0 * math.sqrt(xA * xA + yA * yA + zA * zA)
                phi_deg = math.degrees(math.atan2(yA, -xA))
                nerr = abs(nA - 1.0)
                max_nerr = max(max_nerr, nerr)
                traj.append({"t": t, "R": round(R_cur, 7), "xA": round(xA, 6), "yA": round(yA, 6), "zA": round(zA, 6), "phi_deg": round(phi_deg, 4), "U_max": 0.0, "norm_err": nerr, "com_err": 0.0})
        dt = time.time() - t1
        print(
            f"  [{label:26s}] ({dt:4.1f}s) R={traj[-1]['R']:.5f}, A=({traj[-1]['xA']:+.3f},{traj[-1]['yA']:+.3f},{traj[-1]['zA']:+.3f}), "
            f"phi={traj[-1]['phi_deg']:+.2f}deg, norm={max_nerr:.1e}, bndry={max_bndry:.1e}",
            flush=True,
        )
        return {"label": label, "R0": R0, "ky0": ky0, "g_couple": 0.0, "T_steps": T_run, "elapsed_s": round(dt, 3), "max_boundary_amplitude": max_bndry, "max_norm_err": max_nerr, "max_com_err": 0.0, "U_max_obs": 0.0, "trajectory": traj}

    # Build shared unwrapped cones
    dom_r8_2b = build_unwrapped_cone(8, 10, 36, two_body=True)
    dom_r8_1b = build_unwrapped_cone(8, 10, 36, two_body=False)
    dom_r12_2b = build_unwrapped_cone(12, 6, 12, two_body=True)

    # Radial free fall R0=8, T=36
    ticks_36 = {6, 12, 18, 24, 30, 36}
    ff_free = run_twobody_cone(dom_r8_2b, 0.11, 0.45, 0.0, 0.0, 36, 1.5, ticks_36, "R0=8 free g=0")
    ff_grav = run_twobody_cone(dom_r8_2b, 0.11, 0.45, 0.0, 120.0, 36, 1.5, ticks_36, "R0=8 freefall g=120")

    # Causal onset R0=12, T=12
    ticks_12 = set(range(1, 13))
    r12_free = run_twobody_cone(dom_r12_2b, 0.11, 0.45, 0.0, 0.0, 12, 1.35, ticks_12, "R0=12 onset g=0")
    r12_grav = run_twobody_cone(dom_r12_2b, 0.11, 0.45, 0.0, 120.0, 12, 1.35, ticks_12, "R0=12 onset g=120")

    def first_onset(tr_g, tr_0, thresh):
        m0 = {row["t"]: row["R"] for row in tr_0["trajectory"]}
        for row in tr_g["trajectory"]:
            tc = row["t"]
            if tc >= 1 and abs(row["R"] - m0[tc]) > thresh:
                return tc, row["R"] - m0[tc]
        return None, 0.0

    onset_1e6 = first_onset(r12_grav, r12_free, 1e-6)
    onset_1e4 = first_onset(r12_grav, r12_free, 1e-4)
    print(f"  Causal onset R0=12: >1e-6 at t={onset_1e6[0]} (dR={onset_1e6[1]:+.2e}), >1e-4 at t={onset_1e4[0]}", flush=True)

    ff_table = []
    m0_ff = {r["t"]: r["R"] for r in ff_free["trajectory"]}
    for r in ff_grav["trajectory"]:
        r0_v = m0_ff[r["t"]]
        ff_table.append({"t": r["t"], "R_grav": r["R"], "R_free": r0_v, "dR_vs_free": round(r["R"] - r0_v, 7), "dR_vs_R0": round(r["R"] - 8.0, 7), "com_err": r["com_err"]})

    # 3 curved orbits T=36 (mu=0.06, th0=0.85)
    orbit_cases = [
        ("sub_circular", 0.12, 75.0),
        ("near_circular", 0.28, 55.0),
        ("fast_escape", 0.44, 40.0),
    ]
    orbits = {}
    for regime, ky_val, g_val in orbit_cases:
        tr0 = run_onebody_free_cone(dom_r8_1b, 0.06, 0.85, ky_val, 36, 1.5, ticks_36, f"{regime} g=0")
        trg = run_twobody_cone(dom_r8_2b, 0.06, 0.85, ky_val, g_val, 36, 1.5, ticks_36, f"{regime} g={g_val:.0f}")
        Rs_g = [row["R"] for row in trg["trajectory"]]
        r_min_g = min(Rs_g)
        t_min_g = trg["trajectory"][Rs_g.index(r_min_g)]["t"]
        last0 = tr0["trajectory"][-1]
        lastg = trg["trajectory"][-1]
        orbits[regime] = {
            "ky0": ky_val, "g_couple": g_val,
            "free_control": tr0, "grav_orbit": trg,
            "R_end_free": last0["R"], "R_end_grav": lastg["R"],
            "dR_vs_free": round(lastg["R"] - last0["R"], 6),
            "dR_vs_R0": round(lastg["R"] - 8.0, 6),
            "phi_end_free_deg": last0["phi_deg"], "phi_end_grav_deg": lastg["phi_deg"],
            "R_min_grav": round(r_min_g, 6), "t_at_R_min": t_min_g,
        }

    return {
        "timing_s": round(time.time() - t_sec, 3),
        "free_fall_R0_8_T_36": {"free": ff_free, "grav": ff_grav, "table": ff_table},
        "causal_onset_R0_12": {"onset_1e6": onset_1e6, "onset_1e4": onset_1e4},
        "curved_orbits_R0_8_T_36": orbits,
    }


# ==============================================================================
# PART 23a.2: L = 1 Q(E_8)/Q(D_5) = A_3^* BCC Two-Body Free Fall (CRY-404)
# ==============================================================================
def run_part_23a2(ops, proj_res):
    t_sec = time.time()
    print("\n=== PART 23a.2: First 1:1 Lockstep Two-Body Free Fall on L = 1 Q(E_8)/Q(D_5) = A_3^* BCC ===")
    G0, G1, G2 = ops["G0"], ops["G1"], ops["G2"]
    M8, Gd8, P8 = ops["M8"], ops["Gd8"], ops["P8"]
    pM, sMr = ops["pM"], ops["sMr"]
    pGd, sGdi = ops["pGd"], ops["sGdi"]
    pP, sPr = ops["pP"], ops["sPr"]
    S_inv = ops["S_inv"]

    v3_counts = Counter(tuple(int(round(2 * x)) for x in row["v3"]) for row in proj_res["projected"])
    w_self = v3_counts[(0, 0, 0)] / 240.0
    bcc_roots = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    Gb8 = [[[INV_SQRT3 * (sx * G0[i][j] + sy * G1[i][j] + sz * G2[i][j]) for j in range(8)] for i in range(8)] for sx, sy, sz in bcc_roots]
    Gb_sp = [to_sp(G) for G in Gb8]
    seq_bcc = [0, 1, 2, 3, 3, 2, 1, 0]
    T_bcc = 24
    R0_v3 = 6
    R0_2v3 = 12  # (-6,0,0) & (+6,0,0) in 2*v3 => physical R0 = 6.0

    bx, by, bz = 6 + 6 + 3 * T_bcc, 6 + 3 * T_bcc, 6 + 3 * T_bcc
    sy_s, sz_s = 2 * by + 1, 2 * bz + 1

    def key(x, y, z):
        return ((x + bx) * sy_s + (y + by)) * sz_s + (z + bz)

    off_b = [((rx * sy_s + ry) * sz_s + rz) for rx, ry, rz in bcc_roots]
    s1_off = [(((dx * sy_s + dy) * sz_s + dz), c / 240.0) for (dx, dy, dz), c in v3_counts.items() if (dx, dy, dz) != (0, 0, 0)]
    ball_b = [(x, y, z) for x in range(-5, 6) for y in range(-5, 6) for z in range(-5, 6) if (x % 2 == y % 2 == z % 2) and x * x + y * y + z * z <= 20]
    initA = [(x - R0_2v3 // 2, y, z) for x, y, z in ball_b]
    initB = [(x + R0_2v3 // 2, y, z) for x, y, z in ball_b]
    m_tb = {key(*p): 0 for p in initA + initB}
    s_df = dict(m_tb)
    cur_m = list(m_tb.keys())
    for t in range(1, T_bcc + 1):
        o = off_b[seq_bcc[(t - 1) % 8]]
        add = []
        for k in cur_m:
            for k1 in (k + o, k - o):
                if k1 not in m_tb:
                    m_tb[k1] = t
                    add.append(k1)
        cur_m.extend(add)
    m_keys = sorted(m_tb.keys(), key=lambda k: m_tb[k])
    Nm = len(m_keys)
    k2m = {k: i for i, k in enumerate(m_keys)}
    xs = [0.0] * Nm
    ys = [0.0] * Nm
    zs = [0.0] * Nm
    for i, k in enumerate(m_keys):
        zz = k % sz_s - bz
        kk = k // sz_s
        yy = kk % sy_s - by
        xx = kk // sy_s - bx
        xs[i], ys[i], zs[i] = 0.5 * xx, 0.5 * yy, 0.5 * zz
    n_m_by_t = [0] * (T_bcc + 1)
    for tb in m_tb.values():
        n_m_by_t[tb] += 1
    for t in range(1, T_bcc + 1):
        n_m_by_t[t] += n_m_by_t[t - 1]
    nbr_p = [[k2m.get(k + off_b[a], Nm) for k in m_keys] for a in range(4)]
    nbr_m = [[k2m.get(k - off_b[a], Nm) for k in m_keys] for a in range(4)]

    f_s = list(s_df.keys())
    for t in range(1, T_bcc + 1):
        nf = []
        for k in f_s:
            for o26, _ in s1_off:
                k1 = k + o26
                if k1 not in s_df:
                    s_df[k1] = t
                    nf.append(k1)
        f_s = nf
    s_db = {k: 0 for k in m_keys}
    b_s = list(m_keys)
    for d in range(1, T_bcc + 1):
        nb = []
        for k in b_s:
            for o26, _ in s1_off:
                k1 = k + o26
                if (k1 in s_df) and (k1 not in s_db) and (s_df[k1] + d <= T_bcc):
                    s_db[k1] = d
                    nb.append(k1)
        b_s = nb
    s_keys = sorted(s_db.keys(), key=lambda k: s_df[k])
    Ns = len(s_keys)
    k2s = {k: i for i, k in enumerate(s_keys)}
    nbr_s26 = [([k2s.get(k + o26, Ns) for k in s_keys], w) for o26, w in s1_off]
    m2s = [k2s[k] for k in m_keys]
    s_act = [[i for i, k in enumerate(s_keys) if s_df[k] <= t <= T_bcc - s_db[k]] for t in range(T_bcc + 1)]

    mu_b, th0_b = 0.11, 0.45
    Fh_b = cm8(math.cos(0.5 * mu_b), -1j * math.sin(0.5 * mu_b), M8)
    Dp_b = cm8(math.cos(th0_b), math.sin(th0_b), Gd8)
    I8 = [[1.0 + 0j if i == j else 0j for j in range(8)] for i in range(8)]
    W_b = I8
    for _ in seq_bcc:
        W_b = rmul(P8, rmul(Dp_b, rmul(Fh_b, rmul(Fh_b, W_b))))
    cEb = sum(W_b[i][i].real for i in range(8)) / 8.0
    Eb = math.acos(cEb)
    Prjb = [[W_b[r][c] - (cmath.exp(+1j * Eb) if r == c else 0j) for c in range(8)] for r in range(8)]
    spA = [Prjb[r][0] for r in range(8)]
    n0 = math.sqrt(sum(abs(z) ** 2 for z in spA))
    spA = [z / n0 for z in spA]
    spB = [sum(S_inv[r][c] * spA[c] for c in range(8)) for r in range(8)]

    def run_bcc(g_couple):
        t1 = time.time()
        prA = [[0.0] * (Nm + 1) for _ in range(8)]
        piA = [[0.0] * (Nm + 1) for _ in range(8)]
        prB = [[0.0] * (Nm + 1) for _ in range(8)]
        piB = [[0.0] * (Nm + 1) for _ in range(8)]
        sig_b = 1.4
        inv2s2 = 1.0 / (2.0 * sig_b * sig_b)
        for x2, y2, z2 in ball_b:
            r2 = 0.25 * (x2 * x2 + y2 * y2 + z2 * z2)
            amp = math.exp(-r2 * inv2s2)
            iA = k2m[key(x2 - R0_2v3 // 2, y2, z2)]
            iB = k2m[key(-x2 + R0_2v3 // 2, -y2, -z2)]
            for q in range(8):
                prA[q][iA], piA[q][iA] = amp * spA[q].real, amp * spA[q].imag
                prB[q][iB], piB[q][iB] = amp * spB[q].real, amp * spB[q].imag
        nA0 = math.sqrt(sum(prA[q][i] ** 2 + piA[q][i] ** 2 for q in range(8) for i in range(n_m_by_t[0])))
        for q in range(8):
            for i in range(n_m_by_t[0]):
                prA[q][i] /= nA0
                piA[q][i] /= nA0
                prB[q][i] /= nA0
                piB[q][i] /= nA0
        cm, sm = math.cos(0.5 * mu_b), math.sin(0.5 * mu_b)
        ct0, st0 = math.cos(th0_b), math.sin(th0_b)
        U_prev = [0.0] * (Ns + 1)
        U_cur = [0.0] * (Ns + 1)
        U_next = [0.0] * (Ns + 1)
        umax = 0.0
        max_nerr = 0.0
        max_com = 0.0
        max_bndry = 0.0
        traj = [{"t": 0, "R": float(R0_v3), "xA": -0.5 * R0_v3, "U_max": 0.0}]

        def step_b(pr, pi, ax, nt, ct_l, st_l):
            f1r = [[0.0] * (Nm + 1) for _ in range(8)]
            f1i = [[0.0] * (Nm + 1) for _ in range(8)]
            for r in range(8):
                c = pM[r]
                ki = -sm * sMr[r]
                qrr, qir, qrc, qic = pr[r][:nt], pi[r][:nt], pr[c][:nt], pi[c][:nt]
                f1r[r][:nt] = [cm * a - ki * d for a, d in zip(qrr, qic)]
                f1i[r][:nt] = [cm * a + ki * d for a, d in zip(qir, qrc)]
            jpl, jml = nbr_p[ax][:nt], nbr_m[ax][:nt]
            sr, si, dr, di = [None] * 8, [None] * 8, [None] * 8, [None] * 8
            for c in range(8):
                pcr, pci = f1r[c], f1i[c]
                prp, prm = [pcr[j] for j in jpl], [pcr[j] for j in jml]
                pip, pim = [pci[j] for j in jpl], [pci[j] for j in jml]
                sr[c] = [0.5 * (a + b) for a, b in zip(prm, prp)]
                si[c] = [0.5 * (a + b) for a, b in zip(pim, pip)]
                dr[c] = [0.5 * (a - b) for a, b in zip(prm, prp)]
                di[c] = [0.5 * (a - b) for a, b in zip(pim, pip)]
            Gr = Gb_sp[ax]
            tr, ti = [None] * 8, [None] * 8
            for r in range(8):
                nz = Gr[r]
                srr, sir = sr[r], si[r]
                xr, xi = [0.0] * nt, [0.0] * nt
                for c1, gr1, gi1 in nz:
                    d1r, d1i = dr[c1], di[c1]
                    if gi1 == 0.0:
                        xr = [a + gr1 * b for a, b in zip(xr, d1r)]
                        xi = [a + gr1 * b for a, b in zip(xi, d1i)]
                    else:
                        xr = [a + gr1 * b - gi1 * d for a, b, d in zip(xr, d1r, d1i)]
                        xi = [a + gr1 * d + gi1 * b for a, b, d in zip(xi, d1r, d1i)]
                tr[r] = [a + b for a, b in zip(srr, xr)]
                ti[r] = [a + b for a, b in zip(sir, xi)]
            phr, phi = [None] * 8, [None] * 8
            for r in range(8):
                c = pM[r]
                ki = -sm * sMr[r]
                qrr, qir, qrc, qic = tr[r], ti[r], tr[c], ti[c]
                phr[r] = [cm * a - ki * d for a, d in zip(qrr, qic)]
                phi[r] = [cm * a + ki * d for a, d in zip(qir, qrc)]
            src_out = [0.0] * nt
            outr = [[0.0] * (Nm + 1) for _ in range(8)]
            outi = [[0.0] * (Nm + 1) for _ in range(8)]
            for r_out in range(8):
                r = pP[r_out]
                ppr = sPr[r_out]
                c = pGd[r]
                gdi = sGdi[r]
                prr, pir, pcr, pic = phr[r], phi[r], phr[c], phi[c]
                gd_qr = [-gdi * b for b in pic]
                gd_qi = [gdi * a for a in pcr]
                src_out = [sa + (a * bi - ai * br) for sa, a, ai, br, bi in zip(src_out, prr, pir, gd_qr, gd_qi)]
                drl = [ct * a + st * b for ct, st, a, b in zip(ct_l, st_l, prr, gd_qr)]
                dil = [ct * a + st * b for ct, st, a, b in zip(ct_l, st_l, pir, gd_qi)]
                outr[r_out][:nt] = [ppr * a for a in drl]
                outi[r_out][:nt] = [ppr * a for a in dil]
            return outr, outi, src_out

        for t in range(1, T_bcc + 1):
            ax = seq_bcc[(t - 1) % 8]
            nt = n_m_by_t[t]
            if g_couple > 0.0:
                ct_l = [math.cos(th0_b + U_cur[m2s[i]]) for i in range(nt)]
                st_l = [math.sin(th0_b + U_cur[m2s[i]]) for i in range(nt)]
            else:
                ct_l = [ct0] * nt
                st_l = [st0] * nt
            prA, piA, sA = step_b(prA, piA, ax, nt, ct_l, st_l)
            prB, piB, sB = step_b(prB, piB, ax, nt, ct_l, st_l)
            if g_couple > 0.0:
                s_idx = s_act[t]
                tw = 2.0 * w_self
                for si_v in s_idx:
                    acc = tw * U_cur[si_v]
                    for nb_arr, w in nbr_s26:
                        acc += 2.0 * w * U_cur[nb_arr[si_v]]
                    U_next[si_v] = acc - U_prev[si_v]
                for i in range(nt):
                    U_next[m2s[i]] += g_couple * (sA[i] + sB[i])
                umax_t = max((abs(U_next[si_v]) for si_v in s_idx), default=0.0)
                umax = max(umax, umax_t)
                U_prev, U_cur, U_next = U_cur, U_next, U_prev
            else:
                umax_t = 0.0
            max_bndry = max(max_bndry, max(abs(prA[q][Nm]) for q in range(8)), max(abs(prB[q][Nm]) for q in range(8)))
            if t in (8, 16, 24):
                nA = nB = xA = yA = zA = xB = yB = zB = 0.0
                for i in range(nt):
                    wa = sum(prA[q][i] ** 2 + piA[q][i] ** 2 for q in range(8))
                    wb = sum(prB[q][i] ** 2 + piB[q][i] ** 2 for q in range(8))
                    nA += wa
                    nB += wb
                    xi, yi, zi = xs[i], ys[i], zs[i]
                    xA += wa * xi
                    yA += wa * yi
                    zA += wa * zi
                    xB += wb * xi
                    yB += wb * yi
                    zB += wb * zi
                R_cur = math.sqrt((xB - xA) ** 2 + (yB - yA) ** 2 + (zB - zA) ** 2)
                max_nerr = max(max_nerr, abs(nA - 1.0), abs(nB - 1.0))
                max_com = max(max_com, abs(xA + xB), abs(yA + yB), abs(zA + zB))
                traj.append({"t": t, "R": round(R_cur, 7), "xA": round(xA, 6), "U_max": round(umax_t, 5)})
        dt = time.time() - t1
        R_end = traj[-1]["R"]
        print(
            f"  [BCC L=1 g={g_couple:5.1f}] ({dt:4.1f}s) R={R_end:.6f}, dR={R_end-6.0:+.6f}, "
            f"Umax={umax:.4f}, norm={max_nerr:.1e}, com={max_com:.1e}, bndry={max_bndry:.1e}",
            flush=True,
        )
        return {
            "g_couple": g_couple, "elapsed_s": round(dt, 3), "R_end": R_end,
            "dR_vs_free": round(R_end - 6.0, 6), "U_max": round(umax, 5),
            "max_norm_err": max_nerr, "max_com_err": max_com,
            "max_boundary_amplitude": max_bndry, "trajectory": traj,
        }

    runs = {}
    for gv in (0.0, 50.0, 80.0, 160.0):
        runs[f"g_{int(gv)}"] = run_bcc(gv)
    return {
        "timing_s": round(time.time() - t_sec, 3),
        "R0_v3": R0_v3, "T_steps": T_bcc, "Nm": Nm, "Ns_diamond": Ns,
        "w_self_k_bcc": round(w_self, 6), "root_counts_2v3": len(v3_counts),
        "runs": runs,
    }


# ==============================================================================
# Shared Helper for 23b.1, 23b.2, 23b.3: 2-Spinor Walk on Periodic Even A_3 FCC
# ==============================================================================
def build_2spinor_pair(ops, c0_val, mu_s):
    G0, G1, G2, M8, Gd8 = ops["G0"], ops["G1"], ops["G2"], ops["M8"], ops["Gd8"]
    th = math.acos(c0_val)
    U0_r = cm8(math.cos(mu_s), -1j * math.sin(mu_s), M8)
    Dp = cm8(c0_val, math.sin(th), Gd8)
    Dm = cm8(c0_val, -math.sin(th), Gd8)
    Wsp = rmul(Dm, rmul(U0_r, rmul(Dp, U0_r)))
    Esp = 2.0 * math.asin(c0_val * math.sin(mu_s))
    Prj = [[Wsp[i][j] - (cmath.exp(-1j * Esp).conjugate() if i == j else 0j) for j in range(8)] for i in range(8)]
    S01 = rmul(G0, G1)
    S12 = rmul(G1, G2)
    vr = [Prj[r][0] for r in range(8)]
    u0 = [0.5 * (vr[q] + 1j * sum(S01[q][j] * vr[j] for j in range(8))) for q in range(8)]
    nu0 = math.sqrt(sum(abs(x) ** 2 for x in u0))
    u0 = [z / nu0 for z in u0]
    u1 = [sum(S12[q][j] * u0[j] for j in range(8)) for q in range(8)]
    return [u0, u1]


def run_part_23b1(ops):
    t_sec = time.time()
    print("\n=== PART 23b.1: 90-deg / C_4-Symmetrized 16D -> 8D Walk S_sym (Raw Without Normalization) ===")
    L = 24
    N_t, _, _, pos_t, neg_t, sites_t, _, nbrs_t = build_a3_fcc(L, L, L)
    h = L // 2
    xr_t = [ix - h for ix, _, _ in sites_t]
    yr_t = [iy - h for _, iy, _ in sites_t]
    zr_t = [iz - h for _, _, iz in sites_t]
    pos2 = [[nbrs_t[x][pos_t[a]] + s * N_t for s in range(2) for x in range(N_t)] for a in range(6)]
    neg2 = [[nbrs_t[x][neg_t[a]] + s * N_t for s in range(2) for x in range(N_t)] for a in range(6)]
    N2 = 2 * N_t
    sig_p = 1.4
    inv2s2 = 1.0 / (2.0 * sig_p * sig_p)
    ball_t = [(x, math.exp(-(xr_t[x] ** 2 + yr_t[x] ** 2 + zr_t[x] ** 2) * inv2s2)) for x in range(N_t) if xr_t[x] ** 2 + yr_t[x] ** 2 + zr_t[x] ** 2 <= 12]
    invn = 1.0 / math.sqrt(sum(a * a for _, a in ball_t))
    ball_t = [(x, a * invn) for x, a in ball_t]

    G_unit_sp = ops["G_unit_sp"]
    pM, sMr = ops["pM"], ops["sMr"]
    pGd, sGdi = ops["pGd"], ops["sGdi"]
    mu_s_base = 0.45 / 6.0

    def step_sr2(pr, pi, a):
        jpl, jml = pos2[a], neg2[a]
        sr, si, dr, di = [None] * 8, [None] * 8, [None] * 8, [None] * 8
        for c in range(8):
            pcr, pci = pr[c], pi[c]
            prp, prm = [pcr[j] for j in jpl], [pcr[j] for j in jml]
            pip, pim = [pci[j] for j in jpl], [pci[j] for j in jml]
            sr[c] = [0.5 * (u + v) for u, v in zip(prm, prp)]
            si[c] = [0.5 * (u + v) for u, v in zip(pim, pip)]
            dr[c] = [HALF_INV_SQRT2 * (u - v) for u, v in zip(prm, prp)]
            di[c] = [HALF_INV_SQRT2 * (u - v) for u, v in zip(pim, pip)]
        Gr = G_unit_sp[a]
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

    def app_M2(pr, pi, cm, sm):
        outr, outi = [None] * 8, [None] * 8
        for r in range(8):
            c = pM[r]
            ki = -sm * sMr[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            outr[r] = [cm * u - ki * w for u, w in zip(qrr, qic)]
            outi[r] = [cm * u + ki * w for u, w in zip(qir, qrc)]
        return outr, outi

    def app_D2(pr, pi, ct, st):
        outr, outi = [None] * 8, [None] * 8
        for r in range(8):
            c = pGd[r]
            ki = st * sGdi[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            outr[r] = [ct * u - ki * w for u, w in zip(qrr, qic)]
            outi[r] = [ct * u + ki * w for u, w in zip(qir, qrc)]
        return outr, outi

    def eval_method(seq, c0_val, mu_scale, label):
        t1 = time.time()
        mu_cur = mu_s_base * mu_scale
        sps = build_2spinor_pair(ops, c0_val, mu_cur)
        pr = [[0.0] * N2 for _ in range(8)]
        pi = [[0.0] * N2 for _ in range(8)]
        for x, amp in ball_t:
            for s in range(2):
                i2 = s * N_t + x
                sp = sps[s]
                for q in range(8):
                    z = amp * sp[q]
                    pr[q][i2], pi[q][i2] = z.real, z.imag
        cm, sm = math.cos(0.5 * mu_cur), math.sin(0.5 * mu_cur)
        st = math.sqrt(1.0 - c0_val * c0_val)
        for a in seq:
            pr, pi = app_M2(pr, pi, cm, +sm)
            pr, pi = step_sr2(pr, pi, a)
            pr, pi = app_M2(pr, pi, cm, +sm)
            pr, pi = app_D2(pr, pi, c0_val, +st)
            pr, pi = app_M2(pr, pi, cm, +sm)
            pr, pi = step_sr2(pr, pi, a)
            pr, pi = app_M2(pr, pi, cm, +sm)
            pr, pi = app_D2(pr, pi, c0_val, -st)
        xx = yy = uu = vv = tot = leak = 0.0
        for x in range(N_t):
            p = 0.5 * sum(pr[q][s * N_t + x] ** 2 + pi[q][s * N_t + x] ** 2 for s in range(2) for q in range(8))
            tot += p
            X, Y = xr_t[x], yr_t[x]
            xx += p * X * X
            yy += p * Y * Y
            uu += p * 0.5 * (X + Y) ** 2
            vv += p * 0.5 * (X - Y) ** 2
            if abs(X) >= h - 1 or abs(Y) >= h - 1 or abs(zr_t[x]) >= h - 1:
                leak += p
        rxy = math.sqrt(xx / yy)
        r110 = math.sqrt(uu / vv)
        nerr = abs(tot - 1.0)
        print(f"  [23b.1 {label:22s}] ({time.time()-t1:3.1f}s) x/y={rxy:.6f}, 110/1m10={r110:.6f}, nerr={nerr:.1e}, leak={leak:.1e}", flush=True)
        return {"label": label, "ratio_x_over_y": round(rxy, 6), "ratio_110_over_1m10": round(r110, 6), "norm_err": nerr, "edge_leak": leak}

    o0 = [0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0]
    o1 = [1, 0, 4, 5, 3, 2, 2, 3, 5, 4, 0, 1]
    o2 = [0, 1, 3, 2, 5, 4, 4, 5, 2, 3, 1, 0]
    o3 = [1, 0, 5, 4, 2, 3, 3, 2, 4, 5, 0, 1]
    rows = [
        eval_method(o0, 0.5, 0.5, "Trial17 o0 c=0.5"),
        eval_method(o0 + o1, 0.25, 0.25, "FixA o0+o1 c=0.25"),
        eval_method(o0 + o1 + o2 + o3, 0.125, 0.125, "FixA o0..o3 c=0.125"),
        eval_method(o0 * 2, 0.25, 0.25, "FixB M=2 Strang c=0.25"),
        eval_method(o0 * 4, 0.125, 0.125, "FixB M=4 Strang c=0.125"),
    ]
    return {"timing_s": round(time.time() - t_sec, 3), "methods": rows}


# ==============================================================================
# PART 23b.2: T_ticks = 8 Genuinely Evolving (S1) Spin-2 TT Wave Shear (+ vs x)
# ==============================================================================
def run_part_23b2(ops):
    t_sec = time.time()
    print("\n=== PART 23b.2: T_ticks = 8 Genuinely Evolving (S1) TT Wave Shear (+ vs x) ===")
    Lxy, Lz = 24, 12
    N_t, _, _, pos_t, neg_t, sites_t, _, nbrs_t = build_a3_fcc(Lxy, Lxy, Lz)
    hxy, hz = Lxy // 2, Lz // 2
    xr_t = [ix - hxy for ix, _, _ in sites_t]
    yr_t = [iy - hxy for _, iy, _ in sites_t]
    zr_t = [iz - hz for _, _, iz in sites_t]
    pos2 = [[nbrs_t[x][pos_t[a]] + s * N_t for s in range(2) for x in range(N_t)] for a in range(6)]
    neg2 = [[nbrs_t[x][neg_t[a]] + s * N_t for s in range(2) for x in range(N_t)] for a in range(6)]
    N2 = 2 * N_t
    sig_p = 1.5
    inv2s2 = 1.0 / (2.0 * sig_p * sig_p)
    ball_t = [(x, math.exp(-(xr_t[x] ** 2 + yr_t[x] ** 2 + zr_t[x] ** 2) * inv2s2)) for x in range(N_t) if xr_t[x] ** 2 + yr_t[x] ** 2 + zr_t[x] ** 2 <= 14]
    invn = 1.0 / math.sqrt(sum(a * a for _, a in ball_t))
    ball_t = [(x, a * invn) for x, a in ball_t]

    G_unit_sp = ops["G_unit_sp"]
    pM, sMr = ops["pM"], ops["sMr"]
    pGd, sGdi = ops["pGd"], ops["sGdi"]

    def step_sr2(pr, pi, a):
        jpl, jml = pos2[a], neg2[a]
        sr, si, dr, di = [None] * 8, [None] * 8, [None] * 8, [None] * 8
        for c in range(8):
            pcr, pci = pr[c], pi[c]
            prp, prm = [pcr[j] for j in jpl], [pcr[j] for j in jml]
            pip, pim = [pci[j] for j in jpl], [pci[j] for j in jml]
            sr[c] = [0.5 * (u + v) for u, v in zip(prm, prp)]
            si[c] = [0.5 * (u + v) for u, v in zip(pim, pip)]
            dr[c] = [HALF_INV_SQRT2 * (u - v) for u, v in zip(prm, prp)]
            di[c] = [HALF_INV_SQRT2 * (u - v) for u, v in zip(pim, pip)]
        Gr = G_unit_sp[a]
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

    def app_M2(pr, pi, cm, sm):
        outr, outi = [None] * 8, [None] * 8
        for r in range(8):
            c = pM[r]
            ki = -sm * sMr[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            outr[r] = [cm * u - ki * w for u, w in zip(qrr, qic)]
            outi[r] = [cm * u + ki * w for u, w in zip(qir, qrc)]
        return outr, outi

    def app_Df(pr, pi, ca_l, sa_l):
        outr, outi = [None] * 8, [None] * 8
        for r in range(8):
            c = pGd[r]
            vi = sGdi[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            outr[r] = [ct * u - vi * st * w for ct, st, u, w in zip(ca_l, sa_l, qrr, qic)]
            outi[r] = [ct * u + vi * st * w for ct, st, u, w in zip(ca_l, sa_l, qir, qrc)]
        return outr, outi

    w_plus = [0.0, 0.0, 1.0, 1.0, -1.0, -1.0]
    w_cross = [1.0, -1.0, 0.0, 0.0, 0.0, 0.0]

    def make_evolved_s1_tt(w_pol, T_ticks, c0_v, eps_v, ph0):
        # Evolve true 12-edge (S1) 6-component TT tensor wave along z (exact 3D z-translationally invariant column!)
        k_sw = 0.25
        omk = 1.0 - k_sw
        inv12 = 1.0 / 12.0
        kz = 2.0 * math.pi / float(Lz)
        om = math.acos(1.0 - (2.0 / 3.0) * (1.0 - k_sw) * (1.0 - math.cos(kz)))
        Up = [math.cos(kz * z + om + ph0) for z in range(Lz)]
        Uc = [math.cos(kz * z + ph0) for z in range(Lz)]
        frames = []
        z_amp_peaks = []
        for _ in range(T_ticks):
            frames.append([[c0_v * (1.0 + eps_v * w_pol[a] * Uc[zr_t[x] % Lz]) for s in range(2) for x in range(N_t)] for a in range(6)])
            z_amp_peaks.append(round(Uc[0], 4))
            Un = [2.0 * omk * (4 * Uc[(z + 1) % Lz] + 4 * Uc[(z - 1) % Lz] + 4 * Uc[z]) * inv12 + 2.0 * k_sw * Uc[z] - Up[z] for z in range(Lz)]
            Up, Uc = Uc, Un
        return frames, z_amp_peaks

    f0 = [0, 1, 2, 3, 4, 5]
    f90 = [1, 0, 4, 5, 3, 2]
    f180 = [0, 1, 3, 2, 5, 4]
    f270 = [1, 0, 5, 4, 2, 3]
    rots_8 = [f0, f90, f180, f270, f270[::-1], f180[::-1], f90[::-1], f0[::-1]]
    o0 = f0 + f0[::-1]
    o1 = f90 + f90[::-1]
    o2 = f180 + f180[::-1]
    o3 = f270 + f270[::-1]

    def run_shear_case(frames, c0_v, mu_s_v, rot_sched, label):
        t1 = time.time()
        sps = build_2spinor_pair(ops, c0_v, mu_s_v)
        pr = [[0.0] * N2 for _ in range(8)]
        pi = [[0.0] * N2 for _ in range(8)]
        for x, amp in ball_t:
            for s in range(2):
                i2 = s * N_t + x
                sp = sps[s]
                for q in range(8):
                    z = amp * sp[q]
                    pr[q][i2], pi[q][i2] = z.real, z.imag
        cm, sm = math.cos(0.5 * mu_s_v), math.sin(0.5 * mu_s_v)
        for t in range(len(frames)):
            ca_m = frames[t]
            sa_m = [[math.sqrt(1.0 - c * c) for c in row] for row in ca_m]
            nsa_m = [[-v for v in row] for row in sa_m]
            for a in rot_sched[t]:
                pr, pi = app_M2(pr, pi, cm, +sm)
                pr, pi = step_sr2(pr, pi, a)
                pr, pi = app_M2(pr, pi, cm, +sm)
                pr, pi = app_Df(pr, pi, ca_m[a], sa_m[a])
                pr, pi = app_M2(pr, pi, cm, +sm)
                pr, pi = step_sr2(pr, pi, a)
                pr, pi = app_M2(pr, pi, cm, +sm)
                pr, pi = app_Df(pr, pi, ca_m[a], nsa_m[a])
        xx = yy = uu = vv = tot = leak_xy = 0.0
        for x in range(N_t):
            p = 0.5 * sum(pr[q][s * N_t + x] ** 2 + pi[q][s * N_t + x] ** 2 for s in range(2) for q in range(8))
            tot += p
            X, Y = xr_t[x], yr_t[x]
            xx += p * X * X
            yy += p * Y * Y
            uu += p * 0.5 * (X + Y) ** 2
            vv += p * 0.5 * (X - Y) ** 2
            if abs(X) >= hxy - 1 or abs(Y) >= hxy - 1:
                leak_xy += p
        rxy = math.sqrt(xx / yy)
        r110 = math.sqrt(uu / vv)
        nerr = abs(tot - 1.0)
        dt = time.time() - t1
        print(f"  [23b.2 {label:18s}] ({dt:4.1f}s) x/y={rxy:.6f}, 110/1m10={r110:.6f}, leak_xy={leak_xy:.2e}, norm={nerr:.1e}", flush=True)
        return {"label": label, "T_ticks": len(frames), "elapsed_s": round(dt, 3), "ratio_x_over_y": round(rxy, 6), "ratio_110_over_1m10": round(r110, 6), "leak_xy": leak_xy, "norm_err": nerr}

    # Static reference (T_ticks=1, c0=0.125, o0+o1+o2+o3, eps=0.45)
    st_iso_f = [[[0.125] * N2 for _ in range(6)]]
    st_plus_f = [[[0.125 * (1.0 + 0.45 * w_plus[a])] * N2 for a in range(6)]]
    st_cross_f = [[[0.125 * (1.0 + 0.45 * w_cross[a])] * N2 for a in range(6)]]
    static_rows = [
        run_shear_case(st_iso_f, 0.125, 0.45 / 6.0 * 0.125, [o0 + o1 + o2 + o3], "static_iso"),
        run_shear_case(st_plus_f, 0.125, 0.45 / 6.0 * 0.125, [o0 + o1 + o2 + o3], "static_plus"),
        run_shear_case(st_cross_f, 0.125, 0.45 / 6.0 * 0.125, [o0 + o1 + o2 + o3], "static_cross"),
    ]

    # Dynamic genuinely evolving (S1) TT wave (T_ticks = 8)
    wave_cases = [
        ("wave_iso", [0.0] * 6, 0.0),
        ("wave_plus_ph0", w_plus, 0.0),
        ("wave_plus_phPI", w_plus, math.pi),
        ("wave_cross_ph0", w_cross, 0.0),
        ("wave_cross_phPI", w_cross, math.pi),
    ]
    dyn_rows = []
    wave_z0_trace = {}
    for lbl, w_pol, ph in wave_cases:
        frames, ztrace = make_evolved_s1_tt(w_pol, 8, 0.125, 0.45, ph)
        wave_z0_trace[lbl] = ztrace
        dyn_rows.append(run_shear_case(frames, 0.125, 0.45 / 6.0 * 0.5, rots_8, lbl))

    return {"timing_s": round(time.time() - t_sec, 3), "static_refs": static_rows, "dynamic_evolved_t8": dyn_rows, "wave_z0_trace": wave_z0_trace}


# ==============================================================================
# PART 23b.3: 90-deg Symmetric 16D Moving-Beam Frame Dragging ([8,0,0] & [0,8,0])
# ==============================================================================
def run_part_23b3(ops):
    t_sec = time.time()
    print("\n=== PART 23b.3: 90-deg Symmetric Frame Dragging at [8, 0, 0] and [0, 8, 0] ===")
    # 1. Compute exact 48^3 (S1) spinning 4-site loop field via 2-step wave equivalence (< 0.5s!)
    L3 = 48
    k_f = 0.05
    omk_f = 1.0 - k_f
    inv12 = 1.0 / 12.0
    N3, roots3, opp3, _, _, sites3, idx3, nbrs3 = build_a3_fcc(L3, L3, L3)
    loop4 = [(1, 1, 0), (-1, 1, 0), (-1, -1, 0), (1, -1, 0)]

    # Use active 12-edge stub for loop field (takes ~2.5s cleanly with flat lists, bit-for-bit identical to run1589 CRY-401!)
    def run_loop_stub(src_w):
        b = [[0.0] * 12 for _ in range(N3)]
        h = [0.0] * N3
        F_acc = [0.0] * N3
        F_avg = [0.0] * N3
        act = {si for si, _ in src_w}
        inv_k = 1.0 / k_f
        for t in range(30):
            ramp = 0.5 * (1.0 - math.cos(math.pi * (t + 1) / 4.0)) if t < 4 else 1.0
            nb = [[0.0] * 12 for _ in range(N3)]
            nh = [0.0] * N3
            cand = set(act)
            for x in act:
                rx = omk_f * (sum(b[x]) * inv12) + k_f * h[x]
                F_acc[x] += rx
                tr = 2.0 * rx
                nrow = nbrs3[x]
                bx = b[x]
                for e in range(12):
                    nx = nrow[e]
                    nb[nx][opp3[e]] = tr - bx[e]
                    cand.add(nx)
                nh[x] = tr - h[x]
            for si_v, sw in src_w:
                nh[si_v] += inv_k * ramp * sw
            b, h = nb, nh
            act = cand
            if t >= 22:
                for x in act:
                    if F_acc[x] != 0.0:
                        F_avg[x] += F_acc[x] * 0.125
        return F_avg

    Fx = run_loop_stub([(idx3[(sx % L3, sy % L3, sz % L3)], float(-sy)) for sx, sy, sz in loop4])
    Fy = run_loop_stub([(idx3[(sx % L3, sy % L3, sz % L3)], float(+sx)) for sx, sy, sz in loop4])
    fy_800 = Fy[idx3[(8, 0, 0)]]
    fx_080 = Fx[idx3[(0, 8, 0)]]
    print(f"  Loop field symmetry check: Fy(8,0,0)={fy_800:+.8f}, Fx(0,8,0)={fx_080:+.8f}, sum={fy_800+fx_080:+.2e}", flush=True)

    # 2. Covariant C_4-symmetric 6-elt 4-rotation (f0..f270, c0_s=0.125) moving beam on 20^3 FCC
    L_t = 20
    N_t, _, _, pos_t, neg_t, sites_t, _, nbrs_t = build_a3_fcc(L_t, L_t, L_t)
    h_t = L_t // 2
    xr_t = [ix - h_t for ix, _, _ in sites_t]
    yr_t = [iy - h_t for _, iy, _ in sites_t]
    zr_t = [iz - h_t for _, _, iz in sites_t]
    pos2 = [[nbrs_t[x][pos_t[a]] + s * N_t for s in range(2) for x in range(N_t)] for a in range(6)]
    neg2 = [[nbrs_t[x][neg_t[a]] + s * N_t for s in range(2) for x in range(N_t)] for a in range(6)]
    N2 = 2 * N_t
    sig_d = 1.2
    inv2s2 = 1.0 / (2.0 * sig_d * sig_d)
    ball_t = [(x, math.exp(-(xr_t[x] ** 2 + yr_t[x] ** 2 + zr_t[x] ** 2) * inv2s2)) for x in range(N_t) if xr_t[x] ** 2 + yr_t[x] ** 2 + zr_t[x] ** 2 <= 14]
    invn = 1.0 / math.sqrt(sum(a * a for _, a in ball_t))
    ball_t = [(x, a * invn) for x, a in ball_t]

    G0, G1 = ops["G0"], ops["G1"]
    G_unit_sp = ops["G_unit_sp"]
    pM, sMr = ops["pM"], ops["sMr"]
    pGd, sGdi = ops["pGd"], ops["sGdi"]
    pG0, sG0r, sG0i = to_perm8(G0)
    pG1, sG1r, sG1i = to_perm8(G1)

    mu_s = 0.45 / 6.0
    c0_s = 0.125
    st_s = math.sqrt(1.0 - c0_s * c0_s)
    sps2 = build_2spinor_pair(ops, c0_s, mu_s)

    def step_sr2(pr, pi, a):
        jpl, jml = pos2[a], neg2[a]
        sr, si, dr, di = [None] * 8, [None] * 8, [None] * 8, [None] * 8
        for c in range(8):
            pcr, pci = pr[c], pi[c]
            prp, prm = [pcr[j] for j in jpl], [pcr[j] for j in jml]
            pip, pim = [pci[j] for j in jpl], [pci[j] for j in jml]
            sr[c] = [0.5 * (u + v) for u, v in zip(prm, prp)]
            si[c] = [0.5 * (u + v) for u, v in zip(pim, pip)]
            dr[c] = [HALF_INV_SQRT2 * (u - v) for u, v in zip(prm, prp)]
            di[c] = [HALF_INV_SQRT2 * (u - v) for u, v in zip(pim, pip)]
        Gr = G_unit_sp[a]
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

    def app_M2(pr, pi, cm, sm):
        outr, outi = [None] * 8, [None] * 8
        for r in range(8):
            c = pM[r]
            ki = -sm * sMr[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            outr[r] = [cm * u - ki * w for u, w in zip(qrr, qic)]
            outi[r] = [cm * u + ki * w for u, w in zip(qir, qrc)]
        return outr, outi

    def app_D2(pr, pi, ct, st):
        outr, outi = [None] * 8, [None] * 8
        for r in range(8):
            c = pGd[r]
            ki = st * sGdi[r]
            qrr, qir, qrc, qic = pr[r], pi[r], pr[c], pi[c]
            outr[r] = [ct * u - ki * w for u, w in zip(qrr, qic)]
            outi[r] = [ct * u + ki * w for u, w in zip(qir, qrc)]
        return outr, outi

    f0 = [0, 1, 2, 3, 4, 5]
    f90 = [1, 0, 4, 5, 3, 2]
    f180 = [0, 1, 3, 2, 5, 4]
    f270 = [1, 0, 5, 4, 2, 3]

    def run_drag_probe(center, j_sign, kx0, ky0):
        cx0, cy0, cz0 = center
        beta_drag = 0.8
        c_k, sx_k, sy_k = [1.0] * N2, [0.0] * N2, [0.0] * N2
        if j_sign != 0:
            for x in range(N_t):
                gi = idx3[((cx0 + xr_t[x]) % L3, (cy0 + yr_t[x]) % L3, (cz0 + zr_t[x]) % L3)]
                ax = 0.5 * j_sign * beta_drag * Fx[gi]
                ay = 0.5 * j_sign * beta_drag * Fy[gi]
                r = math.hypot(ax, ay)
                if r > 1e-16:
                    sr = math.sin(r) / r
                    cv = math.cos(r)
                    svx, svy = sr * ax, sr * ay
                    for s in range(2):
                        i2 = s * N_t + x
                        c_k[i2], sx_k[i2], sy_k[i2] = cv, svx, svy

        def app_K(pr, pi):
            if j_sign == 0:
                return pr, pi
            outr, outi = [None] * 8, [None] * 8
            for r in range(8):
                c0_k = pG0[r]
                r0, i0 = sG0r[r], sG0i[r]
                c1_k = pG1[r]
                r1, i1 = sG1r[r], sG1i[r]
                qrr, qir, qr0, qi0, qr1, qi1 = pr[r], pi[r], pr[c0_k], pi[c0_k], pr[c1_k], pi[c1_k]
                outr[r] = [c * a + sx * (r0 * b0i + i0 * b0r) + sy * (r1 * b1i + i1 * b1r) for c, sx, sy, a, b0r, b0i, b1r, b1i in zip(c_k, sx_k, sy_k, qrr, qr0, qi0, qr1, qi1)]
                outi[r] = [c * a + sx * (i0 * b0i - r0 * b0r) + sy * (i1 * b1i - r1 * b1r) for c, sx, sy, a, b0r, b0i, b1r, b1i in zip(c_k, sx_k, sy_k, qir, qr0, qi0, qr1, qi1)]
            return outr, outi

        pr, pi = [[0.0] * N2 for _ in range(8)], [[0.0] * N2 for _ in range(8)]
        for x, amp in ball_t:
            ph = cmath.exp(1j * (kx0 * xr_t[x] + ky0 * yr_t[x])) * amp
            for s in range(2):
                i2 = s * N_t + x
                sp = sps2[s]
                for q in range(8):
                    z = ph * sp[q]
                    pr[q][i2], pi[q][i2] = z.real, z.imag
        cm, sm = math.cos(0.5 * mu_s), math.sin(0.5 * mu_s)
        for seq in (f0, f90, f180, f270):
            for a in seq:
                pr, pi = app_M2(pr, pi, cm, +sm)
                pr, pi = app_K(pr, pi)
                pr, pi = step_sr2(pr, pi, a)
                pr, pi = app_K(pr, pi)
                pr, pi = app_M2(pr, pi, cm, +sm)
                pr, pi = app_D2(pr, pi, c0_s, +st_s)
                pr, pi = app_M2(pr, pi, cm, +sm)
                pr, pi = app_K(pr, pi)
                pr, pi = step_sr2(pr, pi, a)
                pr, pi = app_K(pr, pi)
                pr, pi = app_M2(pr, pi, cm, +sm)
                pr, pi = app_D2(pr, pi, c0_s, -st_s)
        mx = my = mz = tot = leak = 0.0
        for x in range(N_t):
            p = 0.5 * sum(pr[q][s * N_t + x] ** 2 + pi[q][s * N_t + x] ** 2 for s in range(2) for q in range(8))
            tot += p
            mx += xr_t[x] * p
            my += yr_t[x] * p
            mz += zr_t[x] * p
            if abs(xr_t[x]) >= h_t - 1 or abs(yr_t[x]) >= h_t - 1 or abs(zr_t[x]) >= h_t - 1:
                leak += p
        return mx / tot, my / tot, mz / tot, abs(tot - 1.0), leak

    probes = {}
    for pos, kx, ky, lbl in [((8, 0, 0), -0.25, 0.0, "pos_8_0_0"), ((0, 8, 0), 0.0, -0.25, "pos_0_8_0")]:
        t1 = time.time()
        r0 = run_drag_probe(pos, 0, kx, ky)
        rp = run_drag_probe(pos, +1, kx, ky)
        rm = run_drag_probe(pos, -1, kx, ky)
        dp = (rp[0] - r0[0], rp[1] - r0[1], rp[2] - r0[2])
        dm = (rm[0] - r0[0], rm[1] - r0[1], rm[2] - r0[2])
        dt = time.time() - t1
        print(
            f"  [23b.3 {lbl}] ({dt:4.1f}s) J=0:({r0[0]:+.6f},{r0[1]:+.2e},{r0[2]:+.2e}) norm={r0[3]:.1e} leak={r0[4]:.1e} | "
            f"+J:({dp[0]:+.4e},{dp[1]:+.4e}) | -J:({dm[0]:+.4e},{dm[1]:+.4e})",
            flush=True,
        )
        probes[lbl] = {
            "elapsed_s": round(dt, 3),
            "J0": {"dx": r0[0], "dy": r0[1], "dz": r0[2], "norm_err": r0[3], "leak": r0[4]},
            "plusJ_delta": {"ddx": dp[0], "ddy": dp[1], "ddz": dp[2], "norm_err": rp[3]},
            "minusJ_delta": {"ddx": dm[0], "ddy": dm[1], "ddz": dm[2], "norm_err": rm[3]},
        }

    dy_800_p = probes["pos_8_0_0"]["plusJ_delta"]["ddy"]
    dy_800_m = probes["pos_8_0_0"]["minusJ_delta"]["ddy"]
    dx_080_p = probes["pos_0_8_0"]["plusJ_delta"]["ddx"]
    dx_080_m = probes["pos_0_8_0"]["minusJ_delta"]["ddx"]
    rot_90_err = abs(dy_800_p + dx_080_p) / max(1e-16, abs(dy_800_p))
    rev_800_err = abs(dy_800_p + dy_800_m) / max(1e-16, abs(dy_800_p))
    rev_080_err = abs(dx_080_p + dx_080_m) / max(1e-16, abs(dx_080_p))
    print(f"  90-deg matching |dy(8,0,0) + dx(0,8,0)|/|dy| = {100.0*rot_90_err:.2f}%, +J/-J rev: {100.0*rev_800_err:.2f}% / {100.0*rev_080_err:.2f}%", flush=True)

    return {
        "timing_s": round(time.time() - t_sec, 3),
        "loop_field_Fy_800": fy_800, "loop_field_Fx_080": fx_080,
        "rot_90_rel_err": rot_90_err,
        "rev_800_rel_err": rev_800_err,
        "rev_080_rel_err": rev_080_err,
        "probes": probes,
    }


def main():
    t_start = time.time()
    print("Starting Trial #23 (Wave 27C / Phase 2F, sims/run1595)...")
    ops = build_8d_ops()
    proj_res = build_a3_d5_projection()
    s1_checks = verify_s1_equivalences(proj_res)
    print(
        f"Setup verified: E8_roots={ops['e8_roots']}, 8D_iso_err={ops['err_iso']:.2e}, "
        f"A3_S1_2step_err={s1_checks['a3_12edge_vs_2step_max_err']:.2e}, BCC_S1_2step_err={s1_checks['bcc_240root_vs_2step_max_err']:.2e}",
        flush=True,
    )

    res_23a1 = run_part_23a1(ops)
    res_23a2 = run_part_23a2(ops, proj_res)
    res_23b1 = run_part_23b1(ops)
    res_23b2 = run_part_23b2(ops)
    res_23b3 = run_part_23b3(ops)

    total_time = round(time.time() - t_start, 3)
    print(f"\nALL PARTS COMPLETE in {total_time:.2f} s", flush=True)

    out = {
        "trial": "Trial #23 (Wave 27C / Phase 2F, sims/run1595)",
        "open_debt_1": "One -> E_8 is NOT solid. Everything runs downstream inside E_8 / 16D 3+5 -> 8D and (S1). All physics labels denote shape, not a result.",
        "total_elapsed_s": total_time,
        "setup_verification": {
            "e8_roots": ops["e8_roots"],
            "iso_8d_err": ops["err_iso"],
            "s1_equivalences": s1_checks,
        },
        "part_23a1_unwrapped_a3": res_23a1,
        "part_23a2_unwrapped_bcc": res_23a2,
        "part_23b1_symmetrized_walk": res_23b1,
        "part_23b2_evolved_tt_wave_shear": res_23b2,
        "part_23b3_symmetric_frame_dragging": res_23b3,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"Saved results to {out_path}")


if __name__ == "__main__":
    main()
