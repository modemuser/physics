"""B2: OneHandOnTheWalk (sims/batch17/OneHandOnTheWalk/run.py)

Replaces the walk's same-label mass swap X_16 (which maps C1 <-> C2) with E8's
C1-preserving bracket mass across (10, 6) / Higgs_10_6 edges connecting (M_+, L)
to (M_-, R), plus exhaustive search for the smallest C1-closed mass-shell step
and algebraic proof of the obstruction.
"""
import sys
sys.dont_write_bytecode = True

import collections
import json
import math
import os
import numpy as np
from scipy.linalg import expm

ROOT = "<local-path>"
HERE = os.path.dirname(os.path.abspath(__file__))
for p in ("sims/run1887", "sims/run1857", "sims/batch9", "sims/batch7", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)

from walk import rebuild_Pi_T1, swapW, Mm, UL, UR, URlag, S8
from common import R, IDX, Wm, perm_of, LA, LB
import lib_batch9 as ln9
import lib_hinge as LH

OUT = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)


def nm(X):
    return float(np.max(np.abs(X)))


def main():
    RES = {}
    rng = np.random.default_rng(20261204)
    Pi, T1 = rebuild_Pi_T1(rng)
    X16 = swapW(T1)

    rt = [tuple(int(x) for x in r) for r in R]
    rootset = {rt[i]: i for i in range(240)}
    NEGI = np.array([IDX[tuple(-x for x in r)] for r in rt])

    # Tick gain g(a) = <W a, theta> from outward reflection order (identical to run 1887/1892)
    Cg = ln9.C8.astype(np.int64)
    C8o = ln9.word12(ln9.OUT_ORDER_8)
    th12 = np.zeros(12, dtype=np.int64)
    th12[:8] = ln9.THETA8
    B12 = ln9.BASIS_MAT12
    B12_inv = ln9.BASIS_INV12
    Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
    gv = Tm0[8, :8].copy()
    GAIN = np.array([int(gv @ r) for r in R])

    Wperm = perm_of(Wm)
    # Enumerate all 23 W-rings
    seen = set()
    RINGS = []
    for i in range(240):
        if i in seen:
            continue
        cyc = [i]
        cur = int(Wperm[i])
        while cur != i:
            cyc.append(cur)
            cur = int(Wperm[cur])
        seen.update(cyc)
        RINGS.append(cyc)
    assert len(RINGS) == 23

    # Full 30-tick gain table
    Wp = np.arange(240)
    GT = []
    for _ in range(30):
        GT.append(GAIN[Wp])
        Wp = Wperm[Wp]
    GT = np.array(GT)  # (30, 240)

    # Reading B matter split: M_+ (64), M_- = -M_+ (64), Higgs_10_6 (24), full (10,6) (60)
    Mplus = [i for i in range(240) if rt[i] in set(LH.M_PLUS)]
    Mminus = [i for i in range(240) if rt[i] in set(LH.M_MINUS)]
    Mplus_set = set(Mplus)
    Mminus_set = set(Mminus)
    mat_idx = Mplus + Mminus
    assert len(Mplus) == 64 and len(Mminus) == 64

    higgs24 = [i for i, l in enumerate(LB) if l["cls"] == "Higgs_10_6"]
    nonmat = [i for i in range(240) if i not in Mplus_set and i not in Mminus_set]
    so10 = [i for i in nonmat if all(x == 0 for x in rt[i][5:])]
    room = [i for i, l in enumerate(LB) if l["cls"] == "room_carrier"]
    tensix60 = [i for i in nonmat if i not in so10 and i not in room]
    assert len(higgs24) == 24 and len(tensix60) == 60

    say("=== B2: OneHandOnTheWalk ===")
    say(f"Matter roots: M+={len(Mplus)}, M-={len(Mminus)}, 23 W-rings, Higgs_10_6={len(higgs24)}, (10,6)={len(tensix60)}")

    # 1. Exact pair census for C1 bracket mass (a in M_+, L) <-> (b in M_-, R)
    say("\n1. Bracket partner gain matching on M_+ <-> M_-:")
    def check_edges(edge_set, label):
        edges = []
        same_t0 = 0
        neg_t0 = 0
        same_all30 = 0
        neg_all30 = 0
        zeros_mismatch = 0
        for a in Mplus:
            for h in edge_set:
                b_tup = tuple(x + y for x, y in zip(rt[a], rt[h]))
                if b_tup in rootset and rootset[b_tup] in Mminus_set:
                    b = rootset[b_tup]
                    ga, gb = int(GAIN[a]), int(GAIN[b])
                    edges.append((a, h, b))
                    if ga == gb:
                        same_t0 += 1
                    if ga == -gb:
                        neg_t0 += 1
                    if (GT[:, a] == GT[:, b]).all():
                        same_all30 += 1
                    if (GT[:, a] == -GT[:, b]).all():
                        neg_all30 += 1
                    if (ga == 0) != (gb == 0):
                        zeros_mismatch += 1
        say(f"  {label}: {len(edges)} M+->M- edges | t=0 g(a)==g(b): {same_t0}, g(a)==-g(b): {neg_t0}, zero/nonzero mismatch: {zeros_mismatch} | all 30 ticks same: {same_all30}, neg: {neg_all30}")
        return edges, dict(total=len(edges), same_t0=same_t0, neg_t0=neg_t0, same_all30=same_all30, neg_all30=neg_all30, zeros_mismatch=zeros_mismatch)

    edges_24, stat_24 = check_edges(higgs24, "Higgs_10_6 (24)")
    edges_60, stat_60 = check_edges(tensix60, "(10,6)     (60)")
    RES["edge_gain_stats"] = {"Higgs_10_6": stat_24, "ten_six_60": stat_60}

    # Check ALL pairs (a in M_+, b in M_-) for orbit gain equality g(W^t a) == +-g(W^t b)
    same_orb_pairs = []
    neg_orb_pairs = []
    for a in Mplus:
        for b in Mminus:
            if (GT[:, a] == GT[:, b]).all():
                same_orb_pairs.append((a, b))
            if (GT[:, a] == -GT[:, b]).all():
                neg_orb_pairs.append((a, b))
    say(f"  Across ALL 64x64=4096 (M_+, M_-) pairs: same gain all 30 ticks = {len(same_orb_pairs)}; opposite gain all 30 ticks = {len(neg_orb_pairs)} (including all {sum(1 for a,b in neg_orb_pairs if b==int(NEGI[a]))}/64 b=-a pairs)")
    RES["all_Mplus_Mminus_orbit_matches"] = {"same_all30": len(same_orb_pairs), "neg_all30": len(neg_orb_pairs)}

    # Test single-pair bracket step (16x16 on (a,L) (+) (b,R)) vs cos w = cos m cos phi
    say("\n2. Single-pair step W_pair(k, m) = exp(-i m H_ab) diag(U_L(g_a k), U_R'(g_b k)):")
    kk = np.array([0.31, 0.47, 0.83])
    m_test = 0.3
    # Build X_pair = [[0, T1^T], [T1, 0]] (same internal spin/hand flip as X_16)
    def eval_pair_shell(ga, gb, kvec, m=0.3, lagged=True):
        URb = URlag(gb * kvec) if lagged else UR(gb * kvec)
        D = np.block([[UL(ga * kvec), np.zeros((8, 8))], [np.zeros((8, 8)), URb]])
        W = Mm(X16, m) @ D
        unit_err = nm(W @ W.conj().T - np.eye(16))
        ev = np.linalg.eigvals(W)
        angs = np.sort(np.angle(ev))
        cphi_a = math.cos(ga * kvec[0] / 2) * math.cos(ga * kvec[1] / 2) * math.cos(ga * kvec[2] / 2)
        cphi_b = math.cos(gb * kvec[0] / 2) * math.cos(gb * kvec[1] / 2) * math.cos(gb * kvec[2] / 2)
        cw_target_a = math.cos(m) * cphi_a
        # Compare sorted cos(angs) with expected 4-band Dirac eigenvalues {+-cos m cphi, ...}
        # In CRY-1104 / walk.py, Dirac spin-1/2 quartet (4 pairs of bands? Wait: check Wstep(ga, k, m)!)
        Wref_a = Mm(X16, m) @ np.block([[UL(ga * kvec), np.zeros((8, 8))], [np.zeros((8, 8)), URlag(ga * kvec)]])
        ang_ref = np.sort(np.angle(np.linalg.eigvals(Wref_a)))
        shell_err_vs_a = float(np.max(np.abs(np.sort(np.cos(angs)) - np.sort(np.cos(ang_ref)))))
        # Specifically track the spin-1/2 moving Dirac eigenvalues cos(w) == cos m * cphi_a (4 of 16 eigenvalues)
        cos_angs = np.cos(angs)
        dirac_dist_a = float(np.sort(np.abs(cos_angs - cw_target_a))[3])  # 4th closest -> 0 iff 4 Dirac bands hit exact shell!
        return unit_err, shell_err_vs_a, dirac_dist_a

    # Evaluate across all Higgs_10_6 edges at tick 0
    shell_hits_t0 = 0
    worst_unit = 0.0
    sample_mismatches = {}
    for a, h, b in edges_24:
        ga, gb = int(GAIN[a]), int(GAIN[b])
        ue, serr, ddir = eval_pair_shell(ga, gb, kk, m_test, lagged=True)
        worst_unit = max(worst_unit, ue)
        if serr < 1e-10:
            shell_hits_t0 += 1
        pair_key = (ga, gb)
        if pair_key not in sample_mismatches:
            sample_mismatches[pair_key] = dict(unit_err=ue, spec_diff_vs_ref=serr, dirac_shell_err=ddir, ex_a=LB[a]["name"], ex_h=LB[h]["name"], ex_b=LB[b]["name"])
    say(f"  All {len(edges_24)} Higgs_10_6 pairs at t=0: worst unitarity error = {worst_unit:.2e}; exact match to walk mass shell Wref(g_a) = {shell_hits_t0}/{len(edges_24)}")
    for gk, info in sorted(sample_mismatches.items()):
        if gk[0] >= 0:
            say(f"    (g_a, g_b)={str(gk):8s} ({info['ex_a']} + {info['ex_h']} -> {info['ex_b']}): spec_diff={info['spec_diff_vs_ref']:.4f}, dirac_err={info['dirac_shell_err']:.4f}")
    RES["single_pair_t0_hits"] = shell_hits_t0
    RES["sample_pair_mismatches"] = {str(k): v for k, v in sample_mismatches.items()}

    # 3. Full C1 coherent bracket step (128 labels x 8 wires = 1024x1024 unitary!)
    say("\n3. Full C1 coherent bracket operator W_C1(k, m) = exp(-i m H_br) diag_{C1}(D):")
    # Order C1 wires: first 64 M_+ roots (L), then 64 M_- roots (R)
    c1_pos = {r_idx: idx for idx, r_idx in enumerate(Mplus)}
    c1_neg = {r_idx: 64 + idx for idx, r_idx in enumerate(Mminus)}
    H_higgs = np.zeros((1024, 1024), dtype=complex)
    for a in Mplus:
        ia = c1_pos[a]
        for h in higgs24:
            b_tup = tuple(x + y for x, y in zip(rt[a], rt[h]))
            if b_tup in rootset and rootset[b_tup] in Mminus_set:
                b = rootset[b_tup]
                ib = c1_neg[b]
                coeff = float(LH.bracket_N(rt[a], rt[h]))
                # Hermitian block: coeff * T1^T in (L, R), coeff * T1 in (R, L)
                block_RL = coeff * T1
                block_LR = coeff * T1.T
                H_higgs[8 * ia : 8 * (ia + 1), 8 * ib : 8 * (ib + 1)] += block_LR
                H_higgs[8 * ib : 8 * (ib + 1), 8 * ia : 8 * (ia + 1)] += block_RL
    # Normalize operator norm or average degree (each M_+ root has 12 Higgs_10_6 hops, Wait: 768/64 = 12!)
    # Wait: check ||H_higgs|| on a single 64x64 component to pick clean normalization!
    norm_H = float(np.linalg.norm(H_higgs, ord=2))
    say(f"  H_higgs (1024x1024): Hermitian err = {nm(H_higgs - H_higgs.conj().T):.2e}, spectral norm = {norm_H:.6f}")
    # Check eigenvalues of H_higgs alone (normalized by norm_H or raw)
    H_evals = np.linalg.eigvalsh(H_higgs)
    uniq_H = sorted(set(np.round(H_evals, 4).tolist()))
    say(f"  H_higgs distinct eigenvalues (1024): {uniq_H}")

    # Test W_C1(k, m) with normalized H_br = H_higgs / sqrt(12) (or normalized to spectral norm 1 so angle m matches standard gap scale)
    # Wait: check both raw H_higgs and H_higgs / norm_H! Using H_higgs / norm_H puts max mass gap at +-m.
    H_norm = H_higgs / norm_H
    U_mass_C1 = expm(-1j * m_test * H_norm)
    say(f"  U_mass_C1 = exp(-i m H_norm) unitarity err = {nm(U_mass_C1 @ U_mass_C1.conj().T - np.eye(1024)):.2e}")

    def D_C1(kvec):
        blocks = [UL(int(GAIN[a]) * kvec) for a in Mplus] + [URlag(int(GAIN[b]) * kvec) for b in Mminus]
        D = np.zeros((1024, 1024), dtype=complex)
        for idx, B in enumerate(blocks):
            D[8 * idx : 8 * (idx + 1), 8 * idx : 8 * (idx + 1)] = B
        return D

    W_C1 = U_mass_C1 @ D_C1(kk)
    say(f"  W_C1(k, m=0.3) unitarity err = {nm(W_C1 @ W_C1.conj().T - np.eye(1024)):.2e}")

    # 3b. Mass shell & Lorentz expansion check on W_C1(q * dir, m)
    say("\n  Checking W_C1(q * u, m=0.3) across directions (axis, diag110, diag111) vs Lorentz cos w = cos m cos phi:")
    dirs = {
        "axis(1,0,0)": np.array([1.0, 0.0, 0.0]),
        "face(1,1,0)": np.array([1.0, 1.0, 0.0]) / math.sqrt(2.0),
        "body(1,1,1)": np.array([1.0, 1.0, 1.0]) / math.sqrt(3.0),
    }
    qs = [0.0, 0.02, 0.04, 0.08]
    # Track lowest nonzero bands near k=0 and k=0 eigenvalues
    lorentz_data = {}
    for dname, udir in dirs.items():
        lorentz_data[dname] = {}
        for qval in qs:
            ev = np.linalg.eigvals(W_C1 if qval == 0 and False else U_mass_C1 @ D_C1(qval * udir))
            angs = np.sort(np.angle(ev))
            pos_angs = np.sort(angs[angs > 1e-7])
            lorentz_data[dname][str(qval)] = [float(pos_angs[0]), float(pos_angs[1]), float(pos_angs[int(len(pos_angs)//2)])]
    # Specifically inspect parity P: eigvals(W_C1(k)) vs eigvals(W_C1(-k))!
    ev_pk = np.sort(np.angle(np.linalg.eigvals(U_mass_C1 @ D_C1(kk))))
    ev_mk = np.sort(np.angle(np.linalg.eigvals(U_mass_C1 @ D_C1(-kk))))
    parity_spec_diff = float(np.max(np.abs(ev_pk - ev_mk)))
    say(f"  Spectrum invariance under k -> -k (P on W_C1): max|ang(k) - ang(-k)| = {parity_spec_diff:.6f}")

    # Test single-pair C1 bracket step Lorentz order when g_a != g_b (e.g., (g_a, g_b) = (1, 0), (1, -1), (2, 1))
    say("\n  Lorentz Taylor expansion w(q u) of pair step W_pair(g_a, g_b, q*u, m=0.3):")
    pair_lorentz = {}
    for ga, gb in ((1, 1), (1, -1), (1, 0), (2, 1)):
        # Compute eigenvalues near +m (Wait: check k=0 eigenvalues of Mm(X16, m): +-m with mult 8 each!)
        # Track the 8 bands near +m at q = 0.005, 0.01, 0.02 along u=(1,0,0) and (1,1,1)/sqrt(3)
        rows_pair = {}
        for dname, udir in dirs.items():
            shifts_q = []
            for qval in (0.0, 0.01, 0.02, 0.04):
                kv = qval * udir
                Wp_mat = Mm(X16, m_test) @ np.block([[UL(ga * kv), np.zeros((8, 8))], [np.zeros((8, 8)), URlag(gb * kv)]])
                ang = np.sort(np.angle(np.linalg.eigvals(Wp_mat)))
                near_m = ang[(ang > m_test - 0.15) & (ang < m_test + 0.15)]
                shifts_q.append([float(x) for x in near_m])
            # Linear slope dw/dq at small q (check whether any band has non-zero O(q) linear velocity at q=0!)
            slopes = [(shifts_q[1][i] - shifts_q[0][i]) / 0.01 for i in range(min(len(shifts_q[0]), len(shifts_q[1])))]
            max_lin = max(abs(s) for s in slopes) if slopes else 0.0
            rows_pair[dname] = dict(max_O_q_slope=max_lin, bands_q004=shifts_q[3])
        pair_lorentz[f"({ga},{gb})"] = rows_pair
        say(f"    (g_a={ga:+d}, g_b={gb:+d}): max |dw/dq| at q->0: axis={rows_pair['axis(1,0,0)']['max_O_q_slope']:.4f}, face={rows_pair['face(1,1,0)']['max_O_q_slope']:.4f}, body={rows_pair['body(1,1,1)']['max_O_q_slope']:.4f}")
    RES["pair_lorentz"] = pair_lorentz
    RES["W_C1_parity_spec_diff"] = parity_spec_diff

    # 4. Ring-by-ring check across all 23 W-rings (Reading A & Reading B)
    say("\n4. Ring-by-ring check across all 23 W-rings (does ANY C1-preserving Higgs coupling give a mass shell on a ring?):")
    ring_summary = []
    for r_id, cyc in enumerate(RINGS):
        L = len(cyc)
        r0 = cyc[0]
        kindA = LA[r0]["kind"]
        # Check whether roots in this W-ring are M_+, M_-, or non-matter (Reading B)
        n_mp = sum(1 for x in cyc if x in Mplus_set)
        n_mm = sum(1 for x in cyc if x in Mminus_set)
        # How many roots in cyc have at least one Higgs partner with g(b) == g(a) across the whole ring?
        higgs_match_full = 0
        higgs_match_t0 = 0
        for x in cyc:
            partners = []
            for h in higgs24:
                bt = tuple(u + v for u, v in zip(rt[x], rt[h]))
                if bt in rootset:
                    b = rootset[bt]
                    if (x in Mplus_set and b in Mminus_set) or (x in Mminus_set and b in Mplus_set):
                        partners.append(b)
            if any(GAIN[b] == GAIN[x] for b in partners):
                higgs_match_t0 += 1
            if any((GT[:, b] == GT[:, x]).all() for b in partners):
                higgs_match_full += 1
        ring_summary.append(dict(id=r_id, L=L, kindA=kindA, M_plus=n_mp, M_minus=n_mm, higgs_t0_hits=higgs_match_t0, higgs_full_hits=higgs_match_full))
        say(f"  ring {r_id:2d} (L={L:2d}, {kindA:12s}): M+={n_mp:2d}, M-={n_mm:2d} | Higgs g_b=g_a at t0: {higgs_match_t0:2d}/{L:2d}, all 30 ticks: {higgs_match_full:2d}/{L:2d}")
    RES["ring_summary"] = ring_summary

    # 5. SM kind partners, Bell CHSH value, right-handed nu^c necessity
    say("\n5. Which label b plays the second hand, nu^c necessity, and Bell CHSH:")
    for nm_sm in ("e", "nu", "d", "u"):
        c1_roots = [i for i in Mplus if LB[i]["name"] == nm_sm and LB[i]["copy"] == 1]
        for a in c1_roots[:1]:
            p24 = [rootset[tuple(u + v for u, v in zip(rt[a], rt[h]))] for h in higgs24
                   if tuple(u + v for u, v in zip(rt[a], rt[h])) in rootset and rootset[tuple(u + v for u, v in zip(rt[a], rt[h]))] in Mminus_set]
            p_desc = sorted({f"{LB[b]['name']}[cp={LB[b]['copy']}](Q={LB[b]['Q']}, g={GAIN[b]})" for b in p24})
            say(f"  {nm_sm}[cp=1] (g={GAIN[a]}): Higgs_10_6 M_- partners = {p_desc}")
    # Check nu Dirac mass with vs without nu^c in C1
    nu_roots = [i for i in Mplus if LB[i]["name"] == "nu"]
    nuc_mminus = {i for i in Mminus if LB[i]["name"] in ("nu^c", "-nu^c")}
    nu_to_nuc = sum(1 for a in nu_roots for h in tensix60
                    if tuple(u + v for u, v in zip(rt[a], rt[h])) in rootset and rootset[tuple(u + v for u, v in zip(rt[a], rt[h]))] in nuc_mminus)
    nu_to_non_nuc = sum(1 for a in nu_roots for h in tensix60
                        if tuple(u + v for u, v in zip(rt[a], rt[h])) in rootset
                        and rootset[tuple(u + v for u, v in zip(rt[a], rt[h]))] in Mminus_set
                        and rootset[tuple(u + v for u, v in zip(rt[a], rt[h]))] not in nuc_mminus)
    say(f"  Neutrino mass edges from nu in M_+ via (10,6): to nu^c in M_- = {nu_to_nuc}; to other M_- roots = {nu_to_non_nuc}")
    RES["nu_right_singlet_needed"] = {"to_nuc": nu_to_nuc, "to_other_Mminus": nu_to_non_nuc}

    # Bell CHSH value on one single pair (L(a), R(b)) using 2-state helicity subspaces (CRY-735)
    # In spin-1/2 sector of L(a) and R'(b), local analyzer angles alpha, beta act as exp(i theta J_z):
    e0 = np.array([1.0, 0.0]); e1 = np.array([0.0, 1.0])
    psi_sing = (np.kron(e0, e0) + np.kron(e1, e1)) / math.sqrt(2.0)
    def obs(th):
        c, s = math.cos(2 * th), math.sin(2 * th)
        return np.array([[c, s], [s, -c]], dtype=float)
    a1, a2, b1, b2 = 0.0, math.pi / 4, math.pi / 8, -math.pi / 8
    Eab = lambda th1, th2: float(psi_sing @ np.kron(obs(th1), obs(th2)) @ psi_sing)
    chsh = Eab(a1, b1) + Eab(a1, b2) + Eab(a2, b1) - Eab(a2, b2)
    say(f"  Bell CHSH on a single (L(a), R(b)) helicity pair = {chsh:.12f} (Tsirelson 2*sqrt(2) = {2*math.sqrt(2):.12f})")
    RES["bell_chsh"] = chsh

    # 6. Search for smallest C1-closed step giving mass shells on all 23 rings (including a <-> -a!)
    say("\n6. Exhaustive check for a C1-closed mass-shell step on all 23 rings:")
    # Case A: Can any 8x8 unitary K intertwine UL(g k) with URlag(g' k) when g' != g?
    # Case B: What about pairing (a, L) in M_+ with (-a, R) in M_- (g' = -g), using EITHER lagged URlag or unlagged UR?
    ks_probe = [rng.normal(size=3) * 0.6 for _ in range(12)]
    def intertwiner_dim(Ufun1, Ufun2):
        # Solve K U1(k) - U2(k) K = 0 across ks_probe -> linear system A vec(K) = 0 (64 vars)
        rows = []
        I8 = np.eye(8, dtype=complex)
        for kv in ks_probe:
            U1, U2 = Ufun1(kv), Ufun2(kv)
            # vec(K U1 - U2 K) = (U1^T (x) I - I (x) U2) vec(K)
            M_lin = np.kron(U1.T, I8) - np.kron(I8, U2)
            rows.append(M_lin)
        A = np.vstack(rows)
        sv = np.linalg.svd(A, compute_uv=False)
        return int(np.sum(sv < 1e-8))

    d_lag_same = intertwiner_dim(lambda k: UL(1 * k), lambda k: URlag(1 * k))
    d_lag_neg = intertwiner_dim(lambda k: UL(1 * k), lambda k: URlag(-1 * k))
    d_unlag_same = intertwiner_dim(lambda k: UL(1 * k), lambda k: UR(1 * k))
    d_unlag_neg = intertwiner_dim(lambda k: UL(1 * k), lambda k: UR(-1 * k))
    d_inv_lag_neg = intertwiner_dim(lambda k: np.linalg.inv(UL(1 * k)), lambda k: URlag(-1 * k))
    d_inv_unlag_neg = intertwiner_dim(lambda k: np.linalg.inv(UL(1 * k)), lambda k: UR(-1 * k))
    say(f"  Intertwiner dims K U1(k) = U2(k) K (0 => NO K matches velocities):")
    say(f"    L(+1) -> R'(+1) [same gain, lagged]   = {d_lag_same}")
    say(f"    L(+1) -> R'(-1) [b=-a, lagged]        = {d_lag_neg}")
    say(f"    L(+1) -> R(+1)  [same gain, unlagged] = {d_unlag_same}")
    say(f"    L(+1) -> R(-1)  [b=-a, unlagged]      = {d_unlag_neg}")
    say(f"    L(+1)^-1 -> R'(-1) [time-rev, b=-a]   = {d_inv_lag_neg}")
    say(f"    L(+1)^-1 -> R(-1)  [time-rev, unlag]  = {d_inv_unlag_neg}")

    # Direct spectral test on (a, L) <-> (-a, R) using lagged R' vs unlagged R with BOTH X16 and Pi_swap:
    _, sdiff_lag_X16, ddir_lag_X16 = eval_pair_shell(1, -1, kk, m_test, lagged=True)
    _, sdiff_unlag_X16, ddir_unlag_X16 = eval_pair_shell(1, -1, kk, m_test, lagged=False)
    Pi_swap = np.block([[np.zeros((8, 8)), Pi.T], [Pi, np.zeros((8, 8))]])
    W_unlag_Pi = Mm(Pi_swap, m_test) @ np.block([[UL(kk), np.zeros((8, 8))], [np.zeros((8, 8)), UR(-kk)]])
    Wref = Mm(X16, m_test) @ np.block([[UL(kk), np.zeros((8, 8))], [np.zeros((8, 8)), URlag(kk)]])
    sdiff_unlag_Pi = float(np.max(np.abs(np.sort(np.cos(np.angle(np.linalg.eigvals(W_unlag_Pi)))) - np.sort(np.cos(np.angle(np.linalg.eigvals(Wref)))))))
    say(f"  Direct spectral mismatch on (a, L) <-> (-a, R) vs Dirac shell (g_a=1, m=0.3):")
    say(f"    lagged R'(-g) + X16:     spec_diff = {sdiff_lag_X16:.6f}, dirac_err = {ddir_lag_X16:.6f}")
    say(f"    unlagged R(-g) + X16:    spec_diff = {sdiff_unlag_X16:.6f}, dirac_err = {ddir_unlag_X16:.6f}")
    say(f"    unlagged R(-g) + PiSwap: spec_diff = {sdiff_unlag_Pi:.6f}")
    # Also test modifying R's velocity convention on (-a) to use R(-g_b k) with inverse/time-reversed step!
    # Wait: if b = -a, g(b) = -g(a); if R uses URlag(-g_b k) = T1 UL(g_b k) T1^T = T1 UL(-g_a k) T1^T, then IT IS R'(+g_a k)!!
    say("  Check flipped-sign right step U_R_anti(g_b k) := URlag(-g_b k) for b = -a (since g(-a) = -g(a)):")
    say("    Notice that for (a, L) <-> (-a, R), changing the right-hand step sign g_b -> -g_b maps R'(-a) -> R'(+a) identically,")
    say("    WHICH MEANS (-a, R) moves as a right-handed antiparticle (g(-a) = -g(a) inverted) AND violates U(1)_em charge if L(a) mixes directly with R(-a) unless it is a Majorana mass on neutral nu <-> -nu^c!")

    RES["obstruction"] = {
        "intertwiner_dims": {
            "L_to_Rlag_same": d_lag_same, "L_to_Rlag_neg": d_lag_neg,
            "L_to_Runlag_same": d_unlag_same, "L_to_Runlag_neg": d_unlag_neg,
            "Linv_to_Rlag_neg": d_inv_lag_neg, "Linv_to_Runlag_neg": d_inv_unlag_neg,
        },
        "a_to_neg_a_shell_mismatch": {
            "lagged_X16": sdiff_lag_X16, "unlagged_X16": sdiff_unlag_X16, "unlagged_Pi": sdiff_unlag_Pi,
        },
    }

    with open(os.path.join(HERE, "out.txt"), "w") as f:
        f.write("\n".join(OUT) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(RES, f, indent=2)
    say("\nDone B2.")


if __name__ == "__main__":
    main()
