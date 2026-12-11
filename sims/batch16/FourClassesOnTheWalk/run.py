#!/usr/bin/env python3
"""B10 FourClassesOnTheWalk:
Test all 60 W-inverters (±u0 W^k) x {I_16, X_16, link inversion (q -> -q), K*Z_T, K*Z_CPT}
on both the single tick T_tick(q) and the 30-tick day D_day(r; q) for C, P, T, CP, CPT, T_3,
explicitly checking the 6 quark-doublet rings in both Reading A and Reading B.
"""
import sys, json, collections, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from scipy.linalg import null_space
from pathlib import Path
import lib_batch9 as ln9
import lib1659 as LB
import lib03

D = Path(__file__).resolve().parent
OUT = []; RES = {}
T0 = time.time()
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True); OUT.append(s)

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C8 = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
W = ln9.W_MAT.astype(np.int64)
Winv = np.rint(np.linalg.inv(W.astype(float))).astype(np.int64)
Wperm = np.array([IDX[tuple(int(v) for v in (W @ r))] for r in R], dtype=int)
Winv_perm = np.array([IDX[tuple(int(v) for v in (Winv @ r))] for r in R], dtype=int)

th = ln9.THETA8.astype(np.int64)
GAIN = np.array([int((W @ r) @ C8 @ th) for r in R], dtype=np.int64)
bA = np.array(ln9.B_A, dtype=np.int64)

u0 = np.array([1, 0, 0, 0, 0, -2, 2, 0, 0, 0, 1, -1, 1, -3, 3, 0,
               1, 1, 0, -1, 1, -4, 4, 0, 1, 1, 1, -2, 1, -5, 6, 0,
               0, 1, 1, -1, 0, -4, 5, 0, 0, 0, 0, 0, 0, -3, 4, 0,
               0, 0, 0, 0, 0, -2, 3, 0, 0, 0, 0, 0, 0, -1, 2, -1], dtype=np.int64).reshape(8, 8)
assert (u0 @ u0 == I8).all() and (u0 @ W @ u0 == Winv).all()

# --- 1. 23 W-rings and Reading A & B Label Classification (identify quark-doublet rings!) ---
seen = set(); rings = []
for i in range(N):
    if i in seen: continue
    o = [i]
    while Wperm[o[-1]] != i: o.append(int(Wperm[o[-1]]))
    seen.update(o); rings.append(o)

def col_flip(c):
    if isinstance(c, tuple):
        return (-c[0], -c[1])
    if c in ('1', '8'): return c
    return c[:-1] if c.endswith('b') else c + 'b'

def extract_labels(Rdict):
    LA = Rdict['labels']
    return {
        "Q": np.array([float(l['Q']) for l in LA]),
        "T3": np.array([float(l['T3']) for l in LA]),
        "Y": np.array([float(l['Y']) for l in LA]),
        "col": [l['col'] if 'col' in l else tuple(l['col_w']) for l in LA],
        "kind": [l.get('kind', l.get('cls', '?')) for l in LA],
    }

LBL_A = extract_labels(ln9.RA)
LBL_B = extract_labels(ln9.RB)

say("=== 1. 23 W-Rings & Quark-Doublet Identification (Reading A vs Reading B) ===")
quark_doublet_rings_A = []
lepton_doublet_rings_A = []
all_doublet_rings_A = []
quark_doublet_rings_B = []
for ri, o in enumerate(rings):
    cols_A = sorted(set(LBL_A['col'][r] for r in o))
    t3s_A = sorted(set(round(float(LBL_A['T3'][r]), 3) for r in o))
    qs_A  = sorted(set(round(float(LBL_A['Q'][r]), 4) for r in o))
    n_t3_A = sum(1 for r in o if abs(LBL_A['T3'][r]) > 1e-9)
    n_t3_B = sum(1 for r in o if abs(LBL_B['T3'][r]) > 1e-9)
    cols_B = sorted(set(LBL_B['col'][r] for r in o))
    is_col_A = any(c not in ('1', '8') for c in cols_A)
    is_col_B = any(c != (0, 0) for c in cols_B)
    if n_t3_A > 0:
        all_doublet_rings_A.append(ri)
        if is_col_A: quark_doublet_rings_A.append(ri)
        else: lepton_doublet_rings_A.append(ri)
    if n_t3_B > 0 and is_col_B:
        quark_doublet_rings_B.append(ri)
    if n_t3_A > 0 or n_t3_B > 0 or len(o) in (30, 15, 10):
        say(f"  ring {ri:2d} (L={len(o):2d}, gsum={sum(int(GAIN[r]) for r in o):2d}): RA col={cols_A} T3={t3s_A} Q={qs_A} (nt3={n_t3_A}) | RB col={cols_B} (nt3={n_t3_B})")

say(f"RA doublet rings (2T3!=0): {len(all_doublet_rings_A)} rings {all_doublet_rings_A} -> colored(quark)={quark_doublet_rings_A}, colorless={lepton_doublet_rings_A}")
say(f"RB colored doublet rings: {quark_doublet_rings_B}")
RES["doublet_rings"] = {
    "RA_all": all_doublet_rings_A,
    "RA_quark": quark_doublet_rings_A,
    "RA_lepton": lepton_doublet_rings_A,
    "RB_quark": quark_doublet_rings_B,
}

# --- 2. All 60 Inverters on Reading A & Reading B Labels ---
classes = collections.defaultdict(list)
for sgn in (1, -1):
    for k in range(30):
        Wk = np.linalg.matrix_power(W, k)
        M = sgn * (u0 @ Wk)
        assert (M @ M == I8).all() and (M @ W @ M == Winv).all()
        perm = np.array([IDX[tuple(int(v) for v in (M @ r))] for r in R], dtype=int)
        cb = "+b" if (M @ bA == bA).all() else "-b"
        kp = "even" if k % 2 == 0 else "odd"
        def act_props(LBL):
            Q, T3, Y, COL = LBL['Q'], LBL['T3'], LBL['Y'], LBL['col']
            return dict(
                flip_Q=bool(all(abs(Q[perm[i]] + Q[i]) < 1e-12 for i in range(N))),
                keep_Q=bool(all(abs(Q[perm[i]] - Q[i]) < 1e-12 for i in range(N))),
                flip_T3=bool(all(abs(T3[perm[i]] + T3[i]) < 1e-12 for i in range(N))),
                keep_T3=bool(all(abs(T3[perm[i]] - T3[i]) < 1e-12 for i in range(N))),
                flip_Y=bool(all(abs(Y[perm[i]] + Y[i]) < 1e-12 for i in range(N))),
                keep_Y=bool(all(abs(Y[perm[i]] - Y[i]) < 1e-12 for i in range(N))),
                flip_C=bool(all(COL[perm[i]] == col_flip(COL[i]) for i in range(N))),
                keep_C=bool(all(COL[perm[i]] == COL[i] for i in range(N))),
            )
        # Also track gain preservation / flip on tick vs day:
        classes[(cb, kp)].append(dict(sgn=sgn, k=k, cb=cb, kp=kp, perm=perm,
                                      RA=act_props(LBL_A), RB=act_props(LBL_B)))

say("\n=== 2. 4x15 Classes Action on Reading A vs Reading B ===")
RES["classes_labels"] = {}
for key in [('-b', 'even'), ('-b', 'odd'), ('+b', 'odd'), ('+b', 'even')]:
    items = classes[key]
    ra_s = {f: sum(1 for x in items if x['RA'][f]) for f in items[0]['RA']}
    rb_s = {f: sum(1 for x in items if x['RB'][f]) for f in items[0]['RB']}
    say(f"  {key} (n={len(items)}): RA={ra_s}")
    say(f"                       RB={rb_s}")
    RES["classes_labels"][str(key)] = {"RA": ra_s, "RB": rb_s}

# Check Reading B class breakdown by subgroup if RB differs inside a class:
for key in [('-b', 'even'), ('-b', 'odd'), ('+b', 'odd'), ('+b', 'even')]:
    items = classes[key]
    # check ring mapping of quark_doublet_rings_A -> ring indices
    mapped_q_rings = set()
    for it in items:
        perm = it['perm']
        for ri in quark_doublet_rings_A:
            r_dest = [rj for rj, o in enumerate(rings) if perm[rings[ri][0]] in o][0]
            mapped_q_rings.add((ri, r_dest))
    say(f"  {key}: quark doublet ring transitions (ri -> r_dest): {sorted(mapped_q_rings)[:8]}")

# --- 3. Tick & Day Walk Operators: {I_16, X_16, link inversion q->-q} + Antiunitary Z_T, Z_CPT ---
I16 = np.eye(16, dtype=complex)
S8, Rev, X16 = LB.S8.real.astype(float), LB.Rev.real.astype(float), lib03.X16.real.astype(float)
Lq, Rq = LB.L, LB.R
def Uh(k, G): k = np.asarray(k, float); return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Wlag(g, q, m=0.3):
    k = g * np.asarray(q, float)
    UL = Uh(k, Lq); UR = S8 @ Uh(k, Rq) @ S8
    U16 = np.block([[UL, np.zeros((8, 8))], [np.zeros((8, 8)), UR]])
    return (np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16) @ U16

rng = np.random.default_rng(11)
qs = [rng.normal(size=3) * 0.4 for _ in range(8)]
def find_Z(pairs):
    eqs = [np.kron(I16, A.T) - np.kron(B, I16) for A, B in pairs]
    ns = null_space(np.vstack(eqs), rcond=1e-9)
    return [ns[:, c].reshape(16, 16) for c in range(ns.shape[1])]

ZT = find_Z([(np.conj(Wlag(1, q)), np.linalg.inv(Wlag(1, q))) for q in qs])[0]
ZT /= np.linalg.norm(ZT[:, 0])
ZCPT = find_Z([(np.conj(Wlag(1, q)), np.linalg.inv(Wlag(-1, -q))) for q in qs])[0]
ZCPT /= np.linalg.norm(ZCPT[:, 0])
assert np.allclose(ZT.conj().T @ ZT, I16) and np.allclose(ZCPT.conj().T @ ZCPT, I16)
# Note also exact 1-tick link inversion: q -> -q without wire swap vs X16!
# Check what conjugates Wlag(g, q) -> Wlag(-g, q) (remember k = g*q, so Wlag(-g, q) == Wlag(g, -q)!):
# Earlier X16 @ Wlag(g, q) @ X16 == Wlag(g, -q) == Wlag(-g, q)!
# What about Wlag(g, q)^{-1} without K (unitary inversion of tick)? Does ANY unitary Z conjugate Wlag(g, q) -> Wlag(g, q)^{-1}?
dim_U_rev = len(find_Z([(Wlag(1, q), np.linalg.inv(Wlag(1, q))) for q in qs]))
dim_U_rev_mq = len(find_Z([(Wlag(1, q), np.linalg.inv(Wlag(1, -q))) for q in qs]))
say(f"\n=== 3. Wire Intertwiners: dim(Z: Wlag->Wlag^-1)={dim_U_rev}, dim(Z: Wlag(q)->Wlag(-q)^-1)={dim_U_rev_mq} ===")

# Gain orbit sequences G30[r, t] = GAIN[W^t r]
G30 = np.zeros((N, 30), dtype=int)
for r0 in range(N):
    rc = r0
    for t in range(30):
        G30[r0, t] = int(GAIN[rc]); rc = Wperm[rc]

def day_op_ring(r_start, L, q, m=0.3):
    U = np.eye(16, dtype=complex)
    rc = r_start
    for _ in range(L):
        U = Wlag(int(GAIN[rc]), q, m) @ U
        rc = Wperm[rc]
    return U

q0 = qs[0]
say("\n=== 4. All 60 Inverters x {I_16, X_16, link_inv q->-q, K*ZT, K*ZCPT} on Tick & 30-Tick Day ===")
RES["walk_class_tests"] = {}
for key in [('-b', 'even'), ('-b', 'odd'), ('+b', 'odd'), ('+b', 'even')]:
    items = classes[key]
    # Tick-level tests (over all 240 roots):
    # Wait: because c W c = W^-1, conjugation (P_c x Z) T_tick(q) (P_c x Z)^-1 = sum_r |W^-1 r><r| x Z Wlag(g(c r), q) Z^-1.
    # For unitary: only matches T_tick(q')^-1 = sum_r |W^-1 r><r| x Wlag(g(W^-1 r), q')^-1? No, Wlag^-1 needs K!
    # Wait: can P_c x Z map g(c r) -> g(W^-1 r) (without^-1)? NO because label shift changed W -> W^-1!
    # So on 1-tick T_tick: ONLY time-reversed T_tick^-1 matches label shift W^-1, requiring antiunitary K*Z or wait: check all combinations!
    t_I16_inv_q  = 0; t_I16_inv_mq = 0
    t_X16_inv_q  = 0; t_X16_inv_mq = 0
    t_KZT_T      = 0; t_KZT_PT     = 0
    t_KX16_T     = 0; t_KX16_PT    = 0
    t_KZCPT_T    = 0; t_KZCPT_CPT  = 0
    # 30-tick DAY tests (on all 23 rings AND specifically on the 6 quark-doublet rings!):
    # On D_day(r; q) = Wlag(g_{L-1}, q)...Wlag(g_0, q):
    # Check 4 relations between D_day(c r; q) and D_day(r; q) / D_day(r; -q) / inverse / conjugate-inverse, UP TO cyclic shift along the ring (similarity)!
    day_P_c_I16_spec_q  = 0 # spec(D(c r; q)) == spec(D(r; q))
    day_P_c_I16_spec_mq = 0 # spec(D(c r; q)) == spec(D(r; -q))
    day_X16_spec_q      = 0 # spec(X16 D(c r; q) X16) == spec(D(r; q)) -> same as spec(D(c r; -q)) == spec(D(r; q))!
    day_KZT_rev_all23   = 0 # exists cyclic shift s on each ring so ZT conj(D(c W^s r; q)) ZT^dag == D(r; q)^-1
    day_KZT_rev_mq_23   = 0 # exists shift s so ZT conj(D(c W^s r; q)) ZT^dag == D(r; -q)^-1
    day_KZT_exact_no_sh = 0
    day_qdoublets_ok    = 0 # count preserving quark-doublet rings (6) + T3 behavior!

    for it in items:
        perm = it['perm']
        # 1-tick checks across all r in 0..239:
        e_I_q   = max(np.abs(Wlag(GAIN[perm[r]], q0) - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_I_mq  = max(np.abs(Wlag(GAIN[perm[r]], -q0) - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_X_q   = max(np.abs(X16 @ Wlag(GAIN[perm[r]], q0) @ X16 - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_X_mq  = max(np.abs(X16 @ Wlag(GAIN[perm[r]], -q0) @ X16 - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_KZT_q = max(np.abs(ZT @ np.conj(Wlag(GAIN[perm[r]], q0)) @ ZT.conj().T - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_KZT_mq= max(np.abs(ZT @ np.conj(Wlag(GAIN[perm[r]], -q0)) @ ZT.conj().T - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_KX_q  = max(np.abs(X16 @ np.conj(Wlag(GAIN[perm[r]], q0)) @ X16 - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_KX_mq = max(np.abs(X16 @ np.conj(Wlag(GAIN[perm[r]], -q0)) @ X16 - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_KC_q  = max(np.abs(ZCPT @ np.conj(Wlag(GAIN[perm[r]], q0)) @ ZCPT.conj().T - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        e_KC_mq = max(np.abs(ZCPT @ np.conj(Wlag(GAIN[perm[r]], -q0)) @ ZCPT.conj().T - np.linalg.inv(Wlag(GAIN[Winv_perm[r]], q0))).max() for r in range(N))
        if e_I_q < 1e-10: t_I16_inv_q += 1
        if e_I_mq < 1e-10: t_I16_inv_mq += 1
        if e_X_q < 1e-10: t_X16_inv_q += 1
        if e_X_mq < 1e-10: t_X16_inv_mq += 1
        if e_KZT_q < 1e-10: t_KZT_T += 1
        if e_KZT_mq < 1e-10: t_KZT_PT += 1
        if e_KX_q < 1e-10: t_KX16_T += 1
        if e_KX_mq < 1e-10: t_KX16_PT += 1
        if e_KC_q < 1e-10: t_KZCPT_T += 1
        if e_KC_mq < 1e-10: t_KZCPT_CPT += 1

        # 30-tick DAY checks across all 23 rings (using full day L_day = 30 or period L):
        ok_spec_q = True; ok_spec_mq = True; ok_rev_q = True; ok_rev_mq = True; ok_nosh = True; ok_q6 = True
        for ri, o in enumerate(rings):
            L = len(o)
            D_orig_q  = day_op_ring(o[0], L, q0)
            D_orig_mq = day_op_ring(o[0], L, -q0)
            D_c_q     = day_op_ring(perm[o[0]], L, q0)
            # Spectrum check (independent of starting point on the destination ring!)
            s_orig_q  = np.sort(np.angle(np.linalg.eigvals(D_orig_q)))
            s_orig_mq = np.sort(np.angle(np.linalg.eigvals(D_orig_mq)))
            s_c_q     = np.sort(np.angle(np.linalg.eigvals(D_c_q)))
            if np.max(np.abs(s_c_q - s_orig_q)) > 1e-9: ok_spec_q = False
            if np.max(np.abs(s_c_q - s_orig_mq)) > 1e-9: ok_spec_mq = False
            if ri in quark_doublet_rings_A:
                if np.max(np.abs(s_c_q - s_orig_q)) > 1e-9: ok_q6 = False
            # Operator reversal check with ZT up to cyclic start r_sh on o:
            D_inv_q  = np.linalg.inv(D_orig_q)
            D_inv_mq = np.linalg.inv(D_orig_mq)
            if not np.allclose(ZT @ np.conj(D_c_q) @ ZT.conj().T, D_inv_q, atol=1e-9):
                ok_nosh = False
            found_sh_q = any(np.allclose(ZT @ np.conj(day_op_ring(perm[o[s]], L, q0)) @ ZT.conj().T, D_inv_q, atol=1e-9) for s in range(L))
            found_sh_mq = any(np.allclose(ZT @ np.conj(day_op_ring(perm[o[s]], L, q0)) @ ZT.conj().T, D_inv_mq, atol=1e-9) for s in range(L))
            if not found_sh_q: ok_rev_q = False
            if not found_sh_mq: ok_rev_mq = False
        if ok_spec_q: day_P_c_I16_spec_q += 1
        if ok_spec_mq: day_P_c_I16_spec_mq += 1
        if ok_rev_q: day_KZT_rev_all23 += 1
        if ok_rev_mq: day_KZT_rev_mq_23 += 1
        if ok_nosh: day_KZT_exact_no_sh += 1
        if ok_q6: day_qdoublets_ok += 1

    # Also test exact shift sh(k) global formula: g(W^t c r) = sign * g(W^(sh-t) r):
    sh_neg = [it['k'] for it in items if any(all(G30[it['perm'][r], t] == -G30[r, (sh-t)%30] for r in range(N) for t in range(30)) for sh in range(30))]
    sh_pos = [it['k'] for it in items if any(all(G30[it['perm'][r], t] ==  G30[r, (sh-t)%30] for r in range(N) for t in range(30)) for sh in range(30))]
    row = dict(
        cls=str(key),
        tick=dict(I_inv_q=t_I16_inv_q, X_inv_q=t_X16_inv_q, KZT_T=t_KZT_T, KZT_PT=t_KZT_PT,
                  KX16_T=t_KX16_T, KZCPT_T=t_KZCPT_T, KZCPT_CPT=t_KZCPT_CPT),
        day23=dict(spec_I16_q=day_P_c_I16_spec_q, spec_I16_mq=day_P_c_I16_spec_mq,
                   KZT_rev_sh_q=day_KZT_rev_all23, KZT_rev_sh_mq=day_KZT_rev_mq_23,
                   KZT_nosh_q=day_KZT_exact_no_sh, quark6_spec_q=day_qdoublets_ok),
        global_shift_neg=len(sh_neg), global_shift_pos=len(sh_pos)
    )
    RES["walk_class_tests"][str(key)] = row
    say(f"  {str(key):14s} | tick: KZT_T={t_KZT_T:2d} KZT_PT={t_KZT_PT:2d} KX16_T={t_KX16_T:2d} KZCPT_CPT={t_KZCPT_CPT:2d} I/X={t_I16_inv_q}/{t_X16_inv_q}")
    say(f"                 | day(23): spec_q={day_P_c_I16_spec_q:2d} spec_mq={day_P_c_I16_spec_mq:2d} KZT_rev_sh_q={day_KZT_rev_all23:2d} KZT_rev_sh_mq={day_KZT_rev_mq_23:2d} q6_q={day_qdoublets_ok:2d} | g_sh(-/+)={len(sh_neg)}/{len(sh_pos)}")

# --- 5. Explicit Audit on the 6 Quark-Doublet Rings (RA & RB): D_day(c r; q) with & without X_16 / q->-q ---
say("\n=== 5. Detailed Check on the 6 Quark-Doublet Rings (Reading A vs Reading B) ===")
# Check whether D_day(r; q) and D_day(r; -q) have SAME or DIFFERENT eigenvalues on the 6 quark-doublet rings!
for tag, qrings in [("RA_quark6", quark_doublet_rings_A), ("RB_quark6", quark_doublet_rings_B)]:
    parity_diffs = {}
    for ri in qrings:
        o = rings[ri]; L = len(o)
        sp_p = np.sort(np.angle(np.linalg.eigvals(day_op_ring(o[0], L, q0))))
        sp_m = np.sort(np.angle(np.linalg.eigvals(day_op_ring(o[0], L, -q0))))
        parity_diffs[ri] = float(np.max(np.abs(sp_p - sp_m)))
    say(f"  {tag} max |spec(q) - spec(-q)| per ring: { {k: round(v, 3) for k, v in parity_diffs.items()} }")

# Check WHICH classes flip vs keep Q, T3, col, spec(q) vs spec(-q) on the 6 quark-doublet rings specifically:
for key in [('-b', 'even'), ('-b', 'odd'), ('+b', 'odd'), ('+b', 'even')]:
    it = classes[key][0]
    perm = it['perm']
    q_roots_A = [r for ri in quark_doublet_rings_A for r in rings[ri]]
    q_roots_B = [r for ri in quark_doublet_rings_B for r in rings[ri]]
    fq_A = all(abs(LBL_A['Q'][perm[r]] + LBL_A['Q'][r]) < 1e-9 for r in q_roots_A)
    kq_A = all(abs(LBL_A['Q'][perm[r]] - LBL_A['Q'][r]) < 1e-9 for r in q_roots_A)
    ft3_A = all(abs(LBL_A['T3'][perm[r]] + LBL_A['T3'][r]) < 1e-9 for r in q_roots_A)
    fq_B = all(abs(LBL_B['Q'][perm[r]] + LBL_B['Q'][r]) < 1e-9 for r in q_roots_B)
    kq_B = all(abs(LBL_B['Q'][perm[r]] - LBL_B['Q'][r]) < 1e-9 for r in q_roots_B)
    ft3_B = all(abs(LBL_B['T3'][perm[r]] + LBL_B['T3'][r]) < 1e-9 for r in q_roots_B)
    # Check day spectrum with I_16, X_16, and link-inversion (-q) on the 6 RA quark-doublet rings:
    sp_I = max(np.max(np.abs(np.sort(np.angle(np.linalg.eigvals(day_op_ring(perm[rings[ri][0]], len(rings[ri]), q0)))) -
                             np.sort(np.angle(np.linalg.eigvals(day_op_ring(rings[ri][0], len(rings[ri]), q0))))))
               for ri in quark_doublet_rings_A)
    sp_X = max(np.max(np.abs(np.sort(np.angle(np.linalg.eigvals(X16 @ day_op_ring(perm[rings[ri][0]], len(rings[ri]), q0) @ X16))) -
                             np.sort(np.angle(np.linalg.eigvals(day_op_ring(rings[ri][0], len(rings[ri]), q0))))))
               for ri in quark_doublet_rings_A)
    sp_linkinv = max(np.max(np.abs(np.sort(np.angle(np.linalg.eigvals(day_op_ring(perm[rings[ri][0]], len(rings[ri]), -q0)))) -
                                   np.sort(np.angle(np.linalg.eigvals(day_op_ring(rings[ri][0], len(rings[ri]), q0))))))
                     for ri in quark_doublet_rings_A)
    say(f"  {str(key):14s} quark6: RA(flipQ={fq_A},keepQ={kq_A},flipT3={ft3_A}) RB(flipQ={fq_B},keepQ={kq_B},flipT3={ft3_B}) | diff(I,X,link_inv)=({sp_I:.2e},{sp_X:.2e},{sp_linkinv:.2e})")

(D / "out.txt").write_text("\n".join(OUT) + "\n")
json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
say(f"Done in {time.time() - T0:.1f}s")
