#!/usr/bin/env python3
"""B1 MassIsARateOfMeetings: 'everything is 1' all-or-nothing swap M(pi/2) = -i X16 on the walk.
Tests conditions (i) Higgs link present (co-moving and place-hit), (ii) counter-rotating W vs W^-1,
(iii) bit condition (g=0 vs g!=0), day operator spectra & mass shells, and 2nd-order mediated meetings."""
import sys, json, collections, itertools, time, math
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
import lib1659 as LB
import lib03

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
def rid(v): return IDX.get(tuple(int(x) for x in v))

# Gains and W rings (Reading A, as run 1859)
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12; B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])

W = ln9.W_MAT.astype(np.int64)
Widx = [IDX[tuple(int(x) for x in (W @ r))] for r in R]
Winv = np.linalg.matrix_power(W, 29)
Winv_idx = [IDX[tuple(int(x) for x in (Winv @ r))] for r in R]
Fv = np.array([int(r @ C @ ln9.B_A) for r in R])
LA = ln9.RA['labels']; KIND = [l['kind'] for l in LA]; Qch = [l['Q'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET = [involved(y) for y in Y5]

seen = set(); rings = []
for i in range(N):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)

# Walk operators
S8, Rev, T1, X16 = LB.S8, LB.Rev, LB.T1, lib03.X16
Lq, Rq = LB.L, LB.R
def Uh(k, G): k = np.asarray(k, float); return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Mm(m): return np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
def Wlag_1tick(g_val, q, m):
    k = g_val * np.asarray(q, float)
    UL = Uh(k, Lq)
    UR_lag = S8 @ Uh(k, Rq) @ S8
    U16 = np.block([[UL, np.zeros((8, 8))], [np.zeros((8, 8)), UR_lag]])
    return Mm(m) @ U16

# Check commutator [X16, U16(0)]!
U16_0 = np.block([[Uh([0,0,0], Lq), np.zeros((8, 8))], [np.zeros((8, 8)), S8 @ Uh([0,0,0], Rq) @ S8]])
comm_XU = float(np.max(np.abs(X16 @ U16_0 - U16_0 @ X16)))
U16_0_sq_err = float(np.max(np.abs(U16_0 @ U16_0 - np.eye(16))))
X_sq_err = float(np.max(np.abs(X16 @ X16 - np.eye(16))))
XU_anticomm = float(np.max(np.abs(X16 @ U16_0 + U16_0 @ X16)))
say(f"Walk base algebra at q=0: ||[X16, U16(0)]||={comm_XU:.2e}, ||{{X16, U16(0)}}||={XU_anticomm:.2e}, ||U16(0)^2 - I||={U16_0_sq_err:.2e}")

# Helper to evaluate a 30-tick 0/1 sequence seq on the 16-wire lagged walk:
# At tick t, m_t = pi/2 if seq[t] == 1 else 0.
# Also evaluate at q != 0 using ring gains g_seq (if supplied, else 0 for pure q=0 test)!
def eval_day_seq(seq30, g_seq30=None, q=None):
    assert len(seq30) == 30
    if g_seq30 is None: g_seq30 = [0] * 30
    if q is None: q = [0.0, 0.0, 0.0]
    Wday = np.eye(16, dtype=complex)
    for t in range(30):
        m_t = (np.pi / 2.0) if seq30[t] else 0.0
        Wday = Wlag_1tick(g_seq30[t], q, m_t) @ Wday
    evals = np.linalg.eigvals(Wday)
    angs = np.sort(np.angle(evals))
    abs_angs = np.sort(np.abs(angs))
    # Per-tick rest frequency omega_0 = |angle(Wday)| / 30 (and check signed angles too)
    per_tick = abs_angs / 30.0
    uniq_pt = sorted(set(round(float(x), 8) for x in per_tick))
    return dict(
        ones=int(sum(seq30)),
        share=str(Fr(int(sum(seq30)), 30)),
        p_pi2=round(sum(seq30)/30.0 * np.pi / 2.0, 8),
        day_angles_unique=sorted(set(round(float(x), 6) for x in angs)),
        per_tick_abs_unique=uniq_pt,
        counts_per_tick={round(float(k), 6): int(v) for k, v in collections.Counter(round(float(x), 6) for x in per_tick).items()},
    )

# First: check how W_day(0) depends on a general 0/1 sequence of length 30!
# Specifically: what are the exact products U16(0) and (-i X16) U16(0)?
M_pi2_U0 = Mm(np.pi / 2.0) @ U16_0 # = -i X16 U16(0)
say(f"Eigenvalues of U16(0): {sorted(set(round(float(x), 5) for x in np.angle(np.linalg.eigvals(U16_0))))}")
say(f"Eigenvalues of (-i X16) U16(0): {sorted(set(round(float(x), 5) for x in np.angle(np.linalg.eigvals(M_pi2_U0))))}")
say(f"Is ((-i X16) U16(0))^2 = -I or +I? max err from +I: {np.max(np.abs(M_pi2_U0 @ M_pi2_U0 - np.eye(16))):.2e}, from -I: {np.max(np.abs(M_pi2_U0 @ M_pi2_U0 + np.eye(16))):.2e}")

# Let's check for small test patterns of length 30!
say("\n=== Testing sample 0/1 sequences at q=0 ===")
for name, seq in [
    ("all_0", [0]*30),
    ("all_1", [1]*30),
    ("one_1_at_0", [1] + [0]*29),
    ("two_1s_adj_0_1", [1,1] + [0]*28),
    ("two_1s_0_2", [1,0,1] + [0]*27),
    ("every_5th", [1 if t%5==0 else 0 for t in range(30)]),
    ("every_10th", [1 if t%10==0 else 0 for t in range(30)]),
    ("every_3rd", [1 if t%3==0 else 0 for t in range(30)]),
    ("alt_01", [t%2 for t in range(30)]),
]:
    r = eval_day_seq(seq)
    say(f"  {name:16s}: ones={r['ones']:2d}/30 p*pi/2={r['p_pi2']:.6f} | per_tick_abs={r['counts_per_tick']}")

# === Higgs link sets (Reading A) ===
LINK_SETS = {
    "link_34": {(3, 4)},
    "triangle_012": {(0, 1), (1, 2), (0, 2)},
    "pentagon": {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)},
    "all_10": set(itertools.combinations(range(5), 2)),
}
h_neutral_L0    = {i for i in range(N) if KIND[i] == 'L'    and Qch[i] == 0}
h_neutral_Lbar0 = {i for i in range(N) if KIND[i] == 'Lbar' and Qch[i] == 0}
h_neutral_all   = h_neutral_L0 | h_neutral_Lbar0
h_any_LLbar     = {i for i in range(N) if KIND[i] in ('L', 'Lbar')}

# === Condition (i): Higgs link present while W carries places round ===
say("\n=== CONDITION (i-a): Co-moving pair (a_t, b_t) = (W^t a_0, W^t b_0) with -(a_t+b_t) in H_fixed (neutral h) ===")
# Enumerate ALL co-moving mass pairs (a_0, b_0) in MAT_A (100) with a_0 + b_0 + h_0 = 0 (h_0 neutral L^0 or Lbar^0)
mass_pairs_i_a = []
MAT_A = [i for i in range(N) if KIND[i] in ('Q', 'u^c', 'd^c', 'L', 'e^c')]
for a in MAT_A:
    for b in MAT_A:
        if a >= b: continue
        h = rid(-(R[a] + R[b]))
        if h is not None and h in h_neutral_all:
            mass_pairs_i_a.append((a, b, h))

say(f"Total unordered neutral-Higgs mass pairs in MAT_A: {len(mass_pairs_i_a)}")
RES["cond_i_a"] = {}
for ls_name, ls in LINK_SETS.items():
    by_kind = collections.defaultdict(list)
    for a, b, h in mass_pairs_i_a:
        # Trace h_t = W^t h_0 over t=0..29 (note -(W^t a + W^t b) = W^t h)
        ht = h
        seq = []
        gseq = []
        at = a
        for t in range(30):
            # Swap on if SET[ht] in ls (note: check both Q(ht)==0 and SET[ht] in ls! Wait: W keeps Y=0, flips T3 -> flips Q on L!)
            # Wait: W flips T3 -> -T3 on L, so on odd t a neutral L^0 becomes L^(+-1)!!
            # Let's check BOTH: (A) SET[ht] in ls (regardless of T3) and (B) SET[ht] in ls AND Q[ht]==0!
            seq.append(1 if SET[ht] in ls else 0)
            gseq.append(int(GAIN[at]))
            ht = Widx[ht]
            at = Widx[at]
        seq_Q0 = []
        ht = h
        for t in range(30):
            seq_Q0.append(1 if (SET[ht] in ls and Qch[ht] == 0) else 0)
            ht = Widx[ht]
        ev_place = eval_day_seq(seq, gseq)
        ev_Q0    = eval_day_seq(seq_Q0, gseq)
        key = (KIND[a], SET[a], KIND[b], SET[b], SET[h])
        by_kind[(KIND[a], KIND[b])].append((SET[a], SET[b], SET[h], seq, seq_Q0, ev_place, ev_Q0))
    say(f"\n  Higgs set = {ls_name}:")
    summary_ls = {}
    for (ka, kb), rows in sorted(by_kind.items()):
        pat_place = collections.Counter((sum(r[3]), tuple(r[3]), tuple(sorted(r[5]['counts_per_tick'].items()))) for r in rows)
        pat_Q0    = collections.Counter((sum(r[4]), tuple(r[4]), tuple(sorted(r[6]['counts_per_tick'].items()))) for r in rows)
        say(f"    ({ka}, {kb}) [{len(rows)} pairs]:")
        for (cnt, sq, cpt), n in sorted(pat_place.items()):
            say(f"      [place hit] share={cnt}/30 ({Fr(cnt,30)}) x{n:2d}: seq={''.join(map(str,sq))} -> per_tick={dict(cpt)}")
        for (cnt, sq, cpt), n in sorted(pat_Q0.items()):
            say(f"      [place+Q=0] share={cnt}/30 ({Fr(cnt,30)}) x{n:2d}: seq={''.join(map(str,sq))} -> per_tick={dict(cpt)}")
        summary_ls[f"{ka}_{kb}"] = dict(
            place_hits=[(cnt, str(Fr(cnt,30)), n, dict(cpt)) for (cnt, sq, cpt), n in sorted(pat_place.items())],
            q0_hits=[(cnt, str(Fr(cnt,30)), n, dict(cpt)) for (cnt, sq, cpt), n in sorted(pat_Q0.items())],
        )
    RES["cond_i_a"][ls_name] = summary_ls

say("\n=== CONDITION (i-b): Single root a_t = W^t a_0 meets ANY partner b via present Higgs link h in ls ===")
RES["cond_i_b"] = {}
for ls_name, ls in LINK_SETS.items():
    summary_ib = {}
    for kind_nm in ('Q', 'u^c', 'd^c', 'L', 'e^c'):
        roots_k = [i for i in MAT_A if KIND[i] == kind_nm]
        pats = collections.Counter()
        for a in roots_k:
            at = a
            seq = []; gseq = []
            for t in range(30):
                # Does at meet any b in MAT_A via neutral h with SET[h] in ls?
                hit = 0
                for b in MAT_A:
                    h = rid(-(R[at] + R[b]))
                    if h is not None and h in h_neutral_all and SET[h] in ls:
                        hit = 1; break
                seq.append(hit)
                gseq.append(int(GAIN[at]))
                at = Widx[at]
            ev = eval_day_seq(seq, gseq)
            pats[(sum(seq), ''.join(map(str, seq)), tuple(sorted(ev['counts_per_tick'].items())))] += 1
        say(f"  {ls_name} | {kind_nm:4s}:")
        for (cnt, sq, cpt), n in sorted(pats.items()):
            say(f"    share={cnt}/30 ({Fr(cnt,30)}) x{n:2d} seq={sq} -> per_tick={dict(cpt)}")
        summary_ib[kind_nm] = [(cnt, str(Fr(cnt,30)), n, dict(cpt)) for (cnt, sq, cpt), n in sorted(pats.items())]
    RES["cond_i_b"][ls_name] = summary_ib

# === Condition (ii): Counter-rotating hands (a_t = W^t a_0, b_t = W^-t b_0), a_t + b_t + h = 0 ===
say("\n=== CONDITION (ii): Forward W (a_t = W^t a_0) & backward W^-1 (b_t = W^-t b_0) meet via h ===")
# Test for pairs (a_0, b_0) in MAT_A x MAT_A:
#   Case (ii-1): h in ALL 20 neutral Higgs;
#   Case (ii-2): h in link {3,4} neutral Higgs;
#   Case (ii-3): h in triangle {0,1,2} neutral Higgs;
#   Case (ii-4): h in ANY 40 Higgs (L, Lbar).
# Note: in a 30-tick day, (a_0, b_0) in each kind pair (Q, u^c), (Q, d^c), (e^c, L) can start at ANY generation/place!
# Let's group by (KIND[a_0], SET[a_0], KIND[b_0], SET[b_0])!
RES["cond_ii"] = {}
for hset_name, hset in [
    ("neutral_all_20", h_neutral_all),
    ("neutral_link34", {i for i in h_neutral_all if SET[i] == (3, 4)}),
    ("neutral_tri012", {i for i in h_neutral_all if set(SET[i]) <= {0, 1, 2}}),
    ("all_40_Higgs", h_any_LLbar),
]:
    say(f"\n  Higgs pool = {hset_name}:")
    res_pool = {}
    for ka, kb in [('Q', 'u^c'), ('Q', 'd^c'), ('e^c', 'L')]:
        ra = [i for i in MAT_A if KIND[i] == ka]
        rb = [i for i in MAT_A if KIND[i] == kb]
        # Only look at pairs that have >= 1 meeting over the 30-tick day (and also report how many have 0!)
        nz_cnt = 0
        pats = collections.Counter()
        by_places = collections.defaultdict(set)
        for a in ra:
            for b in rb:
                at, bt = a, b
                seq = []; gseq = []
                for t in range(30):
                    h = rid(-(R[at] + R[bt]))
                    seq.append(1 if (h is not None and h in hset) else 0)
                    gseq.append(int(GAIN[at]))
                    at = Widx[at]; bt = Winv_idx[bt]
                cnt = sum(seq)
                if cnt > 0:
                    nz_cnt += 1
                    ev = eval_day_seq(seq, gseq)
                    pats[(cnt, ''.join(map(str, seq)), tuple(sorted(ev['counts_per_tick'].items())))] += 1
                    by_places[(SET[a], SET[b])].add(cnt)
        say(f"    ({ka}, {kb}): {nz_cnt}/{len(ra)*len(rb)} pairs meet (>=1 tick); distinct patterns = {len(pats)}")
        for (cnt, sq, cpt), n in sorted(pats.items())[:8]:
            say(f"      share={cnt}/30 ({Fr(cnt,30)}) x{n:3d} seq={sq} -> per_tick={dict(cpt)}")
        res_pool[f"{ka}_{kb}"] = dict(
            meeting_pairs=nz_cnt, total_pairs=len(ra)*len(rb),
            patterns=[(cnt, str(Fr(cnt,30)), n, sq, dict(cpt)) for (cnt, sq, cpt), n in sorted(pats.items())],
        )
    RES["cond_ii"][hset_name] = res_pool

# === Condition (iii): Bit condition (g == 0 vs g != 0) per W-ring ===
say("\n=== CONDITION (iii): Bit condition (g=0 empty tick vs g!=0 carrying tick) per W-ring ===")
RES["cond_iii"] = {}
for ri, o in enumerate(rings):
    L = len(o)
    ks = dict(collections.Counter(KIND[i] for i in o))
    # Tile ring over 30 ticks (since L | 30 for all 23 rings!)
    assert 30 % L == 0
    g_day = [int(GAIN[o[t % L]]) for t in range(30)]
    seq_zero = [1 if g == 0 else 0 for g in g_day]
    seq_nz   = [1 if g != 0 else 0 for g in g_day]
    ev_z  = eval_day_seq(seq_zero, g_day)
    ev_nz = eval_day_seq(seq_nz, g_day)
    # Also check q != 0 dispersion for seq_zero and seq_nz!
    q_x = [0.02, 0.0, 0.0]
    ev_zq = eval_day_seq(seq_zero, g_day, q_x)
    ev_nzq = eval_day_seq(seq_nz, g_day, q_x)
    say(f"  ring {ri:2d} (L={L:2d}, f={Fv[o[0]]:3d}, kinds={ks}):")
    say(f"    g==0: share={ev_z['share']:5s} per_tick(q=0)={ev_z['counts_per_tick']} | per_tick(qx)={ev_zq['counts_per_tick']}")
    say(f"    g!=0: share={ev_nz['share']:5s} per_tick(q=0)={ev_nz['counts_per_tick']} | per_tick(qx)={ev_nzq['counts_per_tick']}")
    RES["cond_iii"][str(ri)] = dict(
        L=L, f=int(Fv[o[0]]), kinds=ks,
        g_pattern=[int(GAIN[i]) for i in o],
        g0=dict(share=ev_z['share'], per_tick_q0=ev_z['counts_per_tick'], per_tick_qx=ev_zq['counts_per_tick']),
        gnz=dict(share=ev_nz['share'], per_tick_q0=ev_nz['counts_per_tick'], per_tick_qx=ev_nzq['counts_per_tick']),
    )

# === Full coupled sector walk with all-or-nothing m = pi/2 swaps on {3,4} & {3,4}+{2,3} ===
say("\n=== Coupled sector walk with all-or-nothing m = pi/2 swaps (2nd-order mediated test) ===")
# Compare:
# 1) e^c (5 places) + L_adj (5) + L_nonadj (5) in the 5-place model (16 wires per site, or scalar 1-wire-per-site + 16 wires)
#    Wait: with m = pi/2 on a fixed link {3,4} ONLY at ticks where the link is active, how does a 2nd-order mediated state behave?
#    Let's test BOTH:
#    (A) 1-site + 16-wire walk where tick t swaps hands (m=pi/2) only if condition holds (already done above!).
#    (B) Coupled 15-site lepton sector (e^c_0..4 + L_0..9) where at each tick:
#        - the free walk applies Wlag_1tick(g=0, q, m=0) (i.e. U16(0) = blk(Rev S8, S8 Rev)) while shifting places P_15,
#        - AND an all-or-nothing Yukawa swap exp(-i (pi/2) H_edge (x) X16) (or swap between partner sites (a, b) with m = pi/2!)
#        acts ONLY on edges in H_fixed (e.g. {3,4}, or {3,4}+{2,3})!
#    Wait: let's test BOTH:
#      (B1) Direct swap on active edges of H_fixed with angle pi/2 (each edge active on its complement);
#      (B2) Mediated two-step sequence: e.g. state A swaps with heavy state B on ticks S_1 (share p_1), and B swaps with state C on ticks S_2 (share p_2)!
#      Let's compute the exact day eigenvalues for a 2-state and 3-state walk with m = pi/2 swaps!
def two_step_mediated_walk(seq1, seq2):
    """3 states (0, 1, 2) x 16 wires.
    At tick t: if seq1[t], swap (0 <-> 1) with -i X16 (or apply cos(pi/2) I - i sin(pi/2) (|0><1|+|1><0|) x X16);
               if seq2[t], swap (1 <-> 2) with -i X16.
    Check eigenvalues of W_day = prod_{t=29}^0 M_t (I_3 (x) U16(0))."""
    H01 = np.zeros((3, 3)); H01[0, 1] = 1; H01[1, 0] = 1
    H12 = np.zeros((3, 3)); H12[1, 2] = 1; H12[2, 1] = 1
    from scipy.linalg import expm
    S01 = expm(-1j * (np.pi / 2.0) * np.kron(H01, X16))
    S12 = expm(-1j * (np.pi / 2.0) * np.kron(H12, X16))
    U_base = np.kron(np.eye(3), U16_0)
    Wday = np.eye(48, dtype=complex)
    for t in range(30):
        step = U_base
        if seq1[t]: step = S01 @ step
        if seq2[t]: step = S12 @ step
        Wday = step @ Wday
    angs = np.sort(np.abs(np.angle(np.linalg.eigvals(Wday)))) / 30.0
    return {round(float(k), 6): int(v) for k, v in collections.Counter(round(float(x), 6) for x in angs).items()}

med_tests = {}
for nm, s1, s2 in [
    ("every5_0_vs_every5_1", [1 if t%5==0 else 0 for t in range(30)], [1 if t%5==1 else 0 for t in range(30)]),
    ("every10_0_vs_every10_1", [1 if t%10==0 else 0 for t in range(30)], [1 if t%10==1 else 0 for t in range(30)]),
    ("every10_0_vs_every10_2", [1 if t%10==0 else 0 for t in range(30)], [1 if t%10==2 else 0 for t in range(30)]),
    ("once_0_vs_once_1", [1 if t==0 else 0 for t in range(30)], [1 if t==1 else 0 for t in range(30)]),
    ("once_0_vs_once_5", [1 if t==0 else 0 for t in range(30)], [1 if t==5 else 0 for t in range(30)]),
    ("p1_3_30_p2_6_30", [1 if t%10==0 else 0 for t in range(30)], [1 if t%5==2 else 0 for t in range(30)]),
]:
    res_m = two_step_mediated_walk(s1, s2)
    p1, p2 = sum(s1)/30.0, sum(s2)/30.0
    say(f"  Mediated {nm:24s}: p1={p1:.3f}, p2={p2:.3f}, p1*p2*pi/2={p1*p2*np.pi/2:.6f} -> per_tick={res_m}")
    med_tests[nm] = dict(p1=p1, p2=p2, p1_p2_pi2=round(p1*p2*np.pi/2, 8), per_tick=res_m)
RES["mediated_2nd_order"] = med_tests

# === Also check mass shell at q != 0 for selected swap sequences (e.g. g==0 on Q ring, e^c ring, and co-moving {3,4}) ===
say("\n=== Mass shells at q != 0 (checking E^2 - E_0^2 vs |q|^2) ===")
shell_tests = {}
for label, seq, gseq in [
    ("e_c_ring_g0", [1 if GAIN[rings[1][t%5]]==0 else 0 for t in range(30)], [int(GAIN[rings[1][t%5]]) for t in range(30)]),
    ("e_c_every_5th_g", [1 if t%5==0 else 0 for t in range(30)], [int(GAIN[rings[1][t%5]]) for t in range(30)]),
    ("Q_ring_g0", [1 if GAIN[rings[6][t]]==0 else 0 for t in range(30)], [int(GAIN[rings[6][t]]) for t in range(30)]),
]:
    q0_angs = np.sort(np.angle(np.linalg.eigvals(
        np.linalg.multi_dot([Wlag_1tick(gseq[t], [0,0,0], np.pi/2 if seq[t] else 0.0) for t in range(29,-1,-1)])
    )))
    qx_angs = np.sort(np.angle(np.linalg.eigvals(
        np.linalg.multi_dot([Wlag_1tick(gseq[t], [0.02,0,0], np.pi/2 if seq[t] else 0.0) for t in range(29,-1,-1)])
    )))
    qd_angs = np.sort(np.angle(np.linalg.eigvals(
        np.linalg.multi_dot([Wlag_1tick(gseq[t], [0.02/np.sqrt(3)]*3, np.pi/2 if seq[t] else 0.0) for t in range(29,-1,-1)])
    )))
    say(f"  {label:18s}: q0={[round(float(x),5) for x in q0_angs[:4]]}.. | qx={[round(float(x),5) for x in qx_angs[:4]]}.. | qd={[round(float(x),5) for x in qd_angs[:4]]}..")
    shell_tests[label] = dict(
        q0=[round(float(x), 7) for x in q0_angs],
        qx=[round(float(x), 7) for x in qx_angs],
        qd=[round(float(x), 7) for x in qd_angs],
    )
RES["mass_shells"] = shell_tests

json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")
