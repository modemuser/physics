import sys
sys.dont_write_bytecode = True

import collections
import json
import math
import os
import random
import numpy as np

ROOT = "<local-path>"
HERE = os.path.dirname(os.path.abspath(__file__))
for p in ("sims/run1857", "sims/batch9", "sims/batch7"):
    sys.path.insert(0, ROOT + "/" + p)

from common import R, IDX, LA, LB
import lib_batch9 as ln9

OUT = []


def say(s=""):
    print(s, flush=True)
    OUT.append(s)


def cartan_En_np(n):
    C = np.zeros((n, n), dtype=np.int64)
    np.fill_diagonal(C, 2)
    for i, j in [(0, 2), (1, 3), (2, 3)] + [(k, k + 1) for k in range(3, n - 1)]:
        C[i, j] = -1
        C[j, i] = -1
    return C


def refl_En_np(C, i):
    n = C.shape[0]
    M = np.eye(n, dtype=np.int64)
    M[i, :] -= C[i, :]
    return M


def main():
    RES = {}
    say("=== B9: TheRecordOnTheStack ===")
    rt = [tuple(int(x) for x in r) for r in R]
    assert len(rt) == 240

    # Exact stack tick W (23 W-rings, with s_theta) and gain g(r) from E12 / link0 (matching run 1891 Z(beta) & B5!)
    W = ln9.W_MAT.astype(np.int64)
    W_perm = [IDX[tuple(int(x) for x in (W @ np.array(r, dtype=np.int64)))] for r in rt]
    C8o = ln9.word12(ln9.OUT_ORDER_8)
    th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
    Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
    gv = Tm0[8, :8].copy()
    g = [int(gv @ np.array(r, dtype=np.int64)) for r in rt]

    f = []
    for i in range(240):
        cur = i; s = 0
        for _ in range(30):
            s += g[cur]; cur = W_perm[cur]
        assert cur == i
        f.append(s)

    seen = set(); rings = []
    for i in range(240):
        if i in seen: continue
        o = [i]
        while W_perm[o[-1]] != i: o.append(W_perm[o[-1]])
        seen |= set(o); rings.append(o)
    assert len(rings) == 23
    say(f"W-rings: {len(rings)}, lengths={sorted(len(o) for o in rings)}")

    # Also build exact E9 stack matrix T9_mat in simple-root coords and E10 outward tick M10
    C9 = cartan_En_np(9)
    C10 = cartan_En_np(10)
    S9 = [refl_En_np(C9, i) for i in range(9)]
    S10 = [refl_En_np(C10, i) for i in range(10)]
    M9_cox = np.eye(9, dtype=np.int64)
    for i in range(9):
        M9_cox = S9[i] @ M9_cox
    M10_cox = np.eye(10, dtype=np.int64)
    for i in range(10):
        M10_cox = S10[i] @ M10_cox

    # 1. Single-root (k=1), 2-root (k=2), 3-root (k=3) records by tick & by day
    say("\n1. Stack tick records by tick and by day (k = 1, 2, 3 roots):")

    def entropy_from_counts(cnts, tot):
        return -sum((c / tot) * math.log(c / tot) for c in cnts.values() if c > 0)

    for rname, rfn in [
        ("tick_bit (g!=0)", lambda idx: 1 if g[idx] != 0 else 0),
        ("tick_signed (g)", lambda idx: g[idx]),
    ]:
        tapes = {i: () for i in range(240)}
        cur = {i: i for i in range(240)}
        sep_t = None
        S_hist = {}
        for t in range(31):
            cls = collections.Counter(tapes.values())
            H = entropy_from_counts(cls, 240)
            if t in (0, 1, 2, 5, 10, 15, 20, 30):
                S_hist[t] = (len(cls), round(H, 6))
            if sep_t is None and len(cls) == 240:
                sep_t = t
            for i in range(240):
                tapes[i] = tapes[i] + (rfn(cur[i]),)
                cur[i] = W_perm[cur[i]]
        say(f"  k=1 {rname:18s}: ln(240)={math.log(240):.6f}, full sep tick t*={sep_t}, classes/S at (0,1,5,10,30)={[S_hist[k] for k in (0,1,5,10,30)]}")
        RES[f"k1_{rname}"] = {"sep_tick": sep_t, "S_hist": S_hist}

    f_classes = collections.Counter(f)
    H_f = entropy_from_counts(f_classes, 240)
    say(f"  k=1 day-level (n_d = d*f): stabilizes at day d=1 with {len(f_classes)} distinct f-classes (S_wall={H_f:.6f} vs ln 240={math.log(240):.6f}): {dict(sorted(f_classes.items()))}")
    RES["k1_day_f"] = {"classes": len(f_classes), "S_wall": H_f, "hist": {str(k): v for k, v in sorted(f_classes.items())}}

    # Check multi-day vs 30-tick record for k = 2 unordered pairs (28,680)
    pairs_unord = [(i, j) for i in range(240) for j in range(i + 1, 240)]
    N2 = len(pairs_unord)
    f2_cons = collections.Counter(f[i] + f[j] for i, j in pairs_unord)
    H2_f = entropy_from_counts(f2_cons, N2)

    tape_sum_g = {p: () for p in pairs_unord}
    tape_sum_b = {p: () for p in pairs_unord}
    tape_mset_g = {p: () for p in pairs_unord}
    st = list(range(240))
    sep2_sg = sep2_sb = sep2_mg = None
    S2_snap = {}
    for t in range(31):
        c_sg = collections.Counter(tape_sum_g.values())
        c_sb = collections.Counter(tape_sum_b.values())
        c_mg = collections.Counter(tape_mset_g.values())
        if sep2_sg is None and len(c_sg) == N2: sep2_sg = t
        if sep2_sb is None and len(c_sb) == N2: sep2_sb = t
        if sep2_mg is None and len(c_mg) == N2: sep2_mg = t
        if t in (0, 1, 2, 5, 10, 20, 30):
            S2_snap[t] = {
                "sum_g": (len(c_sg), round(entropy_from_counts(c_sg, N2), 5)),
                "sum_b": (len(c_sb), round(entropy_from_counts(c_sb, N2), 5)),
                "mset_g": (len(c_mg), round(entropy_from_counts(c_mg, N2), 5)),
            }
        g_t = [g[st[u]] for u in range(240)]
        b_t = [1 if g_t[u] != 0 else 0 for u in range(240)]
        for i, j in pairs_unord:
            tape_sum_g[(i, j)] += (g_t[i] + g_t[j],)
            tape_sum_b[(i, j)] += (b_t[i] + b_t[j],)
            gi, gj = g_t[i], g_t[j]
            tape_mset_g[(i, j)] += ((gi, gj) if gi <= gj else (gj, gi),)
        st = [W_perm[x] for x in st]
    say(f"  k=2 (N={N2} unordered pairs, ln N={math.log(N2):.5f}):")
    say(f"    Conserved day-sum (f_i + f_j) classes={len(f2_cons)}, S_day={H2_f:.5f}")
    say(f"    Full sep tick (<=30): sum_b={sep2_sb}, sum_g={sep2_sg}, mset_g={sep2_mg}")
    say(f"    At t=30 (1 day; W^30=I so further days repeat same 30-tick cycle): {S2_snap[30]}")
    RES["k2"] = {"N": N2, "lnN": math.log(N2), "f_sum_classes": len(f2_cons), "S_day_fsum": H2_f,
                 "sep_sum_b": sep2_sb, "sep_sum_g": sep2_sg, "sep_mset_g": sep2_mg, "snap": S2_snap}

    # k = 3 exact conserved day-sum across all 2,275,280 triples + 40,000 sampled triples
    dp = [{0: 1}, {}, {}, {}]
    for fi in f:
        for sz in (2, 1, 0):
            for s, cnt in dp[sz].items():
                dp[sz + 1][s + fi] = dp[sz + 1].get(s + fi, 0) + cnt
    N3_exact = sum(dp[3].values())
    H3_f = entropy_from_counts(dp[3], N3_exact)

    rng = random.Random(17)
    sample_triples = set()
    while len(sample_triples) < 40000:
        sample_triples.add(tuple(sorted(rng.sample(range(240), 3))))
    sample_triples = list(sample_triples)
    g_cyc = []; b_cyc = []; st = list(range(240))
    for t in range(30):
        g_cyc.append([g[st[u]] for u in range(240)])
        b_cyc.append([1 if g[st[u]] != 0 else 0 for u in range(240)])
        st = [W_perm[x] for x in st]

    t3_sg = {tr: () for tr in sample_triples}
    t3_sb = {tr: () for tr in sample_triples}
    t3_mg = {tr: () for tr in sample_triples}
    sep3_mg = sep3_sb = None
    S3_snap = {}
    for t in range(30):
        gt = g_cyc[t]; bt = b_cyc[t]
        for tr in sample_triples:
            i, j, k = tr
            t3_sg[tr] += (gt[i] + gt[j] + gt[k],)
            t3_sb[tr] += (bt[i] + bt[j] + bt[k],)
            vals = sorted((gt[i], gt[j], gt[k]))
            t3_mg[tr] += (tuple(vals),)
        c_mg = collections.Counter(t3_mg.values())
        c_sb = collections.Counter(t3_sb.values())
        if sep3_mg is None and len(c_mg) == 40000: sep3_mg = t + 1
        if sep3_sb is None and len(c_sb) == 40000: sep3_sb = t + 1
        if t in (0, 4, 9, 19, 29):
            c_sg = collections.Counter(t3_sg.values())
            S3_snap[t + 1] = {
                "sum_b": (len(c_sb), round(entropy_from_counts(c_sb, 40000), 5)),
                "sum_g": (len(c_sg), round(entropy_from_counts(c_sg, 40000), 5)),
                "mset_g": (len(c_mg), round(entropy_from_counts(c_mg, 40000), 5)),
            }
    say(f"  k=3 (exact C(240,3)={N3_exact}, ln={math.log(N3_exact):.5f}; 40k sample ln={math.log(40000):.5f}):")
    say(f"    Conserved day-sum (f_i+f_j+f_k) classes={len(dp[3])}, exact S_day={H3_f:.5f}")
    say(f"    40k sample sep ticks: mset_g={sep3_mg}, sum_b={sep3_sb}; at t=30: {S3_snap[30]}")
    RES["k3"] = {"N_exact": N3_exact, "f_sum_classes": len(dp[3]), "S_day_fsum": H3_f,
                 "sample_N": 40000, "sep_mset_g": sep3_mg, "sep_sum_b": sep3_sb, "snap30": S3_snap[30]}

    # 2. The 28 f=0 roots against Readings A & B neutral content
    say("\n2. The 28 f=0 roots (zero net day frame shift) vs Readings A & B neutral content:")
    f0_idx = [i for i in range(240) if f[i] == 0]
    assert len(f0_idx) == 28
    by_ring_len = collections.Counter(next(len(o) for o in rings if i in o) for i in f0_idx)
    kind_A_f0 = collections.Counter(LA[i]["kind"] for i in f0_idx)
    qem_A_f0 = collections.Counter(str(LA[i]["Q"]) for i in f0_idx)
    cls_B_f0 = collections.Counter(LB[i]["cls"] for i in f0_idx)
    name_B_f0 = collections.Counter(LB[i]["name"] for i in f0_idx)
    qem_B_f0 = collections.Counter(str(LB[i]["Q"]) for i in f0_idx)
    tot_q0_A = sum(1 for i in range(240) if LA[i]["Q"] == 0)
    tot_q0_B = sum(1 for i in range(240) if LB[i]["Q"] == 0)
    say(f"  f=0 count = {len(f0_idx)}, by ring length = {dict(sorted(by_ring_len.items()))}")
    say(f"  Reading A kinds in f=0: {dict(sorted((str(k), v) for k, v in kind_A_f0.items()))}; Q_em={dict(sorted((str(k), v) for k, v in qem_A_f0.items()))} (total Q_A=0 in E8 = {tot_q0_A})")
    say(f"  Reading B classes in f=0: {dict(sorted((str(k), v) for k, v in cls_B_f0.items()))}")
    say(f"  Reading B names in f=0: {dict(sorted((str(k), v) for k, v in name_B_f0.items()))}; Q_em={dict(sorted((str(k), v) for k, v in qem_B_f0.items()))} (total Q_B=0 in E8 = {tot_q0_B})")
    RES["f0_28"] = {
        "ring_lengths": {str(k): v for k, v in sorted(by_ring_len.items())},
        "ReadingA_kinds": {str(k): v for k, v in kind_A_f0.items()},
        "ReadingA_Qem": {str(k): v for k, v in qem_A_f0.items()},
        "ReadingB_classes": {str(k): v for k, v in cls_B_f0.items()},
        "ReadingB_names": {str(k): v for k, v in name_B_f0.items()},
        "ReadingB_Qem": {str(k): v for k, v in qem_B_f0.items()},
        "total_Q0_A": tot_q0_A, "total_Q0_B": tot_q0_B,
    }

    # 3. E9 (stack walk with s_theta, AND Coxeter M9) vs E10 distinct lattice points reached in t=0..20 turns
    say("\n3. Distinct lattice points reached in t=0..20 turns of E9 vs E10 from 240 E8 roots:")
    pts_9stack = set((rt[i], 0) for i in range(240))
    cur_9stack = [(i, 0) for i in range(240)]
    pts_9cox = set(tuple(int(x) for x in list(r) + [0]) for r in rt)
    cur_9cox = [np.array(list(r) + [0], dtype=np.int64) for r in rt]
    pts_10 = set(tuple(int(x) for x in list(r) + [0, 0]) for r in rt)
    cur_10 = [np.array(list(r) + [0, 0], dtype=np.int64) for r in rt]

    growth_rows = []
    for t in range(0, 21):
        n9s = len(pts_9stack); n9c = len(pts_9cox); n10 = len(pts_10)
        max_lvl9 = max(abs(n) for _, n in cur_9stack)
        m10_norm = max(int(np.linalg.norm(v, ord=1)) for v in cur_10)
        if t in (0, 1, 2, 3, 5, 10, 15, 20):
            say(f"  t={t:2d}: E9_stack={n9s:5d} (max_lvl={max_lvl9:3d}) | E9_cox={n9c:5d} | E10={n10:5d} (max_L1={m10_norm:10d})")
        growth_rows.append({"t": t, "E9_stack_pts": n9s, "E9_stack_lvl": max_lvl9, "E9_cox_pts": n9c, "E10_pts": n10, "E10_L1": m10_norm})
        if t < 20:
            cur_9stack = [(W_perm[idx], lvl + g[idx]) for idx, lvl in cur_9stack]
            for idx, lvl in cur_9stack:
                pts_9stack.add((rt[idx], lvl))
            cur_9cox = [M9_cox @ v for v in cur_9cox]
            for v in cur_9cox:
                pts_9cox.add(tuple(int(x) for x in v))
            cur_10 = [M10_cox @ v for v in cur_10]
            for v in cur_10:
                pts_10.add(tuple(int(x) for x in v))

    evs10 = np.linalg.eigvals(M10_cox.astype(float))
    rho10 = float(np.max(np.abs(evs10)))
    say(f"  Exact spectral radius rho_10 = {rho10:.8f}; E10 L1(20)/L1(19) = {growth_rows[-1]['E10_L1'] / growth_rows[-2]['E10_L1']:.8f}")
    say("  NOTE: Distinct trajectory union points along 240 invertible orbits grow LINEARLY (<=240/step, 5040 at t=20) on BOTH E9_stack and E10, whereas E10 vector NORM (and ambient lattice ball) grows EXPONENTIALLY as rho_10^t!")
    RES["E9_vs_E10_growth"] = {"rho10": rho10, "rows": growth_rows}

    with open(os.path.join(HERE, "out.txt"), "w") as f_out:
        f_out.write("\n".join(OUT) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as f_js:
        json.dump(RES, f_js, indent=2)
    say("\nDone B9.")


if __name__ == "__main__":
    main()
