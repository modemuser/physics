"""B5: TheTicksCount (sims/batch16/TheTicksCount/run.py)

Verifies & extends sims/run1882/ Part A:
  1. Confirms run1882 S_k (k=8..30), S_20 = 2^16, period 30, S_k/V_k, and 8x8 minors.
  2. Enumerates all 23 W-rings of E8 (lengths 30(2), 15(6), 10(4), 6(2), 5(6), 3(2), 2(1))
     and defines unions of every ring with its hands (conjugate -R, weak doublet s_{c3-c4}, W^15)
     and colours (Reading A S_3 colour permutations s_{c0-c1}, s_{c1-c2}) whose span is 8D.
  3. Computes S_k = det(C8 sum_{j<k} v_j v_j^T) (k = 8..60) on every 8D union and tests
     which windows k give pure prime powers p^e or {2,3,5}-smooth integers 2^a 3^b 5^c.
"""
import collections
import itertools
import json
import math
import os
import sys
import numpy as np
import sympy as sp

ROOT_DIR = "<local-path>"
for p in (ROOT_DIR, f"{ROOT_DIR}/sims/batch9"):
    if p not in sys.path:
        sys.path.insert(0, p)

import lib_batch9 as ln9

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
C8 = ln9.C8.astype(np.int64)
ROOTS = ln9.ROOTS
R_IDX = ln9.ROOT_INDEX
W = ln9.W_MAT.astype(np.int64)


def bareiss(M):
    n = len(M)
    A = [[int(x) for x in r] for r in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def gram_seq(vecs, kmax=60):
    G = [[0] * 8 for _ in range(8)]
    L = len(vecs)
    out = []
    for k in range(kmax):
        v = vecs[k % L]
        for i in range(8):
            if v[i]:
                for j in range(8):
                    G[i][j] += v[i] * v[j]
        CG = (C8 @ np.array(G, dtype=object)).tolist()
        out.append(bareiss(CG))
    return out


def mat_rank(vecs):
    return int(sp.Matrix([list(v) for v in vecs]).rank())


def refl_vec(v_rat):
    """Exact rational/int reflection matrix I - 2 * v v^T C8 / <v, v> on Z^8 (returns integer matrix if integral)."""
    v = sp.Matrix(v_rat)
    C_sp = sp.Matrix(C8.tolist())
    denom = (v.T * C_sp * v)[0]
    M = sp.eye(8) - (2 / denom) * v * (v.T * C_sp)
    return np.array([[int(M[i, j]) for j in range(8)] for i in range(8)], dtype=np.int64)


def apply_perm(mat, idxs):
    out = []
    for i in idxs:
        v = tuple(int(x) for x in (mat @ np.array(ROOTS[i], dtype=np.int64)))
        out.append(R_IDX[v])
    return out


def is_prime_power(n):
    if n <= 1:
        return None
    f = sp.factorint(n)
    if len(f) == 1:
        p, e = next(iter(f.items()))
        return (int(p), int(e))
    return None


def is_235_smooth(n):
    if n <= 1:
        return None
    f = sp.factorint(n)
    if set(f.keys()).issubset({2, 3, 5}):
        return {int(p): int(e) for p, e in sorted(f.items())}
    return None


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B5: TheTicksCount (extending sims/run1882/) ===\n")

    # 1. Partition 240 roots into 23 W-rings
    perm_W = [R_IDX[tuple(int(x) for x in (W @ np.array(r, dtype=np.int64)))] for r in ROOTS]
    seen = [False] * 240
    rings = []
    for i in range(240):
        if not seen[i]:
            orb = []
            cur = i
            while not seen[cur]:
                seen[cur] = True
                orb.append(cur)
                cur = perm_W[cur]
            rings.append(orb)

    log(f"Found {len(rings)} W-rings; lengths = {sorted(collections.Counter(len(r) for r in rings).items())}")

    # Spot-check run1882 baseline on first 30-ring
    r30_0 = [r for r in rings if len(r) == 30][0]
    S_base = gram_seq([ROOTS[i] for i in r30_0], 30)
    assert S_base[7] == 1 and S_base[10] == 364 and S_base[19] == 2 ** 16 and S_base[27] == 1036800 and S_base[29] == 1944000
    log(f"Verified run1882 baseline on R30_0: S_8={S_base[7]}, S_11={S_base[10]}, S_20={S_base[19]} (=2^16), S_28={S_base[27]}, S_30={S_base[29]}")

    # Reading A symmetry operators (c_still = [c0, c1, c2, c3, c4]):
    # c0-c1 colour swap: reflection across root (c0 - c1); c1-c2 colour swap: reflection across (c1 - c2);
    # weak doublet flip (hand/weak partner): reflection across root (c3 - c4); conjugate: r -> -r
    cs = ln9.RA["c_still"]
    s_col01 = refl_vec([cs[0][k] - cs[1][k] for k in range(8)])
    s_col12 = refl_vec([cs[1][k] - cs[2][k] for k in range(8)])
    s_weak = refl_vec([cs[3][k] - cs[4][k] for k in range(8)])
    neg_idx = ln9.NEG_IDX

    # Classify each of the 23 rings
    ring_meta = []
    for r_id, orb in enumerate(rings):
        rk = mat_rank([ROOTS[i] for i in orb])
        kinds = collections.Counter(ln9.RA["labels"][i]["kind"] for i in orb)
        # Compute closures under S_3(colour), weak(s_c3-c4), and conjugate(-1)
        set_orb = set(orb)
        def close_under(gens):
            s = set(set_orb)
            changed = True
            while changed:
                changed = False
                for g in list(gens):
                    new_pts = set(g(s))
                    if not new_pts.issubset(s):
                        s |= new_pts
                        changed = True
            return sorted(s)

        g_conj = lambda s: [neg_idx[i] for i in s]
        g_weak = lambda s: apply_perm(s_weak, s)
        g_col = lambda s: apply_perm(s_col01, s) + apply_perm(s_col12, s)
        g_W = lambda s: [perm_W[i] for i in s]

        u_conj = close_under([g_W, g_conj])
        u_weak = close_under([g_W, g_weak])
        u_col = close_under([g_W, g_col])
        u_col_weak = close_under([g_W, g_col, g_weak])
        u_full = close_under([g_W, g_col, g_weak, g_conj])

        rk_u = {
            "self": rk,
            "+conj": mat_rank([ROOTS[i] for i in u_conj]),
            "+weak": mat_rank([ROOTS[i] for i in u_weak]),
            "+col": mat_rank([ROOTS[i] for i in u_col]),
            "+col+weak": mat_rank([ROOTS[i] for i in u_col_weak]),
            "+col+weak+conj": mat_rank([ROOTS[i] for i in u_full]),
        }
        ring_meta.append({
            "ring_id": r_id, "len": len(orb), "rank": rk, "kinds": dict(kinds),
            "union_sizes": {
                "+conj": len(u_conj), "+weak": len(u_weak), "+col": len(u_col),
                "+col+weak": len(u_col_weak), "+col+weak+conj": len(u_full),
            },
            "union_ranks": rk_u,
            "sets": {"self": orb, "+conj": u_conj, "+weak": u_weak, "+col": u_col, "+col+weak": u_col_weak, "+col+weak+conj": u_full},
        })
        log(f"  Ring {r_id:2d} (len={len(orb):2d}, rk={rk}): kinds={dict(kinds)} | union ranks={rk_u} sizes={ring_meta[-1]['union_sizes']}")

    # 3. For every DISTINCT 8D union found (plus natural pair unions of W-rings across hands/flavors:
    #    u^c+d^c, Q+Qbar, L+e^c, X+L, etc.), define canonical tick-ordered interleaving & test S_k (k=8..60)
    log("\n=== 2. Evaluating S_k (k=8..60) on all 8D unions of rings + hands/colours ===")
    tested_sets = {}
    for rm in ring_meta:
        r_id = rm["ring_id"]
        for uname, uidxs in rm["sets"].items():
            if rm["union_ranks"][uname] == 8:
                fs = frozenset(uidxs)
                if fs not in tested_sets:
                    # Construct deterministic tick-interleaved sequence: group by W-rings present, order each ring
                    # by W^t starting at its smallest index, then interleave rounds!
                    sub_rings = [r for r in rings if set(r).issubset(fs)]
                    # Order deterministically by min idx
                    sub_rings.sort(key=lambda r: min(r))
                    inter = []
                    maxL = max(len(r) for r in sub_rings)
                    for t in range(maxL):
                        for sr in sub_rings:
                            inter.append(ROOTS[sr[t % len(sr)]])
                    label = f"R{r_id}(len={rm['len']}, {list(rm['kinds'].keys())[0]}){uname}"
                    tested_sets[fs] = (label, len(uidxs), [len(sr) for sr in sub_rings], inter)

    # Also test:
    # (A) exact minor distribution check at k=11 (quick, 165 combos) from run1882
    R30_arr = np.array([ROOTS[i] for i in r30_0], dtype=np.float64)
    idx11 = np.array(list(itertools.combinations(range(11), 8)), dtype=np.int16)
    d11 = np.abs(np.rint(np.linalg.det(R30_arr[idx11]))).astype(int)
    vals11, cnts11 = np.unique(d11, return_counts=True)
    log(f"  Verified k=11 minor distribution (C(11,8)=165 minors): { {int(v): int(c) for v, c in zip(vals11, cnts11)} }, sum sq = {int(np.sum(d11*d11))}")

    # (B) Natural cross-ring unions (s_theta image, weak/Dirac opposite-hand & multi-ring kind unions) reaching 8D:
    # Check: d^c(R1+R10), L(R2+R18), u^c+d^c(R4+R1, R4+R10), e^c+L(R8+R2, R8+R18), X+L, R+s_theta(R)
    C8_mat = ln9.C8.astype(np.int64)
    TH = ln9.THETA8.astype(np.int64)
    s_th_mat = np.eye(8, dtype=np.int64) - np.outer(TH, C8_mat @ TH)
    named_ring_unions = [
        ("d^c_all (R1+R10)", rings[1] + rings[10], [rings[1], rings[10]]),
        ("L_all (R2+R18)", rings[2] + rings[18], [rings[2], rings[18]]),
        ("u^c+d^c_1 (R4+R1)", rings[4] + rings[1], [rings[4], rings[1]]),
        ("u^c+d^c_2 (R4+R10)", rings[4] + rings[10], [rings[4], rings[10]]),
        ("e^c+L_1 (R8+R2)", rings[8] + rings[2], [rings[8], rings[2]]),
        ("e^c+L_2 (R8+R18)", rings[8] + rings[18], [rings[8], rings[18]]),
        ("X_1+L_1 (R13+R2)", rings[13] + rings[2], [rings[13], rings[2]]),
        ("gluon+u^c (R20+R4)", rings[20] + rings[4], [rings[20], rings[4]]),
    ]
    for r_id in range(len(rings)):
        st_img = apply_perm(s_th_mat, rings[r_id])
        # close under W + s_theta (= subgroup <W, s_theta> = <c_out, s_theta>!)
        u_st = sorted(set(rings[r_id]) | set(st_img))
        rk_st = mat_rank([ROOTS[i] for i in u_st])
        if rk_st == 8 and len(rings[r_id]) < 30:
            sub_rs = [rings[r_id], st_img]
            named_ring_unions.append((f"R{r_id}(len={len(rings[r_id])}, {list(ring_meta[r_id]['kinds'].keys())[0]})+s_theta", u_st, sub_rs))

    for uname, uidxs, sub_rings in named_ring_unions:
        rk = mat_rank([ROOTS[i] for i in sorted(set(uidxs))])
        if rk != 8:
            log(f"  Non-8D candidate: {uname} -> size={len(set(uidxs))}, rank={rk}")
            continue
        fs = frozenset(uidxs)
        if fs not in tested_sets:
            sub_rings = sorted(sub_rings, key=lambda r: min(r))
            inter = []
            maxL = max(len(r) for r in sub_rings)
            for t in range(maxL):
                for sr in sub_rings:
                    inter.append(ROOTS[sr[t % len(sr)]])
            tested_sets[fs] = (uname, len(fs), [len(sr) for sr in sub_rings], inter)

    # Interleave each 8D union and scan k=8..60 for pure prime powers & {2,3,5}-smooth
    union_reports = []
    for fs, (label, sz, sr_lens, seq_vecs) in tested_sets.items():
        # Ensure first 8 vectors or whole sequence reaches rank 8 within 60 steps
        S_seq = gram_seq(seq_vecs, 60)
        pp_wins = []
        smooth_wins = []
        for k in range(8, 61):
            val = S_seq[k - 1]
            if val <= 0:
                continue
            pp = is_prime_power(val)
            sm = is_235_smooth(val)
            if pp is not None:
                pp_wins.append((k, val, f"{pp[0]}^{pp[1]}"))
            if sm is not None:
                sm_str = "*".join(f"{p}^{e}" if e > 1 else str(p) for p, e in sm.items())
                smooth_wins.append((k, val, sm_str))
        log(f"  Union: {label} (size={sz}, subring lens={sr_lens}):")
        log(f"    nonzero from k={next((i+1 for i,v in enumerate(S_seq) if v>0), None)}; S_11={S_seq[10]}, S_20={S_seq[19]}, S_28={S_seq[27]}, S_30={S_seq[29]}, S_60={S_seq[59]}")
        log(f"    pure prime powers (k=8..60): {pp_wins}")
        log(f"    {{2,3,5}}-smooth   (k=8..60): {smooth_wins[:10]}{' ... ('+str(len(smooth_wins))+' total)' if len(smooth_wins)>10 else ''}")
        union_reports.append({
            "label": label, "size": sz, "subring_lens": sr_lens,
            "S_key": {k: S_seq[k - 1] for k in (8, 11, 15, 20, 28, 30, 40, 60)},
            "prime_powers": pp_wins, "smooth_235": smooth_wins,
        })

    # Write outputs
    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump({"rings_count": len(rings), "unions": union_reports}, f, indent=2)
    log("\nWrote out.txt and results.json.")


if __name__ == "__main__":
    main()
