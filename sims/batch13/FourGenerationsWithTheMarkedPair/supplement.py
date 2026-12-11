#!/usr/bin/env python3
"""B9 supplement: complete 31-subset anomaly sums for SU(5) (place-10 + pair-5bar) AND copies 1..4
in BOTH Reading A (W ring, Y_A, Y_m1, Y_m2, marking U(1)) and Reading B (H ring, Y_old, Y_H/5 - cT_B),
neutral roots, allowed chiral sets, and direct test of 'three and a fourth' from 2 marked + 3 unmarked."""
import collections, itertools, json, math, sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np

sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/batch7", "sims/run1857"):
    sys.path.insert(0, ROOT + "/" + p)
import lib_batch9 as ln9
import lib_hinge as lh
from common import R, C8, PR, IDX, Wm, Hm, G as g0, GI as g0_inv, perm_of, LA, LB

D = Path(__file__).resolve().parent
lines = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

def ip8_frac(u, v):
    return sum(F(u[i]) * int(C8[i, j]) * F(v[j]) for i in range(8) for j in range(8) if C8[i, j])

def chain(S):
    S = sorted(S); a = S[0]; b = [x for x in S if PR[a, x] == -1][0]; return a, b

def clock(M, n):
    P = sum(np.linalg.matrix_power(M, k) for k in range(n))
    return [i for i in range(240) if not (P @ R[i]).any()]

CA = clock(Wm, 3); CB = clock(Hm, 3)
gam_A = [i for i in range(240) if (Wm @ R[i] == -R[i]).all()][0]
a2r = IDX[(0, 1, 0, 0, 0, 0, 0, 0)]
YAv = tuple(ln9.RA["Yv"])
YHv = tuple(sum(F(int(g0[i, j])) * YAv[j] for j in range(8)) for i in range(8))
Yold_v = tuple(F(x) for x in lh.Yv)
Yold_A = tuple(sum(F(int(g0_inv[i, j])) * Yold_v[j] for j in range(8)) for i in range(8))

cT_A = [tuple(x) for x in ln9.RA["c_turn"]]
cT_B = [tuple(sum(F(int(g0[i, j])) * cT_A[m][j] for j in range(8)) for i in range(8)) for m in range(5)]

def anom(C_roots, sw, Yv, S):
    a, b = chain(C_roots)
    tot = dict(su3_3=F(0), su3_2_u1=F(0), su2_2_u1=F(0), u1_3=F(0), grav=F(0), w=F(0))
    for s in S:
        x = int(PR[s, a]) + 2 * int(PR[s, b])
        y = ip8_frac(R[s], Yv)
        t = int(PR[s, sw])
        tot["su3_3"] += F(x**3, -6)
        tot["su3_2_u1"] += y * F(x * x, 6)
        tot["su2_2_u1"] += y * F(t * t, 2)
        tot["u1_3"] += y**3
        tot["grav"] += y
        tot["w"] += F(t * t, 2)
    tot["witten_odd"] = int(tot["w"]) % 2 if tot["w"].denominator == 1 else "frac"
    del tot["w"]
    return tot

def is_free(a):
    return all(v == 0 for k, v in a.items() if k != "witten_odd") and a["witten_odd"] == 0

# Build places and pairs on ring of 5 in BOTH Reading A and Reading B (via g0):
# Place a = 10 roots with max_m cT_m == +4/5 at index a (Q, u^c, e^c: su3_3 = +1)
# Pair {b, c} = 5-bar roots with two +3/5 entries at indices b, c (d^c, L: su3_3 = -1)!
# Also check the opposite chiral partner 5 (two -3/5 entries: su3_3 = +1)!
def build_ring5_matter(cTs):
    set50_p45 = [i for i in range(240) if max(ip8_frac(R[i], cTs[m]) for m in range(5)) == F(4, 5)]
    set50_p35 = [i for i in range(240) if sorted(ip8_frac(R[i], cTs[m]) for m in range(5))[-2:] == [F(3, 5), F(3, 5)]]
    p10 = {a: [i for i in set50_p45 if ip8_frac(R[i], cTs[a]) == F(4, 5)] for a in range(5)}
    p5bar = {}
    for b, c in itertools.combinations(range(5), 2):
        p5bar[(b, c)] = [i for i in set50_p35 if ip8_frac(R[i], cTs[b]) == F(3, 5) and ip8_frac(R[i], cTs[c]) == F(3, 5)]
        assert len(p5bar[(b, c)]) == 5
    return p10, p5bar

p10_A, p5_A = build_ring5_matter(cT_A)
p10_B, p5_B = build_ring5_matter(cT_B)

# 1. ALL 31 non-empty subsets of the 5 places using full SU(5) place-10 + pair-5bar matter in BOTH A and B!
say("=== 1. Full SU(5) subset matter (10 on p in S + 5-bar on {q,r} <= S): ALL 31 subsets ===")
def test_31_subsets(tag, C_r, sw, p10, p5, charges_dict):
    by_k = collections.defaultdict(lambda: collections.Counter())
    sample_by_k = {}
    for mask in range(1, 32):
        sub = tuple(a for a in range(5) if (mask >> a) & 1)
        k = len(sub)
        S = [i for a in sub for i in p10[a]] + [i for b, c in itertools.combinations(sub, 2) for i in p5[(b, c)]]
        row = {"sub": sub, "n_roots": len(S), "charges": {}}
        for cn, Yv in charges_dict.items():
            an = anom(C_r, sw, Yv, S)
            ok = is_free(an)
            by_k[k][(cn, ok)] += 1
            row["charges"][cn] = {"free": ok, "anom": {ak: str(av) for ak, av in an.items()}}
        if k not in sample_by_k:
            sample_by_k[k] = row
    say(f"  [{tag}] Summary by generation/place count k = 1..5 (count free / total):")
    for k in range(1, 6):
        n_tot = math.comb(5, k)
        free_str = {cn: by_k[k][(cn, True)] for cn in charges_dict}
        ex_an = {cn: sample_by_k[k]["charges"][cn]["anom"] for cn in charges_dict}
        say(f"    k={k} ({sample_by_k[k]['n_roots']:3d} roots, {n_tot:2d} subsets): free_counts={free_str}")
        if k in (1, 2, 3, 4, 5):
            for cn in charges_dict:
                say(f"      sample sub={sample_by_k[k]['sub']} {cn:18s}: free={sample_by_k[k]['charges'][cn]['free']} anom={ex_an[cn]}")
    return sample_by_k

charges_ringA = {
    "Y_A": YAv,
    "Y_A/5-cT_1": tuple(YAv[j]/5 - cT_A[1][j] for j in range(8)),
    "Y_A/5-cT_2": tuple(YAv[j]/5 - cT_A[2][j] for j in range(8)),
    "Y_A/5-(cT_1+cT_2)/2": tuple(YAv[j]/5 - (cT_A[1][j]+cT_A[2][j])/2 for j in range(8)),
    "cT_1": cT_A[1],
    "Y_old_pullback": Yold_A,
}
charges_ringB = {
    "Y_H=g(Y_A)": YHv,
    "Y_H/5-cT_B1": tuple(YHv[j]/5 - cT_B[1][j] for j in range(8)),
    "Y_H/5-cT_B2": tuple(YHv[j]/5 - cT_B[2][j] for j in range(8)),
    "Y_old": Yold_v,
}
res_A31 = test_31_subsets("Reading A (W ring)", CA, gam_A, p10_A, p5_A, charges_ringA)
res_B31 = test_31_subsets("Reading B (H ring via g0)", CB, a2r, p10_B, p5_B, charges_ringB)

# 2. Subsets of the 4 SM copies (Reading B copy 1..4 & Reading A pullback g0^-1(copy 1..4)): 15 non-empty subsets
say("\n=== 2. Subsets of the 4 copies {1,2,3,4} (15 non-empty subsets) under Y_A, Y_old, marking U(1) ===")
GIP_0 = np.array([IDX[tuple(int(z) for z in (g0_inv @ r))] for r in R])
copies_B = {k: [i for i in range(240) if LB[i]["copy"] == k] for k in (1, 2, 3, 4)}
copies_A = {k: [int(GIP_0[i]) for i in copies_B[k]] for k in (1, 2, 3, 4)}

copy_subsets_report = []
for mask in range(1, 16):
    sub = tuple(k for k in (1, 2, 3, 4) if (mask >> (k - 1)) & 1)
    SA = [i for k in sub for i in copies_A[k]]
    SB = [i for k in sub for i in copies_B[k]]
    row = {
        "copies": list(sub), "n_roots": len(SA),
        "A_Y_A_free": is_free(anom(CA, gam_A, YAv, SA)),
        "A_Ym1_free": is_free(anom(CA, gam_A, charges_ringA["Y_A/5-cT_1"], SA)),
        "A_Ym2_free": is_free(anom(CA, gam_A, charges_ringA["Y_A/5-cT_2"], SA)),
        "A_cT1_free": is_free(anom(CA, gam_A, cT_A[1], SA)),
        "B_Yold_free": is_free(anom(CB, a2r, Yold_v, SB)),
        "B_YHm1_free": is_free(anom(CB, a2r, charges_ringB["Y_H/5-cT_B1"], SB)),
    }
    copy_subsets_report.append(row)
    say(f"  copies={str(list(sub)):12s} | A: Y_A={row['A_Y_A_free']} Ym1={row['A_Ym1_free']} Ym2={row['A_Ym2_free']} cT1={row['A_cT1_free']} | B: Y_old={row['B_Yold_free']} YHm1={row['B_YHm1_free']}")

# 3. Check chiral 64-root sets under marking U(1) (which signs of copies {1,2,3,4} preserve anomaly freedom, and how {1,2} vs {0,3,4} splits them!)
say("\n=== 3. Marking charges cT_{0..4} on copies 1..4 in A and B (2 marked vs 3 unmarked test) ===")
# Notice on Reading A: for copy 1..3, ONE place has cT=+4/5 (x6) +3/5 (x6) +2/5 (x2) +1 (x2) -> dominated by place!
# Which place m in 0..4 has max positive sum(cT_m) on copy k? Look at out.txt lines 93-96:
# Wait: copy 1 -> +56/5 at place 0! copy 2 -> +56/5 at place 4! copy 3 -> +56/5 at place 3!
# And copy 4 -> [-8/5, +12/5, +12/5, -8/5, -8/5] -> POSITIVE ONLY AT {1, 2} (the marked pair)!!
for k in (1, 2, 3, 4):
    s_A = [str(sum(ip8_frac(R[i], cT_A[m]) for i in copies_A[k])) for m in range(5)]
    s_B = [str(sum(ip8_frac(R[i], cT_B[m]) for i in copies_B[k])) for m in range(5)]
    say(f"  Copy {k}: sum cT_A[0..4]={s_A} | sum cT_B[0..4]={s_B} (identical!)")

# Also check Reading B's H-clock of 3 vs E7's clock of 3 on the 5 places!
# On H's ring of 5, check how F = s_7 s_8 or H^10 acts on cT_B!
# Wait: check W_7^4 (from E7 = nodes 0..6) on cT_A AND H^10 / F = s_7 s_8 on cT_B!
import lib_batch9 as ln9_mod
# Build s_7 = refl along node 6 (index 6 in 0..7) and s_8 = index 7:
S_mats = []
for k in range(8):
    e_k = np.zeros(8, dtype=np.int64); e_k[k] = 1
    S_mats.append(np.eye(8, dtype=np.int64) - np.outer(e_k, C8[k]))
W7 = np.eye(8, dtype=np.int64)
for k in ln9.OUT_ORDER_8:
    if k != 8: W7 = S_mats[k - 1] @ W7
W7_4 = np.linalg.matrix_power(W7, 4)
# Also check H^10 and F = S_7 S_8 on cT_B!
H10 = np.linalg.matrix_power(Hm, 10)
F_mat = S_mats[6] @ S_mats[7]
def perm_on_cT(M, cTs, name):
    p = []
    for m in range(5):
        vm = tuple(sum(F(int(M[r, j])) * cTs[m][j] for j in range(8)) for r in range(8))
        hits = [idx for idx in range(5) if cTs[idx] == vm]
        p.append(hits[0] if hits else -1)
    say(f"  {name}: {p}")
    return p
w74_on_cTA = perm_on_cT(W7_4, cT_A, "E7 W_7^4 on cT_A[0..4]")
h10_on_cTB = perm_on_cT(H10, cT_B, "H^10 on cT_B[0..4]")
f78_on_cTB = perm_on_cT(F_mat, cT_B, "s_7 s_8 on cT_B[0..4]")

RES = {
    "ringA_31_subsets_sample": {str(k): v for k, v in res_A31.items()},
    "ringB_31_subsets_sample": {str(k): v for k, v in res_B31.items()},
    "copy_15_subsets": copy_subsets_report,
    "w74_on_cTA": w74_on_cTA,
}
(D / "supplement_results.json").write_text(json.dumps(RES, indent=2))
(D / "supplement_out.txt").write_text("\n".join(lines) + "\n")
say("Done.")
