#!/usr/bin/env python3
"""B9: Four generations with the marked pair (Readings A & B)."""
import collections, itertools, json, sys, time
from fractions import Fraction as F
from pathlib import Path
import numpy as np

sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
sys.path.insert(0, ROOT + "/sims/run1857")
import lib_batch9 as ln9
import lib_hinge as lh
from common import R, C8, PR, IDX, NEG, Wm, Hm, G as g0, GI as g0_inv, perm_of, LA, LB

D = Path(__file__).resolve().parent
t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:5.1f}s] " + " ".join(str(x) for x in a)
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
YAv = tuple(ln9.RA['Yv'])
YHv = tuple(sum(F(int(g0[i, j])) * YAv[j] for j in range(8)) for i in range(8))

cT_A = [tuple(x) for x in ln9.RA['c_turn']]
cS_A = [tuple(x) for x in ln9.RA['c_still']]
cT_B = [tuple(sum(F(int(g0[i, j])) * cT_A[m][j] for j in range(8)) for i in range(8)) for m in range(5)]
cS_B = [tuple(sum(F(int(g0[i, j])) * cS_A[m][j] for j in range(8)) for i in range(8)) for m in range(5)]

w_next = {}
for k in range(5):
    vk = tuple(sum(F(int(Wm[r, j])) * cT_A[k][j] for j in range(8)) for r in range(8))
    m = [m for m in range(5) if cT_A[m] == vk][0]
    w_next[k] = m
cyc_order = [0]
for _ in range(4): cyc_order.append(w_next[cyc_order[-1]])
say(f"W cyclic order on cT_A indices: {cyc_order}")

def group(C, sw, Yv):
    a, b = chain(C); return dict(a=a, b=b, sw=sw, Y=Yv, C=set(C))

def anom(Gp, S):
    a, b = Gp['a'], Gp['b']; Y = Gp['Y']; sw = Gp['sw']
    tot = dict(su3_3=F(0), su3_2_u1=F(0), su2_2_u1=F(0), u1_3=F(0), grav=F(0), w=F(0))
    for s in S:
        x = int(PR[s, a]) + 2 * int(PR[s, b])
        y = ip8_frac(R[s], Y)
        t = int(PR[s, sw])
        tot['su3_3'] += F(x**3, -6)
        tot['su3_2_u1'] += y * F(x * x, 6)
        tot['su2_2_u1'] += y * F(t * t, 2)
        tot['u1_3'] += y**3
        tot['grav'] += y
        tot['w'] += F(t * t, 2)
    tot['witten_odd'] = int(tot['w']) % 2 if tot['w'].denominator == 1 else 'frac'
    del tot['w']
    return tot

def is_free(a):
    return all(v == 0 for k, v in a.items() if k != 'witten_odd') and a['witten_odd'] == 0

M_B = [i for i in range(240) if (LB[i]['copy'] or 0) > 0]
GIP_0 = np.array([IDX[tuple(int(z) for z in (g0_inv @ r))] for r in R])
GP_0 = perm_of(g0)
M_A_img = [int(GIP_0[i]) for i in M_B]

# 1. Check all single and half-sum marking charges on g0^-1(old_matter) (64 chiral roots) in A and B
say("\n=== 1. Charge tests on 64 chiral roots (g0^-1(old_matter) in A, old_matter in B) ===")
Y_mid_A = tuple(YAv[j]/5 - (cT_A[1][j] + cT_A[2][j])/2 for j in range(8))
Y_diff_A = tuple(cT_A[1][j] - cT_A[2][j] for j in range(8))
charges_A = {
    "Y_A": YAv,
    "Y_A/5": tuple(YAv[j]/5 for j in range(8)),
    "Y_A/5 - cT_1": tuple(YAv[j]/5 - cT_A[1][j] for j in range(8)),
    "Y_A/5 - cT_2": tuple(YAv[j]/5 - cT_A[2][j] for j in range(8)),
    "Y_A/5 - (cT_1+cT_2)/2": Y_mid_A,
    "cT_1": cT_A[1],
    "cT_2": cT_A[2],
    "(cT_1+cT_2)/2": tuple((cT_A[1][j] + cT_A[2][j])/2 for j in range(8)),
    "cT_1 - cT_2": Y_diff_A,
    "Y_old_pullback": tuple(sum(F(int(g0_inv[i, j])) * F(lh.Yv[j]) for j in range(8)) for i in range(8)),
}
for cname, Yv in charges_A.items():
    anA = anom(group(CA, gam_A, Yv), M_A_img)
    Yv_B = tuple(sum(F(int(g0[i, j])) * Yv[j] for j in range(8)) for i in range(8))
    anB = anom(group(CB, a2r, Yv_B), M_B)
    assert anA == anB
    say(f"  {cname:22s} | free={str(is_free(anA)):5s} | anom={ {k:str(v) for k,v in anA.items()} }")

# 2. Full 240-root charge table & neutral roots under marking
say("\n=== 2. 240-root table & neutral roots under marking cT_1, cT_2 ===")
table_240 = []
neutral_c1_c2 = []
neutral_c1_plus_c2 = []
neutral_Y_m1 = []
neutral_Y_m2 = []
neutral_Y_mid = []
for i in range(240):
    c_vals = [ip8_frac(R[i], cT_A[m]) for m in range(5)]
    s_vals = [ip8_frac(R[i], cS_A[m]) for m in range(5)]
    yA = ip8_frac(R[i], YAv)
    t3A = F(int(PR[i, gam_A]), 2)
    ym1 = yA/5 - c_vals[1]
    ym2 = yA/5 - c_vals[2]
    ymid = yA/5 - (c_vals[1] + c_vals[2])/2
    row = {
        "idx": i,
        "kindA": LA[i]["kind"],
        "clsB": LB[int(GP_0[i])]["cls"],
        "copyB": LB[int(GP_0[i])]["copy"],
        "T3_A": str(t3A),
        "Y_A": str(yA),
        "cT": [str(x) for x in c_vals],
        "cS": [str(x) for x in s_vals],
        "Y_m1": str(ym1), "Y_m2": str(ym2), "Y_mid": str(ymid),
    }
    table_240.append(row)
    if c_vals[1] == 0 and c_vals[2] == 0: neutral_c1_c2.append(i)
    if c_vals[1] + c_vals[2] == 0: neutral_c1_plus_c2.append(i)
    if ym1 == 0: neutral_Y_m1.append(i)
    if ym2 == 0: neutral_Y_m2.append(i)
    if ymid == 0: neutral_Y_mid.append(i)

say(f"  Neutral counts (of 240): cT1=cT2=0: {len(neutral_c1_c2)}, cT1+cT2=0: {len(neutral_c1_plus_c2)}, Y_m1=0: {len(neutral_Y_m1)}, Y_m2=0: {len(neutral_Y_m2)}, Y_mid=0: {len(neutral_Y_mid)}")
say("  Kinds in cT1=cT2=0 (Reading A):", dict(collections.Counter(LA[i]["kind"] for i in neutral_c1_c2)))
say("  Classes in cT1=cT2=0 (Reading B via g0):", dict(collections.Counter(LB[int(GP_0[i])]["cls"] for i in neutral_c1_c2)))
say("  Kinds in cT1+cT2=0 (Reading A):", dict(collections.Counter(LA[i]["kind"] for i in neutral_c1_plus_c2)))

def ga_multiplets(subset):
    sset = set(subset)
    g_roots = CA + [gam_A]
    seen = set(); orbs = []
    for r in subset:
        if r in seen: continue
        orb = {r}; q = collections.deque([r])
        while q:
            u = q.popleft()
            for gr in g_roots:
                for sgn in (1, -1):
                    v = tuple(int(x) for x in (R[u] + sgn * R[gr]))
                    if v in IDX and IDX[v] in sset and IDX[v] not in orb:
                        orb.add(IDX[v]); q.append(IDX[v])
        seen |= orb; orbs.append(sorted(orb))
    return orbs

orbs_neut = ga_multiplets(neutral_c1_c2)
say(f"  G_A multiplets inside cT1=cT2=0 ({len(orbs_neut)} multiplets): sizes {[len(o) for o in orbs_neut]}")
for o in orbs_neut:
    neg_o = {int(NEG[x]) for x in o}
    is_self = (set(o) == neg_o)
    k0 = LA[o[0]]["kind"]
    y0 = ip8_frac(R[o[0]], YAv)
    say(f"    size={len(o):2d} self_conj={str(is_self):5s} kindA={k0:14s} Y_A={str(y0):5s}")

# 3. Classify ALL 240 roots by their cT signatures
sig_counts = collections.Counter()
for i in range(240):
    cs = tuple(sorted(ip8_frac(R[i], cT_A[m]) for m in range(5)))
    sig_counts[cs] += 1
say("\n=== 3. cT sorted signatures across all 240 roots ===")
for k, v in sorted(sig_counts.items(), key=lambda kv: str(kv[0])):
    say(f"  {[str(x) for x in k]}: {v}")

sig_64 = collections.Counter()
for i in M_A_img:
    cv = [ip8_frac(R[i], cT_A[m]) for m in range(5)]
    sig_64[tuple(sorted(cv))] += 1
say("\n=== 4. cT patterns inside the 64 chiral roots g0^-1(old_matter) ===")
for k, v in sorted(sig_64.items(), key=lambda kv: str(kv[0])):
    say(f"  {[str(x) for x in k]}: {v}")

say("\n=== 5. g0^-1(copy k) for k=1..4 (16 roots each): cT values & marked-pair {1,2} split ===")
for copy_id in (1, 2, 3, 4):
    c_roots_B = [i for i in range(240) if LB[i]["copy"] == copy_id]
    c_roots_A = [int(GIP_0[i]) for i in c_roots_B]
    cv_list = collections.Counter(tuple(str(ip8_frac(R[r], cT_A[m])) for m in range(5)) for r in c_roots_A)
    an_Y_A = anom(group(CA, gam_A, YAv), c_roots_A)
    an_Ym1 = anom(group(CA, gam_A, tuple(YAv[j]/5 - cT_A[1][j] for j in range(8))), c_roots_A)
    an_Ym2 = anom(group(CA, gam_A, tuple(YAv[j]/5 - cT_A[2][j] for j in range(8))), c_roots_A)
    say(f"  Copy {copy_id}: Y_A anom={ {k:str(v) for k,v in an_Y_A.items()} }")
    say(f"          Ym1 anom={ {k:str(v) for k,v in an_Ym1.items()} } | Ym2 anom={ {k:str(v) for k,v in an_Ym2.items()} }")
    for cv, cnt in sorted(cv_list.items()):
        say(f"          cT={list(cv)} x {cnt}")

# 6. Five places on the turning ring
bA = np.array(ln9.B_A, dtype=np.int64)
set_50_pos45 = [i for i in range(240) if max(ip8_frac(R[i], cT_A[a]) for a in range(5)) == F(4,5)]
set_50_neg35 = [i for i in range(240) if min(ip8_frac(R[i], cT_A[a]) for a in range(5)) == F(-3,5)]
place_10 = {a: [i for i in set_50_pos45 if ip8_frac(R[i], cT_A[a]) == F(4,5)] for a in range(5)}

charges_to_test = {
    "Y_A": YAv,
    "Y_A/5-cT_1": tuple(YAv[j]/5 - cT_A[1][j] for j in range(8)),
    "Y_A/5-cT_2": tuple(YAv[j]/5 - cT_A[2][j] for j in range(8)),
    "Y_A/5-(cT_1+cT_2)/2": Y_mid_A,
}
say("\n=== 6. Subsets of place_10[0..4] (31 non-empty subsets) ===")
subset_results_10 = []
for mask in range(1, 32):
    sub = [a for a in range(5) if (mask >> a) & 1]
    S_roots = [i for a in sub for i in place_10[a]]
    entry = {"places": sub, "n_roots": len(S_roots)}
    for cn, Yv in charges_to_test.items():
        an = anom(group(CA, gam_A, Yv), S_roots)
        entry[cn] = is_free(an)
        entry[cn + "_su3_3"] = str(an["su3_3"])
        entry[cn + "_u1_3"] = str(an["u1_3"])
        entry[cn + "_witten"] = an["witten_odd"]
    subset_results_10.append(entry)
free_10 = [e for e in subset_results_10 if any(e[cn] for cn in charges_to_test)]
say(f"  Anomaly-free subsets of place_10[0..4]: {len(free_10)}")

say("\n=== 7. Actual D5 spinor 16s built on the turning ring ===")
def build_turning_16s():
    res16 = []
    for a in range(5):
        p10 = place_10[a]
        others = [x for x in range(5) if x != a]
        for b, c in itertools.combinations(others, 2):
            p5 = [i for i in set_50_neg35 if ip8_frac(R[i], cT_A[b]) == F(-3,5) and ip8_frac(R[i], cT_A[c]) == F(-3,5)]
            assert len(p5) == 5
            assert all(PR[u, v] in (0, 1) for u in p10 for v in p5)
            cands_1 = [i for i in range(240) if i not in p10 and i not in p5 and all(PR[i, u] in (0, 1) for u in p10 + p5)]
            for r1 in cands_1:
                S16 = p10 + p5 + [r1]
                assert all(PR[u, v] in (0, 1, 2) for u in S16 for v in S16)
                res16.append((a, (b, c), r1, S16))
    return res16

t16s = build_turning_16s()
say(f"  Found {len(t16s)} spinor-16s built on place_10[a] + pair {{b,c}} + 1 root")
an16_free = collections.Counter()
for a, bc, r1, S16 in t16s:
    for cn, Yv in charges_to_test.items():
        if is_free(anom(group(CA, gam_A, Yv), S16)):
            an16_free[(a, cn)] += 1
say(f"  Anomaly-free single 16s: {dict(an16_free)}")

t16_a0 = [(bc, r1, S16) for a, bc, r1, S16 in t16s if a == cyc_order[0]]
W6_p = perm_of(np.linalg.matrix_power(Wm, 6))
w6_turn = []
for k in range(5):
    vk = tuple(sum(F(int(np.linalg.matrix_power(Wm, 6)[r, j])) * cT_A[k][j] for j in range(8)) for r in range(8))
    w6_turn.append([m for m in range(5) if cT_A[m] == vk][0])
say(f"  W^6 on cT_A: {w6_turn}")

rep_hits_32 = []
for idx16, (bc, r1, S16_0) in enumerate(t16_a0):
    places_5 = [S16_0]
    cur = S16_0
    for _ in range(4):
        cur = [int(W6_p[x]) for x in cur]
        places_5.append(cur)
    for mask in range(1, 32):
        sub = [a for a in range(5) if (mask >> a) & 1]
        S_cat = [x for a in sub for x in places_5[a]]
        for cn, Yv in charges_to_test.items():
            if is_free(anom(group(CA, gam_A, Yv), S_cat)):
                rep_hits_32.append((idx16, bc, sub, cn, len(S_cat), len(set(S_cat))))

say(f"  Across all {len(t16_a0)} W^6-orbits of 16-plets x 31 subsets x 4 charges: {len(rep_hits_32)} anomaly-free hits!")
if rep_hits_32:
    by_len = collections.Counter((len(h[2]), h[3]) for h in rep_hits_32)
    say("    By (num_places, charge):", dict(by_len))
    for h in rep_hits_32[:10]:
        say("    sample:", h)

# Also check Reading B on M_B (old 4 copies) and copy_cT_sums:
say("\n=== 8. Reading B check (H, cT_B, M_B) and '3 + 1' test ===")
copy_cT_sums = {}
for copy_id in (1, 2, 3, 4):
    c_roots_B = [i for i in range(240) if LB[i]["copy"] == copy_id]
    c_roots_A = [int(GIP_0[i]) for i in c_roots_B]
    sums = [str(sum(ip8_frac(R[r], cT_A[m]) for r in c_roots_A)) for m in range(5)]
    copy_cT_sums[copy_id] = sums
    an_YH = anom(group(CB, a2r, YHv), c_roots_B)
    say(f"  Copy {copy_id}: sum cT_0..4 = {sums} | Y_H anom = { {k:str(v) for k,v in an_YH.items()} }")

RES = {
    "W_cyc_order_on_cT": cyc_order,
    "W6_perm_on_cT": w6_turn,
    "charge_tests_64": {cn: {"free": is_free(anom(group(CA, gam_A, Yv), M_A_img)), "anom": {k:str(v) for k,v in anom(group(CA, gam_A, Yv), M_A_img).items()}} for cn, Yv in charges_A.items()},
    "neutral_counts_240": {
        "cT1_eq_cT2_eq_0": len(neutral_c1_c2),
        "cT1_plus_cT2_eq_0": len(neutral_c1_plus_c2),
        "Y_m1_eq_0": len(neutral_Y_m1),
        "Y_m2_eq_0": len(neutral_Y_m2),
        "Y_mid_eq_0": len(neutral_Y_mid),
    },
    "turning_16s_count": len(t16s),
    "turning_16s_single_free": {str(k): v for k, v in an16_free.items()},
    "subset_32_hits_count": len(rep_hits_32),
    "subset_32_by_len_charge": {str(k): v for k, v in collections.Counter((len(h[2]), h[3]) for h in rep_hits_32).items()},
    "copy_cT_sums": copy_cT_sums,
    "table_240": table_240,
}
(D / "results.json").write_text(json.dumps(RES, indent=2))
(D / "out.txt").write_text("\n".join(lines) + "\n")
say("Done.")
