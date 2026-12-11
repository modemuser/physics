"""B3: Bodies of roots on different links (4 copies of one kind, a gen's 16, electron {e_L, e_R} on 4 links)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

import itertools
from collections import Counter, defaultdict
from common import ROOTS, TL, OLD, OL, BVEC, places
from physics import e8, tick, spacetime, frame
from physics.e8 import inner

print("=== B3: Bodies of roots on different links ===")
LINKS = spacetime.null_links(12)

def eval_4tuple(rlist):
    """Return (all_perp_bool, link_m2, E8_sq, E12_tot, unit_link_E12_sq, T)."""
    perp = all(inner(rlist[i], rlist[j]) == 0 for i in range(4) for j in range(i + 1, 4))
    fs = [inner(r, BVEC) for r in rlist]
    T = sum(fs)
    link_m2 = T * T - sum(f * f for f in fs)
    sum_r = tuple(sum(r[k] for r in rlist) for k in range(8))
    e8_sq = inner(sum_r, sum_r)
    e12_tot = e8_sq - link_m2
    # Unit-link body V_unit = sum (r_i + n_i): E12 form of sum n_i is <w,w> = -12
    unit_e12 = e8_sq - 12
    return perp, link_m2, e8_sq, e12_tot, unit_e12, T

# 1. Electron assignments {e_L, e_R} in TL, OLD, and OL
print("\n-- 1. Electron assignments {e_L, e_R} on 4 links --")
sets_e = {
    "TL {L(-1), e^c(+1)}": [r for r in ROOTS if (TL[r].kind == "L" and TL[r].charge == -1) or TL[r].kind == "e^c"],
    "TL {L(-1), e^c, Lbar(+1), ebar(-1)}": [r for r in ROOTS if (TL[r].kind in ("L", "Lbar") and abs(TL[r].charge) == 1) or TL[r].kind in ("e^c", "ebar")],
    "OL {e, e^c} (all 4 copies)": [r for r in ROOTS if OL[r].kind in ("e", "e^c")],
    "OL {e, -e^c} (same charge -1)": [r for r in ROOTS if OL[r].kind in ("e", "-e^c")],
    "OLD (via gN) {e, e^c}": [r for r in ROOTS if OLD[r].kind in ("e", "e^c")],
}

for label, pool in sets_e.items():
    perp_res = []
    all_link_m2 = Counter()
    all_e12 = Counter()
    n_p = len(pool)
    fs_p = [inner(r, BVEC) for r in pool]
    G_p = [[inner(pool[i], pool[j]) for j in range(n_p)] for i in range(n_p)]
    for i, j, k, l in itertools.product(range(n_p), repeat=4):
        T = fs_p[i] + fs_p[j] + fs_p[k] + fs_p[l]
        lm2 = T * T - (fs_p[i]**2 + fs_p[j]**2 + fs_p[k]**2 + fs_p[l]**2)
        e8sq = 8 + 2 * (G_p[i][j] + G_p[i][k] + G_p[i][l] + G_p[j][k] + G_p[j][l] + G_p[k][l])
        e12 = e8sq - lm2
        all_link_m2[lm2] += 1
        all_e12[e12] += 1
        if G_p[i][j] == 0 and G_p[i][k] == 0 and G_p[i][l] == 0 and G_p[j][k] == 0 and G_p[j][l] == 0 and G_p[k][l] == 0:
            u12 = e8sq - 12
            perp_res.append((lm2, e8sq, e12, u12, T, tuple((TL[pool[x]].kind, places(pool[x]), OL[pool[x]].kind, OL[pool[x]].generation) for x in (i, j, k, l))))
    print(f"\nPool {label} ({len(pool)} roots, {len(pool)**4} tuples):")
    print(f"  Perpendicular 4-tuples (CRY-1691 <r_i, r_j>=0): {len(perp_res)}")
    if perp_res:
        pm2 = Counter(x[0] for x in perp_res)
        pe12 = Counter(x[2] for x in perp_res)
        pu12 = Counter(x[3] for x in perp_res)
        print(f"    Perp link m^2 spectrum: {dict(sorted(pm2.items()))}")
        print(f"    Perp full E12_tot:      {dict(sorted(pe12.items()))}")
        print(f"    Perp unit-link E12_sq:  {dict(sorted(pu12.items()))} (note: e8_sq - 12 = -4 since perp gives e8_sq=8)")
        print(f"    Sample perp tuple: {perp_res[0][:5]} -> {perp_res[0][5]}")
    print(f"  Unrestricted link m^2 ({len(all_link_m2)} distinct): {dict(sorted(all_link_m2.items()))}")
    print(f"  Unrestricted full E12_tot ({len(all_e12)} distinct): {dict(sorted(all_e12.items()))}")

# 2. Four copies of one kind (OL copies 1,2,3,4 on the 4 links; and TL 4-cycles / subsets)
print("\n-- 2. Four copies of one kind on the 4 links (OL copies 1,2,3,4; one colour where coloured) --")
for k in ["e", "nu", "e^c", "nu^c", "u", "d", "u^c", "d^c"]:
    # Group by colour in OL:
    by_col = defaultdict(dict)
    for r in ROOTS:
        lab = OL[r]
        if lab.kind == k and lab.generation in (1, 2, 3, 4):
            by_col[lab.colour][lab.generation] = r
    for col, gmap in sorted(by_col.items()):
        tup = [gmap[1], gmap[2], gmap[3], gmap[4]]
        perp, lm2, e8sq, e12, u12, T = eval_4tuple(tup)
        prods = sorted(set(inner(tup[i], tup[j]) for i in range(4) for j in range(i + 1, 4)))
        print(f"  OL {k:4s} col={str(col):8s}: fs={[inner(x,BVEC) for x in tup]}, prods={prods}, perp={perp}, link_m2={lm2}, E8={e8sq}, E12_tot={e12}")

# 3. A generation's 16 partitioned onto 4 links (OL copy 1, and TL place 1+12? Wait: in TL, a gen is 16? Let's check!)
print("\n-- 3. A generation's 16 (OL copies 1..4) as 4 groups of 4 on the 4 links --")
for gen in (1, 2, 3, 4):
    g16 = [r for r in ROOTS if OL[r].generation == gen]
    assert len(g16) == 16
    # Partition A: 4 groups of 4 by SU(5)/weak kind: L (e,nu + e^c,nu^c? Wait: L=2, R=2, Q=6, uc+dc=6).
    # Partition into 4 groups of 4 roots each:
    # Group 1: (e, nu, e^c, nu^c) [4 leptons]; Group 2..4: each of the 3 quark colours paired with its anticolour (u_c, d_c, u^c_{-c}, d^c_{-c}) [4 roots each]!
    g_lep = [r for r in g16 if OL[r].colour == (0, 0)]
    cols_q = sorted(set(OL[r].colour for r in g16 if OL[r].kind in ("u", "d")))
    groups = [g_lep]
    for c in cols_q:
        neg_c = (-c[0], -c[1])
        groups.append([r for r in g16 if OL[r].colour in (c, neg_c)])
    assert [len(g) for g in groups] == [4, 4, 4, 4]
    fs_4 = [sum(inner(r, BVEC) for r in g) for g in groups]
    T_4 = sum(fs_4)
    m2_4 = T_4 * T_4 - sum(f * f for f in fs_4)
    sum_16 = tuple(sum(r[k] for r in g16) for k in range(8))
    e8_16 = inner(sum_16, sum_16)
    print(f"  OL copy {gen}: sum(f) of 16 = {T_4}, 4x4 colour-pair fs={fs_4}, link m^2={m2_4}, E8_sq={e8_16}, E12_tot={e8_16 - m2_4}")
