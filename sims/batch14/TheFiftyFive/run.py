#!/usr/bin/env python3
"""B4 TheFiftyFive: Reading A (55 matter roots meeting {3,4}) and Reading B (copy 4 vs copies 1-3). Exact."""
import sys, json, collections, itertools, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
import numpy as np
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
import lib_hinge as lh

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
PR = R @ C @ R.T
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
def rid(v): return IDX.get(tuple(int(x) for x in v))
def ip(u, v): return int(np.asarray(u) @ C @ np.asarray(v))
def fip(u, v): return sum(Fr(u[i]) * int(C[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if C[i, j])
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)

LA = ln9.RA['labels']; KIND = [l['kind'] for l in LA]
LB = ln9.RB['labels']
YAv = tuple(ln9.RA['Yv']); YBv = tuple(ln9.RB['Yv'])
cT = [tuple(x) for x in ln9.RA['c_turn']]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET = [involved(y) for y in Y5]

W = ln9.W_MAT.astype(np.int64)
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o
def clockset(M, n):
    Pm = sum(mpow(M, k) for k in range(n))
    return [i for i in range(N) if not (Pm @ R[i]).any()]
def chain(Sx):
    Sx = sorted(Sx); a = Sx[0]; b = [x for x in Sx if PR[a, x] == -1][0]; return a, b
a_c, b_c = chain(clockset(W, 3))
gam_i = [i for i in range(N) if (W @ R[i] == -R[i]).all()][0]

def anom_A(S_):
    tot = dict(su3_3=Fr(0), su3_2_u1=Fr(0), su2_2_u1=Fr(0), u1_3=Fr(0), grav=Fr(0), w=Fr(0))
    for s in S_:
        x = int(PR[s, a_c]) + 2 * int(PR[s, b_c]); y = LA[s]['Y']; t = int(PR[s, gam_i])
        tot['su3_3'] += Fr(x**3, -6); tot['su3_2_u1'] += y * Fr(x*x, 6)
        tot['su2_2_u1'] += y * Fr(t*t, 2); tot['u1_3'] += y**3; tot['grav'] += y; tot['w'] += Fr(t*t, 2)
    tot['witten_odd'] = int(tot['w']) % 2
    del tot['w']
    return {k: str(v) for k, v in tot.items()}, all(v == 0 for v in tot.values())

# Roots of turning A4 (r_{a,b} = cT_a - cT_b)
RRW = {}
for a in range(5):
    for b in range(5):
        if a != b:
            RRW[(a, b)] = rid(tuple(int(Fr(cT[a][k]) - Fr(cT[b][k])) for k in range(8)))
            assert RRW[(a, b)] is not None

MAT_A = [i for i in range(N) if KIND[i] in ('Q', 'u^c', 'd^c', 'L', 'e^c')]
TRIPLE45 = [i for i in MAT_A if SET[i] and set(SET[i]) <= {0, 1, 2}]
FIFTYFIVE = [i for i in MAT_A if SET[i] and not set(SET[i]) <= {0, 1, 2}]
NEG_FF = [int(NEG[i]) for i in FIFTYFIVE]
assert len(TRIPLE45) == 45 and len(FIFTYFIVE) == 55

say("=== (a) Decomposition of the 55 under SM and SU(3)_triple x SU(2)_pair x U(1)_triple ===")
# SU(3)_triple simple roots r_{0,1}, r_{1,2}; SU(2)_pair root r_{3,4}
r01, r12, r34 = RRW[(0, 1)], RRW[(1, 2)], RRW[(3, 4)]
# U(1)_triple charge: sum_{a in 0,1,2} <r, cT_a> / 5 (or 3*Y5[0..2]) -> integer in units of 1/5
def rep_A(i):
    d01, d12, d34 = int(PR[i, r01]), int(PR[i, r12]), int(PR[i, r34])
    su3t = "1" if (d01, d12) == (0, 0) else ("3/3b" if (abs(d01) + abs(d12) <= 2) else "other")
    # exact orbit size under r01, r12
    su2p = "1" if d34 == 0 else ("2" if abs(d34) == 1 else "3")
    u1t = Fr(sum(Y5[i][a] for a in range(3)), 5)
    return (KIND[i], LA[i]['col'], LA[i]['wk'], str(LA[i]['Y']), SET[i], (d01, d12), su2p, str(u1t))

# Group 55 into multiplets under SM x SU(3)_triple x SU(2)_pair
gens_group = [refl(R[x]) for x in (a_c, b_c, gam_i, r01, r12, r34)]
def perm(M): return np.array([IDX[tuple(int(v) for v in (M @ r))] for r in R], dtype=np.int64)
p_gens = [perm(m) for m in gens_group]
par = list(range(N))
def find(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
for pp in p_gens:
    for i in range(N):
        a, b = find(i), find(int(pp[i]))
        if a != b: par[a] = b
comps55 = collections.defaultdict(list)
for i in FIFTYFIVE: comps55[find(i)].append(i)
mults55 = []
for cid, idxs in sorted(comps55.items(), key=lambda kv: (-len(kv[1]), KIND[kv[1][0]])):
    kinds = sorted(set(KIND[i] for i in idxs))
    sets = sorted(set(SET[i] for i in idxs))
    su3_w = sorted(set((int(PR[i, r01]), int(PR[i, r12])) for i in idxs))
    su2_w = sorted(set(int(PR[i, r34]) for i in idxs))
    u1t = sorted(set(str(Fr(sum(Y5[i][a] for a in range(3)), 5)) for i in idxs))
    sm = (LA[idxs[0]]['col'], LA[idxs[0]]['wk'], str(LA[idxs[0]]['Y']))
    # Determine exact SU(3)_triple rep (1, 3, 3bar)
    if len(su3_w) == 1: su3_rep = "1"
    elif (1, 0) in su3_w: su3_rep = "3"
    elif (0, 1) in su3_w: su3_rep = "3bar"
    else: su3_rep = str(su3_w)
    su2_rep = "2" if len(su2_w) == 2 else "1"
    row = dict(size=len(idxs), kind=kinds, SM=sm, SU3_triple=su3_rep, SU2_pair=su2_rep, U1_triple=u1t, places=sets)
    mults55.append(row)
    say(f"  multiplet size={len(idxs):2} kind={kinds[0]:4} SM={sm} (SU3_t, SU2_p, U1_t)=({su3_rep}, {su2_rep}, {u1t[0]}) places={sets}")
RES["part_a_55_multiplets"] = mults55

# === (b) Every triple a + b + c = 0 with a in 55 and b in 55 or -55 ===
say("\n=== (b) All triples a + b + c = 0 with a in 55 and b in (55 or -55) ===")
FF_set = set(FIFTYFIVE); NFF_set = set(NEG_FF); T45_set = set(TRIPLE45)
triples_same = collections.Counter()
triples_opp  = collections.Counter()
# Also track which c can touch the 45 (i.e. does c + x + y = 0 for x in 45, y in anything?)
c_touches_45 = {}
for i in range(N):
    touches = False
    for x in TRIPLE45:
        y = rid(-(R[i] + R[x]))
        if y is not None and y in MAT_A: # Wait: or y in any matter/opposite
            touches = True; break
        # also check x in 45, y in -45 or y in 55
        if y is not None and (y in T45_set or y in FF_set or y in NFF_set):
            touches = True; break
    c_touches_45[i] = touches

# Better: define explicitly whether switching on c (as a VEV: a + b + c = 0) gives any mass term involving the 45!
def touches_45_if_vev(c_idx):
    hits = []
    for x in TRIPLE45:
        y = rid(-(R[c_idx] + R[x]))
        if y is not None:
            hits.append((KIND[x], SET[x], KIND[y], SET[y]))
    return hits

for ia, a in enumerate(FIFTYFIVE):
    for b in FIFTYFIVE[ia:]:
        c = rid(-(R[a] + R[b]))
        if c is not None:
            t45 = len(touches_45_if_vev(c)) > 0
            triples_same[(KIND[a], SET[a], KIND[b], SET[b], KIND[c], SET[c], LA[c]['col'], LA[c]['wk'], str(LA[c]['Y']), t45)] += 1
    for b in NEG_FF:
        c = rid(-(R[a] + R[b]))
        if c is not None:
            t45 = len(touches_45_if_vev(c)) > 0
            triples_opp[(KIND[a], SET[a], KIND[b], SET[b], KIND[c], SET[c], LA[c]['col'], LA[c]['wk'], str(LA[c]['Y']), t45)] += 1

say("  Triples a + b + c = 0 with a, b in 55:", sum(triples_same.values()), "types:", len(triples_same))
by_c_same = collections.Counter()
for k, v in triples_same.items(): by_c_same[(k[4], k[5], k[6], k[7], k[8], k[9])] += v
for k, v in sorted(by_c_same.items()):
    say(f"    c={k[0]} places={k[1]} SM=({k[2]},{k[3]},{k[4]}) touches_45={k[5]} : {v} triples")

say("  Triples a + b + c = 0 with a in 55, b in -55:", sum(triples_opp.values()), "types:", len(triples_opp))
by_c_opp = collections.Counter()
for k, v in triples_opp.items(): by_c_opp[(k[4], k[5], k[6], k[7], k[8], k[9])] += v
for k, v in sorted(by_c_opp.items()):
    say(f"    c={k[0]} places={k[1]} SM=({k[2]},{k[3]},{k[4]}) touches_45={k[5]} : {v} triples")

# Check which c in triples_opp NEVER touch the 45!
safe_c_same = [k for k in by_c_same if not k[5]]
safe_c_opp  = [k for k in by_c_opp if not k[5]]
say("  c in (55, 55, c) not touching 45:", safe_c_same)
say("  c in (55, -55, c) not touching 45:", safe_c_opp)
# Check how many of the 55 can be paired by safe c (specifically singlet steps r_{3,4}, r_{4,3}, or neutral scalars)!
safe_c_indices = [i for i in range(N) if len(touches_45_if_vev(i)) == 0]
say("  ALL roots c in E8 that have NO triple (45, anything, c) [safe from touching 45]:", len(safe_c_indices),
    dict(collections.Counter((KIND[i], SET[i]) for i in safe_c_indices)))
# Wait! What about pairing inside 55 + (-55) using ONLY safe c?
paired_55_by_safe = set()
for a in FIFTYFIVE:
    for b in FIFTYFIVE + NEG_FF:
        c = rid(-(R[a] + R[b]))
        if c is not None and c in safe_c_indices:
            paired_55_by_safe.add(a)
say("  Roots of 55 paired by SOME safe c (not touching 45):", len(paired_55_by_safe), "of 55; unpaired:", len(FF_set - paired_55_by_safe))
# Specifically by safe singlets / neutral steps (SM singlet: col='1', wk='1', Y=0):
safe_singlets = [i for i in safe_c_indices if LA[i]['col'] == '1' and LA[i]['wk'] == '1' and LA[i]['Y'] == 0]
paired_by_safe_singlets = set()
for a in FIFTYFIVE:
    for b in FIFTYFIVE + NEG_FF:
        c = rid(-(R[a] + R[b]))
        if c is not None and c in safe_singlets:
            paired_by_safe_singlets.add(a)
say("  Safe SM singlets:", len(safe_singlets), [(KIND[i], SET[i]) for i in safe_singlets],
    "-> pair how many of 55:", len(paired_by_safe_singlets),
    "unpaired:", dict(collections.Counter((KIND[i], SET[i]) for i in FF_set - paired_by_safe_singlets)))
RES["part_b"] = dict(
    by_c_same={str(k): v for k, v in by_c_same.items()},
    by_c_opp={str(k): v for k, v in by_c_opp.items()},
    safe_c_count=len(safe_c_indices),
    paired_55_by_safe=len(paired_55_by_safe),
    safe_singlets=[(KIND[i], SET[i]) for i in safe_singlets],
    paired_by_safe_singlets=len(paired_by_safe_singlets),
)

# === (c) Fixed link {3, 4} switched on ===
say("\n=== (c) After fixed link {3, 4} (L^0 and Lbar^0 on {3, 4}) is switched on ===")
h34 = [i for i in range(N) if KIND[i] in ('L', 'Lbar') and SET[i] == (3, 4) and LA[i]['Q'] == 0]
say("  Neutral Higgs roots on {3,4}:", [(i, KIND[i], str(LA[i]['Y'])) for i in h34])
# Massless remainder among MAT_A (100 roots):
paired_in_100 = set()
for a in MAT_A:
    for b in MAT_A:
        c = rid(-(R[a] + R[b]))
        if c in h34:
            paired_in_100.add(a); paired_in_100.add(b)
massless_100 = [i for i in MAT_A if i not in paired_in_100]
say("  In M_A (100 roots): paired (massive) =", len(paired_in_100),
    dict(collections.Counter((KIND[i], str(LA[i]['Q']), SET[i] <= (0,1,2) if set(SET[i]) <= {0,1,2} else 'meets34') for i in paired_in_100)))
say("  In M_A (100 roots): massless =", len(massless_100),
    dict(collections.Counter((KIND[i], str(LA[i]['Q']), 'triple' if set(SET[i]) <= {0,1,2} else 'meets34') for i in massless_100)))
anom_m100, free_m100 = anom_A(massless_100)
say("  Anomaly of massless_100:", anom_m100, "free:", free_m100)
# Also check on all 200 (MAT_A + -MAT_A) with h34:
ALL200 = MAT_A + [int(NEG[i]) for i in MAT_A]
paired_in_200 = set()
for a in ALL200:
    for b in ALL200:
        c = rid(-(R[a] + R[b]))
        if c in h34:
            paired_in_200.add(a); paired_in_200.add(b)
massless_200 = [i for i in ALL200 if i not in paired_in_200]
say("  In 200 (matter + mirror): paired =", len(paired_in_200), "; massless =", len(massless_200))
# Check if massless_100 is 3 generations + something:
say("  Massless_100 by kind and charge:", dict(collections.Counter((KIND[i], LA[i]['col'], LA[i]['wk'], str(LA[i]['Y']), str(LA[i]['Q'])) for i in massless_100)))
RES["part_c"] = dict(
    paired_100=len(paired_in_100), massless_100=len(massless_100),
    anom_massless_100=anom_m100, free_massless_100=free_m100,
    massless_100_counts={str(k): v for k, v in collections.Counter((KIND[i], str(LA[i]['Q']), 'triple' if set(SET[i]) <= {0,1,2} else 'meets34') for i in massless_100).items()},
    paired_200=len(paired_in_200), massless_200=len(massless_200),
)

# === (d) Reading B: copy 4 against copies 1-3 ===
say("\n=== (d) Reading B: copy 4 against copies 1-3 ===")
M_B = [i for i in range(N) if (LB[i]['copy'] or 0) > 0]
COPY4 = [i for i in M_B if LB[i]['copy'] == 4]
COPY123 = [i for i in M_B if LB[i]['copy'] in (1, 2, 3)]
NEG_C4 = [int(NEG[i]) for i in COPY4]
# Check anomalies of COPY4 and COPY123 under Reading B (nodes 1,3 colour, node 2 weak, Y_B)
a1r, a3r, a2r = IDX[(1,0,0,0,0,0,0,0)], IDX[(0,0,1,0,0,0,0,0)], IDX[(0,1,0,0,0,0,0,0)]
def anom_B(S_):
    tot = dict(su3_3=Fr(0), su3_2_u1=Fr(0), su2_2_u1=Fr(0), u1_3=Fr(0), grav=Fr(0), w=Fr(0))
    for s in S_:
        x = int(PR[s, a1r]) + 2 * int(PR[s, a3r]); y = LB[s]['Y']; t = int(PR[s, a2r])
        tot['su3_3'] += Fr(x**3, -6); tot['su3_2_u1'] += y * Fr(x*x, 6)
        tot['su2_2_u1'] += y * Fr(t*t, 2); tot['u1_3'] += y**3; tot['grav'] += y; tot['w'] += Fr(t*t, 2)
    tot['witten_odd'] = int(tot['w']) % 2; del tot['w']
    return {k: str(v) for k, v in tot.items()}, all(v == 0 for v in tot.values())

say("  Copy 4 (16) anomaly-free:", anom_B(COPY4)[1], "; Copies 1..3 (48) anomaly-free:", anom_B(COPY123)[1])
# Triples a + b + c = 0 with a in COPY4, b in COPY4 or -COPY4
c_touches_123 = {}
for i in range(N):
    c_touches_123[i] = any(rid(-(R[i] + R[x])) is not None for x in COPY123)
b_same = collections.Counter(); b_opp = collections.Counter()
for ia, a in enumerate(COPY4):
    for b in COPY4[ia:]:
        c = rid(-(R[a] + R[b]))
        if c is not None: b_same[(LB[c]['cls'], LB[c]['name'], LB[c]['copy'], c_touches_123[c])] += 1
    for b in NEG_C4:
        c = rid(-(R[a] + R[b]))
        if c is not None: b_opp[(LB[c]['cls'], LB[c]['name'], LB[c]['copy'], c_touches_123[c])] += 1
say("  (Copy 4, Copy 4, c) triples:", dict(b_same))
say("  (Copy 4, -Copy 4, c) triples:", dict(b_opp))
safe_B = [i for i in range(N) if not c_touches_123[i]]
say("  Roots c not touching copies 1..3 at all:", len(safe_B), dict(collections.Counter((LB[i]['cls'], LB[i]['name'], LB[i]['copy']) for i in safe_B)))
# Check which of COPY4 can pair via safe_B with COPY4 or -COPY4:
paired_C4_safe = {a for a in COPY4 for b in COPY4 + NEG_C4 if (c := rid(-(R[a] + R[b]))) is not None and c in safe_B}
say("  Copy 4 roots paired by safe_B:", len(paired_C4_safe), "of 16")
# Neutral Higgs roots of Reading B: cls == 'higgs' (or check which neutral colourless weak doublets exist in B)
higgs_B = [i for i in range(N) if LB[i]['col_w'] == (0, 0) and LB[i]['Q'] == 0 and abs(LB[i]['T3']) == Fr(1, 2)]
say("  Neutral Higgs-like roots in Reading B:", len(higgs_B), [(i, LB[i]['cls'], LB[i]['name']) for i in higgs_B])
# Check which roots in M_B pair via each Higgs root (e.g. Higgs touching Copy 4 only?)
for hi in higgs_B:
    t4 = sum(1 for a in COPY4 for b in COPY4 if rid(-(R[a]+R[b])) == hi)
    t123 = sum(1 for a in COPY123 for b in COPY123 if rid(-(R[a]+R[b])) == hi)
    tcross = sum(1 for a in COPY4 for b in COPY123 if rid(-(R[a]+R[b])) == hi)
    if t4 or t123 or tcross:
        say(f"    Higgs {LB[hi]['cls']} {LB[hi]['name']}: (4,4)={t4}, (123,123)={t123}, (4,123)={tcross}")

RES["part_d"] = dict(
    copy4_free=anom_B(COPY4)[1], copy123_free=anom_B(COPY123)[1],
    b_same={str(k): v for k, v in b_same.items()},
    b_opp={str(k): v for k, v in b_opp.items()},
    safe_B_count=len(safe_B), paired_C4_safe=len(paired_C4_safe)
)

json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")
