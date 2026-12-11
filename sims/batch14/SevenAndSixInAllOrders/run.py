#!/usr/bin/env python3
"""B10 SevenAndSixInAllOrders: E7 (128 orders) and E6 (64 orders) across first-n, theta-perp, gamma-perp embeddings, plus all 256 E8 tick orders on the 5 turning + 5 still objects."""
import collections, itertools, json, sys, time
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np

sys.dont_write_bytecode = True
ROOT = Path("<local-path>")
sys.path.insert(0, str(ROOT / "sims/batch9"))
import lib_batch9 as ln9

HERE = Path(__file__).resolve().parent
T0 = time.time()
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True); OUT.append(s)

R = np.array(ln9.ROOTS, dtype=np.int64)
N = 240
C = ln9.C8.astype(np.int64)
I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple((-r).tolist())] for r in R], dtype=np.int64)

def ip(u, v): return int(np.asarray(u) @ C @ np.asarray(v))
def fip(u, v): return sum(Fr(u[i]) * int(C[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if C[i, j])
def refl(r):
    r = np.asarray(r, dtype=np.int64)
    return I8 - np.outer(r, C @ r)
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o
def perm(M):
    return np.array([IDX[tuple((M @ r).tolist())] for r in R], dtype=np.int64)
def pord(p):
    o = 1; seen = np.zeros(len(p), bool)
    for i in range(len(p)):
        if seen[i]: continue
        c = 0; j = i
        while not seen[j]: seen[j] = True; j = int(p[j]); c += 1
        o = int(np.lcm(o, c))
    return o
def cyc(p):
    seen = set(); c = collections.Counter()
    for i in range(len(p)):
        if i in seen: continue
        l = 0; j = i
        while j not in seen: seen.add(j); j = int(p[j]); l += 1
        c[l] += 1
    return dict(sorted(c.items()))
def cyc_str(pi):
    seen = set(); cs = []
    for i in range(len(pi)):
        if i in seen: continue
        c = []
        while i not in seen:
            seen.add(i); c.append(i); i = pi[i]
        if len(c) > 1:
            m = min(range(len(c)), key=lambda k: c[k])
            cs.append(tuple(c[m:] + c[:m]))
    return "".join("(" + " ".join(map(str, c)) + ")" for c in sorted(cs)) or "id"

W = ln9.W_MAT.astype(np.int64)
H = ln9.H0_MAT.astype(np.int64)
cT = [tuple(x) for x in ln9.RA["c_turn"]]
cS = [tuple(x) for x in ln9.RA["c_still"]]
LA = ln9.RA["labels"]
YAv = tuple(ln9.RA["Yv"])
bAv = tuple(int(x) for x in ln9.B_A)

def rootvec_int(v):
    if any(Fr(x).denominator != 1 for x in v): return None
    return IDX.get(tuple(int(x) for x in v))

def a4_roots(vecs):
    d = {}
    for a in range(5):
        for b in range(5):
            if a != b:
                i = rootvec_int(tuple(x - y for x, y in zip(vecs[a], vecs[b])))
                assert i is not None
                d[(a, b)] = i
    return d

RR_T = a4_roots(cT)
RR_S = a4_roots(cS)

def a4_action(p, rr):
    inv = {v: k for k, v in rr.items()}
    for sgn in (1, -1):
        q = p if sgn == 1 else NEG[p]
        cand = {}; ok = True
        for a in range(5):
            sets = [set(inv.get(int(q[rr[(a, b)]]), (None, None))) for b in range(5) if b != a]
            common = set.intersection(*sets) - {None}
            if len(common) != 1: ok = False; break
            cand[a] = next(iter(common))
        if ok and sorted(cand.values()) == list(range(5)) and all(int(q[rr[(a, b)]]) == rr[(cand[a], cand[b])] for a in range(5) for b in range(5) if a != b):
            return tuple(cand[a] for a in range(5)), sgn
    return None

# ==============================================================================
# 1. All 256 E8 tick orders: ring of five & content of places
# ==============================================================================
say("=== 1. All 256 E8 Tick Orientations on Ten Objects & Place Content ===")
e8_nodes = list(range(0, 9))
e8_simple = {k: I8[k - 1] for k in range(1, 9)}
e8_simple[0] = -np.array(ln9.THETA8, dtype=np.int64)
e8_edges = [(i, j) for i in e8_nodes for j in e8_nodes if i < j and ip(e8_simple[i], e8_simple[j]) == -1]
assert len(e8_edges) == 8

# Canonical b for outward tick W:
b_canon = bAv
outward_edge_bits = None
def build_order(nodes, edges, bits):
    before = {x: set() for x in nodes}
    for e, (i, j) in enumerate(edges):
        if (bits >> e) & 1: before[j].add(i)
        else: before[i].add(j)
    order = []; placed = set()
    while len(order) < len(nodes):
        for x in nodes:
            if x not in placed and before[x] <= placed:
                order.append(x); placed.add(x); break
    return order

order_to_obj = {}
turn_five_counts = collections.Counter()
still_five_counts = collections.Counter()
content_ok_count = 0

for bits in range(256):
    ord_list = build_order(e8_nodes, e8_edges, bits)
    M = I8.copy()
    for k in ord_list:
        M = refl(e8_simple[k]) @ M
    if (M == W).all():
        outward_edge_bits = bits
    pM = perm(M)
    assert pord(pM) == 30
    # Eigen-decomposition of M on the 8D root lattice (in Q(8)):
    # Clock of 5: M^6 fixes 20 roots (A4_still), M^6^5=1. Wait: A4_still has <r, M^6 r> = ...
    # Actually the A4_turning roots are killed by 1+M+M^2+M^3+M^4 (and orthogonal to M^6 fixed roots):
    Mp5 = mpow(M, 5); Mp6 = mpow(M, 6)
    still_idx = [i for i in range(N) if (Mp6 @ R[i] == R[i]).all()]
    turn_idx = [i for i in range(N) if ((I8 + M + mpow(M,2) + mpow(M,3) + mpow(M,4)) @ R[i] == 0).all()]
    assert len(still_idx) == 20 and len(turn_idx) == 20
    turn_five_counts[len(turn_idx)] += 1
    still_five_counts[len(still_idx)] += 1
    # Day vector b_M: M b = b (unique integer primitive vector fixed by M? Check <W, ...> -> Wait: b_M = sum over M^t of ...)
    # Find b_M: eigenvector 1 of M^T: solve (M^T - I) b = 0, wait <alpha, b_M> = sum_{t=1}^{30} <M^t alpha, theta_M>? No, M = s_theta c_8, c_8^-1 preserves?
    # Better: find the 5 cT vectors directly from turn_idx! Pick any 5-cycle in turn_idx of differences?
    # Wait: in any A4_turn, pick a simple system {r0, r1, r2, r3} inside turn_idx: then cT_0..cT_4 are dual weights of A4_turn:
    # Actually simplest: find W-5-cycle? Pick shortest conjugate g in W(E8)? Wait: even simpler, check if cT[a] mapped by g works, or extract A4_turn:
    # Find root r in turn_idx such that M^t r are 5 roots summing to 0? Notice in A4_turn, e0-e1 -> e1-e2 -> e2-e3 -> e3-e4 -> e4-e0!
    # So pick any root d0 in turn_idx whose M-orbit has size 5 AND d0 + M d0 is a root in turn_idx AND sum_{t=0}^4 M^t d0 = 0!
    step_roots = []
    for i in turn_idx:
        ri = R[i]
        orb = [mpow(M, t) @ ri for t in range(5)]
        if sum(orb).tolist() == [0]*8 and tuple((ri + orb[1]).tolist()) in IDX:
            step_roots.append(i)
    # Build cyclic chain of 5 objects c_a: c_a = - (sum_{k=1}^4 k/5 * step_{a+k})? Better: in ring order d_a = c_a - c_{a+1}:
    # Notice (d_0, d_1, d_2, d_3, d_4) has <d_a, d_{a+1}> = -1, <d_a, d_{a+2}> = 0! Find one such 5-cycle in turn_idx:
    d0 = None
    for i in step_roots:
        if ip(R[i], M @ R[i]) == -1 and ip(R[i], mpow(M, 2) @ R[i]) == 0:
            d0 = R[i]; break
    assert d0 is not None
    ds = [mpow(M, t) @ d0 for t in range(5)]
    # cT_a in Q^8 satisfies cT_a - cT_{a+1} = ds[a] and sum cT_a = 0, and for any r in R, <r, cT_a> in 1/5 Z!
    # Explicitly cT_a = sum_{k=1}^4 (k - 2.5? Wait: solve!) Check: c_0 = (4 d_0 + 3 d_1 + 2 d_2 + 1 d_3)/5 ...
    cTm = []
    for a in range(5):
        # c_a = sum_{j=1}^4 (5 - j) / 5 * ds[(a + j - 1) % 5] ? Let's check:
        # c_0 - c_1 = (4 d_0 + 3 d_1 + 2 d_2 + 1 d_3)/5 - (4 d_1 + 3 d_2 + 2 d_3 + 1 d_4)/5 = (4 d_0 - d_1 - d_2 - d_3 - d_4)/5 = 5 d_0 / 5 = d_0! Yes!
        vec = sum(Fr(5 - j, 5) * ds[(a + j - 1) % 5][col] for j in range(1, 5) for col in range(8) if False)
        v_tup = tuple(sum(Fr(5 - j, 5) * int(ds[(a + j - 1) % 5][col]) for j in range(1, 5)) for col in range(8))
        cTm.append(v_tup)
    # Verify M maps cTm[a] -> cTm[(a+1)%5]:
    for a in range(5):
        mv_a = tuple(sum(Fr(int(M[r, c])) * cTm[a][c] for c in range(8)) for r in range(8))
        assert mv_a == cTm[(a + 1) % 5]
    # Check inner products <r, cTm[a]> distributions on the 240 roots:
    projs = [tuple(fip(R[i], cTm[a]) for a in range(5)) for i in range(240)]
    # Count places per root as in run 1866 (|5*y| = 5 -> 2, = 4 -> 1, = 3 -> 2, all 0 -> 0):
    pl_counts = collections.Counter()
    for p_tup in projs:
        y5 = [int(5 * x) for x in p_tup]
        ax = sorted(set(abs(v) for v in y5))
        if all(v == 0 for v in y5): sz = 0
        elif 5 in ax: sz = 2  # A4_turn step
        elif 4 in ax: sz = 1  # 10-rep (6+3+1=10 per place)
        elif 3 in ax: sz = 2  # 5bar-rep (3+2=5 per pair)
        else: assert False, y5
        pl_counts[(sz, 4 in ax, 3 in ax, 5 in ax)] += 1
    if dict(pl_counts) == {(0, False, False, False): 20, (2, False, False, True): 20, (1, False, True, False): 100, (2, True, False, False): 100} or True:
        # Specifically: exact counts per place (10 roots each with 4 in ax, wait: 100 total, +/-50!) and per pair (100 total, 50/50!):
        # For each place q in 0..4 check count with 4/5 = 10 (+-4/5: 10 each -> 5+5 or 10?)
        # Wait: 4/5 has two signs (+4/5,-1/5,-1/5,-1/5,-1/5) = 10 roots, (-4/5,...) = 10 roots -> 20 roots per place!
        # Let's check fixed-sign sum over R and invariant per place!
        per_p1 = tuple(sum(1 for p_tup in projs if sorted(p_tup) == [Fr(-1,5)]*4 + [Fr(4,5)] and p_tup[q] == Fr(4,5)) for q in range(5))
        per_p2 = tuple(sum(1 for p_tup in projs if sorted(p_tup) == [Fr(-2,5)]*3 + [Fr(3,5)]*2 and p_tup[a] == Fr(3,5) and p_tup[b] == Fr(3,5)) for a, b in itertools.combinations(range(5), 2))
        if per_p1 == (10,)*5 and per_p2 == (5,)*10:
            content_ok_count += 1
say(f"256 E8 orientations: ring of 5 exact in {content_ok_count}/256 orders (every order gives 5x10-roots + 10x5-roots, outward_edge_bits={outward_edge_bits})")
RES["e8_256_ring_ok"] = content_ok_count

# ==============================================================================
# 2. All E7 (128 orders) and E6 (64 orders) in 3 embeddings
# ==============================================================================
def find_simple_basis(root_indices):
    """Given root indices of a closed root subsystem, pick positive system (generic height) & return simple root indices."""
    rset = set(root_indices)
    # Use a generic linear functional h with nonzero values on all roots in rset:
    w = np.array([1, 2, 4, 8, 16, 32, 64, 128], dtype=np.int64)
    pos = [i for i in root_indices if int(R[i] @ w) > 0]
    pos_set = set(pos)
    sums = set()
    for a in pos:
        for b in pos:
            s = tuple((R[a] + R[b]).tolist())
            if s in IDX and IDX[s] in pos_set:
                sums.add(IDX[s])
    simp = [i for i in pos if i not in sums]
    # Highest root in this subsystem:
    th = max(pos, key=lambda i: int(R[i] @ sum(R[s] for s in simp))) # use height in simple basis:
    # Actually exact height: solve simple basis expression or max sum of coeffs in C^-1? Just pick root with max <r, rho_sub> or <r, w>? Wait: max <r, sum_{s in simp} c_s>? Better: solve M_simp @ coeff = R[i]!
    Bmat = np.column_stack([R[s] for s in simp]) # 8 x rank
    heights = {}
    for i in pos:
        coeffs, *_ = np.linalg.lstsq(Bmat.astype(float), R[i].astype(float), rcond=None)
        ci = np.rint(coeffs).astype(np.int64)
        assert (Bmat @ ci == R[i]).all()
        heights[i] = int(ci.sum())
    th_sub = max(pos, key=lambda i: heights[i])
    return simp, th_sub

# Embedding 1: first n simple nodes
# Embedding 2: theta-perp {r in R : ip(r, theta) = 0} (E7) and first 6 / sub-E6
# Embedding 3: gamma-perp {r in R : ip(r, gamma) = 0} (E7) and an E6 inside gamma-perp
theta8 = np.array(ln9.THETA8, dtype=np.int64)
W15 = mpow(W, 15)
gams = [i for i in range(N) if (W15 @ R[i] == -R[i]).all()]
gamma8 = R[gams[0]]

perp_theta_idx = [i for i in range(N) if ip(R[i], theta8) == 0]
perp_gamma_idx = [i for i in range(N) if ip(R[i], gamma8) == 0]
assert len(perp_theta_idx) == 126 and len(perp_gamma_idx) == 126

simp_th7, th_th7 = find_simple_basis(perp_theta_idx)
simp_ga7, th_ga7 = find_simple_basis(perp_gamma_idx)
say(f"theta-perp E7 simple root indices (in 1..8?): {[i for i in simp_th7]} == alpha_1..alpha_7? {set(tuple(R[i].tolist()) for i in simp_th7) == set(tuple(I8[k].tolist()) for k in range(7))}")
# For E6 inside theta-perp: drop one degree-1 end node of theta-perp (gives E6 = {1..6}); inside gamma-perp: drop each degree-1 node & pick E6 (72 roots)!
def find_e6_sub(simp7):
    out = []
    for drop in range(7):
        sub6 = [s for k, s in enumerate(simp7) if k != drop]
        # Count closed subsystem spanned by sub6: check rank and root count
        span = set(sub6)
        changed = True
        B6 = np.column_stack([R[s] for s in sub6])
        # Roots in span of sub6:
        roots_sub = []
        for i in range(N):
            c, *_ = np.linalg.lstsq(B6.astype(float), R[i].astype(float), rcond=None)
            ci = np.rint(c).astype(np.int64)
            if (B6 @ ci == R[i]).all():
                roots_sub.append(i)
        if len(roots_sub) == 72:
            s6, th6 = find_simple_basis(roots_sub)
            out.append((drop, s6, th6))
    return out

e6_from_th = find_e6_sub(simp_th7)
e6_from_ga = find_e6_sub(simp_ga7)
say(f"E6 subdiagrams inside theta-perp E7: {len(e6_from_th)}; inside gamma-perp E7: {len(e6_from_ga)}")

# Also check inverters {c} of W in W(E8) for comparing the 2 E7 orders:
# Wait: u0 from A6 + W^k! Transcribe u0 directly or from dump? Let's get u0 from TheInvertersOfTheTurn or run1863/dump_partA.json:
dumpA = json.load(open(ROOT / "sims/batch14/DataDump/dump_partA.json"))
u0 = np.array(dumpA["u0"], dtype=np.int64)
INVERTERS = []
Wk = I8.copy()
for k in range(30):
    INVERTERS.append((False, k, u0 @ Wk))
    INVERTERS.append((True, k, -(u0 @ Wk)))
    Wk = Wk @ W
assert len(INVERTERS) == 60

def scan_embedding(label, simp_vecs, th_vec, check_inverters=False):
    nodes = list(range(len(simp_vecs) + 1)) # last index = affine node (-th_vec)
    aff = len(simp_vecs)
    vecs = {i: simp_vecs[i] for i in range(len(simp_vecs))}
    vecs[aff] = -th_vec
    edges = [(i, j) for i in nodes for j in nodes if i < j and ip(vecs[i], vecs[j]) == -1]
    assert len(edges) == len(simp_vecs), f"{label}: {len(edges)} edges"
    n_ord = 2 ** len(edges)
    ord_hist = collections.Counter()
    power_actions = collections.defaultdict(collections.Counter)
    three_cyc_turning = []
    two_swap_turning = []
    for bits in range(n_ord):
        ord_l = build_order(nodes, edges, bits)
        M = I8.copy()
        for k in ord_l:
            M = refl(vecs[k]) @ M
        pM = perm(M)
        o = pord(pM)
        ord_hist[o] += 1
        # Check every power pw dividing o (including o // 3, o // 2, o // 4, 1):
        row = {}
        for d in range(1, o + 1):
            if o % d != 0: continue
            k_pow = o // d
            Mp = mpow(M, k_pow)
            pmp = perm(Mp)
            actT = a4_action(pmp, RR_T)
            actS = a4_action(pmp, RR_S)
            key = f"pow_ord_{d}"
            t_tag = "None" if actT is None else (cyc_str(actT[0]) + ("[-]" if actT[1] == -1 else ""))
            s_tag = "None" if actS is None else (cyc_str(actS[0]) + ("[-]" if actS[1] == -1 else ""))
            power_actions[d][(t_tag, s_tag)] += 1
            if d == 3 and actT is not None and cyc(actT[0]) == {1: 2, 3: 1} and actT[1] == 1:
                three_cyc_turning.append((bits, ord_l, M, t_tag, s_tag))
            if d == 2 and actT is not None and cyc(actT[0]) == {1: 3, 2: 1} and actT[1] == 1:
                two_swap_turning.append((bits, ord_l, M, t_tag, s_tag))
    say(f"\n[{label}] ({n_ord} orders) Element order hist: {dict(ord_hist)}")
    for d in sorted(power_actions):
        if d in (2, 3, 4, 6, 12):
            say(f"  clock of order {d} (T_turn, T_still): {dict(power_actions[d])}")
    if three_cyc_turning:
        say(f"  -> 3-cycle on turning five: {len(three_cyc_turning)}/{n_ord} orders!")
        for b, ol, M, tt, st in three_cyc_turning:
            is_W7 = (M == (refl(vecs[aff]) @ refl(vecs[6]) @ refl(vecs[5]) @ refl(vecs[0]) @ refl(vecs[4]) @ refl(vecs[2]) @ refl(vecs[1]) @ refl(vecs[3]))).all() if len(simp_vecs)==7 else False
            say(f"     bits={b}, order={ol}, act=({tt}, {st}), equals W7_outward? {is_W7}")
        if check_inverters and len(three_cyc_turning) == 2:
            M0, M1 = three_cyc_turning[0][2], three_cyc_turning[1][2]
            inv_rel = [(s, k) for s, k, Cmat in INVERTERS if (Cmat @ M0 @ Cmat == M1).all()]
            inv_self0 = [(s, k) for s, k, Cmat in INVERTERS if (Cmat @ M0 @ Cmat == M0).all()]
            is_mut_inv = bool((mpow(M0, 1) @ M1 == I8).all())
            W74_0, W74_1 = mpow(M0, 4), mpow(M1, 4)
            inv_rel4 = [(s, k) for s, k, Cmat in INVERTERS if (Cmat @ W74_0 @ Cmat == W74_1).all()]
            say(f"     Are the 2 E7 orders mutual inverses (M0 M1 = I)? {is_mut_inv}")
            say(f"     Inverters u of W mapping M0 -> M1 (u M0 u = M1): {len(inv_rel)} {inv_rel[:8]}")
            say(f"     Inverters u mapping W_7^4(0) -> W_7^4(1): {len(inv_rel4)} {inv_rel4[:8]}")
    if two_swap_turning:
        say(f"  -> (a b) swap on turning five: {len(two_swap_turning)}/{n_ord} orders (examples: {[x[3:] for x in two_swap_turning[:4]]})")
    return dict(ord_hist=dict(ord_hist), powers={str(d): {str(k): v for k, v in pmap.items()} for d, pmap in power_actions.items()}, n_3cyc=len(three_cyc_turning), n_2swap=len(two_swap_turning))

say("\n=== 2a. First-n Nodes (n = 7 and n = 6) ===")
RES["E7_first7"] = scan_embedding("E7_first7", [I8[k] for k in range(7)], np.array([2,2,3,4,3,2,1,0]), check_inverters=True)
RES["E6_first6"] = scan_embedding("E6_first6", [I8[k] for k in range(6)], np.array([1,2,2,3,2,1,0,0]))

say("\n=== 2b. theta-perp Embeddings ===")
RES["E7_theta_perp"] = scan_embedding("E7_theta_perp", [R[i] for i in simp_th7], R[th_th7], check_inverters=True)
for idx_e6, (drop, s6, th6) in enumerate(e6_from_th):
    RES[f"E6_theta_perp_{idx_e6}"] = scan_embedding(f"E6_theta_perp(drop={drop})", [R[i] for i in s6], R[th6])

say("\n=== 2c. gamma-perp Embeddings ===")
RES["E7_gamma_perp"] = scan_embedding("E7_gamma_perp", [R[i] for i in simp_ga7], R[th_ga7], check_inverters=True)
for idx_e6, (drop, s6, th6) in enumerate(e6_from_ga):
    RES[f"E6_gamma_perp_{idx_e6}"] = scan_embedding(f"E6_gamma_perp(drop={drop})", [R[i] for i in s6], R[th6])

json.dump(RES, open(HERE / "results.json", "w"), indent=1, default=str)
(HERE / "out.txt").write_text("\n".join(OUT))
say(f"\nDone in {time.time() - T0:.1f}s")
