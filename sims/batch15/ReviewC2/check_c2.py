#!/usr/bin/env python3
"""Hostile checks for Batch 15 C2 (Batch 14 B1 and B9 robustness)."""
import sys, json, collections, itertools, math, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from scipy.linalg import expm
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
import lib1659 as LB
import lib03

D = Path(__file__).resolve().parent
OUT = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)

R = np.array(ln9.ROOTS, dtype=np.int64)
N = 240
C = ln9.C8.astype(np.int64)
I8 = np.eye(8, dtype=np.int64)
PR = R @ C @ R.T
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])

def ip(u, v): return int(np.asarray(u) @ C @ np.asarray(v))
def fip(u, v): return sum(Fr(u[i]) * int(C[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if C[i, j])
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
def perm(M): return np.array([IDX[tuple(int(v) for v in (M @ r))] for r in R], dtype=np.int64)
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o

W = ln9.W_MAT.astype(np.int64)
LA = ln9.RA['labels']
KIND = [l['kind'] for l in LA]
YAv = tuple(ln9.RA['Yv'])
cT = [tuple(x) for x in ln9.RA['c_turn']]

# --- Reading A anomaly setup (as B1) ---
def clockset(M, n):
    Pm = sum(mpow(M, k) for k in range(n))
    return [i for i in range(N) if not (Pm @ R[i]).any()]
def chain(Sx):
    Sx = sorted(Sx); a = Sx[0]; b = [x for x in Sx if PR[a, x] == -1][0]; return a, b
a_c, b_c = chain(clockset(W, 3))
gam_i = [i for i in range(N) if (W @ R[i] == -R[i]).all()][0]

def root_data_A():
    out = []
    for i in range(N):
        p = int(PR[i, a_c]); q = int(PR[i, b_c])
        x = p + 2 * q; y = fip(R[i], YAv); t = int(PR[i, gam_i])
        out.append(dict(p=p, q=q, x=x, y=y, t=t, rv=tuple(int(v) for v in R[i])))
    return out
ddA = root_data_A()
def colclass(p, q):
    p, q = -p, -q
    if (p, q) == (0, 0): return '1'
    if (p, q) in ((1, 0), (-1, 1), (0, -1)): return '3'
    if (p, q) in ((0, 1), (1, -1), (-1, 0)): return '3b'
    return '8'
SMN = {('3', '2', Fr(1, 6)): 'Q', ('3b', '1', Fr(-2, 3)): 'u^c', ('3b', '1', Fr(1, 3)): 'd^c',
       ('1', '2', Fr(-1, 2)): 'L', ('1', '1', Fr(1)): 'e^c', ('1', '1', Fr(0)): 'nu^c/1',
       ('3', '2', Fr(-5, 6)): 'X', ('8', '1', Fr(0)): 'gluon', ('1', '3', Fr(0)): 'W3'}
CONJC = {'1': '1', '3': '3b', '3b': '3', '8': '8'}
def conj(k): return (CONJC[k[0]], k[1], -k[2])
def key_of(d): return (colclass(d['p'], d['q']), {0: '1', 1: '2', -1: '2', 2: '3', -2: '3'}[d['t']], d['y'])
keysA = [key_of(x) for x in ddA]
contribA = [(Fr(d['x']**3, -6), d['y']*Fr(d['x']**2, 6), d['y']*Fr(d['t']**2, 2), d['y']**3, d['y']) for d in ddA]
def canon_key(k, d):
    kc = conj(k)
    if k in SMN and kc not in SMN: return (k, 1)
    if kc in SMN and k not in SMN: return (kc, -1)
    if kc == k:
        w = d['rv']; return (k, 1 if w > tuple(-v for v in w) else -1)
    return (k, 1) if str(k) <= str(kc) else (kc, -1)
def kname(k):
    if k in SMN: return SMN[k]
    if conj(k) in SMN: return SMN[conj(k)] + 'bar'
    return str(k)
SMREFL_A = [perm(refl(R[x])) for x in (a_c, b_c, gam_i)]

def orbits_of_gens(perms_list):
    par = list(range(N))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for pp in perms_list:
        for i in range(N):
            a, b = find(i), find(int(pp[i]))
            if a != b: par[a] = b
    bl = collections.defaultdict(list)
    for i in range(N): bl[find(i)].append(i)
    return list(bl.values())

def quick_chiral(perms_list, sm_close=True):
    gens = list(perms_list) + (SMREFL_A if sm_close else [])
    orbs = orbits_of_gens(gens)
    idx = {i: oi for oi, o in enumerate(orbs) for i in o}
    opo = {oi: idx[int(NEG[o[0]])] for oi, o in enumerate(orbs)}
    prs = sorted(set(tuple(sorted((oi, opo[oi]))) for oi in range(len(orbs)) if opo[oi] != oi))
    cols = []
    for o1, o2 in prs:
        c1 = [sum(contribA[i][j] for i in orbs[o1]) for j in range(5)]
        w1 = sum(ddA[i]['t']**2 for i in orbs[o1])
        net = collections.Counter()
        for i in orbs[o1]:
            ck, s = canon_key(keysA[i], ddA[i])
            if conj(ck) == ck: continue
            net[ck] += s
        cols.append((c1, w1, net, len(orbs[o1])))
    if len(prs) > 16:
        return dict(n_pairs=len(prs), skipped="too_many_pairs")
    L = 1
    for c in cols:
        for x in c[0]: L = L * Fr(x).denominator // math.gcd(L, Fr(x).denominator)
    all_keys = sorted(set(k for c in cols for k in c[2]), key=str)
    grp = collections.Counter()
    for c in cols:
        grp[(tuple(int(x * L) for x in c[0]), c[1], tuple(c[2].get(k, 0) for k in all_keys), c[3])] += 1
    states = {(tuple([0]*5), 0, tuple([0]*len(all_keys))): [1, 0]}
    for (an, w, nt, sz), m in sorted(grp.items(), key=lambda kv: -kv[1]):
        opts = []
        for a_ in range(m + 1):
            for b_ in range(m - a_ + 1):
                e = a_ - b_; nz = a_ + b_
                opts.append((e, nz, math.comb(m, a_) * math.comb(m - a_, b_)))
        new = {}
        for (sa, sw_, sn), (cnt, sup) in states.items():
            for e, nz, ways in opts:
                k2 = (tuple(x + e*y for x, y in zip(sa, an)), (sw_ + nz*w) % 4, tuple(x + e*y for x, y in zip(sn, nt)))
                sp_ = sup + nz * sz
                v = new.get(k2)
                if v is None: new[k2] = [cnt*ways, sp_]
                else:
                    v[0] += cnt*ways
                    if sp_ < v[1]: v[1] = sp_
        states = new
        if len(states) > 1_000_000:
            return dict(n_pairs=len(prs), skipped="capped")
    rows = []
    nfree = 0
    for (sa, sw_, sn), (cnt, sup) in states.items():
        if any(sa) or sw_ != 0: continue
        nfree += cnt
        if any(sn): rows.append((cnt, sup, {kname(k): v for k, v in zip(all_keys, sn) if v}))
    def full_gen_count(net):
        q = abs(net.get('Q', net.get('Qbar', 0)))
        if q == 0 or q % 6 != 0: return None
        g = q // 6
        if (abs(net.get('u^c', net.get('u^cbar', 0))) == 3*g and
            abs(net.get('d^c', net.get('d^cbar', 0))) == 3*g and
            abs(net.get('L', net.get('Lbar', 0))) == 2*g and
            abs(net.get('e^c', net.get('e^cbar', 0))) == g):
            return g
        return None
    sm_only = [r for r in rows if set(k.replace('bar', '') for k in r[2]) <= {'Q', 'u^c', 'd^c', 'L', 'e^c', 'nu^c/1'}]
    full_gens = collections.Counter()
    for _, _, net in sm_only:
        gc = full_gen_count(net)
        if gc is not None: full_gens[gc] += 1
    return dict(n_pairs=len(prs), n_free=nfree, n_nonzero=len(rows), sm_only=len(sm_only),
                full_gens=dict(full_gens), min_roots=sorted(set(r[1] for r in rows)))

say("=== CHECK 1: E_7 subsystem choices and 128 reflection orders (Batch 14 B1 robustness) ===")

def e7_simple_system(perp_vec):
    sub = [i for i in range(N) if ip(R[i], perp_vec) == 0]
    assert len(sub) == 126, f"Expected 126 E7 roots, got {len(sub)}"
    # Choose generic linear functional for positive roots
    rng = np.random.default_rng(42)
    h = np.array([1.13, 2.37, 3.71, 5.19, 7.43, 11.1, 13.7, 17.3])
    pos = [i for i in sub if float(R[i] @ h) > 0]
    assert len(pos) == 63
    pos_vecs = {tuple(int(x) for x in R[i]) for i in pos}
    # Simple roots = positive roots not expressible as sum of two positive roots
    simple = []
    for i in pos:
        ri = R[i]
        is_sum = False
        for j in pos:
            diff = tuple(int(x) for x in (ri - R[j]))
            if diff in pos_vecs:
                is_sum = True; break
        if not is_sum:
            simple.append(i)
    assert len(simple) == 7, f"Expected 7 simple roots, got {len(simple)}"
    # Order as standard E7 Dynkin diagram: find branch node (deg 3), length-1 arm, length-2 arm, length-3 arm
    adj = collections.defaultdict(list)
    for a in range(7):
        for b in range(a + 1, 7):
            if ip(R[simple[a]], R[simple[b]]) == -1:
                adj[a].append(b); adj[b].append(a)
    # Center node has degree 3 (node 4 in 1..7)
    center = [a for a in range(7) if len(adj[a]) == 3][0]
    # Walk arms from center
    arms = []
    for nb in adj[center]:
        arm = [nb]; prev, cur = center, nb
        while True:
            nxts = [x for x in adj[cur] if x != prev]
            if not nxts: break
            prev, cur = cur, nxts[0]; arm.append(cur)
        arms.append(arm)
    arms.sort(key=len)
    assert [len(a) for a in arms] == [1, 2, 3], f"Unexpected arm lengths {[len(a) for a in arms]}"
    # Bourbaki E7 numbering: 1 = arm3[2]?? wait 1-3-4-5-6-7 with 2 off 4: arm1=[2], arm2=[3,1], arm3=[5,6,7]
    ordered = [arms[1][1], arms[0][0], arms[1][0], center, arms[2][0], arms[2][1], arms[2][2]]
    s_roots = [R[simple[k]] for k in ordered]
    # Highest root in this simple system: maximize sum of coordinates
    # Since pos roots are linear combinations with non-neg coefficients:
    Smat = np.column_stack(s_roots).astype(float) # 8 x 7
    best_i, best_h = None, -1
    for i in pos:
        c, *_ = np.linalg.lstsq(Smat, R[i].astype(float), rcond=None)
        ht = float(np.sum(c))
        if ht > best_h: best_h = ht; best_i = i
    th_sub = R[best_i]
    return s_roots, th_sub, sub

TH8 = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)
TH7 = np.array([2, 2, 3, 4, 3, 2, 1, 0], dtype=np.int64)
S_std = [I8[k] for k in range(7)]

# Compare: (a) omit node 8, (b) theta_8-perp, (c) gamma-perp
s_tp, th_tp, _ = e7_simple_system(TH8)
s_gp, th_gp, _ = e7_simple_system(R[gam_i])

def word_mats(mats):
    M = I8.copy()
    for X in mats: M = X @ M
    return M

def mat_order(M):
    cur = I8.copy()
    for k in range(1, 200):
        cur = M @ cur
        if (cur == I8).all(): return k
    return None

def e7_turn_from(s_roots, th_sub):
    # Outward order [4, 2, 3, 5, 1, 6, 7, 0] (0-indexed: 3, 1, 2, 4, 0, 5, 6, th)
    seq = [refl(s_roots[k]) for k in (3, 1, 2, 4, 0, 5, 6)] + [refl(th_sub)]
    return word_mats(seq)

for name, (sr, th) in [("omit_node_8", (S_std, TH7)), ("theta8_perp", (s_tp, th_tp)), ("gamma_perp", (s_gp, th_gp))]:
    M7 = e7_turn_from(sr, th)
    ord7 = mat_order(M7)
    # Check eigenvalues / order and commutation with W5, W6
    W5 = mpow(W, 5)
    cW5 = bool((M7 @ W5 == W5 @ M7).all())
    # Check cT action (inner products)
    cT_act = [[int(fip(M7 @ np.array(cT[a], dtype=np.int64), cT[b])) for b in range(5)] for a in range(5)]
    qc = quick_chiral([perm(M7)], sm_close=True)
    say(f"  [{name}] order={ord7}, commutes_W5={cW5}, chiral_SM={qc}")
    say(f"    M7 on cT={cT_act}")

# Now test all 128 orientations of {s_1..s_7, s_{TH7}}!
# Wait: check adjacency among the 8 generators {s_0=s_{TH7}, s_1..s_7} for E_7^{(1)}
gens8 = [TH7] + S_std
adj8 = [[ip(gens8[a], gens8[b]) for b in range(8)] for a in range(8)]
edges8 = [(a, b) for a in range(8) for b in range(a + 1, 8) if ip(gens8[a], gens8[b]) != 0]
say(f"  Affine E7 (TH7 + S1..S7) edges (count={len(edges8)}): {edges8}")
# Wait: since it's a tree with 7 edges, each of the 2^7 = 128 edge orientations defines a topological sort of {0..7}
# (unique Weyl element up to commuting swaps!)!
order_counts = collections.Counter()
chiral_counts = collections.Counter()
cW5_counts = collections.Counter()
for mask in range(1 << len(edges8)):
    # Build DAG: if bit is 0, u -> v; if bit is 1, v -> u
    out_edges = collections.defaultdict(list)
    indeg = [0] * 8
    for ei, (u, v) in enumerate(edges8):
        if (mask >> ei) & 1:
            out_edges[v].append(u); indeg[u] += 1
        else:
            out_edges[u].append(v); indeg[v] += 1
    # Topological sort (Kahn's algo): applied order in matrix product (right-to-left or left-to-right; reversed bit gives inverse)
    q = [x for x in range(8) if indeg[x] == 0]
    topo = []
    while q:
        x = q.pop(0); topo.append(x)
        for y in out_edges[x]:
            indeg[y] -= 1
            if indeg[y] == 0: q.append(y)
    assert len(topo) == 8
    M = word_mats([refl(gens8[x]) for x in topo])
    om = mat_order(M)
    order_counts[om] += 1
    cW5_counts[bool((M @ mpow(W, 5) == mpow(W, 5) @ M).all())] += 1
    qc = quick_chiral([perm(M)], sm_close=True)
    chiral_counts[(om, tuple(sorted(qc.get('full_gens', {}).items())), tuple(qc.get('min_roots', [])))] += 1
say(f"  128 affine-E7 orientations: orders={dict(order_counts)}, commutes_W5={dict(cW5_counts)}")
say(f"  128 chiral_SM signatures: {dict(chiral_counts)}")

# Also check ordinary E_7 (7 generators S1..S7 only, 64 orientations) for comparison:
edges7 = [(a, b) for a in range(1, 8) for b in range(a + 1, 8) if ip(gens8[a], gens8[b]) != 0]
ord7_counts = collections.Counter()
for mask in range(1 << len(edges7)):
    out_e = collections.defaultdict(list); ind = {x: 0 for x in range(1, 8)}
    for ei, (u, v) in enumerate(edges7):
        if (mask >> ei) & 1: out_e[v].append(u); ind[u] += 1
        else: out_e[u].append(v); ind[v] += 1
    q = [x for x in range(1, 8) if ind[x] == 0]; topo = []
    while q:
        x = q.pop(0); topo.append(x)
        for y in out_e[x]:
            ind[y] -= 1
            if ind[y] == 0: q.append(y)
    ord7_counts[mat_order(word_mats([refl(gens8[x]) for x in topo]))] += 1
say(f"  64 ordinary-E7 orientations: orders={dict(ord7_counts)}")

say("\n=== CHECK 2: Batch 14 B9 at q != 0 with use_gain=True ===")
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])
Widx = [IDX[tuple(int(x) for x in (W @ r))] for r in R]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET = [involved(y) for y in Y5]

S8, Rev, X16 = LB.S8, LB.Rev, lib03.X16
Lq, Rq = LB.L, LB.R
def Uh(k, G): k = np.asarray(k, float); return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Mm(m): return np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
def Wlag_1tick(g_val, q, m):
    k = g_val * np.asarray(q, float)
    UL = Uh(k, Lq)
    UR_lag = S8 @ Uh(k, Rq) @ S8
    U16 = np.block([[UL, np.zeros((8, 8))], [np.zeros((8, 8)), UR_lag]])
    return Mm(m) @ U16

rid = lambda v: IDX.get(tuple(int(x) for x in v))
E_fk = np.zeros((8, 8), dtype=np.int64)
for i in range(8):
    for j in range(8):
        if i == j: E_fk[i, j] = 1
        elif i < j: E_fk[i, j] = int(C[i, j]) % 2
def eps(a, b): return -1 if int(np.asarray(a) @ E_fk @ np.asarray(b)) % 2 else 1

def build_walk_q(root_indices, h_roots, q, m, lam, use_gain=True):
    idx_map = {r: k for k, r in enumerate(root_indices)}
    M_roots = len(root_indices)
    Ymat = np.zeros((M_roots, M_roots), dtype=complex)
    for ia, a in enumerate(root_indices):
        for ib, b in enumerate(root_indices):
            h = rid(-(R[a] + R[b]))
            if h is not None and h in h_roots:
                Ymat[ia, ib] = 1j * eps(R[a], R[b])
    U_free = np.zeros((16 * M_roots, 16 * M_roots), dtype=complex)
    for ia, a in enumerate(root_indices):
        ib = idx_map[Widx[a]]
        g_val = int(GAIN[a]) if use_gain else 0
        U_free[16*ib:16*(ib+1), 16*ia:16*(ia+1)] = Wlag_1tick(g_val, q, m)
    return U_free @ expm(-1j * lam * np.kron(Ymat, X16))

e_roots = [i for i in range(N) if KIND[i] == 'e^c']
L_roots = [i for i in range(N) if KIND[i] == 'L']
Q_roots = [i for i in range(N) if KIND[i] == 'Q']
uc_roots = [i for i in range(N) if KIND[i] == 'u^c']
lep_roots = e_roots + L_roots
up_roots = Q_roots + uc_roots
h34_L0 = [i for i in range(N) if KIND[i] == 'L' and SET[i] == (3, 4) and LA[i]['Q'] == 0]
h34_Lbar0 = [i for i in range(N) if KIND[i] == 'Lbar' and SET[i] == (3, 4) and LA[i]['Q'] == 0]

for nm, rts, hs in [("lept_25", lep_roots, h34_L0), ("up_45", up_roots, h34_Lbar0)]:
    for qtag, qv in [("q_0_gainT", [0,0,0]), ("q_axis_gainT", [0.02,0,0]), ("q_diag_gainT", [0.02/math.sqrt(3)]*3)]:
        # Reference U30 phases at lam=0
        U0 = np.linalg.matrix_power(build_walk_q(rts, hs, qv, 0.05, 0.0, use_gain=True), 30)
        ang0 = np.sort(np.angle(np.linalg.eigvals(U0)))
        say(f"  [{nm} | {qtag}] unique unperturbed |angle| count={len(set(round(float(abs(x)),6) for x in ang0))}, sample |ang|={sorted(set(round(float(abs(x)),7) for x in ang0))[:5]}")
        prev_min = None
        for lam in (0.001, 0.003, 0.01, 0.03):
            Ul = np.linalg.matrix_power(build_walk_q(rts, hs, qv, 0.05, lam, use_gain=True), 30)
            angl = np.sort(np.angle(np.linalg.eigvals(Ul)))
            # Nearest-unperturbed shift per eigenvalue (valid when shift << spacing; also sort |ang - 1.5| for comparison)
            diff = np.sort(np.abs(angl - ang0))
            nz = [float(x) for x in diff if x > 1e-10]
            # Bin into distinct clusters (tol 1e-9)
            n_zero = int(np.sum(diff <= 1e-10))
            n_quad = [x for x in nz if x < 0.05 * lam]
            ratio_3x = (nz[0] / prev_min) if (prev_min and nz and abs(lam / 0.003 - 1) < 1e-6 or (prev_min and nz)) else None
            say(f"    lam={lam:.4f}: zero_modes={n_zero}/{len(diff)}, small_nz[:6]={[round(x, 8) for x in nz[:6]]}, max_shift={max(diff):.7f}" +
                (f", min_nz_ratio={nz[0]/prev_min:.4f}" if prev_min and nz else ""))
            prev_min = nz[0] if nz else None

(D / "check_c2_out.txt").write_text("\n".join(OUT) + "\n")
say("Done check_c2.")
