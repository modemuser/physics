import json, itertools, math
from fractions import Fraction as F
import numpy as np, sympy as sp, mpmath as mp
res = {}

# ---------- (a)
rows = []
for q in range(2, 13):
    for p in range(1, q):
        if math.gcd(p, q) != 1: continue
        s = F(p, q) * F(q - p, q)
        pts = []; x = F(0); seen = set()
        while x not in seen:
            seen.add(x); pts.append(x); x = (x + s) % 1
        period = len(pts)
        sp_pts = sorted(seen); n = len(sp_pts)
        even = all(sp_pts[(i + 1) % n] - sp_pts[i] if i + 1 < n else 1 - sp_pts[-1] + sp_pts[0] == F(1, n) for i in range(n))
        rows.append(dict(alpha=f"{p}/{q}", step=str(s), distinct=n, period=period, even=even, q2=q * q, den=s.denominator))
assert all(r["period"] == r["q2"] == r["den"] == r["distinct"] for r in rows)
assert all(r["even"] for r in rows)
res["a_rows"] = rows
res["a_period_equals_q2_all"] = True
res["a_period_nine_alphas"] = [r["alpha"] for r in rows if r["period"] == 9]
res["a_shortest"] = sorted({(r["period"]) for r in rows})[:5]
print("a: %d alphas, period == q^2 for all, all evenly spaced. period 9 only at" % len(rows), res["a_period_nine_alphas"])

# ---------- (b)
mp.mp.dps = 40
def vand(s, N):   # rows j = channels 0..N-1, columns k = ages 0..N-1; s a Fraction or float/mp
    return mp.matrix([[mp.e ** (2j * mp.pi * j * s * k) for k in range(N)] for j in range(N)])
def cond(s, N):
    sv = mp.svd_c(vand(s, N), compute_uv=False)
    mn = min(sv); mx = max(sv)
    return mx / mn if mn > mp.mpf(10) ** -25 else mp.inf
def exact_rank(a, d, N):  # distinct nodes among ages 0..N-1  (integer test)
    return len({(a * k) % d for k in range(N)})
steps = {"2/9": F(2, 9), "1/4": F(1, 4), "3/16": F(3, 16), "4/25": F(4, 25), "6/25": F(6, 25), "1111/5000": F(1111, 5000), "sqrt2-1": mp.sqrt(2) - 1}
Ns = [3, 4, 8, 9, 10, 12, 16, 17, 18, 25, 26]
tab = {}
for name, s in steps.items():
    tab[name] = {}
    for N in Ns:
        if N > 26: continue
        sf = s if not isinstance(s, F) else mp.mpf(s.numerator) / s.denominator
        c = cond(sf, N)
        er = exact_rank(s.numerator, s.denominator, N) if isinstance(s, F) else "n/a"
        tab[name][N] = dict(cond=float(c) if c != mp.inf else "inf", exact_distinct_nodes=er)
    print("b", name, {N: (("%.3g" % v["cond"]) if v["cond"] != "inf" else "inf") for N, v in tab[name].items()})
res["b_table"] = tab
# N = d exact check: condition 1
res["b_cond_at_N_equals_d"] = {nm: tab[nm][d]["cond"] for nm, d in [("2/9", 9), ("1/4", 4), ("3/16", 16), ("4/25", 25)] if d in tab[nm]}
# exact: |det| of DFT-9 via sympy cyclotomic for 2/9: check M M^* = 9 I exactly
z = sp.exp(2 * sp.pi * sp.I / 9)
M = sp.Matrix(9, 9, lambda j, k: z ** (2 * j * k % 9))
MM = (M * M.H).applyfunc(lambda e: sp.nsimplify(sp.simplify(sp.expand_complex(e))))
res["b_exact_unitary_9"] = bool(MM == 9 * sp.eye(9))
print("b exact M M* = 9 I for 2/9, N = 9:", res["b_exact_unitary_9"])
# capacity: window sizes with finite precision first N where cond > 1e6
first_bad = {}
for name, s in steps.items():
    sf = s if not isinstance(s, F) else mp.mpf(s.numerator) / s.denominator
    fb = None
    for N in range(2, 31):
        c = cond(sf, N)
        if c == mp.inf or c > 1e6: fb = N; break
    first_bad[name] = fb
res["b_first_N_cond_over_1e6"] = first_bad
print("b first N with cond > 1e6 (or singular):", first_bad)

# ---------- (c)
res["c_steps_on_grid30"] = [r["alpha"] for r in rows if (r["step"] and (F(r["step"]) * 30).denominator == 1)]
print("c: steps (q<=12) that are multiples of 1/30:", res["c_steps_on_grid30"])
C = np.zeros((8, 8), int)
for i in range(8): C[i, i] = 2
for a, b in [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]: C[a - 1, b - 1] = C[b - 1, a - 1] = -1
def refl(b):
    b = np.array(b); Cb = C @ b
    # s_b(x) = x - (b^T C x) b ; matrix I - b (Cb)^T
    return np.eye(8, dtype=int) - np.outer(b, Cb)
simple = [tuple(int(i == j) for j in range(8)) for i in range(8)]
S = [refl(b) for b in simple]
roots = set(simple); fr = list(simple)
while fr:
    nw = []
    for r in fr:
        for s in S:
            t = tuple(int(v) for v in s @ np.array(r))
            if t not in roots: roots.add(t); nw.append(t)
    fr = nw
roots = sorted(roots)
assert len(roots) == 240
theta = max(roots, key=sum); assert theta == (2, 3, 4, 6, 5, 4, 3, 2), theta
a0 = tuple(-v for v in theta)
gram = lambda x, y: int(np.array(x) @ C @ np.array(y))
assert gram(theta, theta) == 2
# A8: drop node 2 from extended diagram
chain_nodes = [simple[0], simple[2], simple[3], simple[4], simple[5], simple[6], simple[7], a0]
G = np.array([[gram(x, y) for y in chain_nodes] for x in chain_nodes])
want = 2 * np.eye(8, dtype=int)
for i in range(7): want[i, i + 1] = want[i + 1, i] = -1
assert (G == want).all(), G
res["c_a8_gram_is_path"] = True
c = np.eye(8, dtype=int)
for b in chain_nodes: c = c @ refl(b)
order = 1; P = c.copy()
while not (P == np.eye(8, dtype=int)).all(): P = P @ c; order += 1
x = sp.symbols("x")
cp = sp.factor(sp.Matrix(c.tolist()).charpoly(x).as_expr())
print("c: order", order, "charpoly", cp)
res["c_a8_order"] = order; res["c_a8_charpoly"] = str(cp)
res["c_a8_eigen_angles_turns"] = [f"{k}/9" for k in range(1, 9)]
def orbits(M):
    seen = set(); out = []
    for r in roots:
        if r in seen: continue
        o = []; y = r
        while y not in seen:
            seen.add(y); o.append(y); y = tuple(int(v) for v in M @ np.array(y))
        out.append(len(o))
    return sorted(out)
from collections import Counter
oc = Counter(orbits(c)); res["c_orbits_c"] = dict(oc); print("orbits of c on 240 roots:", dict(oc))
c2 = c @ c; res["c_orbits_c2"] = dict(Counter(orbits(c2))); print("orbits of c^2:", res["c_orbits_c2"])
c3 = c @ c @ c; res["c_orbits_c3_fixed_roots"] = sum(1 for r in roots if tuple(int(v) for v in c3 @ np.array(r)) == r); print("roots fixed by c^3:", res["c_orbits_c3_fixed_roots"])
# which roots are in A8 (integer combos of chain nodes): lattice membership by solving
Bm = np.array(chain_nodes).T.astype(float)
inA8 = 0
for r in roots:
    sol = np.linalg.solve(Bm, np.array(r, float))
    if np.allclose(sol, np.round(sol)): inA8 += 1
res["c_roots_in_a8"] = inA8; print("roots in A8 sublattice-system (integer span):", inA8)
# orbit size by whether in A8
# size-3 orbits: roots fixed by c^3 span?
fixed = [r for r in roots if tuple(int(v) for v in c3 @ np.array(r)) == r]
Gf = np.array([[gram(a, b) for b in fixed] for a in fixed]); res["c_size3_roots_rank"] = int(np.linalg.matrix_rank(Gf)); print("rank of the 6 roots fixed by c^3:", res["c_size3_roots_rank"])
# projection rings on eigenplanes: left eigenvectors of c wrt k/9
rings = {}
Cf = np.array(c, float)
w, V = np.linalg.eig(Cf.T)
for k in range(1, 9):
    lam = np.exp(2j * np.pi * k / 9)
    i = np.argmin(abs(w - lam)); f = V[:, i]
    mags = sorted({round(float(abs(f @ np.array(r, float))), 6) for r in roots})
    rings[f"{k}/9"] = len([m for m in mags if m > 1e-9]); 
res["c_rings_per_eigenplane_nonzero_radii"] = rings; print("distinct nonzero radii of root projections per eigenplane:", rings)
# Coxeter element of E8 (order 30) and orders of its powers
cE = np.eye(8, dtype=int)
for s in S: cE = cE @ s
oE = 1; P = cE.copy()
while not (P == np.eye(8, dtype=int)).all(): P = P @ cE; oE += 1
res["c_e8_coxeter_order"] = oE; res["c_e8_power_orders"] = sorted({oE // math.gcd(oE, m) for m in range(1, oE + 1)})
print("E8 Coxeter order", oE, "orders of its powers", res["c_e8_power_orders"])
# sampled element orders of W(E8)
rng = np.random.default_rng(1290)
refls = [refl(r) for r in roots[:120]]  # a root and its negative give the same reflection; roots[:120] may repeat some, fine
allrefl = {tuple(refl(r).flatten()): refl(r) for r in roots}.values(); allrefl = list(allrefl); assert len(allrefl) == 120
orders = Counter()
for _ in range(6000):
    L = rng.integers(1, 9)
    M = np.eye(8, dtype=int)
    for i in rng.integers(0, 120, size=L): M = M @ allrefl[i]
    o = 1; P = M.copy()
    while not (P == np.eye(8, dtype=int)).all() and o <= 60: P = P @ M; o += 1
    orders[o] += 1
res["c_sampled_orders_W_E8_short_words"] = sorted(orders); print("sampled orders:", sorted(orders))
json.dump(res, open("results.json", "w"), indent=1, default=str)

# ---------- (b2) added after the first look: what a not-a-fraction step and random node sets give (guide for the tower's 2e7)
mp.mp.dps = 40
extra = {}
s2 = mp.sqrt(2) - 1
extra["sqrt2-1 cond N=40,60"] = {N: float(cond(s2, N)) for N in (40, 60)}
rr = np.random.default_rng(1290)   # fixed seed: random node sets, nodes put in by hand
rand = {}
for N in (9, 18, 26):
    cs = []
    for _ in range(20):
        ph = rr.random(N)
        A = mp.matrix([[mp.e ** (2j * mp.pi * ph[k] * j) for k in range(N)] for j in range(N)])
        sv = mp.svd_c(A, compute_uv=False); cs.append(float(max(sv) / min(sv)))
    rand[N] = dict(median=float(np.median(cs)), max=max(cs))
extra["random_nodes_channels_0..N-1_20_draws"] = rand
res["b2"] = extra; print("b2", extra)
json.dump(res, open("results.json", "w"), indent=1, default=str)
