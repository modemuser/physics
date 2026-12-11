#!/usr/bin/env python3
"""Run 1346: what is E10?  Exact integer counts.  Run at low priority: nice -n 15 python run.py

C10 coordinates: indices 0..7 = E8 nodes 1..8 in the tower's (Bourbaki) order, 8 = closing node,
9 = tenth node (hangs on the closing node).  Edges: 1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8, 8-closing, closing-tenth.
Lattice coordinates (x, a, b): vector = x + a*delta + b*g with delta = theta + alpha_0 (null),
g = -(delta + alpha_-1) (null, pair(delta, g) = 1).  Norm = x.E8.x + 2 a b.  Level l = c9 = -b, frame a = c8 - c9.
"""
import json, math, sys, time, itertools
from fractions import Fraction

EDGES8 = [(0, 2), (2, 3), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7)]
EDGES10 = EDGES8 + [(7, 8), (8, 9)]
MARKS = [2, 3, 4, 6, 5, 4, 3, 2]
OUT = {}
T0 = time.time()


def log(*a):
    print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)


def cartan(n, edges):
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        C[i][i] = 2
    for i, j in edges:
        C[i][j] = C[j][i] = -1
    return C


C10 = cartan(10, EDGES10)
C8 = cartan(8, EDGES8)
NB10 = [[] for _ in range(10)]
for i, j in EDGES10:
    NB10[i].append(j)
    NB10[j].append(i)


def pair(C, v, w):
    n = len(v)
    return sum(v[i] * C[i][j] * w[j] for i in range(n) for j in range(n))


def det_int(M):
    n = len(M)
    A = [[Fraction(x) for x in r] for r in M]
    d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            for k in range(c, n):
                A[r][k] -= f * A[c][k]
    return int(d)


# ---------------------------------------------------------------- 1. the form
det8, det9, det10 = det_int(C8), det_int([r[:9] for r in C10[:9]]), det_int(C10)
OUT["det"] = {"E8": det8, "nine_node": det9, "ten_node": det10}
log("det E8, nine-node, ten-node:", det8, det9, det10)
delta = MARKS + [1, 0]
a_last = [0] * 9 + [1]
OUT["delta"] = delta
OUT["norm_delta"] = pair(C10, delta, delta)
h = [delta[i] + a_last[i] for i in range(10)]
OUT["norm_delta_plus_tenth"] = pair(C10, h, h)
neg = [2 * delta[i] + a_last[i] for i in range(10)]
OUT["norm_2delta_plus_tenth"] = pair(C10, neg, neg)
log("norms: delta", OUT["norm_delta"], " delta+tenth", OUT["norm_delta_plus_tenth"], " 2delta+tenth", OUT["norm_2delta_plus_tenth"])

# basis change P (columns: alpha_1..alpha_8, delta, -(delta+alpha_-1)); check P^T C P = E8 + H
cols = [[1 if i == j else 0 for i in range(10)] for j in range(8)]
cols.append(delta)
cols.append([-x for x in h])
G = [[pair(C10, cols[i], cols[j]) for j in range(10)] for i in range(10)]
expected = [[C8[i][j] if i < 8 and j < 8 else 0 for j in range(10)] for i in range(10)]
expected[8][9] = expected[9][8] = 1
OUT["basis_change_gives_E8_plus_H"] = (G == expected)
OUT["basis_change_det"] = det_int([[cols[j][i] for j in range(10)] for i in range(10)])
log("P^T C P = E8 + [[0,1],[1,0]]:", G == expected, " det P:", OUT["basis_change_det"])

# ---------------------------------------------------------------- 2. E8 vectors by norm (lattice side)
def e8_by_norm(maxnorm):
    """All x in Z^8 with x.E8.x <= maxnorm, via Cholesky bounds (floats for bounds, exact integer norm check)."""
    n = 8
    # simpler: do standard LDL^T on the reversed index order so the recursion runs from the last coordinate
    # (recompute cleanly)
    A = [[float(C8[i][j]) for j in range(n)] for i in range(n)]
    M = [r[:] for r in A]
    d = [0.0] * n
    q = [[0.0] * n for _ in range(n)]
    for i in range(n):
        d[i] = M[i][i]
        for j in range(i + 1, n):
            q[i][j] = M[i][j] / d[i]
        for j in range(i + 1, n):
            for k in range(j, n):
                M[j][k] -= d[i] * q[i][j] * q[i][k]
                M[k][j] = M[j][k]
    res = []
    x = [0] * n
    EPS = 1e-6

    def rec(i, rest):
        if i < 0:
            res.append(tuple(x))
            return
        c = -sum(q[i][j] * x[j] for j in range(i + 1, n))
        r = math.sqrt(max(rest, 0.0) / d[i]) + EPS
        lo, hi = math.ceil(c - r), math.floor(c + r)
        for xi in range(lo, hi + 1):
            t = d[i] * (xi - c) ** 2
            if t <= rest + 1e-6:
                x[i] = xi
                rec(i - 1, rest - t)
        x[i] = 0

    rec(n - 1, float(maxnorm))
    out = {}
    for v in res:
        nv = pair(C8, v, v)
        if nv <= maxnorm:
            out.setdefault(nv, []).append(v)
    return out


MAXN = 14
log("enumerating E8 vectors up to norm", MAXN)
E8N = e8_by_norm(MAXN)
cnt_theta = {nv: len(L) for nv, L in sorted(E8N.items())}
sigma3 = lambda m: sum(d ** 3 for d in range(1, m + 1) if m % d == 0)
theta_ok = all(cnt_theta.get(2 * m, 0) == 240 * sigma3(m) for m in range(1, MAXN // 2 + 1)) and cnt_theta.get(0) == 1
OUT["e8_vectors_by_norm"] = cnt_theta
OUT["e8_theta_is_240_sigma3"] = theta_ok
log("E8 vectors by norm:", cnt_theta, " = 1, 240 sigma_3(m):", theta_ok)

# ---------------------------------------------------------------- 3. vectors of E10 by (norm, level, frame), lattice side
LEVELS = [0, 1, 2, 3]
FRAMES = [-2, -1, 0, 1, 2]
TARGET_NORMS = [2, 0, -2, -4]


def to_c10(x, a, l):
    """lattice (x, a, b = -l) -> C10 coordinates: c[:8] = x + c8*theta, c8 = a + l, c9 = l."""
    c8 = a + l
    return tuple(x[i] + c8 * MARKS[i] for i in range(8)) + (c8, l)


table = {}   # (norm, level, frame) -> count
vecs = {}    # (norm, level, frame) -> list of C10 tuples (for set comparison)
bad_norm = 0
for l in LEVELS:
    for a in FRAMES:
        for nrm in TARGET_NORMS:
            nx = nrm + 2 * l * a          # x-norm needed: norm = N(x) + 2 a b = N(x) - 2 l a
            L = E8N.get(nx, []) if nx >= 0 and nx <= MAXN else []
            if nx > MAXN:
                table[(nrm, l, a)] = None
                continue
            cs = [to_c10(x, a, l) for x in L]
            for c in cs[:50]:
                if pair(C10, list(c), list(c)) != nrm:
                    bad_norm += 1
            if nrm == 0 and l == 0 and a == 0:
                pass  # includes zero vector (x = 0): counted separately below
            table[(nrm, l, a)] = len(cs)
            vecs[(nrm, l, a)] = cs
OUT["lattice_to_c10_norm_mismatches_in_sample"] = bad_norm
log("lattice -> C10 norm mismatches in first 50 of each cell:", bad_norm)

# smallest height among nonnegative vectors of negative norm inside the window
minneg = None
for (nrm, l, a), cs in vecs.items():
    if nrm < 0:
        for c in cs:
            if all(x >= 0 for x in c):
                if minneg is None or sum(c) < minneg[0]:
                    minneg = (sum(c), nrm, l, a, c)
OUT["smallest_height_negative_nonneg_in_window"] = minneg
log("smallest height of a nonnegative vector of negative norm in the window:", minneg)

# zero vector sits in (norm 0, level 0, frame 0, x = 0): remove it from the count of "vectors of length nought"
if table[(0, 0, 0)] is not None:
    table[(0, 0, 0)] -= 1
    vecs[(0, 0, 0)] = [c for c in vecs[(0, 0, 0)] if any(c)]

# ---------------------------------------------------------------- 4. mirrors and balls
def mirror(v, i):
    p = 2 * v[i] - sum(v[j] for j in NB10[i])
    if p == 0:
        return v
    w = list(v)
    w[i] -= p
    return tuple(w)


# 4a. positive roots by height with level <= 3 (exact: a positive root of height > 1 has a simple root
#     with positive pairing; reflecting lowers height and never raises the tenth coefficient)
HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 150
simple = [tuple(1 if i == j else 0 for i in range(10)) for j in range(10)]
byh = {1: set(simple)}
allpos = set(simple)
t = time.time()
for hgt in range(1, HMAX):
    cur = byh.get(hgt, ())
    for v in cur:
        for i in range(10):
            p = 2 * v[i] - sum(v[j] for j in NB10[i])
            if p < 0:
                w = list(v)
                w[i] -= p
                if w[9] <= 3:
                    w = tuple(w)
                    nh = hgt - p
                    if nh <= HMAX and w not in allpos:
                        allpos.add(w)
                        byh.setdefault(nh, set()).add(w)
    if hgt % 25 == 0:
        log(f"  height {hgt}: roots so far {len(allpos)}")
log("positive roots with tenth coefficient <= 3 and height <= %d: %d" % (HMAX, len(allpos)))
OUT["bfs_window"] = {"height_max": HMAX, "level_max": 3, "positive_roots": len(allpos)}
assert all(pair(C10, list(v), list(v)) == 2 for v in list(allpos)[:20000])
OUT["bfs_all_norm_two_in_sample"] = True

# compare with the lattice side: positive norm-2 vectors (all coordinates >= 0) of height <= HMAX
cmp = {}
mismatch_cells = []
for l in LEVELS:
    for a in FRAMES:
        cs = vecs.get((2, l, a))
        if cs is None:
            continue
        pos_lattice = {c for c in cs if all(x >= 0 for x in c) and sum(c) <= HMAX}
        neg_lattice = {c for c in cs if all(x <= 0 for x in c)}
        mixed = [c for c in cs if not (all(x >= 0 for x in c) or all(x <= 0 for x in c))]
        pos_bfs = {v for v in allpos if v[9] == l and v[8] - v[9] == a}
        ok = pos_lattice == pos_bfs
        cmp[f"l{l}_a{a}"] = {"enumerated": len(cs), "positive_under_height": len(pos_lattice), "bfs": len(pos_bfs),
                             "equal_sets": ok, "mixed_sign": len(mixed), "negative": len(neg_lattice)}
        if not ok:
            mismatch_cells.append((l, a))
OUT["bfs_vs_enumeration"] = cmp
OUT["bfs_vs_enumeration_mismatch_cells"] = mismatch_cells
log("BFS vs enumeration, mismatching cells:", mismatch_cells)
del allpos, byh


def ball_counts(start, gens, kmax, deadline=None, cap=None):
    seen = set(start)
    front = set(start)
    sizes = [len(seen)]
    maxlev = []
    for k in range(1, kmax + 1):
        new = set()
        for v in front:
            for i in gens:
                w = mirror(v, i)
                if w not in seen:
                    new.add(w)
        seen |= new
        front = new
        sizes.append(len(seen))
        if (deadline and time.time() > deadline) or (cap and len(seen) > cap):
            break
    return sizes


def e8_roots():
    return ball_counts(simple[:8], range(8), 20)[-1], None


# the 240 roots of frame 0 (E8 in nodes 1..8)
seen8 = set(simple[:8]); fr = set(simple[:8])
while fr:
    nw = set()
    for v in fr:
        for i in range(8):
            w = mirror(v, i)
            if w not in seen8:
                nw.add(w)
    seen8 |= nw
    fr = nw
frame0 = sorted(seen8)
OUT["frame0_roots"] = len(frame0)
log("frame 0 roots:", len(frame0))

KMAX_E10 = int(sys.argv[2]) if len(sys.argv) > 2 else 28
KMAX_E9 = int(sys.argv[3]) if len(sys.argv) > 3 else 60
branch = {}
for name, start in [("from_frame0", frame0), ("from_one_simple_root", [simple[0]])]:
    e8 = ball_counts(start, range(8), 12)
    log(name, "E8 (8 mirrors):", e8[:8])
    e9 = ball_counts(start, range(9), KMAX_E9)
    log(name, "E9 (9 mirrors) sizes at k=1..10:", e9[1:11], "... k=%d: %d" % (len(e9) - 1, e9[-1]))
    e10 = ball_counts(start, range(10), KMAX_E10, cap=6_000_000)
    log(name, "E10 (10 mirrors) sizes:", e10[:14], "... k=%d: %d" % (len(e10) - 1, e10[-1]))
    branch[name] = {"E8": e8, "E9": e9, "E10": e10}
OUT["balls"] = branch

# fits
def fit_power(sizes, k0, k1):
    pts = [(math.log(k), math.log(sizes[k])) for k in range(k0, min(k1, len(sizes) - 1) + 1)]
    n = len(pts)
    mx = sum(p[0] for p in pts) / n; my = sum(p[1] for p in pts) / n
    return sum((x - mx) * (y - my) for x, y in pts) / sum((x - mx) ** 2 for x, _ in pts)


fits = {}
for name, d in branch.items():
    e9, e10 = d["E9"], d["E10"]
    lastk = len(e9) - 1
    # power fit on the second half; also on the differences (new roots per step) which should be flat for a linear count
    fits[name] = {
        "E9_power_k10_to_end": fit_power(e9, 10, lastk),
        "E9_power_k30_to_end": fit_power(e9, 30, lastk) if lastk >= 31 else None,
        "E9_new_roots_per_step_last5": [e9[k] - e9[k - 1] for k in range(lastk - 4, lastk + 1)],
        "E10_ratios": [round(e10[k] / e10[k - 1], 5) for k in range(1, len(e10))],
    }
    r = fits[name]["E10_ratios"]
    L = len(r)
    fits[name]["E10_ratio_geomean_last10"] = (e10[-1] / e10[-11]) ** 0.1 if len(e10) > 11 else None
    fits[name]["E10_ratio_geomean_last5"] = (e10[-1] / e10[-6]) ** 0.2 if len(e10) > 6 else None
OUT["fits"] = fits
log("fits:", json.dumps({k: {kk: vv for kk, vv in v.items() if kk != "E10_ratios"} for k, v in fits.items()}, indent=1))

# ---------------------------------------------------------------- 5. tables
cnt = {f"{n}|l{l}|a{a}": table[(n, l, a)] for (n, l, a) in table}
OUT["counts_by_norm_level_frame"] = cnt
formula = {}
for l in range(0, 4):
    for a in range(-2, 7):
        m = 1 + l * a
        formula[f"l{l}_a{a}"] = (240 * sigma3(m) if m >= 1 else (1 if m == 0 else 0)) if l >= 1 else 240
OUT["norm2_formula_240_sigma3"] = formula
json.dump(OUT, open("results.json", "w"), indent=1, default=str)
log("done; wrote results.json")
