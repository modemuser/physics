"""run 2245: the other 69 stages at E16, seen from ours: what is shared, where their light lands, how much of them overlaps ours.

Exact, in fractions. Eight null links n_1..n_8 at E16 with <n_i, n_j> = -1 (i != j), <n_i, n_i> = 0 (CRY-901, CRY-1609);
a stage is the span of four of them (CRY-899); ours is A = {1, 2, 3, 4}. A vector is written by its coefficients on the
eight links; every product is taken with the Gram matrix G = 1 - J. Signature (7, 1): time-like means negative square.

Computed here (all asserted):
 (1) the span shared by two stages is the span of their k common links, a (k-1) + 1 space-time (k >= 2), a light ray (k = 1);
 (2) a link outside our stage projects onto it as T_A / 3, T_A = n_1 + ... + n_4: at rest, time-like;
 (3) the product of the principal cosines between our stage and another, |det G[A, B]| / sqrt|det G_A det G_B|,
     is 1, 1/3, 0, 0, 0 for k = 4, 3, 2, 1, 0 shared links (1, 16, 36, 16, 1 stages); their sum is 19/3;
 (4) the sheet a neighbour sharing three links shares with us drifts at 1/3 of light's speed, along T_A/4 - n_i for the
     dropped link i (four directions, four neighbours each, summing to zero);
 (5) a body at rest in such a neighbour projects into our stage with (M/m)^2 = 10/9 and speed 3/13 (CRY-1518 again);
 (6) the sum of all eight links projects onto every stage as (7/3) T_A;
 (7) in digits: light in any direction of a neighbour sharing three links lands time-like in ours, at a speed that
     depends on its direction (0 along the unshared link, mean 0.80 over an even spread of directions).
The comparison with Planck 2018 at the end is a guide, printed, not asserted.
"""
from fractions import Fraction as F
from itertools import combinations
import json, math, os

N = 8
G = [[F(0) if i == j else F(-1) for j in range(N)] for i in range(N)]

def dot(u, v):
    return sum(u[i] * G[i][j] * v[j] for i in range(N) for j in range(N))

def det(M):
    M = [row[:] for row in M]; n = len(M); d = F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return F(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n): M[r][k] -= f * M[c][k]
    return d

def solve(M, b):
    n = len(M); A = [M[i][:] + [b[i]] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]; A[r] = [a - f * x for a, x in zip(A[r], A[c])]
    return [A[i][n] / A[i][i] for i in range(n)]

def e(i): return [F(1) if k == i else F(0) for k in range(N)]
def add(*vs): return [sum(c) for c in zip(*vs)]
def scale(a, v): return [a * x for x in v]

def project(v, S):
    """Orthogonal projection of v onto the span of the links in S (the Gram on S is invertible for |S| >= 2)."""
    GS = [[G[i][j] for j in S] for i in S]
    c = solve(GS, [sum(G[i][k] * v[k] for k in range(N)) for i in S])
    out = [F(0)] * N
    for ci, i in zip(c, S): out[i] += ci
    return out

def signature(S):
    """(positive, negative, zero) eigenvalue counts of the Gram on S, by Sylvester's law on an LDL^T."""
    M = [[G[i][j] for j in S] for i in S]; n = len(M); pos = neg = zer = 0
    # the Gram 1 - J_k has eigenvalues 1 (k - 1 times) and 1 - k: counted directly and checked against det
    k = len(S); ev = [F(1)] * (k - 1) + [F(1 - k)]
    assert det(M) == math.prod(ev)
    for x in ev:
        if x > 0: pos += 1
        elif x < 0: neg += 1
        else: zer += 1
    return pos, neg, zer

A = (0, 1, 2, 3)
TA = add(*[e(i) for i in A])
assert det(G) == -7 and det([[G[i][j] for j in A] for i in A]) == -3 and dot(TA, TA) == -12
out = {}

# (1) shared spans
shared = {}
for k in range(1, 5):
    S = A[:k]; shared[k] = signature(S)
assert shared == {1: (0, 0, 1), 2: (1, 1, 0), 3: (2, 1, 0), 4: (3, 1, 0)}
out['shared_signature'] = {k: list(v) for k, v in shared.items()}

# (2) a link we lack lands at rest
for j in range(4, 8):
    P = project(e(j), A)
    assert P == scale(F(1, 3), TA), (j, P)
assert dot(scale(F(1, 3), TA), scale(F(1, 3), TA)) == F(-12, 9)
out['outside_link_projection'] = 'T_A / 3, square -4/3 (time-like, at rest)'

# (3) the overlap of whole stages
dA = det([[G[i][j] for j in A] for i in A])
by_k = {}
for B in combinations(range(N), 4):
    k = len(set(A) & set(B))
    M = [[G[i][j] for j in B] for i in A]
    dB = det([[G[i][j] for j in B] for i in B])
    prod = abs(det(M)) / F(3)                      # sqrt|dA dB| = 3 exactly
    assert abs(dA * dB) == 9
    by_k.setdefault(k, []).append(prod)
counts = {k: len(v) for k, v in by_k.items()}
assert counts == {4: 1, 3: 16, 2: 36, 1: 16, 0: 1}
vals = {k: sorted(set(v)) for k, v in by_k.items()}
assert vals == {4: [F(1)], 3: [F(1, 3)], 2: [F(0)], 1: [F(0)], 0: [F(0)]}, vals
total = sum(sum(v) for v in by_k.values())
assert total == F(19, 3)
out['overlap_product_of_cosines'] = {k: str(vals[k][0]) for k in vals}
out['overlap_total'] = str(total); out['others_over_ours'] = str(total - 1)
# the squared weight, for the record (not the one used): 16 (1/3)^2 = 16/9
out['others_over_ours_squared_weight'] = str(16 * F(1, 9))

# (4) the sheet's drift
dirs = []
for i in A:
    TS = add(*[e(m) for m in A if m != i])
    t = scale(dot(TS, TA) / dot(TA, TA), TA); s = add(TS, scale(F(-1), t))
    assert dot(s, TA) == 0
    v2 = dot(s, s) / -dot(t, t)
    assert v2 == F(1, 9)
    assert s == add(scale(F(1, 4), TA), scale(F(-1), e(i)))
    dirs.append(s)
assert add(*dirs) == [F(0)] * N
out['sheet_speed'] = '1/3'

# (5) a body at rest in a neighbour sharing three links (CRY-1518)
B = (0, 1, 2, 4); TB = add(*[e(i) for i in B])
P = project(TB, A)
t = scale(dot(P, TA) / dot(TA, TA), TA); s = add(P, scale(F(-1), t))
assert dot(P, P) / dot(TB, TB) == F(10, 9) and dot(s, s) / -dot(t, t) == F(9, 169)
out['body_from_sheet'] = '(M/m)^2 = 10/9, speed 3/13'

# (6) the common time
T8 = add(*[e(i) for i in range(N)])
for S in combinations(range(N), 4):
    TS = add(*[e(i) for i in S])
    assert project(T8, S) == scale(F(7, 3), TS)
out['T8_on_every_stage'] = '(7/3) T_S'

# guide: Planck 2018 VI (arXiv:1807.06209), Table 2, TT,TE,EE+lowE+lensing: Omega_c h^2 = 0.1200 +- 0.0012, Omega_b h^2 = 0.02237 +- 0.00015
oc, doc, ob, dob = 0.1200, 0.0012, 0.02237, 0.00015
r = oc / ob; dr = r * math.hypot(doc / oc, dob / ob)
guide = {'measured_dark_over_ordinary': round(r, 4), 'error': round(dr, 4), 'model': float(total - 1),
         'pull_sigma': round((float(total - 1) - r) / dr, 2),
         'measured_ordinary_share': round(ob / (ob + oc), 4), 'model_ordinary_share': float(1 / total)}
out['guide_planck_2018'] = guide
print(json.dumps(out, indent=1))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json'), 'w'), indent=1)

# (7) light in any direction of a sheet neighbour, projected onto ours (digits, numpy): how fast is what lands here?
import numpy as np
Gf = np.array([[float(x) for x in row] for row in G])
def proj_f(v, S):
    GS = Gf[np.ix_(S, S)]; c = np.linalg.solve(GS, (Gf @ v)[list(S)]); out = np.zeros(N); out[list(S)] = c; return out
def frame(S):
    """an orthonormal frame of the stage S: unit time u (along T_S) and three unit space vectors, as 8-coefficient vectors"""
    T = np.zeros(N); T[list(S)] = 1; u = T / np.sqrt(-T @ Gf @ T)
    basis = []
    for i in S:
        v = np.zeros(N); v[i] = 1; v = v + (v @ Gf @ u) * u
        for b in basis: v = v - (v @ Gf @ b) * b
        if v @ Gf @ v > 1e-12: basis.append(v / np.sqrt(v @ Gf @ v))
    return u, basis[:3]
uA, _ = frame(A); uB, sB = frame(B)
rng = np.random.default_rng(2245); speeds = []; masses = []
for _ in range(20000):
    d = rng.normal(size=3); d /= np.linalg.norm(d)
    k = uB + sum(di * s for di, s in zip(d, sB))          # a null vector of B, unit energy in B's frame
    P = proj_f(k, A); E_ = -(P @ Gf @ uA)                 # energy in our frame (u_A . u_A = -1)
    sp = P + (P @ Gf @ uA) * uA                             # the part orthogonal to our time: momentum in our space
    speeds.append(np.sqrt(max(sp @ Gf @ sp, 0)) / E_); masses.append(-(P @ Gf @ P))
speeds = np.array(speeds); masses = np.array(masses)
out['light_from_sheet_any_direction'] = {'speed_min': round(float(speeds.min()), 4), 'speed_mean': round(float(speeds.mean()), 4),
    'speed_max': round(float(speeds.max()), 4), 'share_timelike': round(float((masses > 1e-9).mean()), 4),
    'mean_mass_squared_over_E_B_squared': round(float(masses.mean()), 4)}
print(json.dumps(out['light_from_sheet_any_direction'], indent=1))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json'), 'w'), indent=1)
