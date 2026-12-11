"""run2133, step 0: the coordinator's problem first.

(a) The orthogonal projection of every E8 root onto E12's (3,1) complement M = Z n_1..n_4 (CRY-531) is exactly zero.
(b) The maps from a root to a direction in space that the records already give, and their images over the 240 roots:
    F  : the frame on the links (src/python/physics/frame.py; CRY-1512, CRY-1515, Lean CRY-1611): v(a) = sum_i f(C4^i a) n_i,
         space part sum_i f_i s_i (s_i the tetrahedron (1/2)(+-1,+-1,+-1), even number of minus signs).
    E3 : the first three products (p1, p2, p3) = (<a,a1>, <a,a2>, <a,a3>) read as position (CRY-1466, CRY-1467; our
         reading of 7 Dec), with the induced form (2/3)(p1^2 + p3^2 + p1 p3) + p2^2/2: the orthogonal projection onto E3.
    L  : the latch's three numbers (A, x, y) (CRY-1435; our 3 + 1 reading), Euclidean in (A, x, y) (metric: the run's).
    Lk : the latch's frame put on the links: space part x (s0 - s2) + y (s1 - s3): planar (by hand; checked here).
Exact integers / Fractions throughout.
"""
import sys, json
from fractions import Fraction
import numpy as np
sys.path.insert(0, '<local-path>')
from physics.e8 import ROOTS, CARTAN, THETA, inner, act
from physics.spacetime import cartan, null_links, form
from physics.tick import tick_matrix, day_vector, generation_day_sums, latch_parts
from physics.frame import frame, on_links

out = {}
# ---------------- (a) projection onto the complement ----------------
# Convention 1: Physics/SpaceTime/FourNullLinks.lean (chain on indices 0..10, extra node 11 on index 2; E8 = 0..6 and 11)
G = np.zeros((12, 12), dtype=object)
for i in range(12):
    G[i, i] = 2
for i in range(10):
    G[i, i + 1] = G[i + 1, i] = -1
G[2, 11] = G[11, 2] = -1
nL = [np.array(v, dtype=object) for v in (
    [2, 4, 6, 5, 4, 3, 2, 1, 0, 0, 0, 3], [2, 4, 6, 5, 4, 3, 2, 1, 1, 0, 0, 3],
    [2, 4, 6, 5, 4, 3, 2, 1, 1, 1, 0, 3], [2, 4, 6, 5, 4, 3, 2, 1, 1, 1, 1, 3])]
E8idx = [0, 1, 2, 3, 4, 5, 6, 11]
N = np.array(nL, dtype=object).T          # 12 x 4
gram_links = [[int(a @ G @ b) for b in nL] for a in nL]
orth = all(int((G @ n)[k]) == 0 for n in nL for k in E8idx)
# E8's own Cartan restricted to E8idx in Lean's labelling: chain 0-1-2-3-4-5-6 with 11 on 2: E8 (T_{2,3,5}) -- embed roots of E8
# via an isomorphism of diagrams: Lean's E8 nodes (0,1,2,3,4,5,6,11) chain 0..6 with 11 on 2; core's Bourbaki: 1-3-4-5-6-7-8 chain with 2 on 4.
# Lean chain 0..6 has the branch at position 2; Bourbaki chain (1,3,4,5,6,7,8) has the branch at its position 2 (node 4). So map
# Lean (0,1,2,3,4,5,6) -> Bourbaki (1,3,4,5,6,7,8) and Lean 11 -> Bourbaki 2.
lean_of_bourbaki = {1: 0, 3: 1, 4: 2, 5: 3, 6: 4, 7: 5, 8: 6, 2: 11}
def embed(r):
    v = np.zeros(12, dtype=object)
    for k in range(1, 9):
        v[lean_of_bourbaki[k]] = r[k - 1]
    return v
# check the embedding is an isometry
iso = all(int(embed(a) @ G @ embed(b)) == inner(a, b) for a in ROOTS[:40] for b in ROOTS[:40])
Gl = np.array([[Fraction(int(x)) for x in row] for row in (N.T @ G @ N)], dtype=object)
Gl_inv = np.array([[Fraction(x) for x in row] for row in np.linalg.inv(np.array(gram_links, dtype=float)).round(12)], dtype=object)
# exact inverse of 1 - J (4x4): (1 - J)^-1 = 1 - J/3
Gl_inv = np.array([[Fraction(1 if i == j else 0) - Fraction(1, 3) for j in range(4)] for i in range(4)], dtype=object)
maxabs = Fraction(0)
for r in ROOTS:
    x = embed(r)
    coeff = Gl_inv @ (N.T @ G @ x)          # coefficients of the M-projection on n_1..n_4
    proj = N @ coeff
    maxabs = max(maxabs, max(abs(Fraction(c)) for c in proj))
# convention 2: physics.spacetime (E8 nodes 1..8, chain 8-9-10-11-12), links null_links(12)
C12 = cartan(12)
L12 = null_links(12)
orth2 = all(sum(C12[k][j] * L12[i][j] for j in range(12)) == 0 for i in range(4) for k in range(8))
maxabs2 = 0
for r in ROOTS:
    x = list(r) + [0, 0, 0, 0]
    pr = [form(12, x, L) for L in L12]
    maxabs2 = max(maxabs2, max(abs(p) for p in pr))
out['a'] = dict(lean_links_gram=gram_links, lean_links_orth_E8=orth, lean_embedding_isometry=iso,
                max_abs_projection_lean_convention=str(maxabs), core_links_orth_E8=orth2,
                max_abs_pairing_root_with_link_core=str(maxabs2))
print('(a) links Gram (Lean convention):', gram_links, ' orthogonal to E8:', orth, ' embedding isometric:', iso)
print('    max |component| of the M-projection of the 240 roots (exact):', maxabs)
print('    core convention: links orthogonal to E8:', orth2, '; max |<root, n_i>| over 240 roots x 4 links:', maxabs2)

# ---------------- (b) the maps on file ----------------
S_TET = [np.array(v, dtype=float) / 2 for v in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]

def map_F(r):
    fr = generation_day_sums(r)
    return sum(fr[i] * S_TET[i] for i in range(4))

# E3: projection onto span(a1, a3) (A2) + a2 (A1). Euclidean frame: a1 = (sqrt2, 0, 0), a3 = (-1/sqrt2, sqrt(3/2), 0), a2 = (0, 0, sqrt2)
A1v = np.array([np.sqrt(2), 0, 0]); A3v = np.array([-1 / np.sqrt(2), np.sqrt(1.5), 0]); A2v = np.array([0, 0, np.sqrt(2)])
Bm = np.array([A1v, A3v, A2v])           # rows
def map_E3(r):
    p = np.array(r, dtype=np.int64) @ CARTAN
    p1, p2, p3 = int(p[0]), int(p[1]), int(p[2])
    # u with <u,a1> = p1, <u,a3> = p3, <u,a2> = p2
    return np.linalg.solve(Bm, np.array([p1, p3, p2], dtype=float))

def map_L(r):
    A, x, y = latch_parts(r)
    return np.array([float(A), float(x), float(y)])

def map_Lk(r):
    A, x, y = latch_parts(r)
    return float(x) * (S_TET[0] - S_TET[2]) + float(y) * (S_TET[1] - S_TET[3])

def image(fun):
    vs = [fun(r) for r in ROOTS]
    zero = sum(1 for v in vs if np.linalg.norm(v) < 1e-12)
    dirs = set()
    for v in vs:
        n = np.linalg.norm(v)
        if n > 1e-12:
            dirs.add(tuple(np.round(v / n, 9)))
    rank = np.linalg.matrix_rank(np.array(vs))
    return dict(zero=zero, n_dirs=len(dirs), rank=int(rank)), dirs, vs

# check E3 induced form
ok_form = True
for r in ROOTS:
    p = np.array(r, dtype=np.int64) @ CARTAN
    p1, p2, p3 = int(p[0]), int(p[1]), int(p[2])
    q = Fraction(2, 3) * (p1 * p1 + p3 * p3 + p1 * p3) + Fraction(p2 * p2, 2)
    if abs(float(q) - float(map_E3(r) @ map_E3(r))) > 1e-9:
        ok_form = False
out['E3_induced_form_ok'] = ok_form

cube = [tuple(np.round(s / np.linalg.norm(s), 9)) for s in S_TET] + [tuple(np.round(-s / np.linalg.norm(s), 9)) for s in S_TET]
for name, fun in (('F', map_F), ('E3', map_E3), ('L', map_L), ('Lk', map_Lk)):
    info, dirs, vs = image(fun)
    info['cube_corners_in_image'] = sum(1 for c in cube if c in dirs)
    out['map_' + name] = info
    print(f'(b) map {name}: zero-direction roots {info["zero"]}, distinct directions {info["n_dirs"]}, rank {info["rank"]}, '
          f'cube corners (+-s_i) among them {info["cube_corners_in_image"]}/8')

# (c) does the frame direction depend on the day phase? (W^t a vs a)
W = tick_matrix()
changed = 0; tot = 0
for r in ROOTS:
    d0 = map_F(r)
    x = r
    for t in range(1, 30):
        x = act(W, x)
        tot += 1
        if np.linalg.norm(map_F(x) - d0) > 1e-9:
            changed += 1
out['F_changes_with_phase_share'] = changed / tot
print(f'(c) frame-map vector of W^t a differs from that of a in {changed}/{tot} (root, t) cases')

# (d) synchronized clocks: products and the reflection rule are phase-free
okp = all(inner(act(W, a), act(W, b)) == inner(a, b) for a in ROOTS[:60] for b in ROOTS[:60])
out['W_isometry_checked'] = okp
print('(d) <W a, W b> = <a, b> on 60 x 60 roots:', okp)
json.dump(out, open('<local-path>', 'w'), indent=1)
