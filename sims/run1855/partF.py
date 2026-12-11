import sys, json, itertools, collections
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import numpy as np
import lib_hinge as lh
from lib1659 import L as LQ, R as RQ
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
LQ = [np.rint(m).astype(int) for m in LQ]; RQ = [np.rint(m).astype(int) for m in RQ]
Z = np.zeros((4, 4), dtype=int)
def d8(M): return np.block([[M, Z], [Z, M]])
U = {'L%d' % a: d8(LQ[a]) for a in range(3)}; U.update({'R%d' % a: d8(RQ[a]) for a in range(3)})
one = np.ones(8, dtype=int); J = np.ones((8, 8), dtype=int); Q8 = np.eye(8, dtype=int) - J
say("== 3a. the walk's quaternion units on the eight wires: diag(L_a, L_a) and diag(R_a, R_a)")
rows = {}
for n, M in U.items():
    sq = M @ M
    rows[n] = dict(square_is_minus_one=bool((sq == -np.eye(8, dtype=int)).all()), signed_perm=bool(((np.abs(M).sum(0) == 1) & (np.abs(M).sum(1) == 1)).all()),
                   M_ones=(M @ one).tolist(), ones_M_ones=int(one @ M @ one), preserves_form_1_minus_J=bool((M.T @ Q8 @ M == Q8).all()),
                   fixed_vector_dim=int(8 - np.linalg.matrix_rank(M - np.eye(8))))
    say(" ", n, rows[n])
RES['units_on_8_wires'] = rows
say("   all six: signed permutations, square -1, no fixed vector (so none fixes N_8 = (1,...,1)), none preserves the links' form 1 - J:", all(r['signed_perm'] and r['square_is_minus_one'] and r['fixed_vector_dim'] == 0 and not r['preserves_form_1_minus_J'] for r in rows.values()))
say("   by hand: an orthogonal map of R^7 cannot square to -1 (det of a real 7x7 matrix with M^2 = -1 would be i^7-type: det(M)^2 = det(-1) = -1 < 0): so no unit is a rotation of the seven space directions")
# E7 roots in R^8 (sum-zero): 56 e_i - e_j and 70 (+-1/2)^8 with four plus
roots7 = []
for i, j in itertools.permutations(range(8), 2):
    v = np.zeros(8); v[i] = 1; v[j] = -1; roots7.append(tuple(v))
for S in itertools.combinations(range(8), 4):
    v = -0.5 * np.ones(8); v[list(S)] = 0.5; roots7.append(tuple(v))
rset = set(roots7); say("E7 roots in the eight-object coordinates: ", len(rset))
best = {}
for n, M in U.items():
    cnts = []
    for sg in itertools.product((1, -1), repeat=8):
        D = np.diag(sg); Mt = D @ M @ D
        c = sum(1 for r in roots7 if tuple(Mt @ np.array(r)) in rset)
        cnts.append(c)
    best[n] = (max(cnts), min(cnts))
say("   over all 256 sign twists D U D: number of the 126 E7 roots mapped to E7 roots (max, min):", best)
RES['E7_image_counts'] = best
# permutation structure, attached to pairings of four links
def permof(M):
    p = [int(np.nonzero(M[:, j])[0][0]) for j in range(4)]; return p
say("   the underlying permutations of the four wires of one hand (coordinates 1,i,j,k = links 1..4):", {n: permof(U[n][:4, :4]) for n in U})
pairings = {'(12|34)': {frozenset((0, 1)), frozenset((2, 3))}, '(13|24)': {frozenset((0, 2)), frozenset((1, 3))}, '(14|23)': {frozenset((0, 3)), frozenset((1, 2))}}
def pairing_of(M):
    p = permof(M); return next(k for k, v in pairings.items() if {frozenset((i, p[i])) for i in range(4)} == v)
say("   pairing of the four links (as the pairs swapped by the unit): L_x, L_y, L_z:", [pairing_of(U['L%d' % a][:4, :4]) for a in range(3)], "; R_x, R_y, R_z:", [pairing_of(U['R%d' % a][:4, :4]) for a in range(3)])
RES['unit_pairings'] = dict(L=[pairing_of(U['L%d' % a][:4, :4]) for a in range(3)], R=[pairing_of(U['R%d' % a][:4, :4]) for a in range(3)])
# cube axes: links s_j = 1/2 (+++),(+--),(-+-),(--+): pairing by sign of coordinate a
S = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
axp = []
for a in range(3):
    pos = frozenset(np.nonzero(S[:, a] > 0)[0].tolist()); neg = frozenset(np.nonzero(S[:, a] < 0)[0].tolist())
    axp.append([k for k, v in pairings.items() if v == {pos, neg}][0])
say("   cube axes x, y, z split the links s_j = (+++),(+--),(-+-),(--+) /2 by the sign of the coordinate: pairings", axp, "(= the pairings of L_x, L_y, L_z with links in this order:", axp == [pairing_of(U['L%d' % a][:4, :4]) for a in range(3)], ")")
RES['cube_axis_pairings'] = axp
# hop factor F_a(alpha) = cos - sin L_a: rotation by alpha in the two planes of the paired links
al = 0.7
for a in range(3):
    Fm = np.cos(al) * np.eye(4) - np.sin(al) * LQ[a]
    p = permof(LQ[a]); planes = sorted({tuple(sorted((i, p[i]))) for i in range(4)})
    off = max(abs(Fm[i, j]) for i in range(4) for j in range(4) if tuple(sorted((i, j))) not in planes and i != j)
    say("   F_%s(alpha) has support only in the planes of the paired links" % 'xyz'[a], planes, ": off-plane max =", off, "; F(pi) = -1:", bool(np.allclose(np.cos(np.pi) * np.eye(4) - np.sin(np.pi) * LQ[a], -np.eye(4))))
# ---------------- 4. three minus ones
say("\n== 4. three 'minus one after a full turn'")
say("(a) F_a(pi) = exp(pi L_a) = -1 on all eight wires, and exp(pi R_a) = -1 as well: the SAME operator -1_8 (centre of both Sp(1)s; exact):", bool(np.allclose(np.cos(np.pi) * np.eye(8) - np.sin(np.pi) * U['L0'], -np.eye(8))) and bool(np.allclose(np.cos(np.pi) * np.eye(8) - np.sin(np.pi) * U['R0'], -np.eye(8))))
# (b) day's sign on the copies: exp(i pi h_r) acts on a state of weight v as (-1)^<v,r>
gam = (-1, -2, -2, -3, -2, -2, -1, -1)
H0 = lh.HIGGS_NEUTRAL_ROOTS
pairs = []; seen = set()
for r in H0:
    if r in seen: continue
    seen |= {r, lh.e8.neg(r)}; pairs.append(r)
r5 = pairs[5]
say("(b) day's sign on the copies of one member type: sign (-1)^<v_j, r> for r = gamma and for gamma's orthogonal Higgs partner r5, v_j = member in copy j = 1..4:")
sg = {}
for nm in ('u', 'd', 'e', 'nu'):
    for sgn in (+1, -1):
        v1 = [v for v in lh.COPIES[1] if lh.NAME_MAP[v][0] == nm][0]
        vs = [lh.shift_copy(v1, c) for c in range(1, 5)]
        sg[nm] = ([(-1) ** (int(lh.ip(v, gam)) % 2) for v in vs], [(-1) ** (int(lh.ip(v, r5)) % 2) for v in vs])
    say("   ", nm, ": sign of gamma on copies 1..4:", sg[nm][0], "; of partner r5:", sg[nm][1], "; product:", [a * b for a, b in zip(*sg[nm])])
RES['day_sign_on_copies'] = {k: v for k, v in sg.items()}
say("   so n_gamma^2 is -1 on two of the four copies (a half), the partner's on the other two; their product is -1 on all four = X^2 of the Higgs unit of the partition (13|24): exp(pi X) = -1_4.")
say("(c) Higgs unit: X_u(p)^2 = X_d(p)^2 = -1_4 (3c): the full turn exp(pi X) = -1_4, which is the same -1_4 as F_a(pi) on the four wires of one hand under copy k = link k.")
# is gamma's own block a unit? no
json.dump(dict(RES=RES, OUT=OUT), open('<local-path>', 'w'), default=str)
