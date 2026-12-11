import sys, json, itertools, collections
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
import lib_hinge as lh
import numpy as np
from fractions import Fraction as Fr
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
e8 = lh.e8; ip = lh.ip; N = lh.bracket_N
H0 = lh.HIGGS_NEUTRAL_ROOTS
say("== 3b. the twelve neutral Higgs roots and the four copies")
seen = set(); pairs = []
for r in H0:
    if r in seen: continue
    nr = e8.neg(r); seen |= {r, nr}; pairs.append((r, nr))
# copies
base = {}
for v in lh.COPIES[1]:
    nm = lh.NAME_MAP[v][0]
    if nm in ('u', 'd', 'e', 'nu'):
        key = (nm, (ip(v, lh.N1), ip(v, lh.N3)))
        base[key] = (v, lh.sixteen.mass_pair(v))
Mp = set(lh.M_PLUS)
def block(r, key):
    """4x4 matrix B[ci,cj]: coefficient of E_(-pi(v_i)) in ad(E_r)E_(v_j) + ad(E_-r) E_(v_j)"""
    v1, p1 = base[key]
    B = np.zeros((4, 4), dtype=int)
    for ci in range(1, 5):
        for cj in range(1, 5):
            vj = lh.shift_copy(v1, cj); pi_i = lh.shift_copy(p1, ci)
            target = e8.neg(pi_i)
            for rr in (r, e8.neg(r)):
                if e8.add(rr, vj) == target: B[ci - 1, cj - 1] += int(N(rr, vj))
    return B
keys = [k for k in base]
say("member types (name, colour):", keys)
# which copy pairs each pair of Higgs roots touches, for u/nu vs d/e
tab = []
for idx, (r, nr) in enumerate(pairs):
    row = {}
    for nm in ('u', 'd', 'e', 'nu'):
        key = [k for k in keys if k[0] == nm][0]
        B = block(r, key)
        row[nm] = B
    tab.append(row)
    nz = {nm: sorted({tuple(sorted((i + 1, j + 1))) for i, j in zip(*np.nonzero(B))}) for nm, B in row.items()}
    say("Higgs pair", idx, r, ": copy pairs with nonzero entries:", nz)
RES['pair_support'] = [{nm: sorted({tuple(sorted((i + 1, j + 1))) for i, j in zip(*np.nonzero(B))}) for nm, B in row.items()} for row in tab]
# Hodge star on 4x4 skew matrices, copy order 1,2,3,4 oriented eps_1234 = +1
eps = np.zeros((4, 4, 4, 4), dtype=int)
for p in itertools.permutations(range(4)):
    eps[p] = round(np.linalg.det(np.eye(4)[list(p)]))
def star(A): return 0.5 * np.einsum('abcd,cd->ab', eps, A)
Dg = np.diag([1, 1, 1, -1])
def sdasd(B):
    A = Dg @ B
    skew = np.abs(A + A.T).max()
    return skew, float(np.sum((A + star(A)) ** 2) / 4), float(np.sum((A - star(A)) ** 2) / 4), A
say("\nsingle root pair block (gauge D = diag(1,1,1,-1) applied, skew checked): |SD part|^2, |ASD part|^2 of D B for each member type and each root pair (coefficient 1 on E_r + E_-r):")
for idx, row in enumerate(tab):
    out = {}
    for nm, B in row.items():
        sk, sd, asd, A = sdasd(B)
        out[nm] = (sk, round(sd, 3), round(asd, 3))
    say("  pair", idx, out)
RES['single_sd_asd'] = [{nm: list(sdasd(B)[:3]) for nm, B in row.items()} for row in tab]
# partitions
def part_of(row):
    nzu = sorted({tuple(sorted((i + 1, j + 1))) for i, j in zip(*np.nonzero(row['u']))})
    nzd = sorted({tuple(sorted((i + 1, j + 1))) for i, j in zip(*np.nonzero(row['d']))})
    return nzu, nzd
parts = collections.defaultdict(list)
for idx, row in enumerate(tab):
    nzu, nzd = part_of(row)
    allp = tuple(sorted(set(nzu) | set(nzd)))
    parts[allp].append(idx)
say("\nthe three partitions of the four copies and the Higgs pairs on them:", {str(k): v for k, v in parts.items()})
RES['partitions'] = {str(k): v for k, v in parts.items()}
# combine the two roots of each partition with signs
say("\nbackground c1 (pair a) + c2 (pair b) on one partition; SD/ASD weight of D B for u, d, e, nu (c = +-1):")
combo = {}
for allp, ids in parts.items():
    for c1, c2 in itertools.product((1, -1), repeat=2):
        if (c1, c2) != (1, 1) and (c1, c2) != (1, -1): continue
        out = {}
        for nm in ('u', 'd', 'e', 'nu'):
            B = c1 * tab[ids[0]][nm] + c2 * tab[ids[1]][nm]
            sk, sd, asd, A = sdasd(B)
            sq = A @ A
            out[nm] = (round(sd, 3), round(asd, 3), 'square = %d * identity' % sq[0, 0] if (sq == sq[0, 0] * np.eye(4)).all() else 'not scalar')
        combo[(allp, c1, c2)] = out
        say("  partition", allp, "ids", ids, "(c1,c2) =", (c1, c2), out)
RES['combo'] = {str(k): v for k, v in combo.items()}
# ---------------- quaternion triples
say("\n== 3c. the three partitions give quaternion triples on the four copies")
import sys
sys.path.insert(0, '<local-path>')
from lib1659 import L as LQ, R as RQ
LQ = [np.rint(m).astype(int) for m in LQ]; RQ = [np.rint(m).astype(int) for m in RQ]
plist = sorted(parts, key=str)
Xu = {}; Xd = {}
for allp in plist:
    ids = parts[allp]
    Xu[allp] = Dg @ (tab[ids[0]]['u'] + tab[ids[1]]['u']); Xd[allp] = Dg @ (tab[ids[0]]['d'] + tab[ids[1]]['d'])
    # also e and nu agree with d and u
    assert (Dg @ (tab[ids[0]]['e'] + tab[ids[1]]['e']) == Xd[allp]).all() or (Dg @ (tab[ids[0]]['e'] + tab[ids[1]]['e']) == -Xd[allp]).all()
    assert (Dg @ (tab[ids[0]]['nu'] + tab[ids[1]]['nu']) == Xu[allp]).all() or (Dg @ (tab[ids[0]]['nu'] + tab[ids[1]]['nu']) == -Xu[allp]).all()
sqs = {str(k): (Xu[k] @ Xu[k]).tolist() for k in plist}
say("X_u(p)^2 for the three partitions p (up-type, c1 = c2 = 1):", [ (Xu[k] @ Xu[k])[0, 0] for k in plist], "scalar:", all((Xu[k] @ Xu[k] == (Xu[k] @ Xu[k])[0, 0] * np.eye(4)).all() for k in plist))
say("X_d(p)^2:", [ (Xd[k] @ Xd[k])[0, 0] for k in plist])
anti = all(((Xu[a] @ Xu[b] + Xu[b] @ Xu[a]) == 0).all() for a, b in itertools.combinations(plist, 2))
anti_d = all(((Xd[a] @ Xd[b] + Xd[b] @ Xd[a]) == 0).all() for a, b in itertools.combinations(plist, 2))
comm = all(((Xu[a] @ Xd[b] - Xd[b] @ Xu[a]) == 0).all() for a in plist for b in plist)
say("up-type units anticommute pairwise:", anti, "; down-type:", anti_d, "; every up-type unit commutes with every down-type unit:", comm)
prod = (Xu[plist[0]] @ Xu[plist[1]], Xu[plist[2]])
say("X_u(p1) X_u(p2) = +X_u(p3) / -X_u(p3):", [bool((prod[0] == s_ * prod[1]).all()) for s_ in (1, -1)], "; X_d(p1) X_d(p2) = +-X_d(p3):", [bool(((Xd[plist[0]] @ Xd[plist[1]]) == s_ * Xd[plist[2]]).all()) for s_ in (1, -1)])
# match with L_a, R_a up to signed permutation of the copies
import itertools as it
def sign_perms():
    for pm in it.permutations(range(4)):
        for sg in it.product((1, -1), repeat=4):
            P = np.zeros((4, 4), dtype=int)
            for i in range(4): P[pm[i], i] = sg[i]
            yield pm, sg, P
sc = int(round(np.sqrt(-(Xu[plist[0]] @ Xu[plist[0]])[0, 0])))
say("scale of the units: X^2 = -s^2 with s =", sc)
matches = []
for pm, sg, P in sign_perms():
    for ax in it.permutations(range(3)):
        for ssg in it.product((1, -1), repeat=3):
            okL = all((P @ Xu[plist[i]] @ P.T == ssg[i] * sc * LQ[ax[i]]).all() for i in range(3)) and all((P @ Xd[plist[i]] @ P.T == ssg[i] * sc * RQ[ax[i]]).all() or (P @ Xd[plist[i]] @ P.T == -ssg[i] * sc * RQ[ax[i]]).all() for i in range(3))
            okR = all((P @ Xu[plist[i]] @ P.T == ssg[i] * sc * RQ[ax[i]]).all() for i in range(3)) and all((P @ Xd[plist[i]] @ P.T == ssg[i] * sc * LQ[ax[i]]).all() or (P @ Xd[plist[i]] @ P.T == -ssg[i] * sc * LQ[ax[i]]).all() for i in range(3))
            if okL or okR: matches.append((pm, sg, ax, ssg, 'up=L' if okL else 'up=R', 'down=R' if okL else 'down=L'))
say("signed permutations P of the four copies and axis assignments with P X_u(p) P^T = +- s L_a, P X_d(p) P^T = +- s R_a (or swapped):", len(matches), "; up=L:", sum(1 for m in matches if m[4] == 'up=L'), "; up=R:", sum(1 for m in matches if m[4] == 'up=R'))
RES['higgs_quaternion_matches'] = len(matches)
ident = [m for m in matches if m[0] == (0, 1, 2, 3) and m[1] == (1, 1, 1, 1)]
say("   matches with the identity identification (copy k = coordinate k of 1,i,j,k; no sign twist):", [(m[2], m[3], m[4]) for m in ident])
if matches: say("   first match: copy->coordinate perm", matches[0][0], "signs", matches[0][1], "axis", matches[0][2])
# the underlying permutations of L_a, R_a
def permof(M):
    p = [int(np.nonzero(M[:, j])[0][0]) for j in range(4)]; return p, [int(M[p[j], j]) for j in range(4)]
say("L_a as signed permutations (image index, sign) on coordinates (1,i,j,k):", [permof(m) for m in LQ])
say("R_a:", [permof(m) for m in RQ])
RES['L_perm'] = [permof(m) for m in LQ]; RES['R_perm'] = [permof(m) for m in RQ]
# Gram of the 12 Higgs roots
Hs = H0
G = [[ip(a, b) for b in Hs] for a in Hs]
say("\nGram of the six positive Higgs roots (pairs 0..5):")
for i, (r, nr) in enumerate(pairs):
    say("  ", i, [int(ip(r, pairs[j][0])) for j in range(6)])
RES['higgs_gram'] = [[int(ip(r, pairs[j][0])) for j in range(6)] for (r, nr) in pairs]
# pairing with theta, gamma, alpha_2, alpha_5 and old weak charge
sys.path.insert(0, '<local-path>')
for i, (r, nr) in enumerate(pairs):
    say("   pair", i, r, "<r,alpha_2> =", ip(r, tuple(int(x) for x in np.eye(8, dtype=int)[1])), "<r,alpha_5> =", ip(r, tuple(int(x) for x in np.eye(8, dtype=int)[4])), "<r,theta> =", ip(r, (2, 3, 4, 6, 5, 4, 3, 2)), "<r,gamma> =", ip(r, (-1, -2, -2, -3, -2, -2, -1, -1)))
import sympy as sp
Hpos = [p[0] for p in pairs]
rk = sp.Matrix([list(r) for r in Hpos]).rank()
say("rank of the six positive neutral Higgs roots:", rk, "; Gram pattern: three orthogonal pairs, all other pairings +-1: the 12 roots are the roots of an A3 (= D3, SU(4) = SO(6)): checking closure")
rs = set(H0); ch = True
while ch:
    ch = False
    for a in list(rs):
        for b in list(rs):
            if ip(a, b) == -1:
                c = e8.add(a, b)
                if c not in rs: rs.add(c); ch = True
say("root closure of the twelve Higgs roots under sums of roots with pairing -1:", len(rs), "(A3: 12)", "; equal to the twelve:", rs == set(H0))
RES['higgs_roots_closed_A3'] = bool(rs == set(H0) and rk == 3)
carr = [v for v in lh.ROOTS if lh.classify_root(v) == 'room_carrier']
say("room carriers (the copies' A3 plus...):", len(carr), "; pairings of the Higgs roots with the 12 carriers:", sorted(collections.Counter(int(ip(a, c)) for a in H0 for c in carr).items()))
say("Higgs gamma:", (-1, -2, -2, -3, -2, -2, -1, -1) in set(H0), "= pair 3; orthogonal Higgs partner of gamma: pair 5 root", pairs[5][0], "; so gamma (the day's SU(2), weak in the tick's frame) is one of the twelve neutral Higgs roots; <gamma, partner> =", ip(pairs[3][0], pairs[5][0]))
RES['gamma_is_higgs_root'] = (-1, -2, -2, -3, -2, -2, -1, -1) in set(H0)
json.dump(dict(RES=RES, OUT=OUT), open('<local-path>', 'w'), default=str)
