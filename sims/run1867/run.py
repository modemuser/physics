#!/usr/bin/env python3
"""Run 1867: the bit as a projection; the 4-cycle of the copies as a ring of four. Exact integers / Fractions / sympy.
Writes only inside sims/run1867. No Lean. Head of run 1865 and of run 1804 executed unedited."""
import sys, json, collections, itertools, time, io, contextlib
sys.dont_write_bytecode = True
for p_ in ('batch9', 'batch7', 'run1780'):
    sys.path.insert(0, '<local-path>' + p_)
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from sympy.combinatorics import Permutation, PermutationGroup
D = '<local-path>'
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()
src = open('<local-path>').read().split("# ---------------------------------------------------------------- 1. the turns on the copies")[0]
ns = {'__file__': '<local-path>', '__name__': 'run1865head'}
with contextlib.redirect_stdout(io.StringIO()): exec(compile(src, 'run1865_head', 'exec'), ns)
for k in ('R', 'N', 'C', 'I8', 'IDX', 'NEG', 'ip', 'refl', 'S', 'perm', 'matof', 'compo', 'inv', 'pord', 'cyc', 'cps', 'ppow', 'TURN', 'P', 'ORD',
          'lab', 'MAT', 'GSTa', 'S4', 'S7p', 'S8p', 'STHp', 'F', 'A', 'ln9', 'signed_perm', 'copy_map', 'STH', 'TH'):
    globals()[k] = ns[k]
RB = ln9.RB
say("run 1865 head loaded: |S4| =", len(S4), ", stabiliser", len(GSTa), "; turns", ORD)
IDP = np.arange(N)
def fmtv(x):
    x = Fr(x); return str(x.numerator) if x.denominator == 1 else str(x)
def rings_of(p, idxs):
    seen = set(); out = []
    for i in idxs:
        if i in seen: continue
        r = [i]; seen.add(i); j = int(p[i])
        while j != i: r.append(j); seen.add(j); j = int(p[j])
        out.append(r)
    return out
def canon(seq):
    L = len(seq); return min(tuple(seq[k:] + seq[:k]) for k in range(L))
def pstr(t): return "(" + ",".join(fmtv(x) for x in t) + ")"
def commute(p, q): return bool((p[q] == q[p]).all())

# ---------------------------------------------------------------- 1. the bit as a projection
say("\n== 1. g_t = <W^t a, theta>: clock components of each ring of W (exact; period 30; k = 0 fixed, 15 two, 10 three, 6 and 12 five)")
Wp = P['W8']; THETA = ln9.THETA8
gth = [ip(Wp_i, THETA) for Wp_i in (R[Wp[i]] for i in range(N))]
W_rings = rings_of(Wp, range(N))
say("W rings:", len(W_rings), sorted(len(r) for r in W_rings))
PER = 30
cosv = {(k, t): sp.cos(2 * sp.pi * k * t / PER) for k in (6, 10, 12, 15) for t in range(PER)}
sinv = {(k, t): sp.sin(2 * sp.pi * k * t / PER) for k in (6, 10, 12, 15) for t in range(PER)}
def dft_exact(g):
    """g: list of 30 ints. returns dict k -> (amplitude^2 exact, phase float) for k in clocks, and c0, c15"""
    out = {}
    c0 = sp.Rational(sum(g), PER)
    c15 = sp.Rational(sum(g[t] * (-1) ** t for t in range(PER)), PER)
    out['c0'] = c0; out['c15'] = c15
    for k in (6, 10, 12):
        Cc = sum(g[t] * cosv[(k, t)] for t in range(PER)); Ss = sum(g[t] * sinv[(k, t)] for t in range(PER))
        A2 = sp.nsimplify(sp.simplify(sp.expand(4 * (Cc ** 2 + Ss ** 2) / PER ** 2)), [sp.sqrt(5)])
        ph = (-float(np.arctan2(float(Ss), float(Cc))) if A2 != 0 else 0.0)   # g_t = A cos(2 pi k t/30 + phase), phase = -atan2(S, C)
        out[k] = (A2, ph)
    return out
rowsW = []
for ri, ring in enumerate(sorted(W_rings, key=lambda r: (len(r), -min(abs(gth[i]) for i in r)))):
    L = len(ring)
    g = [gth[ring[t % L]] for t in range(PER)]
    d = dft_exact(g)
    nz = [k for k in ('c0', 'c15', 6, 10, 12) if (d[k] != 0 if k in ('c0', 'c15') else d[k][0] != 0)]
    # Parseval: (1/30) sum g^2 = c0^2 + c15^2 + sum A^2/2
    par = sp.nsimplify(sp.simplify(d['c0'] ** 2 + d['c15'] ** 2 + sum(d[k][0] for k in (6, 10, 12)) / 2 - sp.Rational(sum(x * x for x in g), PER)))
    # numeric reconstruction
    rec = [float(d['c0']) + float(d['c15']) * (-1) ** t + sum(float(sp.sqrt(d[k][0])) * np.cos(2 * np.pi * k * t / PER + d[k][1]) for k in (6, 10, 12)) for t in range(PER)]
    err = max(abs(rec[t] - g[t]) for t in range(PER))
    rowsW.append(dict(L=L, g=g[:L], nz=nz, par=str(par), err=err, d={str(k): (str(v) if k in ('c0', 'c15') else [str(v[0]), v[1]]) for k, v in d.items()}))
    say(f"ring L={L:>2} g={g[:L]}  clocks present {nz}  c0={d['c0']} c15={d['c15']}  A6^2={d[6][0]} A10^2={d[10][0]} A12^2={d[12][0]}  phases(6,10,12)=({d[6][1]:.4f},{d[10][1]:.4f},{d[12][1]:.4f})  Parseval residual {par}  recon err {err:.1e}")
pure = [r for r in rowsW if len(r['nz']) == 1]
say("pure rings (one clock only, counting the fixed line and the two as clocks):", len(pure), [(r['L'], r['nz']) for r in pure], "; mixed:", len(rowsW) - len(pure))
say("number of rings per set of clocks present:", dict(collections.Counter(tuple(r['nz']) for r in rowsW)))
RES['part1'] = rowsW
# the amplitude on the theta-projection pieces: theta's parts on W's eigenspaces (rational projectors)
x = sp.symbols('x')
Wm = sp.Matrix(TURN['W8'].tolist())
th = sp.Matrix([int(v) for v in THETA])
Ci = sp.Matrix(C.tolist())
def proj(poly_factor):
    # projector onto the eigenspace of the factor f(x): P = (prod of other factors)(W) * inverse on that space; do via kernel of f(W)
    return None
facs = {'1': x - 1, '-1': x + 1, '3': x ** 2 + x + 1, '5': x ** 4 + x ** 3 + x ** 2 + x + 1}
Pj = {}
for nm, f in facs.items():
    others = [g_ for n2, g_ in facs.items() if n2 != nm]
    pol = sp.Integer(1)
    for g_ in others: pol = sp.expand(pol * g_)
    Mo = sp.zeros(8, 8)
    pc = sp.Poly(pol, x).all_coeffs()[::-1]
    Wk = sp.eye(8)
    for c in pc: Mo += c * Wk; Wk = Wk * Wm
    # scale: Mo acts on the f-eigenspace as pol(lambda); P = Mo * (pol(W) on that space)^-1; use inverse of pol mod f
    q = sp.invert(pol, f, x) if sp.Poly(f, x).degree() > 0 else 1
    Q = sp.zeros(8, 8); qc = sp.Poly(q, x).all_coeffs()[::-1] if not isinstance(q, int) else [q]; Wk = sp.eye(8)
    for c in qc: Q += c * Wk; Wk = Wk * Wm
    Pj[nm] = Mo * Q
Psum = sum(Pj.values(), sp.zeros(8, 8))
say("projectors onto W's eigenspaces (1, -1, three, five): sum = identity:", Psum == sp.eye(8), "; each idempotent:", all(Pj[k] * Pj[k] == Pj[k] for k in Pj), "; ranks", {k: Pj[k].rank() for k in Pj})
say("squared length of theta on each eigenspace (norm 2 in all):", {k: str((th.T * Pj[k].T * Ci * Pj[k] * th)[0]) for k in Pj}, "; sum:", sum((th.T * Pj[k].T * Ci * Pj[k] * th)[0] for k in Pj))

# ---------------------------------------------------------------- 2. the 4-cycles
say("\n== 2. the 4-cycles of the copies")
def copyperm(p):
    t = signed_perm(p)
    return None if t is None else t
four = []
for p in S4.values():
    t = signed_perm(p)
    if t is None or any(v < 0 for v in t): continue
    pi = {j + 1: t[j] for j in range(4)}
    c = [1];
    while pi[c[-1]] != 1: c.append(pi[c[-1]])
    if len(c) == 4: four.append((p, pi))
say("4-cycles of the copies in S4 = <s7,s8,s_theta>:", len(four), [tuple(pi[j] for j in (1, 2, 3, 4)) for p, pi in four])
# g^-1 K g of run 1843
src2 = open('<local-path>').read().split("# Weyl reduction")[0]
ns2 = {}
with contextlib.redirect_stdout(io.StringIO()): exec(compile(src2, 'run1804_head', 'exec'), ns2)
I12, C12 = ln9.I12, ln9.C12
r12, r12s = ln9.refl12_root, ln9.refl12_simple
def Fr2int(v):
    assert all(Fr(a).denominator == 1 for a in v); return np.array([int(a) for a in v], dtype=np.int64)
Gmat = np.zeros((12, 12), dtype=np.int64)
for k in range(12): Gmat[:, k] = Fr2int(ns2['g'](ns2['e'](k + 1)))
assert (Gmat.T @ C12 @ Gmat == C12).all()
Ginv = np.rint(np.linalg.inv(Gmat)).astype(np.int64)
Ln = [ln9.LINKS_INT[j] for j in range(4)]
Km = r12s(12) @ r12s(11) @ r12s(10)
Kc = Ginv @ Km @ Gmat
Kc8 = Kc[:8, :8]
pK = perm(Kc8)
idxK = [i for i, (p, pi) in enumerate(four) if (p == pK).all()]
say("g^-1 K g on E8 (run 1843) equals one of the six 4-cycles of S4:", idxK)
assert idxK, "Kc8 not in the six"
C4, PI = four[idxK[0]]
C4inv = inv(C4)
say("C_4 := g^-1 K g: copies 1->%d, 2->%d, 3->%d, 4->%d" % tuple(PI[j] for j in (1, 2, 3, 4)))
cyc4 = [1]
while PI[cyc4[-1]] != 1: cyc4.append(PI[cyc4[-1]])
opp = {frozenset((cyc4[0], cyc4[2])), frozenset((cyc4[1], cyc4[3]))}
say("cycle of the copies:", cyc4, "; opposite pairs:", [sorted(s_) for s_ in opp])
RES['C4_copies'] = cyc4
mat_idx = MAT
say("cycle type of C_4 on the 240:", cyc(C4), "; on the 128 matter roots:", cyc(C4, MAT), "; fixed roots", int((C4 == IDP).sum()))
Fp = F
# labels
def key_full(i):
    l = RB['labels'][i]; return (l['name'], l['Y'], l['T3'], l['Q'], l['BL'], l['col_w'])
def key_parts(i):
    l = RB['labels'][i]; return {'name': l['name'], 'Y': l['Y'], 'T3': l['T3'], 'Q': l['Q'], 'BL': l['BL'], 'col_w': l['col_w']}
def label_test(p, idxs):
    c = collections.Counter(); ok_all = 0
    for i in idxs:
        a, b = key_parts(i), key_parts(int(p[i]))
        okk = True
        for k in a:
            if a[k] == b[k]: c[k] += 1
            else: okk = False
        ok_all += okk
    return ok_all, dict(c)
nonmat = [i for i in range(N) if lab[i] == 0]
say("\nlabels (old labels, RB): kind name, Y, T3, Q, B-L, colour weights.")
say("C_4 on the 128 matter roots: roots with all labels kept:", label_test(C4, MAT)[0], "of 128; per label:", label_test(C4, MAT)[1])
say("C_4 on the 112 non-matter roots: roots with all labels kept:", label_test(C4, nonmat)[0], "of 112")
okcopy = sum(1 for i in MAT if abs(int(lab[C4[i]])) == PI[abs(int(lab[i]))] and (lab[C4[i]] > 0) == (lab[i] > 0))
say("C_4 moves copy j to copy PI(j) with the sign kept on", okcopy, "of 128")
say("F = s7 s8 on the 128: all labels kept:", label_test(Fp, MAT)[0], "; per label", label_test(Fp, MAT)[1])
tab = []
for nm, p in (("s7", S7p), ("s8", S8p), ("s_theta", STHp)):
    tab.append((nm, label_test(p, MAT)[0], label_test(p, nonmat)[0]))
say("generators of S4 (labels kept on matter of 128, on non-matter of 112):", tab)
perS4 = []
for p in S4.values():
    t = signed_perm(p); perS4.append((t, label_test(p, MAT)[0]))
say("all 24 elements of S4: labels kept on matter, distribution:", dict(collections.Counter(v for t, v in perS4)))
bad = sorted({v for t, v in perS4})
RES['labels'] = dict(C4_matter=label_test(C4, MAT), C4_nonmatter=label_test(C4, nonmat)[0], S4_dist=dict(collections.Counter(v for t, v in perS4)))
# what does C4 do to a kind when labels fail?
chg = collections.Counter()
for i in MAT:
    a, b = key_full(i), key_full(int(C4[i]))
    if a != b: chg[(a[0], b[0])] += 1
say("kind -> kind under C_4 where the labels change (first 12):", dict(list(chg.items())[:12]), "; count", sum(chg.values()))
# rings of four on matter
mrings = rings_of(C4, MAT)
say("matter rings of C_4:", len(mrings), "lengths", collections.Counter(len(r) for r in mrings))
one_kind = sum(1 for r in mrings if len({key_full(i) for i in r}) == 1)
four_copies = sum(1 for r in mrings if len({abs(int(lab[i])) for i in r}) == 4)
say("matter rings with the same labels all round:", one_kind, "; passing through all four copies:", four_copies)
RES['rings4'] = dict(n=len(mrings), one_kind=one_kind, four_copies=four_copies)

# closing vectors
tau8 = ns2['tau8']
tauF = {j: [Fr(x) for x in tau8[j]] for j in (1, 2, 3, 4)}
def fip8(u, v): return sum(Fr(u[i]) * int(C[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if C[i, j])
assert all(fip8(tauF[i], tauF[j]) == (1 if i == j else 0) for i in tauF for j in tauF)
def v2(vec): return np.array([int(2 * Fr(x)) for x in vec], dtype=np.int64)
def lin8(*terms): return [sum(Fr(c) * Fr(v[i]) for c, v in terms) for i in range(8)]
uvec = lin8(*[(Fr(1, 2), tauF[j]) for j in (1, 2, 3, 4)])
W15 = ppow(Wp, 15)
gam = [i for i in range(N) if (perm(refl(R[i])) == W15).all()]
say("W^15 = s_gamma, gamma =", [tuple(int(v) for v in R[i]) for i in gam])
GAM = R[gam[0]]
VS = collections.OrderedDict()
VS['theta'] = THETA; VS['gamma'] = GAM
for k in (1, 2, 3, 4, 5, 6, 7, 8): VS[f'alpha_{k}'] = I8[k - 1]
for i, j in itertools.combinations((1, 2, 3, 4), 2):
    kind_ = 'opp' if frozenset((i, j)) in opp else 'adj'
    VS[f'carrier tau{i}-tau{j} ({kind_})'] = lin8((1, tauF[i]), (-1, tauF[j]))
    VS[f'Higgs tau{i}+tau{j} ({kind_})'] = lin8((1, tauF[i]), (1, tauF[j]))
for j in (1, 2, 3, 4): VS[f'tau{j}'] = tauF[j]
VS['u = sum tau/2'] = uvec
Vint = {k: v2(v) for k, v in VS.items()}
def gains(V2): return [Fr(int(x), 2) for x in R @ C @ V2]
def pat_table(p, ringsl, G):
    cnt = collections.Counter(canon([G[i] for i in r]) for r in ringsl)
    return cnt
say("\nbit patterns <C_4^t r, v> of the 32 matter rings of four, per closing vector v (canonical rotation: pattern:count; shares alpha = empty, omega = bit)")
tabv = {}
for nm, V2 in Vint.items():
    G = gains(V2); cnt = pat_table(C4, mrings, G)
    shs = {pstr(k): (Fr(sum(1 for x in k if x == 0), len(k)), Fr(sum(1 for x in k if x != 0), len(k))) for k in cnt}
    tabv[nm] = cnt
    say(f"  v = {nm:<34} " + "; ".join(f"{pstr(k)}:{v}" for k, v in sorted(cnt.items(), key=lambda kv: -kv[1])[:6]) + (f"  (+{len(cnt) - 6} more)" if len(cnt) > 6 else "") +
        "  shares " + ",".join(f"({s[0]},{s[1]})" for s in list(shs.values())[:3]))
def is_bit_pattern(t):
    return len(t) == 4 and any(t[(k) % 4] != 0 and t[(k + 1) % 4] == 0 and t[(k + 2) % 4] == -t[k % 4] and t[(k + 3) % 4] == 0 for k in range(4))
hit = [nm for nm, cnt in tabv.items() if len(cnt) == 1 and is_bit_pattern(list(cnt)[0])]
say("v for which ALL matter rings read (x,0,-x,0) (one pattern):", hit)
hit2 = [nm for nm, cnt in tabv.items() if all(is_bit_pattern(k) for k in cnt)]
say("v for which every matter ring reads some (x,0,-x,0) (several x allowed):", hit2)
# any root
rootsv = []
for i in range(N):
    G = [Fr(int(x)) for x in (R @ C @ R[i])]; cnt = pat_table(C4, mrings, G)
    if all(is_bit_pattern(k) for k in cnt): rootsv.append(i)
say("roots v (of 240) for which every matter ring of C_4 reads (x,0,-x,0):", len(rootsv), "; which of them are +-carriers:",
    sum(1 for i in rootsv if any((np.array([int(x) for x in 2 * (np.array([float(a) for a in tauF[a_]]) - np.array([float(b) for b in tauF[b_]]))]) == 2 * R[i]).all() or
        (np.array([int(x) for x in 2 * (np.array([float(a) for a in tauF[a_]]) - np.array([float(b) for b in tauF[b_]]))]) == -2 * R[i]).all()
        for a_ in tauF for b_ in tauF if a_ != b_)), "; rest as copy-pairs:", len(rootsv))
RES['hit_vectors'] = hit; RES['hit_roots'] = len(rootsv)
# the family cycle beside
say("\nthe family cycle F: matter rings and patterns (lengths:", collections.Counter(len(r) for r in rings_of(Fp, MAT)), ")")
Frings = rings_of(Fp, MAT)
for nm in ('theta', 'gamma', 'alpha_2', 'alpha_7', 'alpha_8', 'tau4', 'u = sum tau/2') + tuple(k for k in VS if k.startswith('carrier tau1-tau2') or k.startswith('carrier tau1-tau4')):
    G = gains(Vint[nm]); cnt = pat_table(Fp, Frings, G)
    say(f"  v = {nm:<34} " + "; ".join(f"{pstr(k)}:{v}" for k, v in sorted(cnt.items(), key=lambda kv: -kv[1])[:5]))
# shares for the 4-ring with the best v
for nm in hit:
    G = gains(Vint[nm]); cnt = pat_table(C4, mrings, G)
    say(f"  {nm}: pattern {[pstr(k) for k in cnt]}; shares (alpha, omega) = (1/2, 1/2); alpha*omega = 1/4; net sum per ring 0")

# ---------------------------------------------------------------- 3. commutation
say("\n== 3. commutation of C_4")
names = {}
for key in ("W8", "H8", "W7", "H7", "W6", "H6"):
    for k in range(1, ORD[key]): names[f"{key}^{k}"] = P[key] if k == 1 else ppow(P[key], k)
names['s_theta'] = STHp; names['s_gamma(=W^15)'] = W15; names['-1'] = NEG
for k in (1, 2, 7, 8): names[f's_alpha{k}'] = perm(S[k])
comm = [nm for nm, p in names.items() if commute(C4, p)]
say("elements among the powers of W8, H8, W7, H7, W6, H6 and s_theta, s_gamma, -1, s_alpha_k that commute with C_4:", comm)
for nm in ('W8^1', 'H8^1', 'W8^15', 'W8^10', 'W8^6', 'H8^15', 'H8^10', 'H8^6', 's_theta', 's_gamma(=W^15)', '-1'):
    say(f"  [C_4, {nm}] = 1 :", commute(C4, names[nm]))
RES['commuting'] = comm
p2 = C4[C4]
M2 = matof(p2)
rk = int(np.linalg.matrix_rank((M2 - I8).astype(float)))
negm = [i for i in range(N) if p2[i] == NEG[i]]
say("C_4^2: order", pord(p2), "; rank(C_4^2 - 1) =", rk, "; roots sent to minus themselves:", len(negm), "; cycle type", cyc(p2))
carr = {}
for i, j in itertools.combinations((1, 2, 3, 4), 2):
    c = lin8((1, tauF[i]), (-1, tauF[j]))
    carr[(i, j)] = np.array([int(x) for x in c], dtype=np.int64)
sc = {k: perm(refl(v)) for k, v in carr.items()}
prod2 = None
for k1, k2 in itertools.combinations(carr, 2):
    if ip(carr[k1], carr[k2]) == 0 and (compo(sc[k1], sc[k2]) == p2).all(): prod2 = (k1, k2)
say("C_4^2 = s_c1 s_c2 with carriers tau_i - tau_j:", prod2, "; <gamma, c1>, <gamma, c2> =", [ip(GAM, carr[k]) for k in prod2] if prod2 else None,
    "; commutes with s_gamma:", commute(p2, W15), "; commutes with -1 (trivially) and equals s_gamma:", (p2 == W15).all(), "; equals -1:", (p2 == NEG).all(), "; equals s_alpha2:", (p2 == perm(refl(I8[1]))).all())
say("C_4^2 equals +-W8^k or +-H8^k for some k:", [nm for nm in names if (names[nm] == p2).all() or (names[nm][NEG] == p2).all() or (NEG[names[nm]] == p2).all()][:5])
RES['C4sq'] = dict(rank=rk, as_carriers=str(prod2))

# ---------------------------------------------------------------- 4. eigenvectors, centraliser
say("\n== 4. three and one from four")
aj = {j: A[j] for j in A}
say("<a_j, a_k> (Gram of the copies' axes a_j = centroid/16):", {(i, j): fmtv(fip8(aj[i], aj[j])) for i in aj for j in aj if i <= j})
okc = True
for j in aj:
    im = [sum(Fr(int(Kc8[r, c])) * aj[j][c] for c in range(8)) for r in range(8)]
    okc &= (im == aj[PI[j]])
say("C_4 a_j = a_(PI j) exactly:", okc, "; C_4 u = u:", [sum(Fr(int(Kc8[r, c])) * uvec[c] for c in range(8)) for r in range(8)] == uvec)
im_t = {}
for j in tauF:
    im = [sum(Fr(int(Kc8[r, c])) * tauF[j][c] for c in range(8)) for r in range(8)]
    im_t[j] = [k for k in tauF if im == tauF[k]]
say("C_4 tau_j = tau_k for the spine's tau_j:", im_t)
c = cyc4
say("eigenvectors of C_4 on span(a_1..a_4), with cycle (c0 c1 c2 c3) =", c, ": v_k = sum_m i^(-k m) a_(c_m), eigenvalue i^k:")
say("  k=0 (1):  a_c0 + a_c1 + a_c2 + a_c3 (the sum of the copies, with u: C_4-invariant)")
say("  k=2 (-1): a_c0 - a_c1 + a_c2 - a_c3 (the alternating vector, apart from the sum)")
say("  k=1,3 (+-i): plane spanned by a_c0 - a_c2 and a_c1 - a_c3, which C_4 turns by a quarter; as carriers tau_c0 - tau_c2 and tau_c1 - tau_c3 (opposite carriers)")
say("  norms^2 of the three real vectors: sum", fmtv(fip8([sum(aj[j][i] for j in aj) for i in range(8)], [sum(aj[j][i] for j in aj) for i in range(8)])),
    "; alternating", fmtv(fip8([aj[c[0]][i] - aj[c[1]][i] + aj[c[2]][i] - aj[c[3]][i] for i in range(8)], [aj[c[0]][i] - aj[c[1]][i] + aj[c[2]][i] - aj[c[3]][i] for i in range(8)])),
    "; a_c0 - a_c2", fmtv(fip8([aj[c[0]][i] - aj[c[2]][i] for i in range(8)], [aj[c[0]][i] - aj[c[2]][i] for i in range(8)])))
say("  the family cycle F: eigenvalues 1, 1, w, w^2; apart vector tau_4 (copy 4 fixed). C_4 singles out no copy; the 'apart' vector is the alternating one.")
# centraliser in the stabiliser
sel = (GSTa[:, C4] == C4[GSTa]).all(axis=1)
Z = GSTa[sel].astype(np.int64)
say("centraliser of C_4 in the stabiliser of the copies (order 92160):", len(Z))
ords = collections.Counter(); inv12 = {}
for p in Z:
    o = pord(p); ords[o] += 1
    if o == 12:
        key = (str(sorted(cyc(p).items())),)
        inv12.setdefault(key, []).append(p)
say("element orders in the centraliser:", dict(sorted(ords.items())))
W7ct = sorted(cyc(P['W7']).items()); W7cp = cps(TURN['W7'])
say("E7's turn W7: cycle type", W7ct, "; charpoly on R^8:", W7cp)
say("order-12 elements of the centraliser: cycle types (classes by cycle type):", {k[0]: len(v) for k, v in inv12.items()})
say("any with the cycle type of W7:", any(k[0] == str(W7ct) for k in inv12))
reps = {}
for k, v in inv12.items():
    reps[k[0]] = cps(matof(v[0]))
say("charpolys of one representative per class:", reps)
say("  equal to W7's charpoly:", [k for k, cpv in reps.items() if cpv == W7cp])
# four-part and three-part of the order-12 elements: what the three is
thr = collections.Counter()
for k, v in inv12.items():
    for p in v[:200]:
        z3 = ppow(p, 4); z4 = ppow(p, 9)
        thr[(str(sorted(cyc(z3).items())), str(sorted(cyc(z4).items())), pord(z4))] += 1
say("the 3-part (x^4) cycle type and 4-part (x^9) cycle type of order-12 elements (sampled):", dict(thr))
F_cyc = sorted(cyc(Fp).items())
say("family cycle F cycle type:", F_cyc, "; W^10:", sorted(cyc(names['W8^10']).items()), "; W7^4:", sorted(cyc(names['W7^4']).items()), "; H7^4:", sorted(cyc(names['H7^4']).items()))
three_cl = [k for k in inv12 if True]
# S4-extended group with turn powers that commute
if comm:
    gens = [C4] + [names[nm] for nm in comm if nm not in ('-1',)]
    Gc = PermutationGroup([Permutation([int(v) for v in g]) for g in gens])
    say("group generated by C_4 and the commuting turn powers/reflections", comm, ": order", Gc.order())
RES['centraliser'] = dict(order=len(Z), element_orders=dict(ords))

# ---------------------------------------------------------------- 5. links
say("\n== 5. the links: X = (g^-1 K g) K on E12")
Kfix = bool(all((Km @ I12[k] == I12[k]).all() for k in range(8)))
say("K = s12 s11 s10 fixes E8's simple roots:", Kfix, "; K cycles the n_j:", [[m + 1 for m in range(4) if (Km @ Ln[j] == Ln[m]).all()][0] for j in range(4)])
say("Kc = g^-1 K g fixes every n_j:", all((Kc @ Ln[j] == Ln[j]).all() for j in range(4)), "")
carr12 = {k: np.concatenate([v, np.zeros(4, dtype=np.int64)]) for k, v in carr.items()}
found = None
for a_, b_, c_ in itertools.permutations(list(carr12), 3):
    if (r12(carr12[a_]) @ r12(carr12[b_]) @ r12(carr12[c_]) == Kc).all(): found = (a_, b_, c_); break
say("Kc = product of three carrier reflections s_(tau_i - tau_j) in E12:", found)
X = Kc @ Km
def ordm(M, cap=100):
    Rm = M.copy()
    for k in range(1, cap + 1):
        if (Rm == np.eye(M.shape[0], dtype=np.int64)).all(): return k
        Rm = M @ Rm
x_ = sp.Symbol('x')
def cp12(M): return sp.factor(sp.Matrix(M.tolist()).charpoly(x_).as_expr())
say("X = Kc K: order", ordm(X), "; isometry of E12:", bool((X.T @ C12 @ X == C12).all()), "; charpoly", cp12(X), "; det", round(np.linalg.det(X)))
say("  X is a product of six reflections of E12 (three carriers, then s12 s11 s10), so X is in W(E12):", found is not None, "; X acts on E8 as C_4 and on the links as K, each fixing the other part (commuting factors):", bool((Kc @ Km == Km @ Kc).all()))
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = THETA
beta = [-Ln[j] - th12 for j in range(4)]
T = [r12(beta[j]) @ C8o for j in range(4)]
assert (T[0] == ln9.T_MAT12).all()
Tinv = [np.rint(np.linalg.inv(t.astype(float))).astype(np.int64) for t in T]
def which_T(M):
    return [k + 1 for k in range(4) if (M == T[k]).all()]
say("T_1 order", ordm(T[0]), "; X T_j X^-1 is some T_k:", [which_T(X @ T[j] @ np.rint(np.linalg.inv(X.astype(float))).astype(np.int64)) for j in range(4)],
    "; K T_j K^-1:", [which_T(Km @ T[j] @ np.rint(np.linalg.inv(Km.astype(float))).astype(np.int64)) for j in range(4)],
    "; Kc T_j Kc^-1:", [which_T(Kc @ T[j] @ np.rint(np.linalg.inv(Kc.astype(float))).astype(np.int64)) for j in range(4)])
say("[C_4, C8o]: C8o = outward Coxeter word on E8's nodes; Kc8 commutes with C8o's E8 part:", bool((Kc8 @ C8o[:8, :8] == C8o[:8, :8] @ Kc8).all()), "; with W:", bool((Kc8 @ ln9.W_MAT == ln9.W_MAT @ Kc8).all()))
KT1 = Km @ T[0]; KT = KT1.copy();
prodT = T[0] @ T[1] @ T[2] @ T[3]
K4 = np.linalg.matrix_power(KT1, 4)
say("K T_1: order", ordm(KT1, 200), "; (K T_1)^4 == T_1 T_2 T_3 T_4:", bool((K4 == prodT).all()), "; (K T_1)^4 == T_4 T_3 T_2 T_1:", bool((K4 == T[3] @ T[2] @ T[1] @ T[0]).all()))
XT1 = X @ T[0]
say("X T_1: order", ordm(XT1, 400), "; (X T_1)^4 == T1T2T3T4:", bool((np.linalg.matrix_power(XT1, 4) == prodT).all()), "; charpoly K T_1:", cp12(KT1), "; charpoly X T_1:", cp12(XT1))
Kc_T1 = Kc @ T[0]
say("Kc T_1 (C_4 on E8 times the tick, links untouched): order", ordm(Kc_T1, 400), "; its 4th power vs T1T2T3T4:", bool((np.linalg.matrix_power(Kc_T1, 4) == prodT).all()))
# the bit: tick j carries g(a) = <W a, theta> to link j
gW = np.array([ip(Wp_i, THETA) for Wp_i in (R[Wp[i]] for i in range(N))])
lk = []
for j in range(4):
    # coefficient of n_j in T_j a (a an E8 root, embedded in E12): T_j a = a' - g(a) (n_j + theta...) check by direct coordinates in the split basis
    pass
Bm = ln9.BASIS_MAT12
def split_coeffs(v):   # v in simple coordinates -> coordinates (E8 simple roots, n_1..n_4)
    return np.rint(np.asarray(v) @ ln9.BASIS_INV12).astype(np.int64)
gain_ok = 0
for i in range(N):
    a12 = np.zeros(12, dtype=np.int64); a12[:8] = R[i]
    v = T[0] @ a12
    cf = split_coeffs(v)
    if cf[8] == gW[i] and (cf[9:] == 0).all(): gain_ok += 1
say("tick T_1 sends root a to (E8 part) + g(a) n_1 with g = <W a, theta> and nothing on n_2..n_4: on", gain_ok, "of 240 roots (checked in the basis E8 + links)")
gC = np.array([gW[int(C4[i])] for i in range(N)])
say("g(C_4 a) == g(a) on", int((gC == gW).sum()), "of 240 roots; the sum over a ring of C_4 of g(a), g(C_4 a)... mean |g| unchanged:", float(np.abs(gC).mean()) == float(np.abs(gW).mean()), "; multiset of g equal under C_4:", sorted(gC) == sorted(gW))
# X T_j vs T_(pi j) X on roots: does the link coefficient agree?
disagree = 0
pj = {1: PI[1], 2: PI[2], 3: PI[3], 4: PI[4]}
for jj in range(4):
    # copies j <-> link 5-j (g(tau_j - tau_k) = n_(5-j) - n_(5-k)); X sends link 5-j -> link K(5-j)
    pass
Kperm = {j + 1: [m + 1 for m in range(4) if (Km @ Ln[j] == Ln[m]).all()][0] for j in range(4)}
say("K on links:", Kperm, "; C_4 on copies:", PI, "; consistent through j -> 5-j:", all(Kperm[5 - j] == 5 - PI[j] for j in (1, 2, 3, 4)))
# does X T_j = T_(K j) X on all 240 roots?  (the bit sent by tick j is carried to the link K j)
for jj in range(4):
    kk = Kperm[jj + 1] - 1
    ok = sum(1 for i in range(N) if (X @ T[jj] @ np.concatenate([R[i], np.zeros(4, dtype=np.int64)]) == T[kk] @ X @ np.concatenate([R[i], np.zeros(4, dtype=np.int64)])).all())
    say(f"  X T_{jj + 1} a == T_{kk + 1} X a (link j -> K j) on {ok} of 240 roots")
# N and u
Nv = sum(Ln)
gu = ns2['g'](uvec_ := tuple(list(uvec) + [Fr(0)] * 4)) if False else ns2['g'](tuple(Fr(x) for x in uvec) + tuple([Fr(0)] * 4))
Nf = [Fr(int(x)) for x in Nv]
thf = [Fr(int(x)) for x in th12]
def fip12(u, v): return sum(Fr(u[i]) * int(C12[i, j]) * Fr(v[j]) for i in range(12) for j in range(12) if C12[i, j])
say("g(u): <g(u), g(u)> =", fmtv(fip12(gu, gu)), "(u has norm 1); <g(u), N> =", fmtv(fip12(gu, Nf)), "; <g(u), theta> =", fmtv(fip12(gu, thf)), "; N: norm", fmtv(fip12(Nf, Nf)), ", <N, theta> =", fmtv(fip12(Nf, thf)), ", <u, theta> =", fmtv(fip8(uvec, [Fr(int(x)) for x in THETA])))
ab = sp.symbols('a b')
eqs = [sp.Rational(gu[i].numerator, gu[i].denominator) - ab[0] * int(Nv[i]) - ab[1] * int(th12[i]) for i in range(12)] if False else None
Mx = sp.Matrix([[int(Nv[i]), int(th12[i])] for i in range(12)]); rhs = sp.Matrix([sp.Rational(gu[i].numerator, gu[i].denominator) for i in range(12)])
try:
    sol = Mx.gauss_jordan_solve(rhs)[0]; say("g(u) = a N + b theta with (a, b) =", list(sol))
except Exception as e:
    say("g(u) is not in span(N, theta) over Q")
ug = ns2['ginv'](tuple(Fr(int(x)) for x in Nv)) if 'ginv' in ns2 else None
if ug is not None:
    say("g^-1(N) =", [fmtv(x) for x in ug], "; N-fixed by K, so g^-1(N) is fixed by Kc; equals u (E8 part)?", list(ug[:8]) == uvec and all(x == 0 for x in ug[8:]), "; <g^-1 N, u> =", fmtv(fip12(ug, list(uvec) + [Fr(0)] * 4)))
    # components of g^-1(N)
    say("  g^-1(N) in E8 (first 8) and the links (last 4):", [fmtv(x) for x in ug[:8]], [fmtv(x) for x in ug[8:]])

# ---- extra: C_4's own eigen-decomposition, its clock-of-four content per closing vector, and comparison with E7's clock of four
say("\n-- C_4 against E7's clock of four, and the closing vector's parts on C_4's eigenspaces")
say("C_4: cycle type", sorted(cyc(C4).items()), "; charpoly on R^8:", cps(Kc8))
for nm in ('W7^3', 'H7^3', 'W7^9', 'H7^9'):
    say(f"  {nm}: cycle type", sorted(cyc(names[nm]).items()), "; charpoly", cps(TURN[nm[:2]] if False else matof(names[nm])))
M_C = sp.Matrix(Kc8.tolist()); I_ = sp.eye(8); C_ = sp.Matrix(C.tolist())
P1 = (I_ + M_C + M_C ** 2 + M_C ** 3) / 4; Pm1 = (I_ - M_C + M_C ** 2 - M_C ** 3) / 4; Pi = (I_ - M_C ** 2) / 2
say("projectors of C_4: ranks fixed (1), alternating (-1), quarter-turn (+-i):", P1.rank(), Pm1.rank(), Pi.rank(), "; sum = 1:", P1 + Pm1 + Pi == I_)
def parts(v):
    vv = sp.Matrix([sp.Rational(Fr(x).numerator, Fr(x).denominator) for x in v])
    return tuple(str((vv.T * Pq.T * C_ * Pq * vv)[0]) for Pq in (P1, Pm1, Pi))
tabp = {}
for nm in VS:
    tabp[nm] = parts(VS[nm])
    if nm.startswith('alpha_') and nm not in ('alpha_2', 'alpha_7', 'alpha_8', 'alpha_6'): continue
    say(f"  |v|^2 on (fixed, -1, quarter-turn) for v = {nm:<34}: {tabp[nm]}")
RES['parts'] = tabp
say("  so the bit under v reads (x, 0, -x, 0) on every ring exactly when v lies in the quarter-turn space (parts (0, 0, |v|^2)); A_1^2 = ((g0-g2)^2 + (g1-g3)^2)/4 = 1 there.")
# g(u) = N/2 + e
Bi = ln9.BASIS_INV12
gu_fr = [Fr(x) for x in gu]
cf = [sum(gu_fr[i] * int(Bi[i, k]) for i in range(12)) for k in range(12)]
say("g(u) in the split basis (E8 simple roots, n_1..n_4):", [fmtv(x) for x in cf], "= (E8 part e; link part c_j n_j)")
# ---------------------------------------------------------------- 6. braids
say("\n== 6. braiding of C_4 with its conjugates")
conj = {}
def addc(nm, p):
    q = compo(p, compo(C4, inv(p)))
    conj.setdefault(q.tobytes(), (nm, q))
    q2 = compo(p, compo(C4inv, inv(p)))
    conj.setdefault(q2.tobytes(), (nm + ' (C4 inverse)', q2))
for nm, p in names.items(): addc(nm, p)
for p in S4.values(): addc('S4 element', p)
def Delta(pk, a, b): return compo(a, compo(b, a))
for pn in (2, 3, 5):
    a = ppow(Wp, 30 // pn); b = ppow(P['H8'], 30 // pn); Dl = Delta(pn, a, b)
    addc(f'Delta_{pn}', Dl)
    if pn == 5: addc('Delta_5^3', ppow(Dl, 3)); addc('Delta_5^2', ppow(Dl, 2))
say("distinct conjugates tried:", len(conj))
brs = []
for q, (nm, b) in conj.items():
    if (b == C4).all(): continue
    if (compo(C4, compo(b, C4)) == compo(b, compo(C4, b))).all(): brs.append((nm, b))
say("conjugates b with C_4 b C_4 = b C_4 b (b != C_4):", len(brs), [nm for nm, b in brs][:15])
orders_br = []
for nm, b in brs[:15]:
    G_ = PermutationGroup([Permutation([int(v) for v in C4]), Permutation([int(v) for v in b])]); orders_br.append((nm, G_.order()))
say("orders of <C_4, b>:", orders_br)
RES['braid'] = dict(n_conj=len(conj), braiding=[nm for nm, b in brs], orders=orders_br)
# also C_4 with a conjugate by W (any power) of order... which conjugates give a group of order 24?
ordS4 = collections.Counter()
for q, (nm, b) in list(conj.items())[:400]:
    if (b == C4).all(): continue
    ordS4[PermutationGroup([Permutation([int(v) for v in C4]), Permutation([int(v) for v in b])]).order()] += 1
say("orders of <C_4, b> for the first 400 conjugates:", dict(sorted(ordS4.items())))

# ---------------------------------------------------------------- 7. mass guide
say("\n== 7. mass guide (not a result): circulant on a ring of four, M = 1 + (1/sqrt2)(u P + conj(u) P^-1), u = e^(i d)")
d_ = sp.symbols('delta', real=True)
n_ = 4
sig = [1 + sp.sqrt(2) * sp.cos(d_ + 2 * sp.pi * k / n_) for k in range(n_)]
S1 = sp.simplify(sum(sig)); S2 = sp.simplify(sp.expand_trig(sum(s_ ** 2 for s_ in sig)))
say("sigma_n = 1 + sqrt2 cos(d + pi n/2), n=0..3: sum =", S1, "; sum sigma^2 =", S2, "; Q = sum sigma^2/(sum sigma)^2 =", sp.simplify(S2 / S1 ** 2), "(signed eigenvalues, every d)")
for nn in (3, 4, 5, 6):
    sg = [1 + sp.sqrt(2) * sp.cos(d_ + 2 * sp.pi * k / nn) for k in range(nn)]
    s1 = sp.simplify(sum(sg)); s2 = sp.simplify(sp.expand_trig(sum(s_ ** 2 for s_ in sg)))
    say(f"   n = {nn}: Q = {sp.simplify(s2 / s1 ** 2)}  (= 2/n)")
pp = sp.symbols('p', positive=True)
A_ = 2 * sp.sqrt(pp)
sgp = [1 + A_ * sp.cos(d_ + sp.pi * k / 2) for k in range(4)]
say("with mixing probability p (A = 2 sqrt p): Q_4 =", sp.simplify(sp.simplify(sp.expand_trig(sum(s_ ** 2 for s_ in sgp))) / sp.simplify(sum(sgp)) ** 2), "(= (1+2p)/4; the triangle has (1+2p)/3)")
say("signs of sigma at p = 1/2: sigma_2 = 1 - sqrt2 cos d < 0 for |d| < pi/4; all four >= 0 only at d = pi/4 (mod pi/2) where sigma = (2, 0, 0, 2)")
Qabs = sp.simplify(S2 / (sum(sp.Abs(s_) for s_ in sig)) ** 2)
say("masses as squares of |sigma|: for 0 < d < pi/4 only sigma_2 < 0, sum|sigma| = 2 + 2 sqrt2 cos d, so Q_abs = 2/(1 + sqrt2 cos d)^2;",
    "d = 0: 6 - 4 sqrt2 =", float(6 - 4 * sp.sqrt(2)), "; d = pi/4: 1/2; numeric check at d = 0.3:", float(S2.subs(d_, 0.3) / sum(abs(s_.subs(d_, 0.3)) for s_ in sig) ** 2), "vs", float(2 / (1 + sp.sqrt(2) * sp.cos(0.3)) ** 2))
tri = [1 + sp.sqrt(2) * sp.cos(d_ + 2 * sp.pi * k / 3) for k in range(3)]
t1 = sp.simplify(sum(tri)); t2 = sp.simplify(sp.expand_trig(sum(s_ ** 2 for s_ in tri)))
say("three and one: triangle (sum 3, sum sq 6) plus a spectator with eigenvalue c:  Q = (6 + c^2)/(3 + c)^2; c = 1 (identity on the fourth copy): Q =", sp.Rational(7, 16), "; c = 0: 2/3 (Koide); the balanced ring of four needs c^2 - 6c + 3 = 0, c = 3 +- sqrt6 to equal 1/2")
say("numeric check of 7/16 and 1/2 via eigenvalues of the 4x4 matrices at d = 0.2:")
for dd in (0.2, 0.7):
    Pm = np.roll(np.eye(4), 1, axis=0); u_ = np.exp(1j * dd)
    M4 = np.eye(4) + (u_ * Pm + np.conj(u_) * Pm.T) / np.sqrt(2)
    ev = np.linalg.eigvalsh(M4)
    P3 = np.roll(np.eye(3), 1, axis=0); M3 = np.eye(3) + (u_ * P3 + np.conj(u_) * P3.T) / np.sqrt(2)
    ev31 = list(np.linalg.eigvalsh(M3)) + [1.0]
    say(f"   d={dd}: ring of four: eigenvalues {np.round(ev, 5)}, Q = {sum(e * e for e in ev) / sum(ev) ** 2:.6f}; three and one: Q = {sum(e * e for e in ev31) / sum(ev31) ** 2:.6f}")

say("\nelapsed %.1f s" % (time.time() - T0))
json.dump(RES, open(D + 'results.json', 'w'), indent=1, default=str)
open(D + 'out.txt', 'w').write("\n".join(OUT) + "\n")
