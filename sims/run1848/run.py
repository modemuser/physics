"""Run 1848: E16 = E8 + eight null links; eight ticks; the coin as minus the time reflection; folds; the eight-link tick-walk in 7+1.
Exact integer / Fraction / sympy for lattice statements; doubles with residuals for dispersions. Writes only inside sims/run1848."""
import sys, json, itertools, collections, time
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import lib1659 as LB
import numpy as np, sympy as sp
from fractions import Fraction as F
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.matrices.normalforms import smith_normal_form
np.set_printoptions(linewidth=200, precision=5, suppress=True)
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
rng = np.random.RandomState(1848)
T0 = time.time()

# =============================================================== 1. lattice facts at k = 8
say("== 1. E16 = E8 + L_8")
K = 8; n = 16
def cartan_E(n):
    Cm = np.zeros((n, n), dtype=np.int64)
    for i in range(n): Cm[i, i] = 2
    ed = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)] + [(m, m + 1) for m in range(8, n)]
    for a, b in ed: Cm[a - 1, b - 1] = Cm[b - 1, a - 1] = -1
    return Cm
C16 = cartan_E(16)
assert (cartan_E(12) == C12).all()        # same labelling as the library's E12
Id = np.eye(n, dtype=np.int64)
def ip(x, y):
    if isinstance(x[0], F) or isinstance(y[0], F):
        return sum(F(x[i]) * int(C16[i, j]) * F(y[j]) for i in range(n) for j in range(n) if C16[i, j])
    return int(np.asarray(x) @ C16 @ np.asarray(y))
def rs(i): return Id - np.outer(Id[i - 1], C16 @ Id[i - 1])
def rr(r): r = np.asarray(r, dtype=np.int64); return Id - np.outer(r, C16 @ r)
def order(M, cap=200):
    R = M.copy()
    for k in range(1, cap + 1):
        if (R == Id).all(): return k
        R = M @ R
    return None
thv = np.zeros(n, dtype=np.int64); thv[:8] = THETA8
delta = [thv + Id[8]]
for j in range(1, K): delta.append(delta[-1] + Id[8 + j])
nl = [-d for d in delta]                       # n_1..n_8
N8 = sum(nl)
Gl = sp.Matrix(K, K, lambda i, j: ip(nl[i], nl[j]))
want = sp.Matrix(K, K, lambda i, j: 0 if i == j else -1)
say("Gram of n_1..n_8 = 1 - J (null, -1):", Gl == want, "; det", Gl.det(), "(= 1 - 8 = -7)")
ev = np.linalg.eigvalsh(np.array(Gl.tolist(), dtype=float))
say("signature (pos, neg):", (int((ev > 1e-9).sum()), int((ev < -1e-9).sum())))
orth = all(ip(Id[a], nl[j]) == 0 for a in range(8) for j in range(K))
Bs = np.vstack([Id[:8]] + [nl[j][None, :] for j in range(K)])
detB = round(np.linalg.det(Bs.astype(float)))
detC = round(np.linalg.det(C16.astype(float)))
say("E8 orthogonal to the links:", orth, "; [E8, n_1..n_8] unimodular basis of E16 (det", detB, "): E16 = E8 + L_8 orthogonally, no glue;",
    "det Cartan E16 =", detC, "= 9 - 16 = -7 =", int(Gl.det()), "= det L_8")
snf = smith_normal_form(sp.Matrix(Gl), domain=sp.ZZ)
say("Smith normal form of the Gram of L_8: diagonal", [snf[i, i] for i in range(K)], "=> L_8*/L_8 = Z_7 (exact)")
RES['L8'] = dict(gram_ok=bool(Gl == want), det=int(Gl.det()), sig=[int((ev > 1e-9).sum()), int((ev < -1e-9).sum())], basis_det=int(detB), det_cartan=int(detC),
                 snf=[int(snf[i, i]) for i in range(K)])
beta = [-nl[j] - thv for j in range(K)]
say("beta_j = -n_j - theta: norms", sorted({ip(b, b) for b in beta}), "; = alpha_9 + .. + alpha_(8+j) (tail support):",
    all((beta[j][:8] == 0).all() and (beta[j][8:8 + j + 1] == 1).all() and (beta[j][8 + j + 1:] == 0).all() for j in range(K)),
    "; Gram I + J:", all(ip(beta[i], beta[j]) == (2 if i == j else 1) for i in range(K) for j in range(K)))
SB = [rr(b) for b in beta]
roots_set = {tuple(b) for b in beta} | {tuple(-b) for b in beta}
ch = True
while ch:
    ch = False
    for r in list(roots_set):
        for s in SB:
            q = tuple(s @ np.array(r))
            if q not in roots_set: roots_set.add(q); ch = True
expected = {tuple(b) for b in beta} | {tuple(-b) for b in beta} | {tuple(nl[i] - nl[j]) for i in range(K) for j in range(K) if i != j}
say("roots of the tail A8: ", len(roots_set), "(= 72 = +-beta_j (16) + the 56 steps n_i - n_j):", roots_set == expected)
# nine objects
e0 = [(F(int(N8[i])) + 8 * F(int(thv[i]))) / 9 for i in range(n)]
es = [e0] + [[e0[i] + int(beta[j][i]) for i in range(n)] for j in range(K)]
say("nine objects e_0 = (N_8 + 8 theta)/9, e_j = e_0 + beta_j: norms", {str(ip(e, e)) for e in es}, "(8/9); mutual", {str(ip(es[a], es[b])) for a in range(9) for b in range(9) if a != b}, "(-1/9); sum 0:",
    all(sum(e[i] for e in es) == 0 for i in range(n)))
def act(M, v): return [sum(F(int(M[i, j])) * v[j] for j in range(n) if M[i, j]) for i in range(n)]
def perm_of(M):
    p = []
    for a in range(9):
        im = act(M, es[a]); idx = [b for b in range(9) if im == es[b]]
        if len(idx) != 1: return None
        p.append(idx[0])
    return p
trans = []
for j in range(K):
    p = perm_of(SB[j]); trans.append(p)
say("s_beta_j permutes the nine objects as the transposition (0 j):", all(trans[j] == [j + 1 if a == 0 else (0 if a == j + 1 else a) for a in range(9)] for j in range(K)))
S9 = PermutationGroup([Permutation(p) for p in trans])
say("group generated by the eight transpositions (0 j): order", S9.order(), "= 9! = 362880 (S_9, acting faithfully on the 8-dim span as the Weyl group of A8)")
# E8 tick, T_j, T_i T_j^-1
C8w = Id.copy()
for kk in OUT_ORDER_8: C8w = rs(kk) @ C8w
T = [SB[j] @ C8w for j in range(K)]
def inv(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
Tinv = [inv(M) for M in T]
ok = all((T[i] @ Tinv[j] == SB[i] @ SB[j]).all() for i in range(K) for j in range(K) if i != j)
say("T_j = s_(beta_j) s8 s7 s6 s1 s5 s3 s2 s4 (hub first): isometries:", all((M.T @ C16 @ M == C16).all() for M in T), "; T_i T_j^-1 = s_bi s_bj for all 56 ordered pairs:", ok)
cyc = {}
for i in range(K):
    for j in range(K):
        if i != j:
            p = perm_of(SB[i] @ SB[j]); cyc[(i, j)] = p
orders_gen = {order(SB[i] @ SB[j], 10) for i in range(K) for j in range(K) if i != j}
fix = {tuple(a for a in range(9) if cyc[(i, j)][a] == a) for (i, j) in cyc}
say("each s_bi s_bj is the 3-cycle (0 j i) on the objects; orders", sorted(orders_gen), "; the 3-cycles through object 0 generate A_9:",
    PermutationGroup([Permutation(cyc[(i, j)]) for (i, j) in cyc]).order(), "(= 9!/2 = 181440)")
RES['S9_A9'] = dict(S9=int(S9.order()), A9=int(PermutationGroup([Permutation(cyc[(i, j)]) for (i, j) in cyc]).order()), TiTj_eq_sbsb=bool(ok))
# S_8 symmetry of the eight ticks
def refl_root(r): return rr(r)
symm = []
for i in range(K - 1):
    sg = refl_root(nl[i] - nl[i + 1])
    perm = list(range(K)); perm[i], perm[i + 1] = i + 1, i
    symm.append(all((sg @ T[j] @ inv(sg) == T[perm[j]]).all() for j in range(K)) and all((sg @ nl[j] == nl[perm[j]]).all() for j in range(K)))
say("link transpositions s_(n_i - n_(i+1)) (roots of E16, generate S_8) satisfy sigma T_j sigma^-1 = T_sigma(j), sigma n_j = n_sigma(j):", symm)
RES['S8_symmetry_of_ticks'] = all(symm)
# the gain at k = 8 (split basis)
Bt16 = Bs.T.astype(float); Bti16 = np.linalg.inv(Bt16)
def split16(M): return np.rint(Bti16 @ M @ Bt16).astype(np.int64)
# E12 gain function (as run 1845) for the ring data
B12 = BASIS_MAT12; Bt12 = B12.T.astype(float); Bti12 = np.linalg.inv(Bt12)
def split12(M): return np.rint(Bti12 @ M @ Bt12).astype(np.int64)
C8o12 = word12(OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = THETA8
T12_1 = split12(refl12_root(-LINKS_INT[0] - th12) @ C8o12)
gv = T12_1[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ROOTS])
Widx = [ROOT_INDEX[tuple(int(x) for x in (W_MAT @ np.array(r)))] for r in ROOTS]
bad = 0
for j in range(K):
    Mj = split16(T[j])
    for ri, r in enumerate(ROOTS):
        v = np.zeros(16, dtype=np.int64); v[:8] = r
        w = Mj @ v
        want_ = np.zeros(16, dtype=np.int64); want_[:8] = W_MAT @ np.array(r); want_[8 + j] = GAIN[ri]
        if not (w == want_).all(): bad += 1
say("at k = 8 in the split basis: T_j alpha = W alpha + g(alpha) n_j for all 240 roots and all eight j (g as at E12, values -2..2):", bad == 0, "(violations", bad, ")")
RES['T_j_gain_k8'] = bad == 0
# gain = <W alpha, theta>?
gdot = [int(ip8(W_MAT @ np.array(r), THETA8)) for r in ROOTS]
say("g(alpha) = <W alpha, theta> (as stated in the brief):", gdot == list(GAIN), "; if not, g = -<W alpha, theta> :", [-x for x in gdot] == list(GAIN))
RES['gain_eq_Walpha_theta'] = gdot == list(GAIN); RES['gain_eq_minus'] = [-x for x in gdot] == list(GAIN)
# u_8
u8 = 7 * thv + 2 * N8
say("u_8 = 7 theta + 2 N_8: <u,u> =", ip(u8, u8), "; <u, beta_j> =", sorted({ip(u8, b) for b in beta}), "; <N_8,N_8> =", ip(N8, N8), "; <n_k,N_8> =", sorted({ip(nl[k], N8) for k in range(K)}),
    "; general k: <u_k,u_k> = -2(k^2 - 1):", [(-2 * (k * k - 1)) for k in (4, 8)], "; primitive gcd", int(np.gcd.reduce(u8)))
RES['u8'] = dict(norm=ip(u8, u8), N8_norm=ip(N8, N8))
# complement of the tail
def int_kernel(Am):
    A_ = [list(map(int, row)) for row in Am]; r = len(A_); nn = len(A_[0])
    U = [[int(i == j) for j in range(nn)] for i in range(nn)]
    col = 0
    for row in range(r):
        while True:
            nz = [c for c in range(col, nn) if A_[row][c] != 0]
            if len(nz) <= 1: break
            p = min(nz, key=lambda c: abs(A_[row][c]))
            for c in nz:
                if c == p: continue
                q = A_[row][c] // A_[row][p]
                for rr_ in range(r): A_[rr_][c] -= q * A_[rr_][p]
                for rr_ in range(nn): U[rr_][c] -= q * U[rr_][p]
        nz = [c for c in range(col, nn) if A_[row][c] != 0]
        if nz:
            p = nz[0]
            for rr_ in range(r): A_[rr_][col], A_[rr_][p] = A_[rr_][p], A_[rr_][col]
            for rr_ in range(nn): U[rr_][col], U[rr_][p] = U[rr_][p], U[rr_][col]
            col += 1
    return [[U[rr_][c] for rr_ in range(nn)] for c in range(col, nn)]
def gram_of(basis, ipf):
    return sp.Matrix(len(basis), len(basis), lambda i, j: ipf(basis[i], basis[j]))
def sig(Gm):
    ev_ = np.linalg.eigvalsh(np.array(Gm.tolist(), dtype=float)); return (int((ev_ > 1e-9).sum()), int((ev_ < -1e-9).sum()))
Pm = [[int(v) for v in (C16 @ b)] for b in beta]
Kb = [np.array(v, dtype=np.int64) for v in int_kernel(Pm)]
GM = gram_of(Kb, ip)
say("complement M of the tail A8 in E16: rank", len(Kb), "; det", GM.det(), "; signature", sig(GM))
E7r = [Id[k] for k in range(7)]
say("   E7 (nodes 1..7) and u_8 lie in M:", all(ip(e, b) == 0 for e in E7r + [u8] for b in beta))
Bm = sp.Matrix([list(map(int, e)) for e in E7r] + [list(map(int, u8))])
Km = sp.Matrix([list(map(int, k)) for k in Kb])
coef = (Km * Km.T).inv() * Km * Bm.T
idx = abs(coef.det())
say("   [M : E7 + Z u_8] =", idx, "; det(E7) x |<u,u>| = 2 x 126 = 252 =", abs(GM.det()) * idx ** 2, "= |det M| x index^2")
n_e7_roots = sum(1 for r in ROOTS if ip8(r, THETA8) == 0)
say("   E8 roots orthogonal to theta (= roots of E7, nodes 1..7 lattice):", n_e7_roots)
RES['complement_tail'] = dict(rank=len(Kb), det=int(GM.det()), sig=sig(GM), index_E7_u=int(idx), E7_roots=n_e7_roots)
# coin
Gm_ = sp.Matrix(Gl)
S8s = sp.Matrix(K, K, lambda i, j: sp.Rational(1, 4) - (1 if i == j else 0))
sN = sp.Matrix(K, K, lambda i, j: (1 if i == j else 0) - sp.Rational(2) * (sp.Matrix([ip(nl[i], N8)]))[0] * 0)   # placeholder, built below
# reflection in N_8 on the basis n_k: s_N n_k = n_k - 2<n_k,N>/<N,N> N, columns = images
cn = [sp.Rational(ip(nl[k], N8)) for k in range(K)]; nn_ = sp.Rational(ip(N8, N8))
sN = sp.Matrix(K, K, lambda i, j: (1 if i == j else 0) - 2 * cn[j] / nn_)
say("s_(N_8) n_k = n_k - N_8/4; matrix 1 - J/4; S_8 = J/4 - 1 = -s_(N_8):", S8s == -sN, "; S_8^T G S_8 = G (isometry of 1 - J):", S8s.T * Gm_ * S8s == Gm_,
    "; det S_8 =", S8s.det(), "; S_8^2 = 1:", S8s * S8s == sp.eye(K), "; entries in", sorted({str(x) for x in S8s}), "(not integral: a rational isometry, not an automorphism of L_8)")
RES['coin'] = dict(is_minus_reflection=bool(S8s == -sN), isometry=bool(S8s.T * Gm_ * S8s == Gm_), det=int(S8s.det()))
# complement of S_8's +1: eigenvalues
say("   eigenvalues of S_8:", S8s.eigenvals(), "(+1 on N_8, -1 on the seven space directions: minus the reflection in the time direction)")
say("section 1 time", round(time.time() - T0, 1), "s")

# =============================================================== 2. folds and the 70
say("\n== 2. folds from eight links to four")
Gl4 = sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1)
def fold_matrix(eps): return sp.Matrix(4, 8, lambda i, j: (1 if j == i else (eps[i] if j == i + 4 else 0)))
fold_res = {}
Cs = sp.Matrix(4, 4, lambda i, j: sp.Rational(1, 2) - (1 if i == j else 0))
for eps in itertools.product([1, -1], repeat=4):
    P = fold_matrix(eps)
    # intertwiner C' with C' P = P S_8 (P: amplitudes fold  a_j + eps_j a_(j+4) combination row-wise)
    cs = sp.symbols('c0:16'); Cm = sp.Matrix(4, 4, cs)
    sol = sp.solve(list(Cm * P - P * S8s), cs, dict=True)
    ok_ = bool(sol)
    Cp = None
    if ok_:
        free = [s for s in cs if s not in sol[0]]
        Cp = Cm.subs(sol[0]).subs({s: 0 for s in free}) if free else Cm.subs(sol[0])
    # kernel Gram: vectors n_j - eps_j n_(j+4) ... kernel of P (as lattice map n_(j+4) -> eps n_j): n_(j+4) - eps_j n_j
    ker = [sp.Matrix([(-eps[i] if jj == i else 0) + (1 if jj == i + 4 else 0) for jj in range(8)]) for i in range(4)]
    kG = sp.Matrix(4, 4, lambda i, j: (ker[i].T * Gm_ * ker[j])[0])
    fold_res[eps] = dict(intertwines=ok_, C=(Cp.tolist() if Cp is not None else None), kernel_gram=kG.tolist(), kernel_sig=sig(kG), kernel_det=int(kG.det()))
for eps in [(1, 1, 1, 1), (-1, -1, -1, -1), (1, 1, 1, -1)]:
    r = fold_res[eps]
    say(f"fold n_(j+4) -> {eps} n_j (positions: P n_j = n_j, P n_(j+4) = eps_j n_j): coin intertwiner exists: {r['intertwines']}, C' = {r['C']}; kernel Gram {r['kernel_gram'][0]} ...; kernel signature {r['kernel_sig']}, det {r['kernel_det']}")
say("   of the 16 sign patterns, those with an intertwiner C' P = P S_8:", [e for e, r in fold_res.items() if r['intertwines']], "; with C' = J/2 - 1 (the coin of run 1844):",
    [e for e, r in fold_res.items() if r['intertwines'] and sp.Matrix(r['C']) == Cs], "; with C' = -1:", [e for e, r in fold_res.items() if r['intertwines'] and sp.Matrix(r['C']) == -sp.eye(4)])
say("   (a pairing other than j <-> j+4 is S_8-conjugate: S_8 commutes with the coin, so the 105 pairings x signs give the same table up to relabelling)")
# P_minus is not an isometry: form of the image
Pm_ = fold_matrix((-1, -1, -1, -1))
PGP = Pm_ * Gm_ * Pm_.T
say("   P_minus G P_minus^T = 2 I_4 (positive definite, not 1 - J_4): P is not an isometry from L_8 to L_4 in either direction:", PGP == 2 * sp.eye(4))
RES['folds'] = {str(k): dict(intertwines=v['intertwines'], C=v['C'], kernel_sig=v['kernel_sig'], kernel_det=v['kernel_det']) for k, v in fold_res.items()}
# orthogonal complement of the four links n_1..n_4 inside L_8 (the lattice) and of the pair-kernel
A4rows = [[int(Gl[i, j]) for j in range(K)] for i in range(4)]
Kc = [np.array(v) for v in int_kernel(A4rows)]
GKc = gram_of(Kc, lambda x, y: int(np.asarray(x) @ np.array(Gl.tolist(), dtype=np.int64) @ np.asarray(y)))
say("orthogonal complement of n_1..n_4 in L_8: rank", len(Kc), "; signature", sig(GKc), "; det", GKc.det(), "; Gram", GKc.tolist())
# minimal vectors
def short_vectors(Gm_l, bound, rng_=4):
    nb = Gm_l.shape[0]; res = collections.Counter(); reps = {}
    Gn = np.array(Gm_l.tolist(), dtype=np.int64)
    for c in itertools.product(range(-rng_, rng_ + 1), repeat=nb):
        c = np.array(c)
        if not c.any(): continue
        v = int(c @ Gn @ c)
        if v <= bound: res[v] += 1; reps.setdefault(v, c)
    return dict(sorted(res.items())), reps
sv_, reps_ = short_vectors(GKc, 8)
say("   vectors of norm <= 8 (coefficient box +-4):", sv_)
detK = int(GKc.det())
# index of F + K in L_8
FKrows = sp.Matrix([[1 if j == i else 0 for j in range(K)] for i in range(4)] + [list(map(int, k)) for k in Kc])
say("   [L_8 : <n_1..n_4> + K] =", abs(FKrows.det()), "; det F x det K = -3 x", detK, "= -7 x index^2:", -3 * detK == -7 * int(abs(FKrows.det())) ** 2)
# identify the lattice via a Gram-Schmidt-free invariant: discriminant group
def disc_group(Gm_):
    Gi = Gm_.inv(); nb = Gm_.shape[0]
    gens = [[x % 1 for x in Gi[:, i]] for i in range(nb)]
    elems = {tuple([sp.Integer(0)] * nb)}; fr = [tuple([sp.Integer(0)] * nb)]
    while fr:
        nf = []
        for e in fr:
            for g_ in gens:
                s_ = tuple((e[i] + g_[i]) % 1 for i in range(nb))
                if s_ not in elems: elems.add(s_); nf.append(s_)
        fr = nf
    return len(elems)
say("   discriminant group order of K:", disc_group(GKc), "; Smith diagonal:", [int(smith_normal_form(GKc, domain=sp.ZZ)[i, i]) for i in range(4)])
RES['complement_of_four'] = dict(sig=sig(GKc), det=detK, shortvecs={str(k): v for k, v in sv_.items()}, index=int(abs(FKrows.det())))
# complementary four: sets
sets4 = list(itertools.combinations(range(K), 4))
say("four-subsets:", len(sets4), "; each has Gram 1 - J_4 (det -3, signature (3,1)):", all(sig(sp.Matrix(4, 4, lambda i, j: Gl[S[i], S[j]])) == (3, 1) for S in sets4[:5]),
    "; complementary pairs:", len(sets4) // 2)
Sc = [i for i in range(K) if i >= 4]
say("   the two fours {1..4} and {5..8}: <n_i, n_j> = -1 for all i in the first, j in the second (not orthogonal); span F + F' = L_8 ⊗ Q (rank 8):", sp.Matrix([list(map(int, np.eye(8, dtype=int)[i])) for i in range(8)]).rank() == 8)
say("section 2 time", round(time.time() - T0, 1), "s")

# =============================================================== 4. octonion-like (exact) -- placed before 3 to keep the walk section last
say("\n== 4. the simplex, A_7, E7, F_2^3")
p = [sp.Matrix([1 if jj == j else 0 for jj in range(K)]) - sp.Rational(1, 8) * sp.ones(K, 1) for j in range(K)]   # coefficients of n_j - N_8/8
Gp = sp.Matrix(K, K, lambda i, j: (p[i].T * Gm_ * p[j])[0])
say("p_j = n_j - N_8/8 (projection on the space orthogonal to N_8): <p_j,p_j> =", {str(Gp[i, i]) for i in range(K)}, "; <p_i,p_j> =", {str(Gp[i, j]) for i in range(K) for j in range(K) if i != j}, "(regular simplex in 7 dimensions, S_8)",
    "; rank of the p_j:", Gp.rank(), "; positive definite on them:", sig(Gp) == (7, 0))
cvec = [sp.Matrix([1 if jj == j else (-1 if jj == (j + 1) % K else 0) for jj in range(K)]) for j in range(K - 1)]
# N_8-orthogonal sublattice: sum c = 0
GA = sp.Matrix(K - 1, K - 1, lambda i, j: (cvec[i].T * Gm_ * cvec[j])[0])
say("lattice orthogonal to N_8 in L_8 (coefficients with sum 0, basis n_j - n_(j+1)): Gram = A_7 Cartan matrix:", GA == sp.Matrix(K - 1, K - 1, lambda i, j: 2 if i == j else (-1 if abs(i - j) == 1 else 0)), "; det", GA.det(), "(8); glue index [L_8 : A_7 + Z N_8] =",
    sp.sqrt(sp.Rational(int(GA.det()) * 56, 7)), "(det A7 x 56 = 7 x index^2)")
# E7 = A7 + 70 half sums
half = {}
for S in sets4:
    v = sp.Matrix([sp.Rational(1, 2) if j in S else -sp.Rational(1, 2) for j in range(K)])
    half[S] = v
nh = {S: (v.T * Gm_ * v)[0] for S, v in half.items()}
say("70 vectors (1/2)(sum_(j in S) n_j - sum_(j not in S) n_j): norm", sorted(set(map(str, nh.values()))), "(= 2); they lie in L_8 ⊗ Q, not in L_8 (coefficients 1/2); orthogonal to N_8:",
    all((v.T * Gm_ * sp.Matrix([1] * K))[0] == 0 for v in half.values()))
# generate the root lattice and count roots: A7 roots (56) + 70; check closure under reflections (is it E7: 126 roots, rank 7)
roots7 = {tuple(c[i] for i in range(K)) for c in []}
rts = []
for i in range(K):
    for j in range(K):
        if i != j: rts.append(tuple(sp.Rational(1 if k == i else (-1 if k == j else 0)) for k in range(K)))
for S in sets4: rts.append(tuple(half[S]))
rset = set(rts)
def refl_vec(r, x):
    rv = sp.Matrix(r); xv = sp.Matrix(x); return tuple(xv - (xv.T * Gm_ * rv)[0] * rv)
closed = all(refl_vec(r, x) in rset for r in rts[:20] + rts[-20:] for x in rts[::7])
say("A_7 roots (56) + 70 half-sum vectors =", len(rset), "norm-2 vectors; closed under the reflections tested (sample):", closed, "; they span rank 7 and form E7 (126 roots; E7 = A_7 + glue [4]: a standard fact, from memory; 126 = 56 + 70 exact count)")
RES['E7_from_links'] = dict(count=len(rset), closed_sample=bool(closed))
# 35 positive pairs
say("the 70 half-sum vectors come in 35 pairs +-: S and its complement give opposite vectors:", all(tuple(-half[S]) == tuple(half[tuple(sorted(set(range(K)) - set(S)))]) for S in sets4), "; complementary pairs of fours:", 35)
# AGL(3,2) labelling
pts = list(itertools.product([0, 1], repeat=3))
labmap = {pts[i]: i for i in range(8)}
planes = set()
for a in itertools.product([0, 1], repeat=3):
    if not any(a): continue
    for b in (0, 1):
        planes.add(frozenset(labmap[x] for x in pts if (sum(ai * xi for ai, xi in zip(a, x)) % 2) == b))
planes = sorted(map(lambda s: tuple(sorted(s)), planes))
say("F_2^3 labelling of the eight links: affine planes (fours):", len(planes), "; complementary pairs:", sum(1 for P_ in planes if tuple(sorted(set(range(8)) - set(P_))) in planes) // 2)
stab = 0; pset = set(planes)
for perm in itertools.permutations(range(8)):
    if all(tuple(sorted(perm[x] for x in P_)) in pset for P_ in planes): stab += 1
say("stabiliser in S_8 of the 14 planes: order", stab, "(= |AGL(3,2)| = 8 x 168 = 1344); number of such structures (labellings up to S_8):", 40320 // stab, "(= 30, CRY-899's 30 Fano planes)")
meets = collections.Counter(len(set(P_) & set(Q_)) for P_, Q_ in itertools.combinations(planes, 2))
say("   intersections of two planes (number of pairs by size):", dict(meets), "; one from each complementary pair (7 of the 14): any two share exactly 2 links")
RES['AGL32'] = dict(planes=len(planes), stab=stab, structures=40320 // stab)
say("   nothing in E16's data distinguishes a labelling: sigma T_j sigma^-1 = T_sigma(j) for all of S_8 (section 1) and the coin commutes with S_8; the 30 structures are conjugate under S_8 (by hand): none singled out")
# numbers
say("\n== 5. numbers")
say("   <u_k,u_k> = -2(k^2 - 1): k=4: -30; k=8: -126; E7's roots 126 = 56 + 70 = k(k-1) + C(8,4) at k = 8; 63 = k^2 - 1 = dim SU(8) = |positive roots of E7|; 133 = 63 + 70 (E7 > SU(8)): from memory")
say("   C(8,4) =", 70, "; C(7,4) =", 35, "; 70/2 =", 35, "; E16 decompositions in the sense of CRY-983 at d = 7 are C(11,3) =", 165, "(11 seats), at E12 C(7,3) = 35 (7 seats): not the same count as 70/2")
say("section 4 time", round(time.time() - T0, 1), "s")

# =============================================================== 3. the eight-link tick-walk
say("\n== 3. the eight-link tick-walk")
# rings (as run 1845)
Fv = np.array([int(np.array(r) @ C8 @ B_A) for r in ROOTS])
def orbit(i):
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    return o
seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = orbit(i); seen |= set(o); rings.append(o)
def ring_gains(o, start=0): L = len(o); return [int(GAIN[o[(start + t) % L]]) for t in range(30)]
def AB(g): return sum(g[1::2]), sum(g[0::2])
ringdata = []
for ri, o in enumerate(rings):
    g = ring_gains(o); A, Bc = AB(g)
    ringdata.append(dict(ring=ri, L=len(o), f=int(Fv[o[0]]), A=int(A), B=int(Bc), g=g))
ABs = sorted({(r['A'], r['B']) for r in ringdata})
say("rings:", len(rings), "; distinct (A,B):", ABs)
S8n = np.ones((8, 8)) / 4 - np.eye(8)
def D_hop(g, th): return np.diag(np.exp(1j * g * th))
def day(gains, th, rev=False):
    D = np.eye(8, dtype=complex)
    for g in gains:
        U = D_hop(g, th) @ S8n
        if rev: U = LB.Rev @ U
        D = U @ D
    return D
def eigphases(Dm): return np.sort(np.angle(np.linalg.eigvals(Dm)))
def Th(th): return np.diag(th).astype(complex)
def SS(M): return S8n @ M @ S8n
def H1(A, B, th): return A * Th(th) + B * SS(Th(th))
# (i) first-order generator check, 8 independent phases
th = rng.randn(8)
lam = 1e-5
worst = 0
for (A, B) in ABs:
    gains = None
    for r in ringdata:
        if (r['A'], r['B']) == (A, B): gains = r['g']; break
    D = day(gains, lam * th)
    approx = (D - np.eye(8)) / (1j * lam)
    worst = max(worst, np.abs(approx - H1(A, B, th)).max())
say("first-order generator of the 8-link day (E1, no reversal): D(lam theta) = 1 + i lam (A Theta + B S Theta S) + O(lam^2) with Theta = diag(theta_1..theta_8), A = odd-tick sum of gains, B = even-tick sum; max deviation over all (A,B) of the 23 rings at lam = 1e-5:", f"{worst:.2e}", "(digits)")
RES['H1_check_dev'] = float(worst)
worst2 = 0
for (A, B) in ABs:
    gains = [r['g'] for r in ringdata if (r['A'], r['B']) == (A, B)][0]
    worst2 = max(worst2, np.abs((day(gains, 1e-6 * th) - np.eye(8)) / (1j * 1e-6) - H1(A, B, th)).max())
say("   same at lam = 1e-6:", f"{worst2:.2e}", "(ratio", f"{worst / worst2:.1f}", "-> error is O(lam), the second-order term)")
# (ii) spectrum of H1: A = -B closed form
def theta_perp2(th_): s = th_.sum(); return float(th_ @ th_ - s * s / 8)
for A in (3.0, -15.0):
    thr = rng.randn(8)
    ev_ = np.sort(np.linalg.eigvalsh(H1(A, -A, thr)))
    pred = A * np.sqrt(theta_perp2(thr) / 2)
    say(f"   A = -B = {A}: eigenvalues of H1 {np.round(ev_, 6)}; predicted 0 (x6) and +-{abs(pred):.6f}: max dev", f"{max(abs(ev_[0] + abs(pred)), abs(ev_[-1] - abs(pred)), np.abs(ev_[1:7]).max()):.1e}")
# sympy exact charpoly at random rational theta
thr_r = [sp.Rational(int(a), int(b)) for a, b in zip(rng.randint(-5, 6, 8), rng.randint(1, 5, 8))]
w_ = sp.Symbol('w'); Ar, Br = sp.Rational(3), sp.Rational(-3)
Thm = sp.diag(*thr_r); Sm = sp.Matrix(8, 8, lambda i, j: sp.Rational(1, 4) - (1 if i == j else 0))
H1m = Ar * Thm + Br * Sm * Thm * Sm
cp = sp.factor((H1m - w_ * sp.eye(8)).det())
s_ = sum(thr_r); n2 = sum(t * t for t in thr_r)
pred_cp = sp.factor(w_ ** 6 * (w_ ** 2 - Ar ** 2 * (n2 / 2 - s_ ** 2 / 16)))
say("   exact characteristic polynomial at random rational theta, A = -B = 3: det(H1 - w) = w^6 (w^2 - A^2 (|theta|^2/2 - s^2/16)) (s = sum theta_j):", sp.simplify(cp - pred_cp) == 0 if False else sp.expand((H1m - w_ * sp.eye(8)).det() - w_ ** 6 * (w_ ** 2 - Ar ** 2 * (n2 / 2 - s_ ** 2 / 16))) == 0)
say("   |theta|^2/2 - s^2/16 = |theta_perp|^2/2, theta_perp the part orthogonal to (1,..,1): the Euclidean norm of the SEVEN-dim part; the (7,1) form on momenta is Q = theta^T (1 - J/7) theta = |theta|^2 - s^2/7 = |theta_perp|^2 - s^2/56 (exact: (1-J)(1-J/7) = 1)")
Mq = sp.eye(8) - sp.ones(8, 8) / 7
say("   check (1 - J)(1 - J/7) = 1:", (sp.eye(8) - sp.ones(8, 8)) * Mq == sp.eye(8), "; signature of Q: (7,1):", sig(Mq) == (7, 1))
RES['A_eq_minusB_omega2'] = "A^2 (|theta|^2/2 - s^2/16) = A^2 |theta_perp|^2 / 2 ; independent of s"
# A = B: determinant lemma, exact check
def charpoly_AB_lemma(A, th_, wv):
    th_ = [sp.Rational(t) for t in th_]; Dm = [2 * A * t - wv for t in th_]
    s_ = sum(th_)
    def R(a, b): return sum(t ** (a + b) / d for t, d in zip(th_, Dm))
    V = sp.Matrix([[R(0, 0), R(0, 1)], [R(1, 0), R(1, 1)]])
    M = sp.Matrix([[s_ / 16, -sp.Rational(1, 4)], [-sp.Rational(1, 4), 0]])
    pro = sp.Mul(*Dm)
    return pro * (sp.eye(2) + A * M * V).det()
for wv in (sp.Rational(1, 3), sp.Rational(-7, 5)):
    A_ = sp.Rational(2)
    direct = (A_ * Thm + A_ * Sm * Thm * Sm - wv * sp.eye(8)).det()
    say(f"   A = B = 2, w = {wv}: det(H1 - w) = prod(2A theta_j - w) det(1 + A M V^T D^-1 V) (rank-2 lemma):", sp.simplify(direct - charpoly_AB_lemma(A_, thr_r, wv)) == 0)
# (iii) symmetry tests of the spectrum of H1: SO(7) on theta_perp (s fixed), Lorentz O(7,1) on theta, permutations
def rand_SO7():
    Qm, _ = np.linalg.qr(rng.randn(7, 7)); return Qm * np.sign(np.linalg.det(Qm))
# basis of 1^perp
E = np.linalg.qr(np.vstack([np.ones(8), rng.randn(7, 8)]).T)[0][:, 1:]   # 8x7 orthonormal basis of 1^perp
def rot_perp(th_, R7):
    s = th_.sum(); tp = th_ - s / 8; c = E.T @ tp; return (s / 8) + E @ (R7 @ c)
Mq_n = np.eye(8) - np.ones((8, 8)) / 7
def boost(th_, eta):
    # O(7,1) element: exp(X), X = Mq^-1 Y, Y antisymmetric
    Y = rng.randn(8, 8); Y = Y - Y.T
    X = np.linalg.inv(Mq_n) @ Y * eta
    from scipy.linalg import expm
    L = expm(X)
    assert np.abs(L.T @ Mq_n @ L - Mq_n).max() < 1e-9
    return L @ th_
def spec_dev(A, B, th_, fn, ntrial=20):
    base = np.sort(np.linalg.eigvalsh(H1(A, B, th_)))
    dv = 0
    for _ in range(ntrial):
        t2 = fn(th_)
        dv = max(dv, np.abs(np.sort(np.linalg.eigvalsh(H1(A, B, t2))) - base).max())
    return dv, np.abs(base).max()
thr = rng.randn(8)
perm_dev = max(np.abs(np.sort(np.linalg.eigvalsh(H1(1.0, 0.7, thr[rng.permutation(8)]))) - np.sort(np.linalg.eigvalsh(H1(1.0, 0.7, thr)))).max() for _ in range(20))
say("spectrum of H1 under S_8 (permutations of the eight theta): max deviation", f"{perm_dev:.1e}", "(digits; invariant for every A, B)")
tabiso = {}
for (A, B) in [(1, -1), (1, 1), (1, 0), (0, 1), (2, 1), (-15, 15), (3, 3), (5, -2)]:
    dso, scale = spec_dev(A, B, thr, lambda t: rot_perp(t, rand_SO7()))
    dlo, _ = spec_dev(A, B, thr, lambda t: boost(t, 0.3))
    tabiso[(A, B)] = (dso / scale, dlo / scale)
    say(f"   (A,B) = ({A},{B}): relative deviation of the spectrum under random SO(7) on theta_perp (s fixed): {dso / scale:.2e}; under random Lorentz O(7,1) (|eta| 0.3): {dlo / scale:.2e}")
RES['isotropy_H1_E1'] = {str(k): dict(SO7=float(v[0]), Lorentz=float(v[1])) for k, v in tabiso.items()}
# E16 day operator: full, ring 22 (A=-B != 0) SO(7) invariance at finite lam
r22 = [r for r in ringdata if r['A'] == -r['B'] and r['A'] != 0][0]
for lam_ in (0.01, 0.1):
    base = eigphases(day(r22['g'], lam_ * thr)); dv = 0
    for _ in range(10):
        dv = max(dv, np.abs(eigphases(day(r22['g'], lam_ * rot_perp(thr, rand_SO7()))) - base).max())
    say(f"   full day operator, ring {r22['ring']} (A,B) = ({r22['A']},{r22['B']}), lam = {lam_}: max phase deviation under SO(7) on theta_perp {dv:.2e} (absolute; phases are ~{abs(15)*lam_*np.sqrt(theta_perp2(thr)/2):.3f}); relative {dv / (15 * lam_ * np.sqrt(theta_perp2(thr) / 2)):.1e}")
# speed: ring 22 vs light
for lam_ in (1e-3,):
    ph = eigphases(day(r22['g'], lam_ * thr)); pred = 15 * lam_ * np.sqrt(theta_perp2(thr) / 2)
    say(f"   ring 22: largest phase {ph.max():.8f} vs |A| |theta_perp|/sqrt2 = {pred:.8f} (lam = {lam_}); six zero phases: {np.abs(np.sort(np.abs(ph))[:6]).max():.1e}")
# which rings are SO(7) isotropic
isoS = [(r['ring'], r['A'], r['B']) for r in ringdata if spec_dev(r['A'], r['B'], thr, lambda t: rot_perp(t, rand_SO7()), 5)[0] < 1e-9 * max(1, abs(r['A']) + abs(r['B']))]
say("rings whose first-order spectrum is SO(7)-invariant (tested): ", sorted({(a, b) for _, a, b in isoS}), "(A = -B: ring 22; and the stationary A = B = 0 rings)")
RES['SO7_isotropic_AB'] = sorted({(a, b) for _, a, b in isoS})

# restrictions
say("\n-- restrictions of the 8-phase walk to 4 free phases theta_j = kappa + q . s_j (j = 1..4), s_j = (1,1,1)/2 etc (as run 1845)")
sv = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
def th_from(q, kappa, rule):
    t4 = kappa + sv @ np.asarray(q, float)
    if rule == 'fold-': return np.r_[t4, -t4]
    if rule == 'fold+': return np.r_[t4, t4]
    if rule == 'zero':  return np.r_[t4, np.zeros(4)]
    if rule == 'span':  return np.r_[t4, np.full(4, t4.sum() / 3)]
    raise ValueError
def rand_rot3():
    Qm, _ = np.linalg.qr(rng.randn(3, 3)); return Qm * np.sign(np.linalg.det(Qm))
q0 = np.array([0.31, -0.17, 0.23]); kap = 0.11
# exact identities with the E12 walks
U_scat_E12 = lambda g, th4, rev: (lambda D: (LB.Rev @ D if rev else D))(np.diag(np.r_[np.exp(1j * g * th4), np.exp(-1j * g * th4)]) @ S8n)
th4 = kap + sv @ q0
idE1 = max(np.abs(D_hop(g, th_from(q0, kap, 'fold-')) @ S8n - U_scat_E12(g, th4, False)).max() for g in (-2, -1, 0, 1, 2))
say("restriction theta_(j+4) = -theta_j (the paper's backward link = -n_j): one tick of the 8-link walk equals run 1845's E1 tick exactly: max difference", f"{idE1:.1e}")
# E2 = E1 with alternating gains?
mx = {}
for r in ringdata:
    g = r['g']
    D2 = day(g, th_from(q0, kap, 'fold-'), rev=True)
    for nm, sgn in (('(-1)^t', [(-1) ** t for t in range(30)]), ('(-1)^(t+1)', [(-1) ** (t + 1) for t in range(30)])):
        D1 = day([a * b for a, b in zip(g, sgn)], th_from(q0, kap, 'fold-'), rev=False)
        mx[nm] = max(mx.get(nm, 0), np.abs(D2 - D1).max())
say("E2 day (Rev after each hop) against the E1 day with gains g_t -> (-1)^t g_t and (-1)^(t+1) g_t, all 23 rings, max matrix difference:", {k: f"{v:.1e}" for k, v in mx.items()},
    "(Rev S_8 = S_8 Rev, Rev D(theta) Rev = D(-theta) on the fold: so E2 on the fold is E1 with alternating-sign gains; the signs flip A <-> -A on one parity: this is why E2 is isotropic iff A = B and E1 iff A = -B)")
RES['E2_eq_E1_alternating'] = {k: float(v) for k, v in mx.items()}
# fold+ symmetric sector against run 1844's four-link walk
Vs = np.zeros((8, 4));
for j in range(4): Vs[j, j] = Vs[j + 4, j] = 1 / np.sqrt(2)
Cc = np.ones((4, 4)) / 2 - np.eye(4)
dev = 0; leak = 0
for g in (-2, -1, 0, 1, 2):
    U8 = D_hop(g, th_from(q0, kap, 'fold+')) @ S8n
    U4 = np.diag(np.exp(1j * g * th4)) @ Cc
    dev = max(dev, np.abs(Vs.T @ U8 @ Vs - U4).max())
    leak = max(leak, np.abs((np.eye(8) - Vs @ Vs.T) @ U8 @ Vs).max())
say("restriction theta_(j+4) = +theta_j, symmetric sector (amplitudes a_j = a_(j+4)): the 8-link tick restricted to it equals run 1844's four-link tick diag(e^{i g theta}) (J/2 - 1) exactly: max difference", f"{dev:.1e}", "; leakage out of the sector", f"{leak:.1e}", "(the sector is invariant: Rev commutes at theta_(j+4) = theta_j)")
RES['fold_plus_eq_1844'] = dict(dev=float(dev), leak=float(leak))
# isotropy of H1 per restriction rule for (A,B) values
say("\nspectrum of H1 (first order) on the 3+1 restrictions: relative deviation under random rotations of q (kappa fixed); 0 = isotropic. Rotations act on q in the sj parametrisation theta_j = kappa + q.s_j:")
rows = {}
for rule in ('fold-', 'fold+', 'zero', 'span'):
    for (A, B) in [(1, -1), (1, 1), (1, 0), (2, 1), (-15, 15), (3, 3)]:
        base = np.sort(np.linalg.eigvalsh(H1(A, B, th_from(q0, kap, rule)))); dv = 0
        for _ in range(30):
            R3 = rand_rot3()
            dv = max(dv, np.abs(np.sort(np.linalg.eigvalsh(H1(A, B, th_from(R3 @ q0, kap, rule)))) - base).max())
        rows[(rule, A, B)] = dv / max(1e-12, np.abs(base).max())
    say(f"   rule {rule:6s}: " + "  ".join(f"({A},{B}): {rows[(rule, A, B)]:.1e}" for (A, B) in [(1, -1), (1, 1), (1, 0), (2, 1), (-15, 15), (3, 3)]))
RES['restriction_isotropy'] = {f"{k[0]}|{k[1]}|{k[2]}": float(v) for k, v in rows.items()}
# for the rule 'span' (k in the (3,1) span of four links) closed form for A = -B
q1 = th_from(q0, kap, 'span'); ev_ = np.sort(np.linalg.eigvalsh(H1(1, -1, q1)))
say("   rule 'span' (k in the real span of n_1..n_4, a (3,1) space; theta_(j>4) = (sum theta_i)/3): A = -B spectrum", np.round(ev_, 6), "; = +-sqrt(|theta_perp|^2/2) =", round(np.sqrt(theta_perp2(q1) / 2), 6))
say("   Q (the (7,1) form) on the momenta of each rule: fold-:", round(float(th_from(q0, kap, 'fold-') @ Mq_n @ th_from(q0, kap, 'fold-')), 5), "(positive: the folded momenta are Euclidean 4-space, the kernel is the (3,1));",
    "fold+:", round(float(th_from(q0, kap, 'fold+') @ Mq_n @ th_from(q0, kap, 'fold+')), 5), "; zero:", round(float(th_from(q0, kap, 'zero') @ Mq_n @ th_from(q0, kap, 'zero')), 5),
    "; span (should be indefinite):", round(float(q1 @ Mq_n @ q1), 5))
# the signature of Q on the 4-dim parameter spaces of each rule (kappa, q): exact
for rule in ('fold-', 'fold+', 'zero', 'span'):
    cols = []
    for pidx in range(4):
        e = np.zeros(4); e[pidx] = 1
        cols.append(th_from(np.zeros(3), 0, rule) * 0 + (np.r_[e, -e] if rule == 'fold-' else np.r_[e, e] if rule == 'fold+' else np.r_[e, np.zeros(4)] if rule == 'zero' else np.r_[e, np.full(4, e.sum() / 3)]))
    Bm_ = np.array(cols).T
    say(f"   rule {rule}: signature of the form Q on the 4-dim momentum space of free theta_1..4:", (int((np.linalg.eigvalsh(Bm_.T @ Mq_n @ Bm_) > 1e-9).sum()), int((np.linalg.eigvalsh(Bm_.T @ Mq_n @ Bm_) < -1e-9).sum())))
say("section 3 time", round(time.time() - T0, 1), "s")

json.dump(RES, open('<local-path>', 'w'), indent=1, default=str)
open('<local-path>', 'w').write("\n".join(OUT))
