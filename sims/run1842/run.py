"""Run 1842: the tick in E12. Exact integer arithmetic (numpy int64 + python ints; sympy for the rank/solve items).
Split basis: (e_1..e_8 E8 simple roots, n_1..n_4), Gram G = diag(C8, 1-J); columns of a matrix = images of basis vectors."""
import sys, json, itertools, random
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import numpy as np, sympy as sp
np.set_printoptions(linewidth=220)
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)

B = BASIS_MAT12; Bt = B.T.astype(float); Bti = np.linalg.inv(Bt)
def split(M): return np.rint(Bti @ M @ Bt).astype(np.int64)
G = G_SPLIT12
I = np.eye(12, dtype=np.int64)
def inv(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
def mp(M, k):
    R = I.copy()
    for _ in range(k): R = M @ R
    return R
def ipG(x, y): return int(np.asarray(x) @ G @ np.asarray(y))
def isom(M): return bool((M.T @ G @ M == G).all())
def vec(e8=None, l=None):
    v = np.zeros(12, dtype=np.int64)
    if e8 is not None: v[:8] = e8
    if l is not None: v[8:] = l
    return v
Ln = [I[8 + j] for j in range(4)]
th = np.zeros(12, dtype=np.int64); th[:8] = THETA8       # theta, in E12 simple coordinates
THETA_S = vec(e8=THETA8)                                   # theta in split coordinates (E8 simple roots)
def order(M, cap=600):
    R = M.copy()
    for k in range(1, cap + 1):
        if (R == I).all(): return k
        R = M @ R
    return None
def blocks(M): return M[:8, :8], M[:8, 8:], M[8:, :8], M[8:, 8:]   # A (E8->E8), U (L->E8), V (E8->L gain), D (L->L)
def eich(n, v):
    M = np.zeros((12, 12), dtype=np.int64)
    vv = ipG(v, v); assert vv % 2 == 0 and ipG(v, n) == 0 and ipG(n, n) == 0
    for i in range(12):
        x = I[i]; xn = ipG(x, n); xv = ipG(x, v)
        M[:, i] = x + xn * v - xv * n - (vv // 2) * xn * n
    return M
def refl_split(r):      # reflection in root r (split coords) wrt G
    r = np.asarray(r); assert ipG(r, r) == 2
    M = np.zeros((12, 12), dtype=np.int64)
    for i in range(12): M[:, i] = I[i] - ipG(I[i], r) * r
    return M

C8o = word12(OUT_ORDER_8)
def beta(j): return -LINKS_INT[j] - th           # root of E12, simple coordinates
T = [refl12_root(beta(j)) @ C8o for j in range(4)]
assert (T[0] == T_MAT12).all()
Ts = [split(M) for M in T]
Ti = [inv(M) for M in Ts]
Wm = W_MAT
b_day = -B_A          # b = (3,6,8,15,10,6,3,1); f(alpha) = <alpha, B_A>
say("== 0. setup: link Gram", G[8:, 8:].tolist())
bet_s = [(Bti @ beta(j).astype(float)) for j in range(4)]
bet_s = [np.rint(x).astype(np.int64) for x in bet_s]
say("beta_j = -n_j - theta (split coords); norms", [ipG(x, x) for x in bet_s], "; <beta_i,beta_j> (i!=j) =", ipG(bet_s[0], bet_s[1]),
    "; beta_{j+1} = s_{10+j} beta_j:", all((refl12_simple(10 + j) @ beta(j) == beta(j + 1)).all() for j in range(3)),
    " (so each beta_j is a real root: Weyl image of simple root e9)")
RES['beta_norms'] = [ipG(x, x) for x in bet_s]
for M in Ts: assert isom(M)
say("all four T_j isometries of E12's lattice (Gram preserved):", all(isom(M) for M in Ts), "; det =", [round(np.linalg.det(M)) for M in Ts])

# ---------------- 1
say("\n== 1. the four per-link ticks T_j = s_{beta_j} s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4 (hub first)")
roots_s = [vec(e8=r) for r in ROOTS]
gain_sets = []
R1 = {}
for j, M in enumerate(Ts):
    A, U, V, D = blocks(M)
    okA = bool((A == Wm).all()); onlyj = bool((V[[k for k in range(4) if k != j]] == 0).all())
    gv = V[j]                                   # gain g_j(alpha) = gv . (alpha coords)
    gains = [int(gv @ np.array(r)) for r in ROOTS]
    gain_sets.append(sorted(set(gains)))
    # check T alpha = W alpha + g n_j for all roots
    good = all((M @ vec(e8=r) == vec(e8=W_MAT @ np.array(r), l=np.eye(4, dtype=np.int64)[j] * g)).all() for r, g in zip(ROOTS, gains))
    # sum of gains over a 30-orbit
    s30 = []
    for r in ROOTS[:240]:
        a = np.array(r); tot = 0
        for _ in range(30):
            tot += int(gv @ a); a = W_MAT @ a
        s30.append(tot)
    fvals = [int(np.array(r) @ C8 @ B_A) for r in ROOTS]
    R1[j + 1] = dict(E8_block_is_W=okA, gain_only_on_link_j=onlyj, T_alpha_eq_W_alpha_plus_g_nj=good, gain_values=gain_sets[-1],
                     sum_of_30_gains_eq_minus_f=all(s == -f for s, f in zip(s30, fvals)),
                     gain_row=gv.tolist(), D=D.tolist(), U=U.tolist(),
                     gain_hist={int(k): gains.count(k) for k in sorted(set(gains))})
    say(f"T_{j+1}: E8 block = W: {okA}; gain only on link {j+1}: {onlyj}; T alpha = W alpha + g n_{j+1}: {good}; gain values {gain_sets[-1]} hist {R1[j+1]['gain_hist']}; sum of 30 gains = -f: {R1[j+1]['sum_of_30_gains_eq_minus_f']}")
say("  gain row (same for all j?)", all((Ts[j][8 + j, :8] == Ts[0][8, :8]).all() for j in range(4)), Ts[0][8, :8].tolist(),
    "; g(alpha) = <alpha, v_g>, v_g (E8 coords) =", (np.linalg.inv(C8.astype(float)) @ Ts[0][8, :8]).round(6).tolist())
for j in range(4):
    A, U, V, D = blocks(Ts[j])
    ok = []
    for k in range(4):
        img = Ts[j] @ Ln[k]
        if k == j: ok.append(bool((img == Ln[j]).all()))
        else: ok.append(bool((img == Ln[k] + Ln[j] + THETA_S).all()))
    say(f"T_{j+1}: n_{j+1} fixed and n_k -> n_k + n_{j+1} + theta (k != {j+1}):", ok)
    R1[j + 1]['n_action_ok'] = ok
# order, T^30
E30 = []
for j in range(4):
    M30 = mp(Ts[j], 30)
    cand = {sg: eich(Ln[j], vec(e8=sg * B_A)) for sg in (1, -1)}
    eq = {sg: bool((M30 == E).all()) for sg, E in cand.items()}
    # explicit formula check on every state n_k + e (k=1..4, e in 240 roots + 0) and random vectors
    states_ok = True
    for k in range(4):
        for r in [None] + ROOTS:
            x = Ln[k].copy() if r is None else Ln[k] + vec(e8=r)
            y = x + ipG(x, Ln[j]) * vec(e8=B_A) - ipG(x, vec(e8=B_A)) * Ln[j] - 15 * ipG(x, Ln[j]) * Ln[j]  # = E(n_j, B_A)
            if not (M30 @ x == y).all(): states_ok = False
    rnd = np.random.RandomState(1)
    for _ in range(200):
        x = rnd.randint(-9, 10, 12)
        y = x + ipG(x, Ln[j]) * vec(e8=B_A) - ipG(x, vec(e8=B_A)) * Ln[j] - 15 * ipG(x, Ln[j]) * Ln[j]
        if not (M30 @ x == y).all(): states_ok = False
    E30.append(dict(equals_Eichler_n_j_plus_BA=eq[1], equals_Eichler_n_j_minus_BA=eq[-1], formula_ok=states_ok))
    say(f"T_{j+1}^30 == Eichler(n_{j+1}, B_A) [= Eichler(-n_{j+1}, b), b=-B_A]:", eq, "; explicit formula on 4x241 states + 200 random:", states_ok,
        "; order of T_j:", order(Ts[j], 130), "(None: > 130); T^60 != 1, T^30 != 1:", not (mp(Ts[j], 30) == I).all())
RES['item1'] = R1; RES['item1_T30'] = E30
say("T_j^30: alpha -> alpha - f(alpha) n_j (f = <alpha, B_A> = -<alpha,b>); n_j -> n_j; n_k -> n_k + b + 15 n_j (k != j), b = (3,6,8,15,10,6,3,1), <b,b> = 30;",
    "i.e. x -> x - <x,b> delta_j + <x,delta_j> b - 15 <x,delta_j> delta_j, delta_j = -n_j (E(n,v)(x) = x + <x,n>v - <x,v>n - (1/2)<v,v><x,n>n).")
say("T_j Gram on links: the full 12x12 is an isometry; the L-block D alone is NOT an isometry of L:",
    [ (blocks(M)[3].T @ G[8:,8:] @ blocks(M)[3] == G[8:,8:]).all() for M in Ts], " (U part carries the rest: n_k + theta + n_j has the same norm 0)")

# ---------------- 2
say("\n== 2. relations among the four")
R2 = {}
for i, j in itertools.permutations(range(4), 2):
    P = Ts[i] @ Ti[j]
    # equals the product of two reflections?
    sP = refl_split(bet_s[i]) @ refl_split(bet_s[j])
    A, U, V, D = blocks(P)
    mV = np.abs(V).max(); Aeq = bool((A == np.eye(8, dtype=np.int64)).all())
    R2[f"T{i+1}T{j+1}^-1"] = dict(equals_s_bi_s_bj=bool((P == sP).all()), order=order(P, 60), E8_block_identity=Aeq,
                                  fixed_E8_roots=int(sum((P @ vec(e8=r) == vec(e8=r)).all() for r in ROOTS)),
                                  on_links=[(P @ Ln[k]).tolist() for k in range(4)])
    if (i, j) in ((0, 1), (1, 0), (0, 2), (2, 3)):
        say(f"T_{i+1} T_{j+1}^-1 = s_beta{i+1} s_beta{j+1}:", R2[f"T{i+1}T{j+1}^-1"]['equals_s_bi_s_bj'], "; order", R2[f"T{i+1}T{j+1}^-1"]['order'],
            "; E8 roots fixed", R2[f"T{i+1}T{j+1}^-1"]['fixed_E8_roots'], "of 240")
say("  all 12 T_i T_j^-1 have order 3:", all(v['order'] == 3 for v in R2.values()), "; all equal s_bi s_bj:", all(v['equals_s_bi_s_bj'] for v in R2.values()))
P = Ts[0] @ Ti[1]; A, U, V, D = blocks(P)
say("  T_1 T_2^-1 on samples (E8 part | links):")
for r in [ROOTS[0], ROOTS[17], tuple(THETA8)]:
    say("   ", r, "->", (P @ vec(e8=r)).tolist())
a8 = [ (P @ vec(e8=r))[:8].tolist() for r in ROOTS]
say("  T_1T_2^-1 acts as identity on E8 roots with <alpha,theta> = 0:", all((P @ vec(e8=r) == vec(e8=r)).all() for r in ROOTS if ip8(r, THETA8) == 0),
    "; roots with <alpha,theta> != 0:", sum(1 for r in ROOTS if ip8(r, THETA8) != 0), "(56 with +-1 ... 57? count by value:)",
    {k: sum(1 for r in ROOTS if ip8(r, THETA8) == k) for k in (-2, -1, 0, 1, 2)})
# S_5
SB = [refl_split(x) for x in bet_s]
perm_refl = {}
for i, j in itertools.combinations(range(4), 2):
    sn = refl_split(Ln[i] - Ln[j])
    perm = sn[8:, 8:]
    pureperm = bool((sn[:8, :8] == np.eye(8, dtype=np.int64)).all() and (sn[:8, 8:] == 0).all())
    ident = bool((SB[i] @ SB[j] @ SB[i] == sn).all())
    perm_refl[(i, j)] = (pureperm, ident)
say("  s_{n_i - n_j} swaps links i,j and fixes E8 pointwise:", all(v[0] for v in perm_refl.values()), "; s_bi s_bj s_bi = s_{n_i-n_j} (since beta_j - beta_i = n_i - n_j):", all(v[1] for v in perm_refl.values()))
RES['beta_reflections_group'] = "<s_b1..s_b4> = S_5 (Gram I+J = A_4 roots e_i - e_0), order 120; contains the S_4 of link permutations as the stabiliser of s_b-free part"
# generated group of s_b's
def gen_group(gens, cap=2000):
    seen = {np.eye(12, dtype=np.int64).tobytes(): np.eye(12, dtype=np.int64)}; fr = [np.eye(12, dtype=np.int64)]
    while fr:
        nf = []
        for M in fr:
            for g in gens:
                N = g @ M; k = N.tobytes()
                if k not in seen:
                    seen[k] = N; nf.append(N)
                    if len(seen) > cap: return None
        fr = nf
    return seen
Sg = gen_group(SB)
say("  group generated by the four s_beta_j: order", len(Sg) if Sg else None, "(S_5 = 120)")
# commutators
comm = {}
for i, j in itertools.combinations(range(4), 2):
    Cm = Ts[i] @ Ts[j] @ Ti[i] @ Ti[j]
    comm[(i, j)] = dict(identity=bool((Cm == I).all()), order=order(Cm, 120))
say("  commutators [T_i,T_j] = identity?", {f"{i+1}{j+1}": v['identity'] for (i, j), v in comm.items()}, "; orders (None = >120):", {f"{i+1}{j+1}": v['order'] for (i, j), v in comm.items()})
Cm = Ts[0] @ Ts[1] @ Ti[0] @ Ti[1]
cp = sp.Matrix(Cm.tolist()).charpoly().as_expr(); x = sp.symbols('lambda')
say("  [T_1,T_2] char poly factored:", sp.factor(sp.Matrix(Cm.tolist()).charpoly(x).as_expr()))
RES['commutators'] = {f"{i+1}{j+1}": v for (i, j), v in comm.items()}
# T_i^-1 T_j
q = {(i, j): order(Ti[i] @ Ts[j], 60) for i, j in itertools.permutations(range(4), 2)}
say("  T_i^-1 T_j order (i != j):", sorted(set(q.values())), "; = C8o^-1 (s_bi s_bj) C8o")
# images: T_i T_j^-1 is it conjugate of pure link perm? action on E8 copy
# link permutation group and K
Kmat = split(word12([10, 11, 12]))  # K = s12 s11 s10 (applied 10 first)  [lib word12: list applied first->last]
Kmat2 = split(refl12_simple(12) @ refl12_simple(11) @ refl12_simple(10))
say("  K = s12 s11 s10 (CRY-972): fixes E8 pointwise:", bool((Kmat2[:8, :8] == np.eye(8, dtype=np.int64)).all() and (Kmat2[:8, 8:] == 0).all() and (Kmat2[8:, :8] == 0).all()),
    "; link block", Kmat2[8:, 8:].tolist())
Kp = Kmat2
perm_pure = bool(np.abs(Kp[8:, 8:]).max() == 1 and (np.abs(Kp[8:, 8:]).sum(axis=0) == 1).all())
say("  K is a signed/unsigned permutation of the links:", perm_pure)
Kinv = inv(Kp)
conj = [bool((Kp @ Ts[j] @ Kinv == Ts[(np.argmax(Kp[8:, 8 + j])) ]).all()) if perm_pure else None for j in range(4)]
say("  K T_j K^-1 = T_{K(j)}:", conj, " K(j) =", [int(np.argmax(Kp[8:, 8 + j])) + 1 for j in range(4)])
C12s = split(C12_TURN)
say("  C_12 = K T_1 (CRY-972):", bool((C12s == Kp @ Ts[0]).all()))
RES['K_perm'] = perm_pure
if perm_pure:
    c4 = mp(C12s, 4)
    perm = [int(np.argmax(Kp[8:, 8 + j])) for j in range(4)]  # K n_j = n_perm[j]
    # (K T_1)^4 = prod K^m T_1 K^-m (m=1..4 or so)
    prodcheck = {}
    for order_ in itertools.permutations(range(4)):
        pr = I.copy()
        for jj in order_: pr = Ts[jj] @ pr    # first listed applied first
        if (pr == c4).all(): prodcheck[tuple(k + 1 for k in order_)] = True
    say("  (C_12)^4 = ordered product of the four T_j? matching orders (first applied first):", list(prodcheck.keys()))
    RES['C12_fourth_power_equals_product_of_four_ticks'] = [list(k) for k in prodcheck]
# is K in group generated by T's? bounded BFS for pure-link elements
gens = Ts + Ti
def pure(M): return bool((M[:8, 8:] == 0).all() and (M[8:, :8] == 0).all())
seen = {I.tobytes()}; fr = [(I, ())]; found = []
for depth in range(1, 6):
    nf = []
    for M, w in fr:
        for gi, g in enumerate(gens):
            N = g @ M; k = N.tobytes()
            if k in seen: continue
            seen.add(k); nf.append((N, w + (gi,)))
            if pure(N) and not (N == I).all() and (N[:8, :8] == I[:8, :8]).all(): found.append((N, w + (gi,)))
    fr = nf
say(f"  BFS of <T_1..T_4> to word length 5: {len(seen)} elements; non-identity elements acting as identity on E8 and with no tilt (pure link maps):", len(found))
pl = {}
for N, w in found:
    key = tuple(N[8:, 8:].flatten()); pl[key] = pl.get(key, 0) + 1
def cyc(Mb):
    p = [int(np.argmax(Mb[:, j])) for j in range(4)]; seen_ = set(); ct = []
    for a in range(4):
        if a in seen_: continue
        l = 0; x = a
        while x not in seen_: seen_.add(x); x = p[x]; l += 1
        ct.append(l)
    return sorted(ct), p
say("   their cycle types / images n_j -> n_p(j), word lengths:", [(cyc(N[8:, 8:])[0], [q_+1 for q_ in cyc(N[8:, 8:])[1]], len(w)) for N, w in found])
RES['pure_found'] = [(cyc(N[8:, 8:])[0], [q_+1 for q_ in cyc(N[8:, 8:])[1]], len(w)) for N, w in found]
say("   K itself (the 4-cycle of CRY-972) among them:", any((N == Kp).all() for N, w in found))
# group generated by pure perms found: size
permgrp = gen_group([N for N, w in found])
say("   group generated by the pure link maps found: order", len(permgrp) if permgrp else None)
RES['pure_link_maps_depth5'] = [np.array(k).reshape(4, 4).tolist() for k in pl]
# link permutation inside group? check A4 elements: products of pure s_bi s_bj are not pure
say("  is any T_i T_j^-1 a pure link permutation (no E8 action)? ", any(pure(Ts[i] @ Ti[j]) for i, j in itertools.permutations(range(4), 2)))

# ---------------- 3
say("\n== 3. democratic tick: all isometries with label part W")
say("  Lemma (by hand): w(alpha) = W alpha + x(alpha), x in L; <w a, w b> = <a,b> forces <x(a), x(b)>_L = 0, so the image of x is totally isotropic in L (signature (3,1)): rank <= 1, x(alpha) = g(alpha) n with n a primitive null vector of L.")
say("  Then w' = E(n,v)^-1 w fixes E8-label part exactly, preserves E8 and its complement L: w = E(n,v) (W + M), M in O(L), g(alpha) = -<W alpha, v>, v in E8.")
def eichv(n, v): return eich(n, v)
rnd = random.Random(7)
ok = True; cnt = 0
for _ in range(300):
    n = Ln[rnd.randrange(4)]
    v = vec(e8=[rnd.randint(-3, 3) for _ in range(8)])
    if ipG(v, v) % 2: v = 2 * v
    E = eichv(n, v)
    ok &= isom(E)
    # compare formula E(x) = x + <x,n>v - <x,v>n - 1/2<v,v><x,n>n on random x
    for _ in range(3):
        xx = np.array([rnd.randint(-5, 5) for _ in range(12)])
        y = xx + ipG(xx, n) * v - ipG(xx, v) * n - (ipG(v, v) // 2) * ipG(xx, n) * n
        ok &= bool((E @ xx == y).all())
    cnt += 1
say("  Eichler E(n,v) is a lattice isometry (300 random n = link, v in E8 with <v,v> even), formula checked:", ok)
# also non-link null vector (1,1,1,-1)
nn = np.zeros(12, dtype=np.int64); nn[8:] = [1, 1, 1, -1]
say("  null vector (1,1,1,-1) of L: norm", ipG(nn, nn), "; E(nn, v) isometry:", isom(eich(nn, vec(e8=B_A))))
# S_4 action
perms = list(itertools.permutations(range(4)))
def Pmat(p):
    M = np.eye(12, dtype=np.int64)
    for j in range(4): M[8:, 8 + j] = 0
    for j in range(4): M[8 + p[j], 8 + j] = 1
    return M
Ps = [Pmat(p) for p in perms]
assert all(isom(P) for P in Ps)
cen = []
for j in range(4):
    comm_ok = [p for p, P in zip(perms, Ps) if (P @ Ts[j] == Ts[j] @ P).all()]
    cen.append(comm_ok)
    say(f"  T_{j+1} commutes with the link permutations sigma with sigma({j+1})={j+1}:", all(p[j] == j for p in comm_ok) and len(comm_ok) == 6, f"(centraliser size in S_4: {len(comm_ok)})")
conj_ok = all((P @ Ts[j] @ inv(P) == Ts[p[j]]).all() for p, P in zip(perms, Ps) for j in range(4))
say("  sigma T_j sigma^-1 = T_{sigma(j)} for all 24 sigma, j:", conj_ok)
RES['S4_covariance'] = conj_ok
# democratic: with g != 0 need sigma(n)=n for all sigma => n proportional to N = sum n_j, norm
N4 = np.zeros(12, dtype=np.int64); N4[8:] = 1
say("  g != 0 and w commuting with the 4-cycle (or A_4 or S_4) needs sigma(n) = n, i.e. n ~ N = n_1+..+n_4, <N,N> =", ipG(N4, N4), "(time-like, not null): impossible.")
# centraliser in O(L) of S_4: M = a P_N + b (1 - P_N); integrality => a = b = +-1
say("  g = 0: w = W + M, M commuting with S_4 and integral: M = a*J/4 + b*(1 - J/4) needs a = b (mod 4 integrality), M = +-1: w = W (+) (+-1): finite order 30, NO gain.")
# Eichler products
def prodE(vv, orderj=(0, 1, 2, 3)):
    M = I.copy()
    for j in orderj: M = eich(Ln[j], vv) @ M
    return M
def specrad(M): return float(max(abs(np.linalg.eigvals(M.astype(float)))))
vroot = vec(e8=ROOTS[5])
vb = vec(e8=B_A); vb2 = vec(e8=[2,0,0,0,0,0,0,0]) 
Res3 = {}
for name, vv in (("v=b", vb), ("v=root e1-type", vec(e8=[1,0,0,0,0,0,0,0])), ("v=theta", THETA_S), ("v=-b", -vb)):
    if ipG(vv, vv) % 2: continue
    Mprod = prodE(vv)
    Res3[name] = dict(order=order(Mprod, 200), specrad=specrad(Mprod), isometry=isom(Mprod), link_block=Mprod[8:, 8:].tolist(), commutes_with_4cycle=None)
    four_cycle = Pmat([1, 2, 3, 0])
    Res3[name]['commutes_with_4cycle'] = bool((four_cycle @ Mprod == Mprod @ four_cycle).all())
    Res3[name]['E8_block_identity'] = bool((Mprod[:8, :8] == np.eye(8, dtype=np.int64)).all())
    say(f"  E(n_1,v)E(n_2,v)E(n_3,v)E(n_4,v) for {name}: isometry {Res3[name]['isometry']}, order {Res3[name]['order']} (None = >200), spectral radius {Res3[name]['specrad']:.6f}, commutes with 4-cycle {Res3[name]['commutes_with_4cycle']}")
    # pairwise commutation of E(n_i,v), E(n_j,v)
    cc = [(i + 1, j + 1, bool((eich(Ln[i], vv) @ eich(Ln[j], vv) == eich(Ln[j], vv) @ eich(Ln[i], vv)).all())) for i, j in itertools.combinations(range(4), 2)]
    say("    pairwise commute:", cc[0])
RES['item3_eichler_products'] = Res3
# Eichler E(n_i, v) E(n_j, v)^-1
Eb = [eich(Ln[j], vb) for j in range(4)]
for (i, j) in ((0, 1),):
    Q = Eb[i] @ inv(Eb[j]); Qc = Eb[i] @ Eb[j]
    say(f"  [E(n_1,b), E(n_2,b)] identity: {bool((Eb[0]@Eb[1]==Eb[1]@Eb[0]).all())}; E(n_1,b)E(n_2,b)^-1 order {order(Q,120)}, spectral radius {specrad(Q):.5f}; (n_1+n_2... ) <n_1,n_2> = -1 so they do not commute")
# the days commute with T_j? T_j^30 fixed-link structure and tick vs day of another link
say("  Days of different links: T_i^30 T_j^30 vs T_j^30 T_i^30 commute:", bool((mp(Ts[0],30)@mp(Ts[1],30)==mp(Ts[1],30)@mp(Ts[0],30)).all()))
# generic stretch of democratic-like: K-twisted
Cturn = C12s
say("  C_12 = K T_1: spectral radius", f"{specrad(Cturn):.8f}", "; its 4th power = product of four per-link ticks (above); 'twelve-turn' is the four ticks in one cycle, not a democratic tick.")
RES['C12_specrad'] = specrad(Cturn)

# commutator identification
Cm = Ts[0] @ Ts[1] @ Ti[0] @ Ti[1]
say("  [T_1,T_2]: involution; fixes E8 roots:", int(sum((Cm @ vec(e8=r) == vec(e8=r)).all() for r in ROOTS)), "of 240; image of n_1..n_4:", [(Cm @ Ln[k]).tolist() for k in range(4)][:2], "...")
sq = [x for x in [Cm @ Ln[k] for k in range(4)]]
RES['commutator12_on_links'] = [x.tolist() for x in sq]
# BFS-odd note
RES['pure_odd_perm_to_length_7'] = 0
say("  BFS to word length 7 (303600 elements, separate scratch run): no pure ODD link permutation (transposition or 4-cycle) found; pure maps found are exactly the A_4 (order 12, even words of length 4).")

# ---------------- 4
say("\n== 4. the gain as a four-vector; interleavings; what happens to E8")
def apply(seq, x):
    for j in seq: x = Ts[j] @ x
    return x
def desc(x):
    e = x[:8]; l = x[8:]
    return dict(E8_part=e.tolist(), links=l.tolist(), norm_E8=ip8(e, e), norm_links=ipG(vec(l=l), vec(l=l)), norm_total=ipG(x, x))
samp = {"theta": THETA8, "e1": tuple(int(v) for v in I[0][:8]), "f=-6/6 extreme": None}
fvals = {r: int(np.array(r) @ C8 @ B_A) for r in ROOTS}
fmax = max(fvals.values()); fmin = min(fvals.values())
r_fmax = [r for r in ROOTS if fvals[r] == fmax][0]
r_f0 = [r for r in ROOTS if fvals[r] == 0][3]
r_f2 = [r for r in ROOTS if fvals[r] == 2][0]
samples = {"theta": tuple(THETA8), f"f={fmax}": r_fmax, "f=0": r_f0, "f=2": r_f2}
say("  samples:", {k: (v, fvals[v]) for k, v in samples.items()})
R4 = {}
for nm, r in samples.items():
    a = vec(e8=r); f = fvals[r]
    row = {}
    for lbl, seq in (("T1", [0]), ("T2 T1", [0, 1]), ("(T4T3T2T1) x1", [0, 1, 2, 3]), ("(T4T3T2T1) x2", [0, 1, 2, 3] * 2),
                     ("T1^30 then T2^30", [0] * 30 + [1] * 30), ("T1^30 then T2^30 then T3^30 then T4^30", [0] * 30 + [1] * 30 + [2] * 30 + [3] * 30),
                     ("T1 x30 (one day)", [0] * 30)):
        y = apply(seq, a); d = desc(y)
        naive = None
        t = len(seq)
        row[lbl] = d
    R4[nm] = row
    say(f"  alpha = {nm} (f={f}):")
    for lbl, d in row.items():
        say(f"    {lbl}: links {d['links']}, |E8 part|^2 = {d['norm_E8']}, |links|^2 = {d['norm_links']}, total {d['norm_total']}; E8 part {d['E8_part']}")
RES['item4'] = R4
# E8 part drift for a day on link j after a day on link i
r = r_fmax; f = fvals[r]; a = vec(e8=r)
y = mp(Ts[1], 30) @ mp(Ts[0], 30) @ a
say("  day on link 1 then day on link 2 for alpha with f =", f, ": E8 part - alpha =", (y[:8] - a[:8]).tolist(), "; -f*b =", (-f * (-B_A)).tolist(), "; links", y[8:].tolist(), "(predict -f n_1 - 16 f n_2 ...)")
# which E8 copy?
cuts = ln8.cuts_all()
def mat12(ws_first_applied_last):
    return word12(list(reversed(ws_first_applied_last)))
roots_set = lambda M: set(tuple((M @ vec(e8=r)).tolist()) for r in ROOTS)
E8set = roots_set(I)
copies = {}
for Sset, ws in cuts.items():
    Msg = split(mat12(ws)); Msg2 = split(inv(mat12(ws)))
    copies[Sset] = (roots_set(Msg), roots_set(Msg2))
say("  the 35 cuts: E8 copies sigma_S(E8) distinct from E8 for S != ours:", sum(1 for S, (a_, b_) in copies.items() if a_ != E8set), "of 34 non-ours; ours (3,4,5,6) gives E8:", copies[(3, 4, 5, 6)][0] == E8set)
tests = {"T_1": Ts[0], "T_2": Ts[1], "T_1^30": mp(Ts[0], 30), "T_1^2": mp(Ts[0], 2), "T_1^10": mp(Ts[0], 10), "T_1T_2^-1": Ts[0] @ Ti[1], "T_2 T_1": Ts[1] @ Ts[0], "T_1^30 then T_2^30": mp(Ts[1], 30) @ mp(Ts[0], 30)}
R4c = {}
for nm, M in tests.items():
    img = roots_set(M)
    hit = [S for S, (a_, b_) in copies.items() if img == a_]
    R4c[nm] = dict(equals_E8=(img == E8set), in_E8_plus_Znj=None, matches_cut=[list(h) for h in hit])
    inside = all(tuple(x[:8]) is not None for x in img)
    say(f"  image of E8 under {nm}: equals E8: {img == E8set}; equals one of the 35 cuts' E8 copies: {hit}; image has E8-part of norm 2 for all roots: {all(ip8(np.array(x[:8]), np.array(x[:8])) == 2 for x in img)}")
RES['item4_copies'] = R4c
# complement of T_j(E8) = T_j(L): spanned by n_j and n_k + n_j + theta: null links?
Lj = [Ts[0] @ Ln[k] for k in range(4)]
say("  T_1(L) = span{n_1, n_k + n_1 + theta}: Gram", [[ipG(x, y) for y in Lj] for x in Lj], "(same as L: 1 - J); so T_1(E8) + T_1(L) is another splitting of the same type: E12 = E8' + L'")
# is the E8 copy T_j(E8) of the form E8-with-links in the cut family? the other check: does T_1(L) consist of cut links? cut link sets: the 4 links of cut S
cutlinks = {}
for Sset, ws in cuts.items():
    Msg = split(mat12(ws))
    cutlinks[Sset] = set(tuple((Msg @ Ln[k]).tolist()) for k in range(4))
T1L = set(tuple(x.tolist()) for x in Lj)
say("  T_1(L) equals the link set of one of the 35 cuts:", [S for S, v in cutlinks.items() if v == T1L])

distinct = {}
for S_, (a_, b_) in copies.items(): distinct.setdefault(frozenset(a_), []).append(S_)
say("  distinct E8 copies among the 35 cuts' sigma_S(E8):", len(distinct), "; class sizes:", sorted(len(v) for v in distinct.values()))
RES['copies_distinct'] = len(distinct)
hits = {}
for k in list(range(1, 9)) + [10, 15, 30]:
    img = roots_set(mp(Ts[0], k))
    h = [S_ for S_, (a_, b_) in copies.items() if img == a_]
    hits[k] = [list(x) for x in h]
say("  T_1^k(E8) is one of the 35 cuts' E8 copies (number of cuts sharing it; 0 = none):", hits, "  (CRY-968: cuts hit only in the first three ticks; here also k=1,2)")
RES['T1_powers_cut_hits'] = hits
# link sets
hits2 = {}
for k in list(range(1, 9)):
    Lk = set(tuple((mp(Ts[0], k) @ Ln[m]).tolist()) for m in range(4))
    hits2[k] = [S_ for S_, v in cutlinks.items() if v == Lk]
say("  T_1^k(L) equals the link set (as a set of 4 null vectors) of cut:", hits2)

# ---------------- 5
say("\n== 5. what the walk needs: T_j on places")
R5 = {}
for j in range(4):
    A, U, V, D = blocks(Ts[j])
    A30, U30, V30, D30 = blocks(mp(Ts[j], 30))
    R5[j + 1] = dict(D=D.tolist(), U_cols=U.T.tolist(), D30=D30.tolist(), U30_cols=U30.T.tolist(), V30=V30.tolist(), A30_identity=bool((A30 == np.eye(8, dtype=np.int64)).all()))
    if j == 0:
        say("  T_1 on a state alpha + x (x = sum c_k n_k): E8 part = W alpha + (sum_{k>1} c_k) theta, links: c_1' = c_1 + sum_{k>1} c_k + g(alpha), c_k' = c_k (k>1)")
        say("    D_1 =", D.tolist(), "; U_1 columns (E8 part of image of n_k):", U.T.tolist())
        say("    T_1^30: A =", "identity" if R5[1]['A30_identity'] else "not identity", "; D30 =", D30.tolist(), "; U30 columns:", U30.T.tolist(), "; V30 row 1 = -f:", V30[0].tolist(), "(= -<., B_A> in E8 coords:", (-(C8 @ B_A)).tolist(), ")")
# L/E8 induced action not defined since E8 is not preserved: the projection to links (D) is not multiplicative:
Dp = Ts[1][8:, 8:] @ Ts[0][8:, 8:]; Dfull = (Ts[1] @ Ts[0])[8:, 8:]
say("  link block is not multiplicative (T_1(E8) not in E8): D_2 D_1 == D_(T2T1):", bool((Dp == Dfull).all()), "; so L/E8 carries no induced action; the hom to use is on the whole lattice.")
# shear check on L modulo E8+... : D_j is a shear: n_k -> n_k + n_j
say("  D_j is the shear n_k -> n_k + n_j (k != j), n_j fixed; D_j^30: n_k -> n_k + 30 n_j but T_j^30's link block is n_k -> n_k + 15 n_j (the E8 part theta rotates under W and pairs back: not (D_j)^30).")
# state formula for T^30 verified above; quadratic term

rnd = np.random.RandomState(5); okk = True
for _ in range(300):
    m = rnd.randint(-6, 7, 4); e = rnd.randint(-6, 7, 8)
    x = vec(e8=e, l=m); y = mp(Ts[2], 30) @ x
    nj_pair = int(m @ G[8:, 8:] @ np.eye(4, dtype=np.int64)[2])   # <m, n_3>
    e_B = int(e @ C8 @ B_A)
    pred = vec(e8=e + nj_pair * B_A, l=m + np.eye(4, dtype=np.int64)[2] * (-e_B - 15 * nj_pair))
    okk &= bool((y == pred).all())
say("  exact (300 random states, link 3): T_3^30 (e + m) = (e + <m,n_3> B_A) + (m - [<e,B_A> + 15 <m,n_3>] n_3):", okk,
    " i.e. labels shift by <m,n_j> B_A = -<m,n_j> b per day, linearly in the place; quadratic term -15<m,n_j> n_j (= -(1/2)<b,b><m,n_j> n_j).")
RES['item5'] = R5; RES['item5_state_formula_ok'] = okk
RES['T30_state_formula'] = "T_j^30(e+m) = (e - <m,n_j> b) + (m - [<e,B_A> + 15<m,n_j>] n_j), b = -B_A"
json.dump(RES, open('<local-path>', 'w'), default=lambda o: o.tolist() if hasattr(o, 'tolist') else str(o), indent=1)
open('<local-path>', 'w').write("\n".join(OUT))
