"""Run 1850: the dangling U(1) of every storey (fundamental coweight of the new node), E1..E16, and in the tick's chains.
Exact Fractions / sympy. Writes only inside sims/run1850."""
import sys, json, itertools, collections, io, contextlib
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import lib1829 as L9
import sympy as sp
from fractions import Fraction as F
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
def fs(v): return "(" + ", ".join(str(x) for x in v) + ")"
def cartan_E(n):
    Cm = sp.zeros(n, n)
    for i in range(n): Cm[i, i] = 2
    ed = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)] + [(m, m + 1) for m in range(8, 16)]
    for a, b in ed:
        if a <= n and b <= n: Cm[a - 1, b - 1] = Cm[b - 1, a - 1] = -1
    return Cm
def tofr(x): x = sp.Rational(x); return F(int(x.p), int(x.q))
CI = {n: cartan_E(n).inv() if cartan_E(n).det() != 0 else None for n in range(1, 17)}
def cow(n, node, N=None):
    """fundamental coweight of node (1-based) inside E_n, in simple-root coordinates (length n)"""
    return [tofr(CI[n][i, node - 1]) for i in range(n)]
def ipn(n, u, v):
    Cm = cartan_E(n)
    return sum(F(u[i]) * int(Cm[i, j]) * F(v[j]) for i in range(n) for j in range(n) if Cm[i, j] != 0)
def pad(v, m): return list(v) + [F(0)] * (m - len(v))
def hist(vals):
    c = collections.Counter(vals); return {str(k): c[k] for k in sorted(c)}
def lcm_den(v):
    from math import lcm
    r = 1
    for x in v: r = lcm(r, F(x).denominator)
    return r
def ip8f(u, v): return ip8([F(x) for x in u], [F(x) for x in v])
def Wapply(v): return [sum(F(int(W_MAT[i, j])) * F(v[j]) for j in range(8)) for i in range(8)]
THF = [F(int(x)) for x in THETA8]
BA = [F(int(x)) for x in B_A]
roots = [tuple(int(x) for x in r) for r in ROOTS]

# =============================================================== 1. storeys E1..E8
say("== 1. Storeys E1..E8 (Bourbaki order 1..8; storey n = first n nodes; CRY-026, Ground.lean)")
C8s = {n: cow(n, n) for n in range(1, 9)}
c = {n: pad(C8s[n], 8) for n in range(1, 9)}
om = {n: cow(8, n) for n in range(1, 9)}          # E8's own fundamental coweights
R1 = {}
for n in range(1, 9):
    v = c[n]
    assert all(ip8f(v, I8[i]) == (1 if i == n - 1 else 0) for i in range(n))
    nrm = ip8f(v, v)
    k = lcm_den(v)
    inE = [r for r in roots if all(x == 0 for x in r[n:])]
    chE = hist([ip8f(r, v) for r in roots if r in set(inE)])
    chAll = hist([ip8f(r, v) for r in roots])
    chOm = hist([ip8f(r, om[n]) for r in roots])
    R1[n] = dict(vec=[str(x) for x in v], norm=str(nrm), denom=k, ch_E_n=chE, ch_E8=chAll, ch_E8_coweight=chOm, omega_n_E8=[str(x) for x in om[n]],
                 omega_norm=str(ip8f(om[n], om[n])))
    say(f"E{n}: c_{n} = {fs(v)}; norm {nrm}; smallest integer multiple {k}; charges on roots of E{n} {chE}; on all 240 (pairing) {chAll}")
    say(f"     E8's own coweight omega_{n} = {fs(om[n])} norm {ip8f(om[n], om[n])}; charges (= coefficient of a_{n}) {chOm}")
RES['storeys'] = R1
assert c[8] == THF
g = [ip8f(Wapply(list(r)), THF) for r in roots]
Winv = np.rint(np.linalg.inv(W_MAT.astype(float))).astype(np.int64)
Winvth = [sum(F(int(Winv[i, j])) * THF[j] for j in range(8)) for i in range(8)]
gb = [ip8f(r, Winvth) for r in roots]
say("c_8 = theta (highest root) exactly:", c[8] == THF, "; charges -2..2 with multiplicities", hist([ip8f(r, THF) for r in roots]))
say("tick's bit g(alpha) = <W alpha, theta> == <alpha, W^-1 theta>:", g == gb, "; W^-1 theta =", fs(Winvth), "; W theta =", fs(Wapply(THF)), "(= -alpha_8:", Wapply(THF) == [F(-int(i == 7)) for i in range(8)], ")")
say("  gain histogram:", hist(g))
RES['bit'] = dict(g_eq=bool(g == gb), Winv_theta=[str(x) for x in Winvth], hist=hist(g))
# b = sum x_n c_n ; and in omegas
Mc = sp.Matrix([[sp.Rational(c[n][i].numerator, c[n][i].denominator) for n in range(1, 9)] for i in range(8)])
xb = Mc.LUsolve(sp.Matrix([int(x) for x in B_A]))
say("b_A = sum x_n c_n (storey U(1)s): x =", [str(x) for x in xb])
fb = [int(x) for x in (C8 @ B_A)]
say("b_A = sum <b,alpha_n> omega_n  with <b, alpha_n> =", fb, " (E8's own coweights)")
RES['b_in_storeys'] = dict(x_storey=[str(x) for x in xb], x_omega=fb)
# W action, pairing with b
say("-- <c_n, b_A>, W c_n, relation to c_m")
R1w = {}
for n in range(1, 9):
    Wc = Wapply(c[n]); pb = ip8f(c[n], BA)
    rel = [(m, s) for m in range(1, 9) for s in (1, -1) if Wc == [s * x for x in c[m]]]
    # is W c_n in the span of c_m's with small support? the part of W c_n along c_n
    R1w[n] = dict(pair_b=str(pb), Wc=[str(x) for x in Wc], equals=rel, norm_same=bool(ip8f(Wc, Wc) == ip8f(c[n], c[n])))
    say(f"c_{n}: <c_n,b_A> = {pb}; W c_{n} = {fs(Wc)}; equals +-c_m: {rel}; fixed: {Wc == c[n]}; <c_n, W c_n> = {ip8f(c[n], Wc)}")
RES['W_on_storeys'] = R1w
# W orbits of c_n among all c_m? (is any W^k c_n = +-c_m)
orb = {}
for n in range(1, 9):
    v = c[n]; hit = []
    for k in range(1, 31):
        v = Wapply(v)
        for m in range(1, 9):
            for s in (1, -1):
                if v == [s * x for x in c[m]]: hit.append((k, m, s))
    orb[n] = hit
say("W^k c_n = +-c_m for some k in 1..30:", orb)
RES['W_orbit_hits'] = {str(k): v for k, v in orb.items()}

# ---- old labels (reading B)
say("== 1b. In the old labels (CRY-213): Y, T3, colour wires alpha_1 alpha_3, B-L, generation vectors E_a of run 1829")
Yv, T3v, BLv = [tuple(F(x) for x in v) for v in (lh.Yv, lh.T3v, lh.BLv)]
N1v = tuple(F(int(i == 0)) for i in range(8)); N3v = tuple(F(int(i == 2)) for i in range(8))
al = lambda k: tuple(F(int(i == k - 1)) for i in range(8))
tau8 = L9.NS["tau8"]
FV = lambda t: tuple(F(v) for v in t)
E = {1: FV(tau8[1]), 2: FV(tau8[2]), 3: FV(tau8[3])}
sub = lambda u, v: tuple(a - b for a, b in zip(u, v))
E[0] = sub(E[1], al(6)); E[-1] = sub(E[0], al(5))
Qv = tuple(Yv[i] + T3v[i] for i in range(8))
chk = [ip8f(r, Qv) for r in roots]
say("Q = Y + T3 vs the tower's electric form:", [str(x) for x in Qv] == [str(x) for x in lh.Qv] or ip8f(lh.Qv, lh.Qv) == ip8f(Qv, Qv), "; |Y|^2", ip8f(Yv, Yv), "|T3|^2", ip8f(T3v, T3v), "|B-L|^2", ip8f(BLv, BLv), "|Q|^2", ip8f(Qv, Qv))
# orthogonality of Y, T3, colour, BL
say("<Y,T3>, <Y,N1>, <Y,N3>, <Y,N2>:", ip8f(Yv, T3v), ip8f(Yv, N1v), ip8f(Yv, N3v), ip8f(Yv, al(2)), "; <BL,Y>, <BL,T3>, <BL,N1>, <BL,N3>:", ip8f(BLv, Yv), ip8f(BLv, T3v), ip8f(BLv, N1v), ip8f(BLv, N3v))
# Y vs c_4
r4 = [Yv[i] / c[4][i] if c[4][i] != 0 else None for i in range(8)]
say("Y / c_4 componentwise:", [str(x) for x in r4], "; Y = lambda c_4?", len({x for x in r4 if x is not None}) == 1 and all(Yv[i] == 0 for i in range(8) if c[4][i] == 0))
RES['Y_vs_c4'] = [str(x) for x in r4]
basisB = [N1v, N3v, T3v, Yv, BLv, E[1], E[2], E[3]]
names_B = ["colour_a1(N1)", "colour_a3(N3)", "T3", "Y", "B-L", "E_1", "E_2", "E_3"]
MB = sp.Matrix([[sp.Rational(b[i].numerator, b[i].denominator) for b in basisB] for i in range(8)])
say("rank of {N1,N3,T3,Y,BL,E1,E2,E3}:", MB.rank())
basisB2 = [N1v, N3v, T3v, Yv, BLv, al(7), al(8), tuple(THF)]
MB2 = sp.Matrix([[sp.Rational(b[i].numerator, b[i].denominator) for b in basisB2] for i in range(8)])
say("rank of run 1829's basis {N1,N3,T3,Y,BL,a7,a8,theta}:", MB2.rank())
def solveB(v, M, names):
    sol = M.LUsolve(sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in v]))
    return {nm: str(sol[i]) for i, nm in enumerate(names) if sol[i] != 0}
# orthogonal pieces: Y, T3, colour plane, rest
def orthB(v):
    aY = ip8f(v, Yv) / ip8f(Yv, Yv); aT = ip8f(v, T3v) / ip8f(T3v, T3v)
    G = sp.Matrix([[ip8f(a, b) for b in (N1v, N3v)] for a in (N1v, N3v)]); G = G.applyfunc(lambda x: sp.Rational(x.numerator, x.denominator) if isinstance(x, F) else x)
    rhs = sp.Matrix([sp.Rational(ip8f(v, N1v).numerator, ip8f(v, N1v).denominator), sp.Rational(ip8f(v, N3v).numerator, ip8f(v, N3v).denominator)])
    s = G.LUsolve(rhs)
    col = [tofr(s[0]), tofr(s[1])]
    rest = [v[i] - aY * Yv[i] - aT * T3v[i] - col[0] * N1v[i] - col[1] * N3v[i] for i in range(8)]
    BLp = [BLv[i] - ip8f(BLv, Yv) / ip8f(Yv, Yv) * Yv[i] for i in range(8)]
    aB = ip8f(rest, BLp) / ip8f(BLp, BLp)
    rest2 = [rest[i] - aB * BLp[i] for i in range(8)]
    return dict(Y=str(aY), T3=str(aT), colour_N1_N3=[str(x) for x in col], BL=str(aB), room_rest_norm=str(ip8f(rest2, rest2)), room_norm=str(ip8f(rest, rest)),
                SMnorm=str(aY * aY * ip8f(Yv, Yv) + aT * aT * ip8f(T3v, T3v)), colour_norm=str(col[0] * ip8f(v, N1v) + col[1] * ip8f(v, N3v)))
R1b = {}
for n in range(1, 9):
    o = orthB(c[n]); R1b[n] = dict(orth=o, basisB=solveB(c[n], MB, names_B) if MB.rank() == 8 else None, basis1829=solveB(c[n], MB2, ["N1", "N3", "T3", "Y", "B-L", "a7", "a8", "theta"]))
    say(f"c_{n} = {o['Y']} Y + {o['T3']} T3 + {o['colour_N1_N3']}.(N1,N3) + {o['BL']} (B-L)_perp + room-rest (norm {o['room_rest_norm']}); room part norm {o['room_norm']}")
    say(f"     in run 1829 basis {R1b[n]['basis1829']}" + (f"; in {{..E1,E2,E3}} {R1b[n]['basisB']}" if R1b[n]['basisB'] else ""))
RES['storeys_old_labels'] = R1b
# ---- tick's frame (reading A)
say("== 1c. In the tick's frame (reading A, CRY-975/978; lib_batch9.load_reading_a)")
A = load_reading_a()
bA = list(A['b']); T3A = A['T3v']; YA = A['Yv']; col1, col2 = A['col_wires']; cturn = A['c_turn']
gam = tuple(F(int(x)) for x in (2, 3, 4, 6, 4, 3, 2, 1))
say("[gamma printed below]"); say("Y'v = b/6:", [str(x) for x in YA] == [str(F(int(x), 6)) for x in B_A], "; T3'v = gamma/2 or -gamma/2:", tuple(T3A) == tuple(g_ / 2 for g_ in gam) or tuple(T3A) == tuple(-g_ / 2 for g_ in gam), "|T3'|^2", ip8f(T3A, T3A), "|Y'|^2", ip8f(YA, YA))
say("orthogonality still/turning: <b,c'_a>:", [str(ip8f(B_A, cturn[a])) for a in range(5)], " ring vectors c'_a sum:", [str(sum(cturn[a][i] for a in range(5))) for i in range(8)][:3], "... rank of c':", L9.lh.rank_exact([tuple(x) for x in cturn]))
gam = tuple(2 * x for x in T3A)
say('gamma_A = 2 T3_A =', fs(gam), 'is a root:', ip8f(gam, gam) == 2 and tuple(int(x) for x in gam) in set(roots))
def proj(v, vecs):
    """orthogonal projection of v onto span(vecs); returns (coeffs on the vecs in that basis, norm of the projection)"""
    M = sp.Matrix([[sp.Rational(F(x).numerator, F(x).denominator) for x in vv] for vv in vecs])  # rows
    Gm = sp.Matrix(len(vecs), len(vecs), lambda i, j: sp.Rational(ip8f(vecs[i], vecs[j]).numerator, ip8f(vecs[i], vecs[j]).denominator))
    rhs = sp.Matrix([sp.Rational(ip8f(v, vv).numerator, ip8f(v, vv).denominator) for vv in vecs])
    s = Gm.LUsolve(rhs)
    p = [sum(tofr(s[i]) * F(vecs[i][k]) for i in range(len(vecs))) for k in range(8)]
    return [tofr(x) for x in s], ip8f(p, p)
colv = [tuple(col1), tuple(col2)]
turnv = [tuple(x) for x in cturn[:4]]
R1c = {}
for n in range(1, 9):
    v = c[n]
    sb, nb = proj(v, [tuple(F(int(x)) for x in B_A)]); sg, ng = proj(v, [tuple(gam)]); sc, ncol = proj(v, colv); st, nt = proj(v, turnv)
    tot = nb + ng + ncol + nt
    R1c[n] = dict(along_b=str(sb[0]), along_Yprime=str(sb[0] * 6), n_b=str(nb), along_gamma=str(sg[0]), n_gamma=str(ng), colour_coeffs=[str(x) for x in sc], n_colour=str(ncol), turning_coeffs=[str(x) for x in st], n_turn=str(nt), total=str(tot), norm=str(ip8f(v, v)))
    say(f"c_{n}: norm {ip8f(v, v)} = b-part {nb} + gamma-part {ng} + colour-plane part {ncol} + turning-five part {nt} (sum {tot}); along b: {sb[0]} b = {sb[0] * 6} Y'v")
RES['storeys_tick_frame'] = R1c
# =============================================================== 2. E9, E10
say("== 2. E9 and E10")
C9 = cartan_E(9)
delta = [int(x) for x in THETA8] + [1]
say("E9: det Cartan =", C9.det(), "; delta = theta + alpha_9 pairs with alpha_1..alpha_9:", [ipn(9, delta, [int(i == j) for i in range(9)]) for j in range(9)], "; <delta,delta> =", ipn(9, delta, delta))
c9in10 = cow(10, 9)
c10in10 = cow(10, 10)
say("E10: det Cartan =", cartan_E(10).det(), "(unimodular); coweight of node 9 in E10 =", fs(c9in10), "norm", ipn(10, c9in10, c9in10), "; coweight of node 10 =", fs(c10in10), "norm", ipn(10, c10in10, c10in10))
# the links
def link(j, n):  # n_j in E_n coordinates
    v = [-int(x) for x in THETA8] + [0] * (n - 8)
    for t in range(9, 9 + j): v[t - 1] -= 1
    return [F(x) for x in v]
def Nlink(k, n): return [sum(link(j, n)[i] for j in range(1, k + 1)) for i in range(n)]
n1 = link(1, 10); n2 = link(2, 10)
say("n_1 = -delta:", [int(x) for x in n1] == [-x for x in delta] + [0], "; c(9 in E10) = n_1 + n_2:", [a + b for a, b in zip(n1, n2)] == c9in10, "; <c, delta>:", ipn(10, c9in10, delta + [0]))
RES['E9'] = dict(det=int(C9.det()), delta_pairings=[int(ipn(9, delta, [int(i == j) for i in range(9)])) for j in range(9)],
                 level_vector_E10=[str(x) for x in c9in10], level_norm=str(ipn(10, c9in10, c9in10)), eq_n1_plus_n2=bool([a + b for a, b in zip(n1, n2)] == c9in10),
                 cow10_in10=[str(x) for x in c10in10], cow10_norm=str(ipn(10, c10in10, c10in10)))
# level of the affine roots: check <x, c9in10> = coefficient of delta for alpha + n delta (all E9 roots of height <= something): linear: levels of simple roots
say("level of simple roots of E9 read by the E10 vector:", [str(ipn(10, c9in10, [int(i == j) for i in range(10)])) for j in range(9)], "(alpha_9 = delta - theta has level 1, E8's have 0)")
# dual basis of links
say("== 2b. dual basis of the k links: G = I - J (diag 0, off-diag -1); n_j^* = n_j - N/(k-1)")
R2 = {}
for k in range(2, 9):
    Gk = sp.Matrix(k, k, lambda i, j: 0 if i == j else -1)
    Gi = Gk.inv()
    nrm_ = tofr(Gi[0, 0]); s_all = tofr(sum(Gi))
    R2[k] = dict(norm_dual=str(nrm_), sum_norm=str(s_all), integral_in_L=bool(k == 2), formula_ok=bool(all(Gi[i, j] == (1 if i == j else 0) - sp.Rational(1, k - 1) for i in range(k) for j in range(k))))
    say(f"k={k}: n_j^* = n_j - N/{k-1}; norm {nrm_} ({'null' if nrm_ == 0 else 'space-like' if nrm_ > 0 else 'time-like'}); sum_j n_j^* = -N/{k-1}, norm {s_all}; in L_k itself: {k == 2}; formula ok {R2[k]['formula_ok']}")
RES['dual_links'] = R2
# =============================================================== 3. E10..E16
say("== 3. The new node's coweight in E_(8+k), in the basis (E8, links), against the dual n_k^*")
R3 = {}
for k in range(2, 9):
    n = 8 + k
    cn = cow(n, n)
    Bm = sp.Matrix([[int(1 if i == j else 0) for j in range(n)] for i in range(8)] + [[sp.Rational(x.numerator, x.denominator) for x in link(j, n)] for j in range(1, k + 1)])
    u = sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in cn]).T * Bm.inv()
    u = [tofr(x) for x in u]
    E8part, linkpart = u[:8], u[8:]
    nrm_ = ipn(n, cn, cn)
    nk_star = [F(0)] * k
    # dual n_k^* = n_k - N/(k-1): link coords
    dual = [(F(1) if j == k - 1 else F(0)) - F(1, k - 1) for j in range(k)]
    sgn = -1  # claim: coweight = - n_k^*
    ok = linkpart == [sgn * x for x in dual]
    # pairings with the links
    pl = [ipn(n, cn, link(j, n)) for j in range(1, k + 1)]
    # time-like / space-like
    kind = 'null' if nrm_ == 0 else ('space-like' if nrm_ > 0 else 'time-like')
    # in the lattice?
    inlat = all(x.denominator == 1 for x in cn)
    # other storey coweights: node 8+j in E_n for j<k restricted?
    R3[k] = dict(n=n, cow=[str(x) for x in cn], E8part=[str(x) for x in E8part], linkpart=[str(x) for x in linkpart], norm=str(nrm_), kind=kind, eq_minus_dual_last=bool(ok), pair_links=[str(x) for x in pl], integral=bool(inlat), det=int(cartan_E(n).det()))
    say(f"E{n} (k={k}): coweight of node {n} = {fs(cn)}; E8 part {fs(E8part)}; link coefficients {fs(linkpart)}; norm {nrm_} ({kind}); = -n_k^* exactly: {ok}; pairings with n_1..n_k {fs(pl)}; in the lattice: {inlat}; det Cartan {cartan_E(n).det()}")
RES['storey_cow_above'] = R3
# nested vs democratic: n_k^{*(k)} (in L_k) vs n_k^{*(k+1)} etc
say("-- nested: c(E_{8+k}) = -n_k^{*(k)}; in L_{k+1} the last storey's is -n_{k+1}^{*(k+1)}; the previous storey's c(E_{8+k}) as a vector of L_{k+1}: ")
for k in range(2, 8):
    # -n_k^{*(k)} = -(n_k - N_k/(k-1)) as vector in L_{k+1}; its pairing with n_{k+1}
    nn = 8 + k + 1
    v = [-(l) for l in [link(k, nn)[i] - Nlink(k, nn)[i] / (k - 1) for i in range(nn)]]
    pk1 = ipn(nn, v, link(k + 1, nn))
    # difference with -n_k^{*(k+1)}
    d2 = [-(link(k, nn)[i] - Nlink(k + 1, nn)[i] / k) for i in range(nn)]
    diff = [v[i] - d2[i] for i in range(nn)]
    say(f"k={k}: c_(E_{8+k}) seen in L_{k+1}: norm {ipn(nn, v, v)}, pairs {pk1} with n_{k+1}; minus the democratic -n_k^*(k+1): difference norm {ipn(nn, diff, diff)}, difference = (1/{k*(k-1)}) (N_{k+1} - {k+1} n_{k+1}-ish)?")
# =============================================================== 4. sums, Weyl vectors
say("== 4. Sums: E8 rho^vee; sum of storey c_n; Weyl vectors of E_(8+k) in the split basis")
rho8 = [sum(om[n][i] for n in range(1, 9)) for i in range(8)]
say("sum of E8's coweights = rho^vee:", fs(rho8), "norm", ip8f(rho8, rho8), "; charges = heights:", all(ip8f(r, rho8) == sum(r) for r in roots))
csum = [sum(c[n][i] for n in range(1, 9)) for i in range(8)]
say("sum of the storey c_n (intrinsic):", fs(csum), "norm", ip8f(csum, csum), "; charges on roots (hist):", hist([ip8f(r, csum) for r in roots]))
RES['sums_E8'] = dict(rho=[str(x) for x in rho8], rho_norm=str(ip8f(rho8, rho8)), csum=[str(x) for x in csum], csum_norm=str(ip8f(csum, csum)))
R4 = {}
for k in range(1, 9):
    n = 8 + k
    if cartan_E(n).det() == 0: continue
    rho = [tofr(sum(CI[n][i, j] for j in range(n))) for i in range(n)]
    Bm = sp.Matrix([[int(1 if i == j else 0) for j in range(n)] for i in range(8)] + [[sp.Rational(x.numerator, x.denominator) for x in link(j, n)] for j in range(1, k + 1)])
    uu = [tofr(x) for x in sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in rho]).T * Bm.inv()]
    ph = ipn(n, rho, rho)
    # symmetric part: E8 part rho8, link part t N
    # u_k = (k-1) theta + 2 N_k
    uk = [(k - 1) * F(int(THETA8[i])) if i < 8 else F(0) for i in range(n)]
    uk = [uk[i] + 2 * Nlink(k, n)[i] for i in range(n)]
    # Weyl vector in terms: E8 part, link part
    sym_t = (F(29) + F(k + 1, 2)) / (k - 1) if k > 1 else None
    R4[k] = dict(n=n, rho_E8part=[str(x) for x in uu[:8]], rho_linkpart=[str(x) for x in uu[8:]], norm=str(ph), E8_part_is_rho_vee=bool(uu[:8] == rho8), sym_t=str(sym_t) if sym_t is not None else None)
    say(f"E{n}: Weyl vector rho: E8 part = rho_E8 ({uu[:8] == rho8}); link coefficients {fs(uu[8:])}; norm {ph}")
    if k > 1:
        # S_k-average of the link part is t N_k ; norm of rho_E8 + tN
        t = sym_t; nsym = F(620) + t * t * ipn(n, Nlink(k, n), Nlink(k, n))
        # compare with u: sym part rho_E8 + t N vs u_k, <u_k,rho>
        say(f"      S_k-symmetrised: rho_E8 + t N_k with t = {t}; norm {nsym}; <rho, u_k> = {ipn(n, rho, uk)}; <rho, N_k> = {ipn(n, rho, Nlink(k, n))}; <rho,theta> = {ipn(n, rho, [F(int(x)) for x in THETA8] + [F(0)] * k)}")
RES['weyl_vectors'] = R4
# =============================================================== 5. chains
say("== 5. U(1)s in other chains")
R5 = {}
for k in range(1, 9):
    n = 8 + k
    # complement of E7 (nodes 1..7) + tail (nodes 9..n): coweight of node 8 in E_n if non-degenerate
    if cartan_E(n).det() == 0:
        # E9: complement of E7 + A1(node 9)?: in degenerate lattice: vector orthogonal to nodes 1..7 and 9
        R5[k] = dict(note='E9 degenerate: the Cartan matrix is singular; the complement of E7 + A1 is the plane (alpha_8, delta)')
        say(f"E{n}: Cartan singular; complement of E7 and the tail node 9 is spanned by alpha_8 and delta (rank 2 with a null direction)")
        continue
    cw8 = cow(n, 8)
    uk = [F(0)] * n
    for i in range(8): uk[i] = (k - 1) * F(int(THETA8[i]))
    Nl = Nlink(k, n)
    uk = [uk[i] + 2 * Nl[i] for i in range(n)]
    lam = None
    ratios = {uk[i] / cw8[i] for i in range(n) if cw8[i] != 0}
    ok0 = all(uk[i] == 0 for i in range(n) if cw8[i] == 0)
    R5[k] = dict(n=n, cow8=[str(x) for x in cw8], norm=str(ipn(n, cw8, cw8)), u_over_cw8=[str(x) for x in ratios], proportional=bool(len(ratios) == 1 and ok0), norm_u=str(ipn(n, uk, uk)))
    say(f"E{n}: U(1) orthogonal to E7 and the tail A{k} = coweight of node 8: norm {ipn(n, cw8, cw8)}; u_k = {list(ratios)} x it: proportional {len(ratios) == 1 and ok0}; norm u_k = {ipn(n, uk, uk)}")
RES['E7_tail_U1'] = R5
# the tick's chain
rf = [r for r in roots if ip8f(r, BA) == 0]
say("roots with <alpha,b> = 0:", len(rf), "(= 2 + 6 + 20 : A1 x A2 x A4);", "rank of their span:", L9.lh.rank_exact([tuple(F(x) for x in r) for r in rf]), "; b pairs 0 with all of them; |b|^2 =", ip8f(BA, BA))
# W acts on b: fixed; eigenspace dims
# index checks
say("indices: det(E7) x det(A1) / det(E8) = 2*2/1 -> index", 2, "; A7 x A1: 8*2 -> 4; A4 x A4: 5*5 -> 5;  A1 x A2 x A4 (rank 7): 2*3*5 = 30 = |b|^2: the sublattice they span (rank 7) and Z b have glue giving index 1 over E8: ", "30 x 30 /1 -> 30 = index^2? (indices: sqrt(2*3*5*30)=30)")
RES['tick_chain'] = dict(roots_f0=len(rf), b_norm=str(ip8f(BA, BA)), det_product=2 * 3 * 5)
# SU(5) chains: reading B: A4 = nodes 1..4 => A2(1,3) x A1(2) x U(1): the U(1) is c_4; reading A: still A4 ... U(1) = b
still = [tuple(x) for x in A['c_still'][:5]]
colroots = [tuple(sub_ for sub_ in [a - b for a, b in zip(still[i], still[j])]) for i in range(3) for j in range(3) if i != j]
Y1 = [ip8f(cc, BA) for cc in colroots]
say("reading A: still A4 roots c_i - c_j: <colour roots, b> =", set(Y1), "; <gamma, b> =", ip8f(gam, BA), "; so b is the U(1) of A2 x A1 inside the still A4 (the hypercharge Y' = b/6): fixed by the 3-clock and the 2-clock, the day's reading f = <., b>")
# reading B: hypercharge direction in A4(1,2,3,4) is c_4: check <c_4,a1>=<c_4,a2>=<c_4,a3>=0
say("reading B: A4 on nodes 1,2,3,4 contains A2(1,3) x A1(2); U(1) left = c_4:", [ip8f(c[4], I8[i]) for i in range(4)], "; Y = lambda c_4 with lambda =", r4[0], r4[1], r4[2], r4[3])
json.dump(RES, open('<local-path>', 'w'), indent=1, default=str)
open('<local-path>', 'w').write("\n".join(OUT))

# =============================================================== extra checks
say("== 6. extras")
G = [[ip8f(c[m], c[n]) for n in range(1, 9)] for m in range(1, 9)]
say("Gram of the eight storey U(1)s c_1..c_8: diagonal", [str(G[i][i]) for i in range(8)], "; all off-diagonal zero:", all(G[i][j] == 0 for i in range(8) for j in range(8) if i != j), "(c_m is orthogonal to alpha_1..alpha_(m-1), which span c_n for n<m)")
say("diagonal = (C_n^-1)_nn; for n >= 4 it is (10-n)/(9-n):", [str(G[n-1][n-1]) for n in range(4, 9)], [str(F(10 - n, 9 - n)) for n in range(4, 9)])
RES['gram_storeys'] = dict(diag=[str(G[i][i]) for i in range(8)], orthogonal=bool(all(G[i][j] == 0 for i in range(8) for j in range(8) if i != j)))
# periods of orbits under W
per = {}
for n in range(1, 9):
    v = c[n]
    for k in range(1, 61):
        v = Wapply(v)
        if v == c[n]: per[n] = k; break
say("period of c_n under W (smallest k with W^k c_n = c_n):", per, "; so c_1, c_3 are fixed by W^15 = s_gamma, c_2 by W^10, the rest only by W^30 = 1; none by W")
RES['W_period'] = per
# W and its eigen-pieces of each c_n: already in 1c. total check
say("tick-frame split sums equal the norms:", all(R1c[n]['total'] == R1c[n]['norm'] for n in range(1, 9)))
# charges of c_5..c_8 on the old sixteens (copies 1..4) and the colour/weak content
Rcop = {}
for k in (1, 2, 3, 4):
    row = {}
    for n in range(1, 9):
        row[n] = sorted({str(ip8f(r, c[n])) for r in lh.COPIES[k]})
    Rcop[k] = row
    say(f"copy {k} ({len(lh.COPIES[k])} roots): charges of c_5, c_6, c_7, c_8:", {n: row[n] for n in (5, 6, 7, 8)})
RES['copy_charges'] = {str(k): {str(n): v for n, v in row.items()} for k, row in Rcop.items()}
# copy part g_a = E_a - (T3 - Y)/2 - BL/4: norms, mutual products, product with c_n
gcp = {a: tuple(E[a][i] - (T3v[i] - Yv[i]) / 2 - BLv[i] / 4 for i in range(8)) for a in (1, 2, 3)}
say("g_a = E_a - (T3 - Y)/2 - B-L/4: Gram", {f"{a}{b}": str(ip8f(gcp[a], gcp[b])) for a in (1, 2, 3) for b in (1, 2, 3) if a <= b}, "; <g_a, c_5>:", [str(ip8f(gcp[a], c[5])) for a in (1, 2, 3)], "; <g_a, Y>, <g_a,T3>:", [(str(ip8f(gcp[a], Yv)), str(ip8f(gcp[a], T3v))) for a in (1, 2, 3)])
say("c_6 = (4/3) g_1:", [c[6][i] for i in range(8)] == [F(4, 3) * gcp[1][i] for i in range(8)], "; c_7 = g_1/2 + 3 g_2/2:", c[7] == [gcp[1][i] / 2 + 3 * gcp[2][i] / 2 for i in range(8)], "; c_8 = g_1 + g_2 + 2 g_3:", c[8] == [gcp[1][i] + gcp[2][i] + 2 * gcp[3][i] for i in range(8)])
# c_5 against 5(B-L) - 4Y
X5 = [5 * BLv[i] - 4 * Yv[i] for i in range(8)]
rr_ = {c[5][i] / X5[i] for i in range(8) if X5[i] != 0}
say("c_5 / (5(B-L) - 4Y):", [str(x) for x in rr_], "; |X|^2 =", ip8f(X5, X5), "; c_5 = -(1/4)(5(B-L) - 4Y)")
RES['old_label_reading'] = dict(c5_over_X=[str(x) for x in rr_], c6_g1=bool([c[6][i] for i in range(8)] == [F(4, 3) * gcp[1][i] for i in range(8)]))
# the sum of the dangling U(1)s up the tower: sum of storey c_n for n<=8 plus c_(8+k) = -n_k^*(k) for k=2..K (E9 contributes none), in basis (E8 | links)
say("== 6b. the whole stack of storey U(1)s up to E16 as vectors of (E8 | L_8); sum and norm")
tot_E8 = [sum(c[n][i] for n in range(1, 9)) for i in range(8)]
for K in range(2, 9):
    link_part = [F(0)] * 8
    for k in range(2, K + 1):
        d = [(F(1) if j == k - 1 else F(0)) - F(1, k - 1) for j in range(k)]
        for j in range(k): link_part[j] += -d[j]
    # norm of link part with G = I - J scaled (n_i.n_j = -1)
    nl = sum(link_part[i] * link_part[j] * (0 if i == j else -1) for i in range(8) for j in range(8))
    say(f"sum over storeys E1..E8, E10..E{8+K}: E8 part norm {ip8f(tot_E8, tot_E8)}, link part {fs(link_part[:K])} norm {nl}")
# u_k/(k-1) = theta - 2 sum n_j^*  : theta + 2 sum_j (-n_j^*)
okk = True
for k in range(2, 9):
    n = 8 + k
    cw8 = cow(n, 8)
    Nl = Nlink(k, n)
    cand = [F(int(THETA8[i])) if i < 8 else F(0) for i in range(n)]
    cand = [cand[i] + 2 * Nl[i] / (k - 1) for i in range(n)]
    okk = okk and (cand == cw8)
say("coweight of node 8 in E_(8+k) (= the U(1) orthogonal to E7 and the tail A_k) = theta + 2N/(k-1) = theta - 2 sum_j n_j^* = c_8 + 2 sum_j (democratic U(1)s), k = 2..8:", okk)
RES['u_decomp'] = bool(okk)
# the E10 U(1) is delta
d10 = cow(10, 10)
say("E10's storey U(1) = coweight of node 10 = -delta (null):", d10 == [-F(x) for x in delta + [0]], "; and E9's level vector in E10 (node 9) =", fs(c9in10), "= n_1 + n_2 (norm -2); delta pairs 1 with it")
# Weyl vector link part staircase
for k in (2, 4, 8):
    n = 8 + k; rho = [tofr(sum(CI[n][i, j] for j in range(n))) for i in range(n)]
    say(f"E{n}: <rho, n_j> =", [str(ipn(n, rho, link(j, n))) for j in range(1, k + 1)], "(= -(29 + j): rho, a staircase, is not S_k-symmetric)")

ok9 = {}
for k in range(2, 9):
    n = 8 + k
    c9 = cow(n, 9); Nl = Nlink(k, n)
    ok9[k] = (c9 == [x / (k - 1) for x in Nl], str(ipn(n, c9, c9)))
say("coweight of node 9 (the frame number / level functional) in E_(8+k) == N_k/(k-1) = -sum_j n_j^* (S_k-symmetric, time-like), norm -k/(k-1):", ok9)
RES['node9_cow'] = {str(k): v for k, v in ok9.items()}
# E8 chains
say("E8 > E7 x A1 (theta): the A1 is spanned by theta = c_8: the top storey's U(1) is the Cartan of an SU(2), enhanced (norm 2 = a root): the only storey whose U(1) is a root; E7's c_7 has norm 3/2 (not a root): E7 > E6 x U(1) not enhanced. The other storeys' c_n are not roots; E4's c_4 (norm 6/5) is the A4's weight.")
json.dump(RES, open('<local-path>', 'w'), indent=1, default=str)
open('<local-path>', 'w').write("\n".join(OUT))
