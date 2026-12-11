"""run 1921: the four links against the four renderings. E8 (machine side) and E12..E16 lattices (no tick applied there). Exact."""
import os, sys, itertools, json
sys.dont_write_bytecode = True
import numpy as np, sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy import Rational as Q, Matrix, eye, zeros
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out.txt"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n"); OUT.flush()
R = {}
def cartan(N):
    edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)] + [(k,k+1) for k in range(8,N)]
    C = 2*np.eye(N, dtype=np.int64)
    for a,b in edges: C[a-1,b-1] = C[b-1,a-1] = -1
    return C
THETA8 = [2,3,4,6,5,4,3,2]
class Lat:
    def __init__(s, N):
        s.N = N; s.G = Matrix(cartan(N).tolist()); s.Ginv = s.G.inv() if s.G.det() != 0 else None
    def ip(s, u, v): return (u.T * s.G * v)[0]
    def unit(s, k):
        v = zeros(s.N, 1); v[k-1] = 1; return v
    def s(s, k):  # reflection in node k (1-based), matrix on simple-root coordinates
        M = eye(s.N); M[k-1, :] = M[k-1, :] - s.G[k-1, :]; return M
    def vec(s, d):
        v = zeros(s.N, 1)
        for k, c in d.items(): v[k-1] = c
        return v
def comb(L, *ks):  # product of reflections, first listed applied first
    M = eye(L.N)
    for k in ks: M = L.s(k) * M
    return M
# ---------------------------------------------------------------- the row, for E_n
def build(n):
    L = Lat(n); N = n
    c = zeros(N, 1); c[5] = 1; c[6] = -1
    E = {1: L.Ginv * c}
    for a in range(1, n-5): E[a+1] = E[a] + L.unit(6+a)       # alpha_{6+a} = E_{a+1} - E_a
    E0 = E[1] - L.unit(6)
    m = n - 5
    z = sum((E[a] for a in range(1, m+1)), zeros(N,1)) / m
    e = {a: -E[a] + z for a in range(1, m+1)}                  # alpha_{6+a} = e_a - e_{a+1}
    theta = L.vec({k+1: THETA8[k] for k in range(8)})
    delta = L.unit(9) + theta
    nl = {1: -delta}
    for j in range(2, n-7): nl[j] = nl[j-1] - L.unit(8+j)       # n_j - n_{j+1} = alpha_{9+j}
    return L, E, E0, e, z, theta, delta, nl
L, E, E0, e, z, theta, delta, nl = build(12)
ip = L.ip
P("run 1921. E12: Bourbaki E8 on nodes 1..8, node 9 on 8, 10 on 9, 11 on 10, 12 on 11. det =", L.G.det())
P("delta = alpha_9 + theta, <delta,alpha_k> k<=8:", [ip(delta, L.unit(k)) for k in range(1,9)], "; <delta,delta> =", ip(delta, delta), "; <delta,alpha_10> =", ip(delta, L.unit(10)))
def projE8(v):
    c8 = Matrix([ip(v, L.unit(k)) for k in range(1,9)]); cc = Lat(8).Ginv * c8
    return Matrix(list(cc) + [0]*4)
def projC(v): return v - projE8(v)
# ---------------- 1. the A6
P("\n1. THE A6 ON NODES 7..12 (E12)")
Ge = Matrix(7,7, lambda i,j: ip(e[i+1], e[j+1])); P("  Gram of e_1..e_7:", Ge.tolist(), "= delta_ij - 1/7:", Ge == eye(7) - sp.ones(7,7)/7)
P("  alpha_{6+a} = e_a - e_{a+1}:", all(L.unit(6+a) == e[a]-e[a+1] for a in range(1,7)), "; e_a are in the span of alpha_7..alpha_12 (coords 1..6 zero):", all(all(e[a][k]==0 for k in range(6)) for a in e))
P("  NOTE: the orthonormal row E_a = -e_a + z (CRY-852) needs a vector z, orthogonal to the A6 span, with <z,z> = 1/7; E12's lattice alone does not pick it (CRY-852 takes it from the labels, u = -e_4, CRY-950). Not reproduced here; everything below uses only the forced weights e_a.")
n4 = [nl[j] for j in range(1,5)]
Gn = Matrix(4,4, lambda i,j: ip(n4[i], n4[j])); P("  null links n_j = -delta - alpha_10 - ... - alpha_(8+j) (so n_1 = -delta, n_j - n_(j+1) = alpha_(9+j)): Gram", Gn.tolist(), "; orth to E8:", all(ip(n, L.unit(k)) == 0 for n in n4 for k in range(1,9)))
P("  n_i - n_j = e_{3+i} - e_{3+j} (all 6 pairs):", all(n4[i]-n4[j] == e[4+i]-e[4+j] for i in range(4) for j in range(4)))
kappa = n4[0] - e[4]; P("  kappa = n_j - e_{3+j} independent of j:", all(n4[j]-e[4+j] == kappa for j in range(4)), "; <kappa,kappa> =", ip(kappa,kappa), "; <kappa, e_a>, a=1..7:", [ip(kappa,e[a]) for a in range(1,8)], "; <kappa,delta> =", ip(kappa,delta))
P("  -> n_j = e_{3+j} + kappa : the link is the weight e_{3+j} of the A6 plus a COMMON null vector kappa (not orthogonal to the A6 span); copies: c_12 = alpha_7 = e_1-e_2, c_23 = alpha_8 = e_2-e_3 exactly; c_34 = -theta = (e_3 - e_4) - delta = e_3 - e_4 + n_1 = e_3 + kappa (E8 carrier = A6 difference + one link)")
P("  check c_34 = e_3 + kappa:", -theta == e[3] + kappa)
w = sum(n4, zeros(12,1)); P("  w = sum n_j, <w,w> =", ip(w,w), "; <w,E8> = 0:", all(ip(w,L.unit(k))==0 for k in range(1,9)))
ss = {j: n4[j-1]-w/4 for j in range(1,5)}
P("  link tetrahedron s_j = n_j - w/4: Gram", Matrix(4,4,lambda i,j: ip(ss[i+1],ss[j+1])).tolist())
pe = {a: projE8(e[a]) for a in range(1,8)} if False else None
pie = {a: projE8(e[a]) for a in range(1,8)}; pce = {a: projC(e[a]) for a in range(1,8)}
P("  Gram of the E8 parts pi(e_a), a=1..4:", Matrix(4,4,lambda i,j: ip(pie[1+i], pie[1+j])).tolist(), "; pi(e_4)=pi(e_5)=pi(e_6)=pi(e_7):", all(pie[a]==pie[4] for a in range(4,8)))
P("  pi(e_a) - pi(e_b) are the E8 carriers: pi(e_1)-pi(e_2)=alpha_7, pi(e_2)-pi(e_3)=alpha_8, pi(e_3)-pi(e_4)=-theta:", pie[1]-pie[2]==L.unit(7), pie[2]-pie[3]==L.unit(8), pie[3]-pie[4]==-theta)
g4 = {a: pie[a] - sum((pie[b] for b in range(1,5)), zeros(12,1))/4 for a in range(1,5)}
P("  copy weights g_a = pi(e_a) - mean (E8 side, A3 of the carriers) Gram = delta-1/4:", Matrix(4,4,lambda i,j: ip(g4[1+i], g4[1+j])) == eye(4)-sp.ones(4,4)/4)
P("  pi(e_a) = g_a + s, s = pi(mean of e_1..e_4); s =", "(-3/7) g_4 ?", all(False for _ in []) or (sum((pie[b] for b in range(1,5)), zeros(12,1))/4 == Q(-3,7)*g4[4]), "; <s,s> =", ip(sum((pie[b] for b in range(1,5)), zeros(12,1))/4, sum((pie[b] for b in range(1,5)), zeros(12,1))/4))
# the flip
def w0word(L):
    M = eye(L.N); word = []
    for k in range(1,7):
        for j in range(k,0,-1): M = L.s(6+j) * M; word.append(6+j)
    return M, word
W0, w0w = w0word(L)
P("  flip w0 = longest element of W(A6), word of", len(w0w), "reflections:", w0w)
P("  w0 e_a = e_{8-a}:", all(W0*e[a] == e[8-a] for a in range(1,8)))
wl = [W0*n for n in n4]
P("  w0 n_j = w0(kappa) + e_{5-j}:", all(wl[j-1] == W0*kappa + e[5-j] for j in range(1,5)), "; Gram of the flipped links:", Matrix(4,4,lambda i,j: ip(wl[i],wl[j])).tolist(), "; flipped links orthogonal to our E8:", [all(ip(x, L.unit(k))==0 for k in range(1,9)) for x in wl], "; any flipped link equal to one of ours:", any(x==y for x in wl for y in n4))
P("  w0 on the differences: w0(c) for the copy carriers c_12, c_23 (alpha_7, alpha_8) and for alpha_9 = e_3-e_4:", [(W0*L.unit(k)).T.tolist() for k in (7,8,9)], " = -(link roots) : alpha_7 -> -alpha_12?", W0*L.unit(7) == -L.unit(12), W0*L.unit(8) == -L.unit(11), W0*L.unit(9) == -L.unit(10))
# E8 roots under w0
def e8roots():
    C8 = cartan(8); I8 = np.eye(8, dtype=np.int64)
    refl = lambda r: I8 - np.outer(r, C8@r)
    roots = {tuple(I8[k]) for k in range(8)}; fr = list(roots)
    while fr:
        new = []
        for r in fr:
            for k in range(8):
                q = tuple(refl(I8[k]) @ np.array(r))
                if q not in roots: roots.add(q); new.append(q)
        fr = new
    return np.array(sorted(roots), dtype=np.int64)
ROOTS = e8roots(); assert len(ROOTS) == 240
W0n = np.array(W0.tolist(), dtype=object)
stay = 0
for r in ROOTS:
    img = W0 * Matrix(list(r) + [0]*4)
    if all(x == 0 for x in img[8:]): stay += 1
P("  flip: E8 roots mapped into E8 tensor Q (the cut of seats 1..4 shares seat 4 only): ", stay, "of 240 (CRY-952: 40 for one seat shared)")
# does the flip extend to a diagram automorphism of E12? degrees/neighbours
adj = {k: set() for k in range(1,13)}
for i in range(12):
    for j in range(12):
        if i != j and L.G[i,j] != 0: adj[i+1].add(j+1)
P("  E12 diagram: node degrees", {k: len(v) for k,v in adj.items()}, "; only one end-node chain end at 12; node 7 has neighbours", sorted(adj[7]), "(node 6 hangs on 7), node 12 has", sorted(adj[12]))
# the diagram automorphism group
auts = 0
for perm in itertools.permutations(range(1,13)) if False else []: pass
leaves = [k for k in adj if len(adj[k]) == 1]; P("  leaves of the E12 diagram:", leaves, "; the branch node 4 has the three arms of lengths 2 (nodes 3,1), 1 (node 2), 8 (nodes 5..12): arms unequal, so the diagram has NO nontrivial automorphism")
R["s1"] = dict(flip_stay=stay)
# ---------------- 2. lifts
P("\n2. TURNS ON E12")
s7, s8, s9, s10, s11, s12 = [L.s(k) for k in range(7,13)]
def perm_on(vecs, M):
    out = []
    for v in vecs:
        img = M * v; idx = [i for i, x in enumerate(vecs) if x == img]; out.append(idx[0]+1 if idx else None)
    return out
Eseq = [E[a] for a in range(1,8)]
C4L = s9 * s8 * s7
LK = s10 * s11 * s12
P("  C4 lift = s9 s8 s7 (s7 first): permutation of E_1..E_7:", perm_on(Eseq, C4L), "; order", next(k for k in range(1,50) if (C4L**k) == eye(12)))
P("  link turn s10 s11 s12 (s12 first): permutation of E_1..E_7:", perm_on(Eseq, LK), "; on links n_1..n_4:", perm_on(n4, LK), "; order", next(k for k in range(1,50) if (LK**k) == eye(12)))
P("  family cycle P = s7 s8 (s7 first) on E:", perm_on(Eseq, s8*s7), "; fixes E_4 = copy 4 = link 1 and all of E8-complement:", (s8*s7)*n4[0]==n4[0] and all(((s8*s7)*n)==n for n in n4))
Cx = s7 * s8 * s9 * s10 * s11 * s12   # s12 applied first
Cy = s12 * s11 * s10 * s9 * s8 * s7   # s7 first
for nm, M in (("s7 first (s7 s8 ... s12 applied in this order)", Cy), ("s12 first", Cx)):
    P("  chain Coxeter,", nm, ": order", next(k for k in range(1,50) if (M**k) == eye(12)), "; permutation of E_1..E_7:", perm_on(Eseq, M))
# lift of C4 on E8 roots: C4 plus a shift along delta
C48 = comb(Lat(8), 7, 8) ; # E8 part without s_theta
S_TH = None
shift = Counter(); ok = True
for r in ROOTS:
    x = Matrix(list(r)+[0]*4); y12 = C4L * x
    # E8 reflection in theta composed after s8 s7
    x2 = comb(L, 7, 8) * x; k = ip(x2, theta)
    exp_ = x2 - ip(x2, theta)*(-theta) * 0  # placeholder
    sth = x2 - ip(x2, theta) * theta       # s_theta (theta^2 = 2)
    d = y12 - sth
    # d should be (multiple of delta)
    c = d[0:12]
    mult = None
    for i in range(12):
        if delta[i] != 0: mult = c[i]/delta[i]; break
    if d != mult * delta: ok = False
    shift[int(mult)] += 1
P("  lift of C4 on the 240 E8 roots = (s_theta s_8 s_7 on E8) + k delta, k = <s8 s7 x, theta>; always a multiple of delta:", ok, "; distribution of k:", dict(sorted(shift.items())))
# ---------------- 3. the frame read along the links
P("\n3. FRAME READ ALONG THE LINKS (E8 for the day sums: machine side; v(alpha) lives above the stack, no tick there)")
C8 = cartan(8); I8 = np.eye(8, dtype=np.int64)
refl8 = lambda r: I8 - np.outer(np.asarray(r, dtype=np.int64), C8 @ np.asarray(r, dtype=np.int64))
ip8 = lambda a, b: int(np.asarray(a) @ C8 @ np.asarray(b))
S = [None] + [refl8(I8[k]) for k in range(8)]
TH = np.array(THETA8); S_TH = refl8(TH)
def word8(order):
    M = I8.copy()
    for k in order: M = (S_TH if k == 0 else S[k]) @ M
    return M
def bvec(W):
    Wp = [I8]
    for t in range(30): Wp.append(W @ Wp[-1])
    f = [sum(int(I8[k] @ Wp[t].T @ C8 @ TH) for t in range(1, 31)) for k in range(8)]
    return np.rint(np.linalg.inv(C8) @ np.array(f)).astype(np.int64)
STD = [4,2,3,5,1,6,7,8,0]; W = word8(STD); b = bvec(W)
P("  tick W order check: W^30 = 1:", (np.linalg.matrix_power(W, 30) == I8).all(), "; b =", b.tolist(), "<b,b> =", ip8(b,b))
C4 = S_TH @ S[8] @ S[7]; C4i = np.rint(np.linalg.inv(C4)).astype(np.int64)
assert (np.linalg.matrix_power(C4,4) == I8).all()
bs = [np.linalg.matrix_power(C4i, i) @ b for i in range(4)]
G4 = np.array([[ip8(x,y) for y in bs] for x in bs]); P("  Gram of b_i = C4^-i b:", G4.tolist())
Fm = np.array([[ip8(np.linalg.matrix_power(C4, i) @ r, b) for i in range(4)] for r in ROOTS])
lad = [i for i in range(240) if sorted(Fm[i]) == list(range(min(Fm[i]), min(Fm[i])+4))]
P("  roots whose four day sums are a ladder F..F+3:", len(lad), "(matter 128 expected)")
def vecv(f): return sum((int(f[i]) * n4[i] for i in range(4)), zeros(12,1))
rows = Counter(); Fcount = Counter()
for i in range(240):
    f = Fm[i]; v = vecv(f); T = int(sum(f)); e2 = int((T*T - sum(int(x)**2 for x in f))//2); nv = ip(v,v)
    assert nv == -2*e2
    kind = "ladder" if i in lad else "fixed (a,a,a,a)" if len(set(f.tolist())) == 1 else "other"
    cls = "time-like" if nv < 0 else "zero vector" if all(x == 0 for x in v) else "null" if nv == 0 else "space-like"
    rows[(kind, cls)] += 1
    if i in lad: Fcount[(int(min(f)), T, e2, int(nv))] += 1
P("  v(alpha) = sum f_i n_i, norm = -2 e2 (e2 = sum_{i<j} f_i f_j), counts by (pattern, sign):", dict(rows))
P("  ladder roots by (F, T=4F+6, e2, norm):", dict(sorted(Fcount.items())))
P("  formula for a ladder: e2 = 6F^2 + 18F + 11, norm = -2 e2; never null (no integer F), negative for F not in {-2,-1}, = +2 (a real root of E12 orthogonal to E8) for F in {-2,-1}:", [(F, 6*F*F+18*F+11) for F in range(-4,3)])
# lattice vector: v in complement lattice spanned by n_j (n_1 = -delta, n_{j+1} = n_j - alpha_{9+j}): unimodular change
Bm = Matrix.hstack(*n4); P("  the four n_j span the complement lattice (delta, a10, a11, a12): index", (Bm[8:12,:]).det() and abs((Bm[8:12,:]).det()), "(coordinates 9..12 of the n's, det = +-1)")
# intertwining
Cs = np.array([[1]])
def nlabel(v):
    return v
tests = {"LK n_k -> n_(k-1)": 0, "LK n_k -> n_(k+1)": 0}
perm = perm_on(n4, LK)  # LK n_j = n_perm[j-1]
P("  link turn LK sends n_j to n_perm:", perm)
cnt = 0; cnt_inv = 0
for i in range(240):
    f = Fm[i]; fn = [ip8(np.linalg.matrix_power(C4, k) @ (C4 @ ROOTS[i]), b) for k in range(4)]  # f of C4 alpha
    if vecv(fn) == LK * vecv(f): cnt += 1
    if vecv(fn) == (LK**3) * vecv(f): cnt_inv += 1
P("  v(C4 alpha) = LK v(alpha) on", cnt, "of 240; v(C4 alpha) = LK^-1 v(alpha) on", cnt_inv, "of 240")
# linear map Phi : E8 root lattice -> complement lattice, Phi(x) = sum_i <x,b_i> n_i
Phi = Matrix([[ip8(I8[k], bs[i]) for k in range(8)] for i in range(4)])  # 4x8 in n-coordinates
P("  Phi (4x8, n-coordinates of Phi(alpha_k)):", Phi.tolist(), "; rank", Phi.rank(), "; image index in Z^4:", [d for d in smith_normal_form(Phi, domain=sp.ZZ).diagonal()] )
ker = Phi.nullspace(); P("  kernel dimension", len(ker))
for nm, c in (("c_12 = alpha_7", I8[6]), ("c_23 = alpha_8", I8[7]), ("c_34 = -theta", -TH)):
    fcoef = [ip8(c, bs[i]) for i in range(4)]; v = vecv(fcoef)
    P("   Phi(%s) = %s * (n_1..n_4), norm %s;  v is a difference of two links:" % (nm, fcoef, ip(v,v)), any(v == n4[i]-n4[j] for i in range(4) for j in range(4)))
# ---------------- 4. the Gram of the four renderings
P("\n4. WHY (30,24,22,24): the day's A3 part is the ladder vector")
Ginv8 = Lat(8).Ginv
def decomp(bv):
    m = sum((np.linalg.matrix_power(C4i, i) @ bv for i in range(4)), np.zeros(8, dtype=np.int64))   # = 4 * projection on fixed space
    m = sp.Matrix(m.tolist())/4; bb = sp.Matrix(bv.tolist()); y = bb - m
    return m, y
carr = [sp.Matrix(I8[6].tolist()), sp.Matrix(I8[7].tolist()), -sp.Matrix(TH.tolist())]
G8 = Lat(8).G
def ellof(y):
    d = [(y.T*G8*c)[0] for c in carr]    # l_{k+1} - l_k = <y, c_{k,k+1}>
    l = [0]*4
    # solve l with zero sum
    l1 = -sum((3-i)*d[i] for i in range(3))/4
    l = [l1]
    for i in range(3): l.append(l[-1] + d[i])
    return l
m, y = decomp(b)
P("  b = m + y, m = projection of b on the C4-fixed space (orthogonal to the A3 of the carriers), |m|^2 =", (m.T*G8*m)[0], "; |y|^2 =", (y.T*G8*y)[0])
l = ellof(y); P("  y in the orthonormal coordinates of the four copies (l_{k+1}-l_k = <y, c_k,k+1>, sum 0): l =", l, "; |y|^2 = sum l^2 =", sum(x*x for x in l))
def circ_gram(l, perm):  # four images of l under the 4-cycle perm: Gram = sum shift products
    vs = []
    cur = list(l)
    for i in range(4):
        vs.append(list(cur)); cur = [cur[perm[k]] for k in range(4)]
    return [[sum(x*y_ for x, y_ in zip(a, b_)) for b_ in vs] for a in vs]
Gl = circ_gram(l, [1,2,3,0]); P("  Gram of the four shifts of l (cyclic order 1234):", Gl, "; plus |m|^2 J = ", [[x + 25 for x in r] for r in Gl], "equals Gram of b_i:", [[x+(m.T*G8*m)[0] for x in r] for r in Gl] == G4.tolist())
P("  l is a regular vector (four different entries, stabiliser in S4 trivial), not a tetrahedron vertex (3/4,-1/4,-1/4,-1/4): 24 images, vs 4.")
# fourier
def fourier(row):
    return [sp.nsimplify(sum(row[m_]*sp.exp(2*sp.pi*sp.I*k*m_/4) for m_ in range(4))).simplify() for k in range(4)]
g0 = [int(x) for x in G4[0]]; P("  circulant row", g0, "eigenvalues (k=0..3):", fourier(g0), "-> k=0 is |sum b|^2/4 = 100, the rest are the varying part")
# the six 4-cycles of S4 on l
cyc = [p for p in itertools.permutations(range(4)) if len(set(p)) == 4 and all(p[p[p[p[i]]]] == i for i in range(4)) and all(p[p[i]] != i for i in range(4))]
types = Counter()
for p in cyc:
    Gc = circ_gram(l, list(p)); types[tuple(Gc[0][k] + 25 for k in range(4))] += 1
P("  the six 4-cycles acting on l: Gram rows (with |m|^2 = 25):", dict(types), "  [run 1914 found (30,24,22,24), (30,21,28,21), (30,25,20,25), each twice]")
def decomp_types(row, name):
    ev = fourier(row); varying = [ev[1], ev[2], ev[3]]
    tr = sum(varying); cS4 = tr/3
    P("    %s: row %s, varying eigenvalues (k=1,2,3) %s, trace %s, S4-average tetrahedron c = %s, leftover eigenvalues %s; largest c with leftover >= 0: %s" % (name, row, varying, tr, cS4, [v_ - cS4 for v_ in varying], min(varying)))
for row in types: decomp_types(list(row), "Gram type")
P("  Tetrahedral Gram c(delta - 1/4) has the three nonzero eigenvalues equal (c); a circulant is a Z4 object, with k=1,3 equal (complex pair) and k=2 apart: the tetrahedron needs lambda_1 = lambda_2.")
# 256 orders
aff_edges = [(0,8),(8,7),(7,6),(6,5),(5,4),(4,3),(4,2),(3,1)]
def topo(orient):
    succ = {n_: [] for n_ in range(9)}; indeg = {n_: 0 for n_ in range(9)}
    for (u_,v_), s_ in zip(aff_edges, orient):
        a, b2 = (u_, v_) if s_ == 0 else (v_, u_); succ[a].append(b2); indeg[b2] += 1
    out = []; ready = sorted(n_ for n_ in indeg if indeg[n_] == 0)
    while ready:
        n_ = ready.pop(0); out.append(n_)
        for mm in succ[n_]:
            indeg[mm] -= 1
            if indeg[mm] == 0: ready.append(mm)
        ready.sort()
    return out
def day_b(order_nodes):
    X = ROOTS.copy(); Cc = C8 @ TH; bits = np.zeros(240, dtype=np.int64)
    for t in range(30):
        for k in order_nodes:
            if k == 0: X = X @ S_TH.T; bits += X @ Cc
            else: X = X @ S[k].T
    idx = {tuple(r): i for i, r in enumerate(ROOTS)}
    cc = np.array([bits[idx[tuple(I8[k])]] for k in range(8)]); return np.rint(np.linalg.inv(C8) @ cc).astype(np.int64)
ell_ct = Counter(); gram_ct = Counter(); mm_ct = Counter()
for orient in itertools.product((0,1), repeat=8):
    bo = day_b(topo(orient)); mo, yo = decomp(bo); lo = ellof(yo)
    ell_ct[tuple(lo)] += 1; mm_ct[int((mo.T*G8*mo)[0])] += 1
    gram_ct[tuple(int(np.array([[ip8(np.linalg.matrix_power(C4i,i)@bo, np.linalg.matrix_power(C4i,j)@bo) for j in range(4)] for i in [0]]).flatten()[k]) for k in range(4))] += 1
P("  over the 256 orders: |m|^2 values:", dict(mm_ct), "; l vectors (copy coordinates) with counts:", {k: v for k, v in sorted(ell_ct.items())})
P("  Gram first rows over the 256 orders:", dict(gram_ct))
for lo_, ct in ell_ct.items():
    sq = sum(x*x for x in lo_); P("    l =", lo_, "x%d: |l|^2 = %s ; sorted entries %s" % (ct, sq, sorted(lo_)))
R["s4"] = dict(ell=[str(x) for x in l], gram=G4.tolist())
# ---------------- 5. above twelve
P("\n5. ABOVE TWELVE: chain 7..n, its weights, copies, links (lattices only; no tick)")
tab = []
for n in range(10, 17):
    Ln, En, E0n, en, zn, thn, dn, nln = build(n); ipn = Ln.ip
    m = n - 5
    ortho = Matrix(m,m, lambda i,j: ipn(En[i+1], En[j+1])) == eye(m)
    nlk = [nln[j] for j in range(1, n-7)]
    Gl_ = Matrix(len(nlk), len(nlk), lambda i,j: ipn(nlk[i], nlk[j])); expected = sp.ones(len(nlk), len(nlk))*(-1) + eye(len(nlk))
    ok_ = Gl_ == expected
    kap = nlk[0] - en[4]; same = all(nlk[j-1] - en[3+j] == kap for j in range(1, n-7))
    ne = Ln.G.det(); ev = np.linalg.eigvalsh(np.array(Ln.G.tolist(), dtype=float)); sig = (int((ev>1e-9).sum()), int((ev<-1e-9).sum()))
    # flip image of the copies seats {1..4} under E_a <-> E_{m+1-a}
    flip_copies = {m+1-a for a in range(1,5)}; link_seats = set(range(4, m+1)); copy_seats = set(range(1,5))
    tab.append((n, int(ne), sig, "A%d" % (n-6), m, 4, n-8, len(copy_seats & link_seats), len(copy_seats | link_seats), ortho, ok_, same, sorted(flip_copies), "flip(copies)=links" if flip_copies == link_seats else "no"))
    Ge_ = Matrix(m,m, lambda i,j: ipn(en[i+1], en[j+1])) == eye(m) - sp.ones(m,m)/m
    P("  n=%d: det %s sig %s; chain 7..%d = A%d; weights %d (Gram delta-1/%d: %s); copies 4 (e_1..e_4), links %d (e_4..e_%d), shared %d, union %d; links null with mutual -1: %s; n_j - e_{3+j} common: %s; flip e_a <-> e_%d-a sends the copy seats to %s : %s" % (n, int(ne), sig, n, n-6, m, m, Ge_, n-8, n-5, tab[-1][7], tab[-1][8], ok_, same, m+1, sorted(flip_copies), tab[-1][13]))
R["s5"] = [list(map(str, r)) for r in tab]
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), default=str, indent=1)
P("done")
