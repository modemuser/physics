"""Run 1836: the clock of 8 (D5 / E13 / the walk) and the number 13. Exact where marked."""
import sys, json, itertools, math, os
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
sys.path.insert(0, "<local-path>")
sys.path.insert(0, "<local-path>")
sys.path.insert(0, "<local-path>")
from tower import e8
import lib_hinge as lh
import lib as l17
OUT = os.path.dirname(os.path.abspath(__file__))
R = {}
x = sp.symbols('x')

def P(*a):
    print(*a, flush=True)

# ---------------------------------------------------------------- common
def cartan(n):
    return l17.cartan(n)

def refl_apply(C, k, v):
    """s_k on simple-root coordinates v (list)."""
    v = list(v); n = len(v)
    d = sum(int(C[k-1, j]) * v[j] for j in range(n))
    v[k-1] -= d
    return v

def turn_matrix(C, order):
    n = C.shape[0]
    cols = []
    for j in range(n):
        v = [1 if i == j else 0 for i in range(n)]
        for k in order:
            v = refl_apply(C, k, v)
        cols.append(v)
    return sp.Matrix(cols).T   # column j = image of basis j

# ================================================================ ITEM 1: D5
P("== ITEM 1: the fifth storey D5 (nodes 1..5)")
C8 = sp.Matrix(e8.CARTAN)
ORDER5 = [4, 2, 3, 5, 1]            # tick's order restricted (node 4 first)
c5 = turn_matrix(cartan(5), ORDER5)
cp5 = sp.factor(c5.charpoly(x).as_expr())
P("charpoly c5:", cp5)
# eigenvalue arguments
ev = [complex(z) for z in np.linalg.eigvals(np.array(c5.tolist(), dtype=float))]
args8 = sorted(round((math.atan2(z.imag, z.real) / (2*math.pi)) * 8, 6) % 8 for z in ev)
P("eigen angles in eighths of a turn:", args8)
R["D5_charpoly"] = str(cp5); R["D5_eigen_eighths"] = args8
def c5_apply(v):
    v = list(v)
    for k in ORDER5:
        v = refl_apply(C8, k, v)
    return tuple(v)
roots = [tuple(r) for r in e8.ROOTS]
d5roots = [r for r in roots if r[5] == r[6] == r[7] == 0]
P("roots of D5:", len(d5roots))
def cycles(f, S):
    S = set(S); seen = set(); cyc = []
    for r in sorted(S):
        if r in seen: continue
        c = [r]; seen.add(r); y = f(r)
        while y != r:
            c.append(y); seen.add(y); y = f(y)
        cyc.append(c)
    return cyc
cy = cycles(c5_apply, d5roots)
P("cycles of c5 on the 40 roots, lengths:", sorted(len(c) for c in cy))
R["D5_cycles_on_40"] = sorted(len(c) for c in cy)
# the copies of the sixteen
NM = lh.NAME_MAP
copies = {}
for r, (nm, cp) in NM.items():
    if cp > 0:
        copies.setdefault(cp, []).append(r)
P("copies sizes:", {k: len(v) for k, v in copies.items()})
rings = {}
for cp in sorted(copies):
    cyc = cycles(c5_apply, copies[cp])
    assert all(all(y in set(copies[cp]) for y in c) for c in cyc)
    rings[cp] = cyc
    P(" copy", cp, "cycle lengths", sorted(len(c) for c in cyc))
R["copy_cycle_lengths"] = {str(k): sorted(len(c) for c in v) for k, v in rings.items()}
def short(nm):
    return nm
ringnames = {}
for cp in sorted(rings):
    ringnames[cp] = [[NM[r][0] for r in c] for c in rings[cp]]
P("rings of copy 1 (names along c5):")
for c in ringnames[1]:
    P("  ", c)
R["copy1_rings"] = ringnames[1]
# T^4 as a map on names (copy 1)
def power(f, k):
    def g(v):
        for _ in range(k): v = f(v)
        return v
    return g
c4 = power(c5_apply, 4)
m4 = {}
for r in copies[1]:
    m4.setdefault(NM[r][0], set()).add(NM[c4(r)][0])
P("c5^4 on names (copy 1):", {k: sorted(v) for k, v in m4.items()})
R["c5^4_on_names"] = {k: sorted(v) for k, v in m4.items()}
# what c5^4 does to D5 coordinates: weight picture
# --- Tits lift on the spinor (Fock space of 5 fermion modes, even part)
n = 5
Zm = np.diag([1., -1.]); I2 = np.eye(2); am = np.array([[0., 1.], [0., 0.]])
def kron_list(ms):
    out = np.array([[1.]])
    for m in ms: out = np.kron(out, m)
    return out
def a_op(i):
    return kron_list([Zm]*i + [am] + [I2]*(n-i-1))
A_ = [a_op(i) for i in range(n)]
Ad = [a.T for a in A_]
def Eop(node):
    # tower node -> simple root of D5: 1: e1-e2, 3: e2-e3, 4: e3-e4, 2: e4-e5, 5: e4+e5
    if node == 1: return Ad[0] @ A_[1]
    if node == 3: return Ad[1] @ A_[2]
    if node == 4: return Ad[2] @ A_[3]
    if node == 2: return Ad[3] @ A_[4]
    if node == 5: return Ad[3] @ Ad[4]
def tits(node):
    E = Eop(node); X = E - E.T
    assert np.allclose(X @ X @ X, -X)
    return np.eye(2**n) + X + X @ X
S = {k: tits(k) for k in range(1, 6)}
T = np.eye(2**n)
for k in ORDER5:
    T = S[k] @ T
par = [bin(i).count("1") % 2 for i in range(2**n)]
even = [i for i in range(2**n) if par[i] == 0]; odd = [i for i in range(2**n) if par[i] == 1]
for name, idx in (("even", even), ("odd", odd)):
    Tm = T[np.ix_(idx, idx)]
    Ti = np.rint(Tm).astype(int)
    assert np.allclose(Tm, Ti)
    M = sp.Matrix(Ti.tolist())
    cp = sp.factor(M.charpoly(x).as_expr())
    T4 = np.linalg.matrix_power(Ti, 4); T8 = np.linalg.matrix_power(Ti, 8)
    P(f"Tits lift T of c5 on the {name} spinor: charpoly", cp)
    P("   T^4 = -1?", np.array_equal(T4, -np.eye(16, dtype=int)), " T^4 = +1?", np.array_equal(T4, np.eye(16, dtype=int)),
      " T^8 = +1?", np.array_equal(T8, np.eye(16, dtype=int)), " T^8 = -1?", np.array_equal(T8, -np.eye(16, dtype=int)))
    # cycle structure with sign product
    perm = {j: int(np.nonzero(Ti[:, j])[0][0]) for j in range(16)}
    sgn = {j: int(Ti[perm[j], j]) for j in range(16)}
    seen = set(); cl = []
    for j in range(16):
        if j in seen: continue
        L = 0; s = 1; y = j
        while True:
            seen.add(y); s *= sgn[y]; y = perm[y]; L += 1
            if y == j: break
        cl.append((L, s))
    P("   cycles (length, sign product):", cl)
    R[f"tits_{name}"] = dict(charpoly=str(cp), T4_is_minus1=bool(np.array_equal(T4, -np.eye(16, dtype=int))),
                             T4_is_plus1=bool(np.array_equal(T4, np.eye(16, dtype=int))),
                             T8_is_plus1=bool(np.array_equal(T8, np.eye(16, dtype=int))),
                             T8_is_minus1=bool(np.array_equal(T8, -np.eye(16, dtype=int))), cycles=cl)
# no power of c5 (or of the E9 tick / E8 Coxeter) is a quarter turn: eigenvalue orders
P("orders of eigenvalues of c5:", "8 (x4), 2 (x1); of E9 tick: Phi_2 Phi_3 Phi_5 + (x-1)^2; E8 Coxeter: 30,15,10,6")

# ================================================================ ITEM 2: E13
P("\n== ITEM 2: the clock of 8 at E13")
N = 13
CN = cartan(N)
ORDER13 = [4, 2, 3, 5, 1] + list(range(6, 14))
Cm = turn_matrix(CN, ORDER13)
cp13 = sp.factor(Cm.charpoly(x).as_expr())
P("charpoly C13:", cp13)
R["E13_charpoly"] = str(cp13)
Phi8 = Cm**4 + sp.eye(N)
B = l17.int_kernel(Phi8)
B = l17.lll_gram(B, CN)
G = l17.gram_of(B, CN)
P("pocket Gram:", G.tolist(), "det", G.det())
R["pocket_gram"] = G.tolist(); R["pocket_det"] = int(G.det())
Bm = sp.Matrix(B).T              # 13 x 4
# T on pocket
Tm = (Bm.T * Bm).inv() * Bm.T * Cm * Bm
P("T on pocket (basis coordinates):", Tm.tolist())
P("T^4 = -1:", Tm**4 == -sp.eye(4), " J=T^2, J^2=-1:", (Tm**2)**2 == -sp.eye(4))
Jp = Tm**2
R["pocket_T4_minus1"] = bool(Tm**4 == -sp.eye(4))
# split pocket vectors
def split(v):
    return l17.split([int(t) for t in v], N)
rows = []
for b in B:
    e, a, T_ = split(b)
    rows.append((e, a, T_))
    P(" basis vec", b, "E8 part", e, "links", a, "T", T_, " |E8 part|^2 =", l17.e8norm(e), " link form", sum(t*t for t in a) - T_*T_)
# quadratic forms on the pocket
def qE(v):
    e, a, T_ = split(v); return l17.e8norm(e)
def qL(v):
    e, a, T_ = split(v); return sum(t*t for t in a) - T_*T_
QE = sp.Matrix(4, 4, lambda i, j: sp.Rational((qE([B[i][k] + B[j][k] for k in range(N)]) - qE(B[i]) - qE(B[j])), 2) if i != j else qE(B[i]))
QL = sp.Matrix(4, 4, lambda i, j: sp.Rational((qL([B[i][k] + B[j][k] for k in range(N)]) - qL(B[i]) - qL(B[j])), 2) if i != j else qL(B[i]))
assert QE + QL == G
P("Gram of E8 part:", QE.tolist(), "\nGram of link part:", QL.tolist())
tr_E = (G.inv() * QE).trace() / 4
P("mean share of pocket norm in E8:", tr_E, " in links:", 1 - tr_E)
R["pocket_share_E8"] = str(tr_E); R["pocket_share_links"] = str(1 - tr_E)
# time part: <v,w>/ sqrt(-20); w = sum n_i ; <v,w> = -(L-1) T, L = 5
Tvec = sp.Matrix([split(b)[2] for b in B])
QT = sp.Matrix(4, 4, lambda i, j: sp.Rational(-(4*Tvec[i])*(4*Tvec[j]), 20))   # (<v,w><u,w>)/<w,w> with <w,w> = -20
P("T (the links' total) of pocket basis:", list(Tvec))
QS = QL - QT
P("link part = space + time; Gram of time part:", QT.tolist())
P("mean share of pocket norm: space", (G.inv()*QS).trace()/4, " time", (G.inv()*QT).trace()/4)
R["pocket_share_space"] = str((G.inv()*QS).trace()/4); R["pocket_share_time"] = str((G.inv()*QT).trace()/4)
# intersections
Emat = sp.Matrix([split(b)[0] for b in B])          # 4 x 8
Lmat = sp.Matrix([split(b)[1] for b in B])          # 4 x 5
P("rank of E8-projection of pocket:", Emat.rank(), " rank of link-projection:", Lmat.rank())
R["rank_E8proj"] = Emat.rank(); R["rank_linkproj"] = Lmat.rank()
# J on projections
# e(Jv) = Emat-row transform: for coords c (row), e(v)=c*Emat. Jv has coords c*Jp^T (if v = Bm c)
# Check: is there K with L(Jv) = L(v) K ?  (rows)
Jt = Jp.T
LJ = Lmat * 0
# vector with coords c -> Jv has coords Jp*c ; rows c^T -> c^T Jp^T
LJ = Jt * Lmat if False else None
# basis vector i -> J b_i = sum_j Jp[j,i] b_j ; link part = sum_j Jp[j,i] Lmat[j]
LmatJ = sp.Matrix(4, 5, lambda i, k: sum(Jp[j, i]*Lmat[j, k] for j in range(4)))
EmatJ = sp.Matrix(4, 8, lambda i, k: sum(Jp[j, i]*Emat[j, k] for j in range(4)))
# solve K: Lmat * K = LmatJ (5x5 K); consistent if rows of LmatJ in row space relation: use pocket coordinates: LmatJ = Jp^T Lmat
P("link part of J v equals (J acting on coordinates) applied to link part: trivially linear; is it a map ON the links (5x5 K with a(Jv) = a(v) K)?")
sol = sp.linsolve((Lmat, LmatJ), *[]) if False else None
# direct test: Lmat has rank r; K exists iff nullspace(Lmat^T-row relations) of coefficient maps: rows relations c^T Lmat = 0 must give c^T Jp^T Lmat = 0
relsL = (Lmat.T).nullspace()
ok = all(((Jp.T * c).T * Lmat).is_zero_matrix for c in relsL)
P("  relations among link parts (dim %d): J-compatible: %s" % (len(relsL), ok))
R["J_maps_links_to_links"] = bool(ok)
relsE = (Emat.T).nullspace()
okE = all(((Jp.T * c).T * Emat).is_zero_matrix for c in relsE)
R["J_maps_E8_to_E8"] = bool(okE)
P("  E8 parts (relations dim %d): J-compatible: %s" % (len(relsE), okE))
# if injective both, J_L defined on image; is it a quarter turn for the link form, for E8 form?
if Lmat.rank() == 4:
    # J_L in coordinates c -> same coordinates; the induced form on links: QL.  Is J orthogonal for QL ?
    P("  J orthogonal for the link form QL?", (Jp.T*QL*Jp - QL).is_zero_matrix, " for E8 form QE?", (Jp.T*QE*Jp - QE).is_zero_matrix,
      " (J orthogonal for the sum G: ", (Jp.T*G*Jp - G).is_zero_matrix, ")")
    R["J_orth_QL"] = bool((Jp.T*QL*Jp - QL).is_zero_matrix); R["J_orth_QE"] = bool((Jp.T*QE*Jp - QE).is_zero_matrix)
    # how much of J's action leaks: norm in E8 of J-image part
    P("  signature of QL on pocket:", l17.signature(QL), " of QE:", l17.signature(QE))
    R["sig_QL"] = l17.signature(QL); R["sig_QE"] = l17.signature(QE)
# pocket intersect E8 span / link span
nsE = sp.Matrix(Lmat.T).nullspace()   # c with c^T Lmat = 0  -> vectors of pocket with zero link part
nsL = sp.Matrix(Emat.T).nullspace()
P("pocket vectors with zero link part (inside E8):", len(nsE), "; with zero E8 part (inside links):", len(nsL))
R["pocket_in_E8_dim"] = len(nsE); R["pocket_in_links_dim"] = len(nsL)
# minimal vectors ring
sv = l17.short_vectors(G, 4)
mins = sv.get(4, [])
P("minimal vectors norm 4:", len(mins), " norm 2:", len(sv.get(2, [])))
def apply_c(c):
    return tuple(int(t) for t in (Tm * sp.Matrix(c)))
def cyc_c(S):
    seen = set(); out = []
    for s in S:
        if s in seen: continue
        c = [s]; seen.add(s); y = apply_c(s)
        while y != s: c.append(y); seen.add(y); y = apply_c(y)
        out.append(len(c))
    return out
P("cycles of T on the 8 minimal vectors:", cyc_c([tuple(m) for m in mins]))
R["min_vec_cycles"] = cyc_c([tuple(m) for m in mins])
# pocket min vectors: their link parts T and E8 norms
for m in mins[:8]:
    v = [sum(m[i]*B[i][k] for i in range(4)) for k in range(N)]
    e, a, T_ = split(v)
    P("   min vec link coords", a, "T", T_, "E8 norm", l17.e8norm(e))
# D5-type: 5-dim invariant space Phi8*Phi2
Phi82 = (Cm**4 + sp.eye(N)) * (Cm + sp.eye(N))
B5 = l17.int_kernel(Phi82)
B5 = l17.lll_gram(B5, CN) if l17.signature(l17.gram_of(B5, CN))[1] == 0 else B5
G5 = l17.gram_of(B5, CN)
P("5-dim invariant space of Phi8*Phi2: Gram", G5.tolist(), "signature", l17.signature(G5), "det", G5.det())
R["V5_gram"] = G5.tolist(); R["V5_sig"] = l17.signature(G5); R["V5_det"] = int(G5.det())
if l17.signature(G5)[1] == 0:
    sv5 = l17.short_vectors(G5, 4)
    P("   vectors of norm 2 in V5 (real roots turned):", len(sv5.get(2, [])), "; norm 4:", len(sv5.get(4, [])))
    R["V5_norm2"] = len(sv5.get(2, [])); R["V5_norm4"] = len(sv5.get(4, []))
# the -1 eigenvector
mm = l17.int_kernel(Cm + sp.eye(N))
P("(-1)-eigenvectors integer kernel:", mm, " Gram:", l17.gram_of(mm, CN).tolist())
R["minus1_eigvec_norm"] = [int(t) for t in l17.gram_of(mm, CN)]
# D5 root lattice: the same sublattice for c5 (vectors of Phi8 in D5)
B5d = l17.int_kernel((c5**4 + sp.eye(5)))
G5d = l17.gram_of(B5d, cartan(5))
P("D5: Phi8-part of D5 root lattice Gram", G5d.tolist(), "det", G5d.det())
R["D5_phi8_det"] = int(G5d.det())
# 3+1 : squared projections of the 64 matter roots on the pocket
Ginv = G.inv()
def proj_sq(r):
    v = sp.Matrix(list(r) + [0]*(N-8))
    u = (Bm.T * CN * v)
    return (u.T * Ginv * u)[0, 0]
for cp in sorted(copies):
    cnt = {}
    for r in copies[cp]:
        s = proj_sq(r); cnt[str(s)] = cnt.get(str(s), 0) + 1
    P(" copy", cp, "squared projections on pocket:", dict(sorted(cnt.items())))
    R[f"copy{cp}_proj"] = cnt
# the pocket and E8's D5: how much of the pocket lies on the first five nodes?
P("pocket vectors' coordinates on nodes 1..5 vs others (basis rows):")
for b in B: P("   ", b)

# ================================================================ ITEM 3: the walk
P("\n== ITEM 3: the walk's step and the group")
def qmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return (a1*a2-b1*b2-c1*c2-d1*d2, a1*b2+b1*a2+c1*d2-d1*c2, a1*c2-b1*d2+c1*a2+d1*b2, a1*d2+b1*c2-c1*b2+d1*a2)
bas = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
def Lmatq(u):
    return np.array([list(qmul(u, e)) for e in bas]).T
Lq = {a: Lmatq(bas[a]) for a in (1, 2, 3)}
assert np.allclose(Lq[1] @ Lq[2], Lq[3])
I4 = np.eye(4); Z4 = np.zeros((4, 4))
Rev = np.block([[Z4, I4], [I4, Z4]])
S8 = np.ones((8, 8))/4 - np.eye(8)
def Vstar(k):
    F = {a: np.cos(k[a-1]/2)*I4 - np.sin(k[a-1]/2)*Lq[a] for a in (1, 2, 3)}
    A = F[3] @ F[2] @ F[1]; Bk = F[1] @ F[2] @ F[3]
    return Rev @ np.block([[A, Z4], [Z4, Bk]]) @ S8
def order_of_eigs(M, maxn=240, tol=1e-9):
    ev = np.linalg.eigvals(M)
    ords = set()
    for z in ev:
        for m in range(1, maxn+1):
            if abs(z**m - 1) < tol: ords.add(m); break
        else: ords.add(None)
    return sorted(o for o in ords if o is not None), any(o is None for o in ords)
V0 = Vstar((0, 0, 0))
P("V* at rest: V*^2 = 1?", np.allclose(V0 @ V0, np.eye(8)), " eigenvalues:", np.round(np.linalg.eigvals(V0).real, 6).tolist())
R["rest_order"] = 2 if np.allclose(V0 @ V0, np.eye(8)) else None
grid = {}
pts = {"pi/2 steps": [0, np.pi/2, np.pi, 3*np.pi/2], "pi/4 steps": [i*np.pi/4 for i in range(8)]}
for nm, vals in pts.items():
    cnt = {}
    for k in itertools.product(vals, repeat=3):
        o, irr = order_of_eigs(Vstar(k), maxn=48)
        key = (max(o) if o else None, irr)
        cnt[key] = cnt.get(key, 0) + 1
    P(f" max eigenvalue-order of V*(k) over k in {nm}^3:", {str(k): v for k, v in sorted(cnt.items(), key=lambda t: str(t))})
    grid[nm] = {str(k): v for k, v in cnt.items()}
R["step_orders_grid"] = grid
for k in [(np.pi, 0, 0), (np.pi/2, 0, 0), (np.pi, np.pi/2, 0), (np.pi, np.pi, np.pi), (2*np.pi/3, 0, 0), (2*np.pi, 0, 0)]:
    o, irr = order_of_eigs(Vstar(k))
    ev = np.linalg.eigvals(Vstar(k)); angs = sorted(set(round(float(np.angle(z))/np.pi, 4) for z in ev))
    P(f" k = {tuple(round(t/np.pi,3) for t in k)} pi: eigen orders {o}, irrational {irr}, phases/pi {angs}")
# J of CRY-860 at generic k
kg = (0.3, 0.5, 0.7)
V = Vstar(kg); A_ = (V - V.T)/2
w, U = np.linalg.eig(-A_ @ A_)
# -A^2 symmetric PSD
ws, Us = np.linalg.eigh(-A_ @ A_)
nz = ws > 1e-9
inv_sqrt = (Us[:, nz] / np.sqrt(ws[nz])) @ Us[:, nz].T
Jw = A_ @ inv_sqrt
P("generic k: dimension where J exists:", int(nz.sum()), " J^2 = -P:", np.allclose(Jw @ Jw, -(Us[:, nz] @ Us[:, nz].T)), " [J,V]=0:", np.allclose(Jw @ V, V @ Jw))
fwd_fwd = np.linalg.norm(Jw[:4, :4]); fb = np.linalg.norm(Jw[:4, 4:])
P("  J blocks: |ff|+|bb| norm^2 =", round(float(np.linalg.norm(Jw[:4,:4])**2 + np.linalg.norm(Jw[4:,4:])**2), 6), " |fb|+|bf| norm^2 =", round(float(np.linalg.norm(Jw[:4,4:])**2 + np.linalg.norm(Jw[4:,:4])**2), 6))
R["J_walk_mix"] = dict(diag_blocks=float(np.linalg.norm(Jw[:4,:4])**2 + np.linalg.norm(Jw[4:,4:])**2),
                       off_blocks=float(np.linalg.norm(Jw[:4,4:])**2 + np.linalg.norm(Jw[4:,:4])**2), dim=int(nz.sum()))
# Bell's J_L = Rev diag(L_x, L_x)
JL = Rev @ np.block([[Lq[1], Z4], [Z4, Lq[1]]])
Zb = np.diag([1.]*4 + [-1.]*4)
P("Bell's J_L = Rev diag(L,L): J^2=-1:", np.allclose(JL @ JL, -np.eye(8)), " J^T=-J:", np.allclose(JL.T, -JL), " ZJ=-JZ:", np.allclose(Zb @ JL, -JL @ Zb),
  " commutes with V*(k) generic:", np.allclose(JL @ V, V @ JL))
# small k along x: compare
for t in (1e-1, 1e-2):
    V = Vstar((t, 0, 0)); A_ = (V - V.T)/2
    ws, Us = np.linalg.eigh(-A_ @ A_)
    nz = ws > 1e-12
    Pr = Us[:, nz] @ Us[:, nz].T
    Jx = A_ @ ((Us[:, nz] / np.sqrt(ws[nz])) @ Us[:, nz].T)
    P(f" k=({t},0,0): dim J {int(nz.sum())}; |J_walk - P Rev diag(Lx,Lx) P| =", round(float(np.linalg.norm(Jx - Pr @ JL @ Pr)), 4),
      " versus |J_walk| =", round(float(np.linalg.norm(Jx)), 4))
# --- the group G_L
u = {a: np.block([[Z4, -Lq[a]], [Lq[a], Z4]]) for a in (1, 2, 3)}
u[4] = Rev
def close_group(gens, cap=20000, key_dec=6):
    I = np.eye(8)
    elems = {tuple(np.round(I.flatten(), key_dec)): I}
    frontier = [I]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                p = h @ g
                kk = tuple(np.round(p.flatten(), key_dec) + 0.0)
                if kk not in elems:
                    elems[kk] = p; new.append(p)
                    if len(elems) > cap: return elems
        frontier = new
    return elems
def elem_order(g, maxn=64):
    p = g.copy()
    for m in range(1, maxn+1):
        if np.allclose(p, np.eye(8), atol=1e-9): return m
        p = g @ p
    return None
GL = close_group([u[1], u[2], u[3], u[4]])
ords = {}
for g in GL.values():
    o = elem_order(g); ords[o] = ords.get(o, 0) + 1
P("group generated by u_1..u_4 (eight wires): size", len(GL), " orders", dict(sorted(ords.items())))
R["GL_size"] = len(GL); R["GL_orders"] = {str(k): v for k, v in ords.items()}
# permutation action of K and Rev on eight wires
perm4 = {1: 4, 4: 3, 3: 2, 2: 1}   # n_j -> n_perm4[j]
def wire_perm(sign_flip=False):
    # wires 0..3 forward n_1..n_4, 4..7 backward -n_1..-n_4
    pm = np.zeros((8, 8))
    for j in range(1, 5):
        t = perm4[j]
        pm[t-1, j-1] = 1; pm[4+t-1, 4+j-1] = 1
    return pm
Kp = wire_perm()
def mat_order(M, maxn=64):
    p = M.copy()
    for m in range(1, maxn+1):
        if np.allclose(p, np.eye(M.shape[0])): return m
        p = M @ p
Pg = close_group([Kp, Rev])
ords2 = {}
for g in Pg.values():
    o = elem_order(g); ords2[o] = ords2.get(o, 0) + 1
P("group of K (4-cycle of links) and Rev as permutations of the eight wires: size", len(Pg), " orders", dict(sorted(ords2.items())), "(= Z4 x Z2)")
R["perm_group_orders"] = {str(k): v for k, v in ords2.items()}
# signed (negative) cycle on the links: 8-cycle on the eight wires
Kneg = np.zeros((8, 8))
# n1 -> n4 -> n3 -> n2 -> -n1 : wires: f1->f4->f3->f2->b1->b4->b3->b2->f1
cyc8 = [0, 3, 2, 1, 4, 7, 6, 5]
for i, j in enumerate(cyc8):
    Kneg[cyc8[(i+1) % 8], j] = 1
P("negative 4-cycle as an 8-cycle of wires: order", mat_order(Kneg), " fourth power = Rev:", np.allclose(np.linalg.matrix_power(Kneg, 4), Rev))
R["neg_cycle_order"] = mat_order(Kneg); R["neg_cycle_4th_is_Rev"] = bool(np.allclose(np.linalg.matrix_power(Kneg, 4), Rev))
# Pin lift of K in the Clifford representation: r_jk = (u_j - u_k)/sqrt2 (a reflection), K = r_34 r_23 r_12 (apply r_12 first)
def r(j, k): return (u[j] - u[k]) / math.sqrt(2)
PK = r(3, 4) @ r(2, 3) @ r(1, 2)
P("Pin lift of K: P K^... orders: P order", mat_order(PK, 64), " P^4 =", "1" if np.allclose(np.linalg.matrix_power(PK, 4), np.eye(8)) else ("-1" if np.allclose(np.linalg.matrix_power(PK, 4), -np.eye(8)) else "other"))
# does P act on u_j as permutation (up to sign)?
for j in range(1, 5):
    Q = PK @ u[j] @ np.linalg.inv(PK)
    tag = [(k, s) for k in range(1, 5) for s in (1, -1) if np.allclose(Q, s*u[k])]
    P("   P u_%d P^-1 = " % j, tag)
Gbig = close_group([u[1], u[2], u[3], u[4], PK], cap=3000)
ords3 = {}
for g in Gbig.values():
    o = elem_order(g); ords3[o] = ords3.get(o, 0) + 1
P("group generated by G_L and the Pin lift of K: size", len(Gbig), " orders", dict(sorted(ords3.items(), key=lambda t: (t[0] is None, t[0]))))
R["pin_group_size"] = len(Gbig); R["pin_group_orders"] = {str(k): v for k, v in ords3.items()}
# elements of order 8 whose square is a quarter turn of a plane (J^2 = -1, J^T=-J)
cnt8 = 0; sq_ok = 0
for g in Gbig.values():
    if elem_order(g) == 8:
        cnt8 += 1
        s = g @ g
        if np.allclose(s @ s, -np.eye(8)) and np.allclose(s.T, -s): sq_ok += 1
P("   elements of order 8:", cnt8, " of which the square is a quarter turn (J^2=-1, J^T=-J):", sq_ok)
R["pin_order8"] = cnt8; R["pin_order8_square_quarter"] = sq_ok

# ---- 3b: the sign-correct lift of K, and the walk's J against the group
om4 = u[1] @ u[2] @ u[3] @ u[4]
PK2 = PK @ om4
okperm = all(any(np.allclose(PK2 @ u[j] @ np.linalg.inv(PK2), s*u[k]) for k, s in [(perm4[j], 1)]) for j in range(1, 5))
P("sign-correct lift P' = P w4 acts as u_j -> u_K(j):", okperm, " order", mat_order(PK2, 64), " P'^4 = -1:", np.allclose(np.linalg.matrix_power(PK2, 4), -np.eye(8)),
  " P'^2 quarter turn:", np.allclose(np.linalg.matrix_power(PK2, 4), -np.eye(8)))
R["lift_P_prime"] = dict(acts_as_K=bool(okperm), order=mat_order(PK2, 64), fourth_power_minus1=bool(np.allclose(np.linalg.matrix_power(PK2, 4), -np.eye(8))))
P("entries of P' (distinct abs values):", sorted(set(np.round(np.abs(PK2).flatten(), 6).tolist())))
def inset(Mx, S):
    return tuple(np.round(Mx.flatten(), 6) + 0.0) in S
P("Bell's J_L = Rev diag(L_x,L_x): in G_L (32)?", inset(JL, GL), " in the 128-group?", inset(JL, Gbig))
sqs = set()
for g in Gbig.values():
    if elem_order(g) == 8:
        s_ = g @ g
        sqs.add(tuple(np.round(s_.flatten(), 6) + 0.0))
P("J_L is the square of an element of order 8 of the 128-group:", tuple(np.round(JL.flatten(), 6) + 0.0) in sqs, " (number of distinct squares of order-8 elements:", len(sqs), ")")
R["JL_in_GL"] = bool(inset(JL, GL)); R["JL_in_128"] = bool(inset(JL, Gbig)); R["JL_is_square_of_order8"] = bool(tuple(np.round(JL.flatten(), 6) + 0.0) in sqs)
Gfull = close_group([u[1], u[2], u[3], u[4], r(1, 2), r(2, 3), r(3, 4)], cap=20000)
sq_full = set(); n8 = 0
for g in Gfull.values():
    if elem_order(g) == 8:
        n8 += 1; s_ = g @ g; sq_full.add(tuple(np.round(s_.flatten(), 6) + 0.0))
P("group of G_L with all link-transposition reflections (Pin lift of S4): size", len(Gfull), " order-8 elements", n8,
  " J_L is the square of one:", tuple(np.round(JL.flatten(), 6) + 0.0) in sq_full)
R["Gfull_size"] = len(Gfull); R["Gfull_order8"] = n8; R["JL_square_in_Gfull"] = bool(tuple(np.round(JL.flatten(), 6) + 0.0) in sq_full)
# walk's J near rest, directions
def Jwalk(k):
    V = Vstar(k); A_ = (V - V.T)/2
    ws, Us = np.linalg.eigh(-A_ @ A_); nz = ws > 1e-12
    Pr = Us[:, nz] @ Us[:, nz].T
    return A_ @ ((Us[:, nz] / np.sqrt(ws[nz])) @ Us[:, nz].T), Pr
for ax in (1, 2, 3):
    k = [0, 0, 0]; k[ax-1] = 0.3
    Jx, Pr = Jwalk(tuple(k))
    JLa = Rev @ np.block([[Lq[ax], Z4], [Z4, Lq[ax]]])
    P(f" along axis {ax}, k=0.3: |J_walk - P Rev diag(L_a,L_a) P| = {np.linalg.norm(Jx - Pr @ JLa @ Pr):.2e}")
    R[f"Jwalk_axis{ax}_err"] = float(np.linalg.norm(Jx - Pr @ JLa @ Pr))
kd = np.array([1., 2., 2.])/3*0.01
Jx, Pr = Jwalk(tuple(kd))
q = kd/np.linalg.norm(kd)
Lq_dir = q[0]*Lq[1] + q[1]*Lq[2] + q[2]*Lq[3]
JLd = Rev @ np.block([[Lq_dir, Z4], [Z4, Lq_dir]])
P(" generic direction k = 0.01*(1,2,2)/3: |J_walk - P Rev diag(L_n,L_n) P| =", float(np.linalg.norm(Jx - Pr @ JLd @ Pr)))
R["Jwalk_generic_dir_err"] = float(np.linalg.norm(Jx - Pr @ JLd @ Pr))

# ================================================================ ITEM 5: 13 directions
P("\n== ITEM 5: 13 directions")
dirs = []
for v in itertools.product((-1, 0, 1), repeat=3):
    if v == (0, 0, 0): continue
    if v > tuple(-t for t in v): dirs.append(v)
kinds = {"axes": 0, "face diagonals": 0, "body diagonals": 0}
for v in dirs:
    s = sum(abs(t) for t in v); kinds[{1: "axes", 2: "face diagonals", 3: "body diagonals"}[s]] += 1
P("directions of the cube lattice mod sign:", len(dirs), kinds)
# PG(2,3) lines
lines = []
for a in dirs:   # normals
    L = [d for d in dirs if sum(a[i]*d[i] for i in range(3)) % 3 == 0]
    lines.append((a, L))
P("PG(2,3): points", len(dirs), "lines", len(lines), "points per line", set(len(L) for _, L in lines))
real_plane = 0
for a, L in lines:
    if np.linalg.matrix_rank(np.array(L, dtype=float)) == 2: real_plane += 1
P("lines of PG(2,3) that are also real planes through the origin:", real_plane, "of 13")
R["dirs13"] = dict(total=len(dirs), kinds=kinds, lines=len(lines), real_planar_lines=real_plane)
# E13 facts
n13 = [[0]*5 for _ in range(5)]
wnorm = sum((0 if i == j else -1) for i in range(5) for j in range(5))
P("E13 time direction w = sum of five links: <w,w> =", wnorm)
R["E13_w_norm"] = wnorm

# ================================================================ ITEM 6: CHSH
P("\n== ITEM 6: CHSH on settings restricted to multiples of 2pi/m")
def chsh_best(m, doubled=False):
    ang = np.arange(m) * 2*np.pi/m
    best = (0, None)
    # E = cos(theta_a - theta_b); S = E(a,b) + E(a,b') + E(a',b) - E(a',b'), a = 0 by symmetry
    ia = 0
    for ia2 in range(m):
        for ib in range(m):
            for ib2 in range(m):
                a, a2, b, b2 = 0, ang[ia2], ang[ib], ang[ib2]
                S_ = np.cos(a-b) + np.cos(a-b2) + np.cos(a2-b) - np.cos(a2-b2)
                if abs(S_) > best[0] + 1e-12: best = (abs(S_), (ia2, ib, ib2))
    return best
res6 = {}
for m in [2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 30, 40, 60, 120]:
    if m > 60:
        # vectorised
        ang = np.arange(m)*2*np.pi/m
        a2 = ang[:, None, None]; b = ang[None, :, None]; b2 = ang[None, None, :]
        S_ = np.cos(-b) + np.cos(-b2) + np.cos(a2-b) - np.cos(a2-b2)
        bst = float(np.abs(S_).max()); arg = np.unravel_index(np.abs(S_).argmax(), S_.shape)
    else:
        bst, arg = chsh_best(m)
    res6[m] = (bst, tuple(int(t) for t in arg))
    P(f" m={m:3d}: best S = {bst:.10f}   (2 sqrt2 = {2*math.sqrt(2):.10f}; gap {2*math.sqrt(2)-bst:.2e})  settings (a'=,b=,b'=) steps {arg}, step = {360/m:.4g} deg")
R["chsh"] = {str(m): dict(best=v[0], args=v[1]) for m, v in res6.items()}
# exact maximum for m = 30: express with cosines of multiples of 12 deg
m = 30
ia2, ib, ib2 = res6[30][1]
exact = sp.cos(0 - 2*sp.pi*ib/m) + sp.cos(0 - 2*sp.pi*ib2/m) + sp.cos(2*sp.pi*ia2/m - 2*sp.pi*ib/m) - sp.cos(2*sp.pi*ia2/m - 2*sp.pi*ib2/m)
P("m=30 exact form:", sp.nsimplify(sp.simplify(exact)), "=", sp.N(exact, 15))
R["chsh30_exact"] = str(sp.simplify(exact))
# all m up to 64: 2 sqrt2 reached iff 8 | m ?
reach = [m for m in range(2, 65) if abs(chsh_best(m)[0] - 2*math.sqrt(2)) < 1e-9] if False else None
reach = []
for m in range(2, 49):
    ang = np.arange(m)*2*np.pi/m
    a2 = ang[:, None, None]; b = ang[None, :, None]; b2 = ang[None, None, :]
    S_ = np.cos(-b) + np.cos(-b2) + np.cos(a2-b) - np.cos(a2-b2)
    if np.abs(S_).max() > 2*math.sqrt(2) - 1e-9: reach.append(m)
P("m in 2..48 reaching 2 sqrt2:", reach)
R["chsh_reach"] = reach
json.dump(R, open(os.path.join(OUT, "results.json"), "w"), indent=1, default=str)
P("done")
