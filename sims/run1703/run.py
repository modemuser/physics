"""Run 1703: E38_Phi30 (top island) and E61 double pocket, exact. Pure python + sympy.
Conventions of runs 1517/1532/1534: C_N = E8 nodes 1..8 (tower/e8.py), node 9 on node 8, chain 10..N;
T_N = G_N F_N, F = {2,3} u {odd i >= 5}.
"""
import json, sys, time, math, itertools
from fractions import Fraction as F
from collections import Counter, defaultdict
sys.path.insert(0, "<local-path>")
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ, QQ
from tower import e8, standard_model as sm

t0 = time.time()
OUT = {}
SMB = sm.build()
COPY = SMB["COPY"]
LAB = sm.LAB
RO = list(e8.ROOTS)
C8 = [row[:] for row in e8.CARTAN]


def cartan_N(n):
    C = [[0] * n for _ in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = C8[i][j]
    for i in range(n):
        C[i][i] = 2
    for i in range(7, n - 1):
        C[i][i + 1] = C[i + 1][i] = -1
    return C


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mm(A, B):
    A = np.array(A, dtype=object); B = np.array(B, dtype=object)
    return (A @ B).tolist()


def mirror_mat(C, idx):
    n = len(C)
    M = eye(n)
    for j in range(n):
        M[idx][j] -= C[idx][j]
    return M


def bip(C):
    n = len(C)
    f = [i for i in range(1, n + 1) if i in (2, 3) or (i >= 5 and i % 2 == 1)]
    g = [i for i in range(1, n + 1) if i not in f]
    Fm = eye(n)
    for k in f:
        Fm = mm(mirror_mat(C, k - 1), Fm)
    Gm = eye(n)
    for k in g:
        Gm = mm(mirror_mat(C, k - 1), Gm)
    return Fm, Gm, mm(Gm, Fm)


def polyM(coeffs_desc, A):
    n = len(A)
    res = [[0] * n for _ in range(n)]
    for c in coeffs_desc:
        res = mm(res, A)
        for i in range(n):
            res[i][i] += c
    return res


def cyc(d):
    x = sp.symbols("x")
    return [int(c) for c in sp.Poly(sp.cyclotomic_poly(d, x), x).all_coeffs()]


def mpow(A, k):
    n = len(A)
    R = eye(n)
    B = A
    while k:
        if k & 1:
            R = mm(R, B)
        B = mm(B, B)
        k >>= 1
    return R


def rref_nullspace(M):
    """rational basis of ker M (rows), pivots-form: returns (R rows Fraction, pivot cols)."""
    dm = DomainMatrix([[QQ(int(v)) for v in row] for row in M], (len(M), len(M[0])), QQ)
    ns = dm.nullspace()  # rows basis
    if ns.shape[0] == 0:
        return [], []
    rr, piv = ns.rref()
    R = [[F(int(x.numerator), int(x.denominator)) for x in row] for row in rr.to_Matrix().tolist()] if False else None
    L = rr.to_list()
    R = [[F(int(x.numerator), int(x.denominator)) for x in row] for row in L]
    return R, list(piv)


def kernel_gcd_row(u):
    """integer kernel basis of the single row u (list of ints), columns ops."""
    n = len(u)
    w = list(u)
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]  # columns as rows: U[j] is column j
    # reduce with euclid across columns
    while True:
        nz = [j for j in range(n) if w[j] != 0]
        if len(nz) <= 1:
            break
        j0 = min(nz, key=lambda j: abs(w[j]))
        for j in nz:
            if j != j0:
                q = w[j] // w[j0]
                w[j] -= q * w[j0]
                U[j] = [a - q * b for a, b in zip(U[j], U[j0])]
    return [U[j] for j in range(n) if w[j] == 0]


def saturate(R, piv, n):
    """integer basis of (Q-span of rows R) cap Z^n; R is in rref with pivot columns piv."""
    k = len(R)
    nonp = [j for j in range(n) if j not in piv]
    X = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    for col in nonp:
        cvec = [R[i][col] for i in range(k)]
        s = [sum(F(X[r][i]) * cvec[i] for i in range(k)) for r in range(k)]
        q = 1
        for v in s:
            q = q * v.denominator // math.gcd(q, v.denominator)
        if q == 1:
            continue
        u = [int(v * q) for v in s]
        ker = kernel_gcd_row(u + [-q])
        Y = [row[:k] for row in ker]
        X = [[sum(Y[a][r] * X[r][i] for r in range(k)) for i in range(k)] for a in range(len(Y))]
    Y = []
    for xr in X:
        y = [sum(F(xr[i]) * R[i][j] for i in range(k)) for j in range(n)]
        assert all(v.denominator == 1 for v in y)
        Y.append([int(v) for v in y])
    return Y


def lll_rows(B):
    dm = DomainMatrix([[ZZ(v) for v in r] for r in B], (len(B), len(B[0])), ZZ).lll()
    return [[int(x) for x in r] for r in dm.to_list()]


def form(C, u, v):
    n = len(C)
    return sum(u[i] * C[i][j] * v[j] for i in range(n) for j in range(n) if C[i][j] and u[i] and v[j])


def gram(C, B):
    n = len(C)
    CB = [[sum(C[i][j] * b[j] for j in range(n) if b[j]) for i in range(n)] for b in B]
    return [[sum(b[i] * cb[i] for i in range(n)) for cb in CB] for b in B]


def fp_enum(G, bound):
    """all nonzero x (integer coords) with x^T G x <= bound (float enumeration, exact recheck)."""
    n = len(G)
    A = np.array(G, dtype=float)
    Lc = np.linalg.cholesky(A)  # A = L L^T ; x^T A x = |L^T x|^2
    R = Lc.T
    out = []
    x = [0] * n
    eps = 1e-6

    def rec(i, rem):
        if i < 0:
            out.append(tuple(x)); return
        # coordinate i: R[i,i]*x_i + sum_{j>i} R[i,j] x_j
        c = sum(R[i, j] * x[j] for j in range(i + 1, n))
        r = math.sqrt(max(rem, 0)) / R[i, i]
        lo = math.ceil(-c / R[i, i] - r - eps); hi = math.floor(-c / R[i, i] + r + eps)
        for xi in range(lo, hi + 1):
            t = R[i, i] * xi + c
            if t * t <= rem + eps:
                x[i] = xi
                rec(i - 1, rem - t * t)
        x[i] = 0
    rec(n - 1, bound)
    res = []
    for v in out:
        if any(v):
            nv = sum(v[i] * G[i][j] * v[j] for i in range(n) for j in range(n))
            if nv <= bound:
                res.append((v, nv))
    return res


def mat_inv_frac(M):
    return [[F(int(x.numerator), int(x.denominator)) for x in row] for row in sp.Matrix(M).inv().tolist()]


# ------------------------------------------------------------------ E38
N = 38
C38 = cartan_N(N)
F38, G38, T38 = bip(C38)
Phi30 = cyc(30)
K = polyM(Phi30, T38)
R, piv = rref_nullspace(K)
print("kernel dim", len(R), "pivots", piv[:8], time.time() - t0)
assert len(R) == 8
nonp_nonint = any(R[i][j].denominator != 1 for i in range(8) for j in range(N))
OUT["E38_kernel_dim"] = len(R)
OUT["E38_pivots"] = piv
B = saturate(R, piv, N)
OUT["E38_rref_basis_already_integral"] = not nonp_nonint
# check first 8 columns identity form (pivot = nodes 1..8)?
print("pivots", piv)
# basis of Z-lattice; check zero node 9 and v8+v10 = 0
for b in B:
    assert b[8] == 0 and b[7] + b[9] == 0
# pocket basis in 'a' coordinates (first 8 coords) if pivots are 0..7
a_is_coords = (piv == list(range(8)))
OUT["E38_pivots_are_E8_nodes"] = a_is_coords
G38p = gram(C38, B)
detG = sp.Matrix(G38p).det()
sh = fp_enum(G38p, 40)
mn = min(nv for _, nv in sh)
cnt = Counter(nv for _, nv in sh)
OUT["E38_det"] = int(detG)
OUT["E38_min"] = mn
OUT["E38_theta_to_40"] = {int(k): v for k, v in sorted(cnt.items())}
print("det", detG, "min", mn, "theta", sorted(cnt.items())[:8])

# T action on pocket basis (in B coords)
Bm = sp.Matrix(B)  # 8 x 38
def act(Tm, vec):
    return [sum(Tm[i][j] * vec[j] for j in range(N) if vec[j]) for i in range(N)]
# coordinates solving: use pivot columns (a)
def coords(v):
    # v lies in span of B; B restricted to pivot cols is invertible
    Bp = sp.Matrix([[b[j] for j in piv] for b in B])
    sol = Bp.T.solve(sp.Matrix([v[j] for j in piv]))
    return sol
Tpocket = []
for b in B:
    Tb = act(T38, b)
    c = coords(Tb)
    assert [sum(c[i] * B[i][j] for i in range(8)) for j in range(N)] == Tb
    Tpocket.append([int(x) for x in c])
Tp = sp.Matrix(Tpocket).T  # columns images
tp_order = None
Pw = sp.eye(8)
for k in range(1, 61):
    Pw = Pw * Tp
    if Pw == sp.eye(8):
        tp_order = k; break
OUT["E38_T_order_on_pocket"] = tp_order
OUT["E38_T15_is_minus_I"] = (Tp ** 15 == -sp.eye(8))

# ------------------------------------------------------------------ (b) coordinates E8 + links
# vector in Z^38 -> (a in Z^8 simple-root coords, c in Z^30 link coefficients)
q = 30
THETA = e8.THETA
def to_ac(v):
    a = [v[k] for k in range(8)]
    c = [0] * q
    # node 9 = n_1 - theta
    a = [a[k] - v[8] * THETA[k] for k in range(8)]
    c[0] += v[8]
    for i in range(1, 30):  # node 9+i = n_i - n_{i-1}  (0-based links)
        coef = v[8 + i]
        c[i] += coef
        c[i - 1] -= coef
    return a, c
# verify embedding reproduces C38 Gram on the simple nodes
def form_ac(x, y):
    a, c = x; a2, c2 = y
    s = sum(a[i] * C8[i][j] * a2[j] for i in range(8) for j in range(8))
    s += sum(c[i] * c2[i] for i in range(q)) * 1 - sum(c) * sum(c2) * 1  # sum c_i c2_j (delta - 1) -> n_i.n_j = -1 (i!=j)
    return s
# n_i.n_j = -1 (i != j), 0 on diagonal: sum_{i,j} c_i c2_j (-1 + delta_ij) = sum c_i c2_i - sum c sum c2
nodes = [[1 if j == i else 0 for j in range(N)] for i in range(N)]
ok = all(form_ac(to_ac(nodes[i]), to_ac(nodes[j])) == C38[i][j] for i in range(N) for j in range(N))
OUT["E38_embedding_reproduces_Cartan"] = ok
print("embedding ok", ok)
AC = [to_ac(b) for b in B]
sumc = [sum(c) for a, c in AC]
OUT["E38_pocket_proper_time_sum_c_all_zero"] = all(s == 0 for s in sumc)
# pocket as graph: a-part matrix A (8x8), link part L (8x30)
A = sp.Matrix([a for a, c in AC])
Lm = sp.Matrix([c for a, c in AC])
OUT["E38_E8_part_det"] = int(A.det())
Cm8 = sp.Matrix(C8)
# link functional per link j: c_j(a): L = A * W  -> W = A^-1 L  (8 x 30), c_j = a . W[:,j]
W = A.inv() * Lm
RHO = []  # rho_j = C8^-1 W[:, j] (vector in simple-root coords): c_j(a) = <a, rho_j>
Cinv = Cm8.inv()
for j in range(q):
    rho = Cinv * W[:, j]
    RHO.append([int(x) for x in rho])
roots_set = set(RO)
OUT["E38_all_rho_are_E8_roots"] = all(tuple(r) in roots_set for r in RHO)
OUT["E38_rho_distinct"] = len(set(map(tuple, RHO)))
# E8 Coxeter element c8 = G8 F8
F8, G8, T8 = bip(cartan_N(8))
c8 = sp.Matrix(T8)
orb = []
v = sp.Matrix(THETA)
for k in range(30):
    orb.append(tuple(int(x) for x in v)); v = c8 * v
OUT["E8_coxeter_order"] = next(k for k in range(1, 61) if c8 ** k == sp.eye(8))
OUT["E38_rho_set_equals_theta_orbit_of_c8"] = (set(map(tuple, RHO)) == set(orb))
# which power: rho_j = c8^{-k} theta etc; and permutation of links by T
pos = {r: k for k, r in enumerate(orb)}
kpow = [pos.get(tuple(r)) for r in RHO]
OUT["E38_link_j_is_c8_power_k_of_theta"] = kpow
# T permutes links: c(T a) : find permutation sigma with RHO[sigma(j)] ... check acts by cyclic shift on k mod 30
shifts = set()
# T on a: a' = c8 a (verify)
Tp_in_a = None
Ta = sp.Matrix([[ (Tp_col := None) ]]) if False else None
# derive a-action: a(T v) from AC: T maps basis b_i -> sum Tpocket; a-action matrix = A^T Tp A^-T  (rows of A are a-parts)
Aact = (A.T * Tp * A.T.inv())  # acts on column a-vectors
OUT["E38_T_on_E8_part_equals_c8"] = (Aact == c8)
# link permutation: c_j(Ta) = <c8 a, rho_j> = <a, c8^-1 rho_j>  => new amplitude j <- link with rho = c8^-1 rho_j ... get permutation
perm = []
for j in range(q):
    r2 = tuple(int(x) for x in (c8.inv() * sp.Matrix(RHO[j])))
    perm.append([i for i in range(q) if tuple(RHO[i]) == r2][0])
cycles = []
seen = set()
for j in range(q):
    if j in seen: continue
    cy = [j]; seen.add(j); k = perm[j]
    while k != j:
        cy.append(k); seen.add(k); k = perm[k]
    cycles.append(len(cy))
OUT["E38_T_permutation_of_30_links_cycle_type"] = cycles

# pocket Gram closed form: G = C8 + sum_j rho_j rho_j^T (in the metric): check
Mq = sp.zeros(8, 8)
for r in RHO:
    rv = sp.Matrix(r)
    w = Cm8 * rv
    Mq += w * w.T
Gform = Cm8 + Mq       # in a coordinates
Gpock_a = A * Cm8 * A.T + Lm * Lm.T - sp.Matrix(sumc) * sp.Matrix(sumc).T
# a-coordinates Gram of pocket (basis = rows of A is a basis of E8: express in a-coordinates)
# Gram in basis B is A C8 A^T + L L^T ; compare with  A (C8 + M) A^T
OUT["E38_Gram_closed_form_C8_plus_sum_rho_rho"] = (sp.Matrix(G38p) == A * Gform * A.T)
OUT["E38_pocket_det_in_a_coords"] = int(Gform.det())
# eigen-structure per Coxeter plane
chi = sp.factor(sp.Matrix(Cinv * Gform).charpoly().as_expr())
OUT["E38_charpoly_C8inv_G"] = str(chi)
ev = np.linalg.eigvals(np.array((Cinv * Gform).tolist(), dtype=float))
OUT["E38_lambda_values_C8inv_G"] = sorted(set(round(float(abs(e)), 9) for e in ev))
# similarity to E8
OUT["E38_n_min_vectors"] = cnt[mn]
OUT["E38_E8_roots_count_for_comparison"] = 240

# 240 roots: orbits under c8, pocket norm of lift, copy/member content
Gm = Gform
def lift_norm(r):
    rv = sp.Matrix(r)
    return int((rv.T * Gm * rv)[0])
rootorb = {}
orbs = []
seenr = set()
for r in RO:
    if r in seenr: continue
    o = []; v = sp.Matrix(r)
    for k in range(30):
        t = tuple(int(x) for x in v); o.append(t); seenr.add(t); v = c8 * v
    orbs.append(o)
OUT["E8_root_orbits_count_sizes"] = [len(o) for o in orbs]
orbtab = []
for i, o in enumerate(orbs):
    ln = lift_norm(o[0])
    assert all(lift_norm(r) == ln for r in o[:3])
    cc = Counter()
    for r in o:
        cp = COPY.get(r)
        if cp in LAB:
            cc[("C%d" % (LAB.index(cp) + 1), SMB["member"](r))] += 1
        else:
            cc["other"] += 1
    neg_in = (tuple(-x for x in o[0]) in set(o))
    orbtab.append({"orbit": i, "contains_theta": tuple(THETA) in set(o), "lift_norm_E8_plus_links": ln,
                   "antipodal_closed": neg_in, "matter_count": sum(v for k_, v in cc.items() if k_ != "other"),
                   "content": {str(k_): v for k_, v in cc.items()}})
OUT["E38_orbit_table"] = orbtab

# (d) projections ||P v_r||^2 = (C8 r)^T G^-1 (C8 r)  [G in a-coords]
Ginv = Gform.inv()
def proj(r):
    w = Cm8 * sp.Matrix(r)
    return (w.T * Ginv * w)[0]
P240 = {r: proj(r) for r in RO}
per_copy = defaultdict(list)
per_cm = defaultdict(list)
for r in RO:
    cp = COPY.get(r)
    if cp in LAB:
        ci = LAB.index(cp) + 1
        per_copy[ci].append(P240[r])
        per_cm[(ci, SMB["member"](r))].append(P240[r])
OUT["E38_copy_means"] = {str(c): str(sum(v) / len(v)) for c, v in sorted(per_copy.items())}
OUT["E38_copy_member_proj"] = {"%d/%s" % k: [str(x) for x in v] for k, v in sorted(per_cm.items())}
quarks = {"u", "d", "u^c", "d^c"}
OUT["E38_quark_lepton_means_per_copy"] = {}
for ci in (1, 2, 3, 4):
    qv = [x for (c, m), v in per_cm.items() if c == ci and m in quarks for x in v]
    lv = [x for (c, m), v in per_cm.items() if c == ci and m not in quarks for x in v]
    OUT["E38_quark_lepton_means_per_copy"][str(ci)] = [str(sum(qv) / len(qv)), str(sum(lv) / len(lv))]
OUT["E38_proj_sum_over_240"] = str(sum(P240.values()))
OUT["E38_proj_240_min_max"] = [str(min(P240.values())), str(max(P240.values()))]

# family weights K = diag per member over copies 1,2,3; M K M singular values at delta = 2/9
def Mmat(delta):
    u = np.exp(1j * delta); P = np.roll(np.eye(3), 1, axis=0)
    return np.eye(3) + (u * P + np.conj(u) * P.T) / math.sqrt(2)
def sv_ratios(Kd, delta=2 / 9):
    M = Mmat(delta)
    s = np.linalg.svd(M @ np.diag(Kd) @ M, compute_uv=False)
    s = sorted(s)
    return s, s[1] / s[0], s[2] / s[1]
base = sv_ratios([1, 1, 1])
OUT["family_K_identity_check"] = {"sv": [float(x) for x in base[0]], "ratios": [float(base[1]), float(base[2])]}
fam = {}
for m in sm.MEMBERS:
    ws = [per_cm[(c, m)] for c in (1, 2, 3)]
    if all(len(w) == 1 for w in ws):
        Kd = [float(w[0]) for w in ws]
        s, r1, r2 = sv_ratios(Kd)
        fam[m] = {"K": [str(w[0]) for w in ws], "ratios": [r1, r2]}
cm3 = [float(sum(per_copy[c]) / len(per_copy[c])) for c in (1, 2, 3)]
s, r1, r2 = sv_ratios(cm3)
fam["copy_means"] = {"K": cm3, "ratios": [r1, r2]}
OUT["family_K_from_pocket"] = fam

# (e) powers of T on E8 roots: copy action
def act_root(k, r):
    return tuple(int(x) for x in (c8 ** k) * sp.Matrix(r))
mat = [r for r in RO if COPY.get(r) in LAB]
matset = set(mat)
powtab = {}
for k in range(1, 31):
    ck = c8 ** k
    img = [tuple(int(x) for x in ck * sp.Matrix(r)) for r in mat]
    inm = sum(1 for t in img if t in matset)
    fixed = sum(1 for r, t in zip(mat, img) if r == t)
    copymap = Counter()
    for r, t in zip(mat, img):
        cp2 = COPY.get(t)
        copymap[("C%d" % (LAB.index(COPY[r]) + 1), ("C%d" % (LAB.index(cp2) + 1)) if cp2 in LAB else ("mirror/force" if cp2 else "?"))] += 1
    order = 30 // math.gcd(30, k)
    powtab[k] = {"order": order, "matter_to_matter": inm, "fixed": fixed, "fixed_space_dim": int(8 - (sp.eye(8) - ck).rank()),
                 "copymap": {"%s->%s" % kk: v for kk, v in sorted(copymap.items())}}
OUT["E38_powers_of_T_on_matter"] = powtab
# opposite of matter root
opp_in_matter = sum(1 for r in mat if tuple(-x for x in r) in matset)
OUT["E8_opposite_of_matter_root_is_matter"] = [opp_in_matter, len(mat)]
# T^10 complex structure: eigenvalues
c10 = c8 ** 10
OUT["T10_minpoly_is_x2+x+1"] = (c10 * c10 + c10 + sp.eye(8) == sp.zeros(8, 8))
# eigen exponents
eg = np.linalg.eigvals(np.array(c8.tolist(), dtype=float))
OUT["c8_eigen_exponents_of_30"] = sorted(round((np.angle(e) / (2 * math.pi) * 30) % 30, 6) for e in eg)

print("E38 done", time.time() - t0)

# ------------------------------------------------------------------ E61
def pocket_lattice(Cn, Tm, d):
    n = len(Cn)
    K = polyM(cyc(d), Tm)
    R_, pv = rref_nullspace(K)
    Bm_ = saturate(R_, pv, n)
    return Bm_, pv, len(R_)

N61 = 61
C61 = cartan_N(N61)
F61, G61, T61 = bip(C61)
B8, pv8, k8 = pocket_lattice(C61, T61, 8)
B18, pv18, k18 = pocket_lattice(C61, T61, 18)
print("E61 dims", k8, k18, time.time() - t0)
G8p = gram(C61, B8); G18p = gram(C61, B18)
cross = [[form(C61, b1, b2) for b2 in B18] for b1 in B8]
Ball = B8 + B18
Gall = gram(C61, Ball)
# saturation of B8+B18 inside ker(Phi8 Phi18)
K10 = polyM(cyc(8), T61)
K10 = mm(polyM(cyc(18), T61), K10)
R10, pv10 = rref_nullspace(K10)
B10 = saturate(R10, pv10, N61)
G10 = gram(C61, B10)
det8 = int(sp.Matrix(G8p).det()); det18 = int(sp.Matrix(G18p).det()); det10 = int(sp.Matrix(G10).det()); detall = int(sp.Matrix(Gall).det())
zero8 = [j + 1 for j in range(N61) if all(b[j] == 0 for b in B8)]
zero18 = [j + 1 for j in range(N61) if all(b[j] == 0 for b in B18)]
zero10 = [j + 1 for j in range(N61) if all(b[j] == 0 for b in B10)]
# E8 part and link part ranks
def part_ranks(Bs):
    AC_ = [to_ac_n(b) for b in Bs]
    return AC_
def to_ac_n(v):
    nn = len(v)
    a = [v[k] - v[8] * THETA[k] for k in range(8)]
    c = [0] * (nn - 8)
    c[0] += v[8]
    for i in range(1, nn - 8):
        c[i] += v[8 + i]; c[i - 1] -= v[8 + i]
    return a, c
def rank(M):
    return sp.Matrix(M).rank()
ac8 = [to_ac_n(b) for b in B8]; ac18 = [to_ac_n(b) for b in B18]
r8 = {"E8_part_rank_V8": rank([a for a, c in ac8]), "E8_part_rank_V18": rank([a for a, c in ac18]),
      "E8_part_rank_V8+V18": rank([a for a, c in ac8 + ac18]),
      "link_part_rank_V8": rank([c for a, c in ac8]), "link_part_rank_V18": rank([c for a, c in ac18]),
      "link_part_rank_V8+V18": rank([c for a, c in ac8 + ac18]),
      "sum_c_zero_V8": all(sum(c) == 0 for a, c in ac8), "sum_c_zero_V18": all(sum(c) == 0 for a, c in ac18)}
# which sublattice of E8: V8's E8 part inside D5 (nodes 1..5 only)? V18 inside E7 (nodes 1..7)?
r8["V8_E8_part_supported_on_nodes_1_5_when_v9_zero"] = all(all(b[j] == 0 for j in range(5, 9)) for b in B8)
r8["V18_E8_part_supported_on_nodes_1_7"] = all(all(b[j] == 0 for j in range(7, 9)) for b in B18)
# torus angles / periods
def order_on(Bs, Tm, maxk=400):
    # action on lattice basis
    n = len(Tm)
    Bsm = sp.Matrix(Bs)
    pv = rref_nullspace.__name__  # unused
    # solve coords via least squares on rationals
    cols = []
    for b in Bs:
        Tb = [sum(Tm[i][j] * b[j] for j in range(n) if b[j]) for i in range(n)]
        sol = (Bsm * Bsm.T).inv() * Bsm * sp.Matrix(Tb)
        cols.append(sol)
    return sp.Matrix.hstack(*cols)
T8mat = order_on(B8, T61); T18mat = order_on(B18, T61)
def ordr(M, mx=100):
    P = sp.eye(M.shape[0])
    for k in range(1, mx):
        P = P * M
        if P == sp.eye(M.shape[0]): return k
ev8 = np.linalg.eigvals(np.array(T8mat.tolist(), dtype=float)); ev18 = np.linalg.eigvals(np.array(T18mat.tolist(), dtype=float))
sat_index = None
# index of Z B8 + Z B18 in B10: |det(G_all)| / det(G10) = index^2
idx2 = F(detall, det10)
min10 = min(nv for _, nv in fp_enum(G10, 40)) if False else None
E61 = {"dim_V8": k8, "dim_V18": k18, "zero_nodes_V8": zero8, "zero_nodes_V18": zero18, "zero_nodes_10": zero10,
       "det_V8": det8, "det_V18": det18, "det_B8+B18": detall, "det_sat10": det10, "index_squared": str(idx2),
       "cross_gram_all_zero": all(v == 0 for r in cross for v in r), "T_order_V8": ordr(T8mat), "T_order_V18": ordr(T18mat),
       "angles_V8_over_2pi_times_8": sorted(round(float((np.angle(e) / (2 * math.pi) * 8) % 8), 6) for e in ev8),
       "angles_V18_over_2pi_times_18": sorted(round(float((np.angle(e) / (2 * math.pi) * 18) % 18), 6) for e in ev18),
       "ranks": r8}
sh8 = fp_enum(G8p, 40); sh18 = fp_enum(G18p, 40)
E61["min_V8"] = min(nv for _, nv in sh8); E61["min_V18"] = min(nv for _, nv in sh18)
E61["n_min_V8"] = sum(1 for _, nv in sh8 if nv == E61["min_V8"]); E61["n_min_V18"] = sum(1 for _, nv in sh18 if nv == E61["min_V18"])
# blocks: components after deleting zero nodes
def comps(deleted, n):
    out = []; cur = []
    for j in range(1, n + 1):
        if j in deleted:
            if cur: out.append(cur); cur = []
        else:
            cur.append(j)
    if cur: out.append(cur)
    return out
def comp_type(cmp_nodes):
    return "len%d[%d..%d]" % (len(cmp_nodes), cmp_nodes[0], cmp_nodes[-1])
E61["V8_components"] = [comp_type(c) for c in comps(set(zero8), N61)]
E61["V18_components"] = [comp_type(c) for c in comps(set(zero18), N61)]
# projections of 240 roots on V8, V18, joint: per copy means
def pocket_proj(Bs, Gp):
    Gi = sp.Matrix(Gp).inv()
    res = {}
    n = len(Bs[0])
    for r in RO:
        v = list(r) + [0] * (n - 8)
        bvec = sp.Matrix([form(C61, v, b) for b in Bs])
        res[r] = (bvec.T * Gi * bvec)[0]
    return res
p8 = pocket_proj(B8, G8p); p18 = pocket_proj(B18, G18p)
cm = {}
for lab, pp in (("V8", p8), ("V18", p18), ("V8+V18", {r: p8[r] + p18[r] for r in RO})):
    cm[lab] = {}
    for ci in (1, 2, 3, 4):
        vals = [pp[r] for r in RO if COPY.get(r) == LAB[ci - 1]]
        cm[lab][str(ci)] = str(sum(vals) / len(vals))
E61["copy_means"] = cm
OUT["E61"] = E61
print("E61 done", time.time() - t0)

# ------------------------------------------------------------------ (c) counts table
cands = [("8 = E8 rank (lead of run 1650)", 8), ("10 = pocket's minimal norm", 10), ("29 = directions of space at E38", 29),
         ("30 = links = ticks a day (W=1 one per link)", 30), ("38 = rank of E38", 38), ("60 = minimal vectors of pocket", 60),
         ("240 = E8 roots", 240), ("248 = E8 dimension", 248), ("8x30 = 240 = orbits x ticks", 240), ("1920 = 8*240", 1920)]
tab = []
for name, tw in cands:
    G = 48 / math.pi ** 2 / tw
    S = 3.728919 * tw
    tab.append({"T/W": tw, "name": name, "G=(48/pi^2)W/T": G, "S=3.7289 T/W nats": S, "passes_T>=6.359W": tw >= 6.359224})
OUT["counts_table"] = tab
# ------------------------------------------------------------------ extras (second wave of probes)
# copy x orbit table and link part (roof readings) per copy
rho_arr = [sp.Matrix(r) for r in RHO]
def link_norm(r):
    rv = Cm8 * sp.Matrix(r)
    return sum(int((rv.T * rr)[0]) ** 2 for rr in rho_arr)
orb_of = {}
for i, o in enumerate(orbs):
    for r in o:
        orb_of[r] = i
cop_orb = defaultdict(Counter); cop_link = defaultdict(list)
for r in RO:
    cp = COPY.get(r)
    if cp in LAB:
        ci = LAB.index(cp) + 1
        cop_orb[ci][orb_of[r]] += 1
        cop_link[ci].append(link_norm(r))
OUT["copy_orbit_counts"] = {str(c): dict(sorted(v.items())) for c, v in cop_orb.items()}
OUT["copy_mean_link_part_sum_roof_readings_sq"] = {str(c): str(F(sum(v), len(v))) for c, v in cop_link.items()}
# roof reading <r,theta> distribution per copy
roof = defaultdict(Counter)
for r in RO:
    cp = COPY.get(r)
    if cp in LAB:
        roof[LAB.index(cp) + 1][r[7]] += 1       # coefficient on node 8 = <r, theta>
OUT["copy_roof_reading_node8_coefficient"] = {str(c): dict(sorted(v.items())) for c, v in roof.items()}
# per member mean pocket projection (average over the copy's roots of that member and over copies 1-3)
mem_mean = {}
for m in sm.MEMBERS:
    mem_mean[m] = {str(c): str(sum(per_cm[(c, m)]) / len(per_cm[(c, m)])) for c in (1, 2, 3, 4) if (c, m) in per_cm}
OUT["member_mean_projection"] = mem_mean
# family weights with member-averaged K (quarks too) and delta-equivalent shift of the first ratio
Fam2 = {}
for m in sm.MEMBERS:
    Kd = [float(sum(per_cm[(c, m)]) / len(per_cm[(c, m)])) for c in (1, 2, 3)]
    s, r1, r2 = sv_ratios(Kd)
    Fam2[m] = {"K": Kd, "ratios": [r1, r2]}
OUT["family_K_member_averaged"] = Fam2
# delta shift giving the same first ratio with K = identity
from scipy.optimize import brentq
def r1_of(d): return sv_ratios([1, 1, 1], d)[1]
for key in ("nu", "e^c", "u", "d"):
    tgt = Fam2[key]["ratios"][0]
    OUT.setdefault("delta_equivalent_of_pocket_weights", {})[key] = float(brentq(lambda d: r1_of(d) - tgt, 0.15, 0.3))
# E61 time component: v_9 on pockets (sum of links), and minimal vectors
tcomp = {}
for lab, Bs, Gp in (("V8", B8, G8p), ("V18", B18, G18p)):
    sh = fp_enum(Gp, 40)
    mn_ = min(nv for _, nv in sh)
    vals = Counter()
    for x, nv in sh:
        if nv == mn_:
            v = [sum(x[i] * Bs[i][j] for i in range(len(Bs))) for j in range(N61)]
            vals[v[8]] += 1
    tcomp[lab] = {"min_norm": mn_, "v9_on_minimal_vectors": dict(sorted(vals.items()))}
# is the time functional v9 non-zero on the pocket (rank) and T-average zero
tcomp["V8_v9_row"] = [b[8] for b in B8]; tcomp["V18_v9_row"] = [b[8] for b in B18]
OUT["E61_time_component"] = tcomp
# E38: v9 identically zero
OUT["E38_v9_zero_on_pocket"] = all(b[8] == 0 for b in B)
OUT["time_s"] = time.time() - t0
json.dump(OUT, open("<local-path>", "w"), indent=1, default=str)
print("done", OUT["time_s"])
