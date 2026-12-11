"""run2132: gauge, Lorentz-invariance and Lagrangian conditions on the 12 coefficients of the 1PN two-body EOM.
All symbolic (sympy) in 3D; coefficients are read off by sampling the exact expressions at random rational
states and solving the linear system exactly (rationals), so every number below is exact.
(1) gauge: delta x_1 = alpha m2 n, delta x_2 = -alpha m1 n (the only 1PN contact transformation of the form
    m_other x (O(1) vector), analytic in v; velocity terms in delta x are 1.5PN or higher, a time shift
    t -> t + lambda d_t chi moves trajectories at 2PN).  delta F_1 = d^2(delta x_1)/dt^2 - (delta r . grad) F_N.
(2) Lorentz: invariance under the infinitesimal boost t' = t - w.x, x' = x - w t, at first order in w, 1PN:
    (w.d_v1 + w.d_v2) F_P = (grad F_N . v2)(w.r) - 2 F_N (w.v1) - v1 (w.F_N),  F_N = -m2 r/|r|^3.
(3) Lagrangian: L = sum m v^2/2 + k sum m v^4 + m1 m2/r + (m1 m2/r)[A(v1^2+v2^2) + B v1.v2 + C (n.v1)(n.v2)
    + E((n.v1)^2+(n.v2)^2)] - D m1 m2 (m1+m2)/(2 r^2); Euler-Lagrange with Newtonian accelerations in 1PN terms."""
import json, random, sys, sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
DM = lambda M: DomainMatrix.from_Matrix(M).convert_to(QQ)
sys.stdout.reconfigure(line_buffering=True)

NAMES = ['a1', 'a2', 'a3', 'a4', 'a5', 'a6', 'a7', 'a8', 'b1', 'b2', 'b3', 'b4']
X1 = sp.Matrix(sp.symbols('x1:4')); X2 = sp.Matrix(sp.symbols('y1:4'))
V1 = sp.Matrix(sp.symbols('v1:4')); V2 = sp.Matrix(sp.symbols('u1:4'))
m1, m2 = sp.symbols('m1 m2', positive=True)
cs = sp.symbols('c1:13')
dot = lambda a, b: (a.T * b)[0]
R = X1 - X2; r = sp.sqrt(dot(R, R)); n = R / r

def basis_vec(n, v1, v2, m1, m2, r):
    sc = [dot(v1, v1), dot(v1, v2), dot(v2, v2), dot(n, v1) ** 2, dot(n, v1) * dot(n, v2), dot(n, v2) ** 2, m1 / r, m2 / r]
    cols = [s * n for s in sc] + [v1 * dot(n, v1), v1 * dot(n, v2), v2 * dot(n, v1), v2 * dot(n, v2)]
    return cols                                   # F_P,1 = (m2/r^2) sum_k c_k cols[k]
COLS1 = basis_vec(n, V1, V2, m1, m2, r)
FP1 = (m2 / r ** 2) * sum((cs[k] * COLS1[k] for k in range(12)), sp.zeros(3, 1))
FN1 = -m2 * R / r ** 3; FN2 = m1 * R / r ** 3

def ddt(expr):
    """total time derivative along Newtonian motion (positions -> velocities -> Newtonian accelerations)."""
    out = sp.zeros(*expr.shape) if hasattr(expr, 'shape') else 0
    for xs, vs, acc in ((X1, V1, FN1), (X2, V2, FN2)):
        for k in range(3):
            out = out + sp.diff(expr, xs[k]) * vs[k] + sp.diff(expr, vs[k]) * acc[k]
    return out

rng = random.Random(2132)
def rnd(): return sp.Rational(rng.randint(-9, 9), rng.randint(1, 5))
def sample():
    s = {}
    q = list(rng.choice([(1, 2, 2), (2, 3, 6), (2, 6, 9), (4, 4, 7), (1, 4, 8), (2, 10, 11)])); rng.shuffle(q)
    sc = sp.Rational(rng.randint(1, 9), rng.randint(1, 4))      # |x1 - x2| rational
    for kk in range(3):
        s[X2[kk]] = rnd(); s[X1[kk]] = s[X2[kk]] + sc * q[kk] * rng.choice((1, -1))
    for v in list(V1) + list(V2): s[v] = rnd()
    s[m1] = sp.Rational(rng.randint(1, 9), 7); s[m2] = sp.Rational(rng.randint(1, 9), 5)
    return s

def read_coeffs(vec_expr, nsamp=16):
    """write a 3-vector expression (body 1's 1PN acceleration) as (m2/r^2) sum c_k cols_k; exact solve."""
    rows, rhs = [], []
    for _ in range(nsamp):
        s = sample(); pref = (m2 / r ** 2).xreplace(s)
        cols = [c.xreplace(s) for c in COLS1]; val = vec_expr.xreplace(s)
        for comp in range(3):
            rows.append([sp.Rational(pref * c[comp]) for c in cols]); rhs.append(sp.Rational(val[comp]))
    A = sp.Matrix(rows); bvec = sp.Matrix(rhs)
    sol = DM(A.T * A).lu_solve(DM(A.T * bvec)).to_Matrix()
    assert all(z == 0 for z in (A * sol - bvec)), 'not in the basis'
    return [sp.nsimplify(z) for z in sol]

if __name__ == '__main__':
    out = {}
    # (1) gauge
    al = sp.Symbol('alpha')
    dx1 = al * m2 * n; dx2 = -al * m1 * n
    dF = ddt(ddt(dx1)) - sum(((dx1 - dx2)[k] * sp.diff(FN1, X1[k]) for k in range(3)), sp.zeros(3, 1))
    G = read_coeffs(dF.subs(al, 1)); out['gauge_alpha_direction'] = [str(z) for z in G]
    print('gauge  delta x_1 = alpha m2 n:  delta c / alpha =', dict(zip(NAMES, G)))
    # (2) Lorentz: residual is affine in c; collect linear conditions
    w = sp.Matrix(sp.symbols('w1:4'))
    lhs = sum((w[k] * (sp.diff(FP1, V1[k]) + sp.diff(FP1, V2[k])) for k in range(3)), sp.zeros(3, 1))
    gradFN_v2 = sum((sp.diff(FN1, X1[k]) * V2[k] for k in range(3)), sp.zeros(3, 1))
    rhs = gradFN_v2 * dot(w, R) - 2 * FN1 * dot(w, V1) - V1 * dot(w, FN1)
    res = lhs - rhs
    conds = []
    for _ in range(16):
        s = sample(); s.update({w[k]: rnd() for k in range(3)})
        for comp in range(3): conds.append(sp.expand(res[comp].xreplace(s)))
    Mc = sp.Matrix([[sp.diff(e, c) for c in cs] for e in conds]); b0 = sp.Matrix([-e.subs({c: 0 for c in cs}) for e in conds])
    rk = DM(Mc).rank(); print('Lorentz: rank of conditions', rk, '-> invariant family dim', 12 - rk)
    aug = DM(Mc.row_join(b0)).rref()[0].to_Matrix()
    lor = [sp.nsimplify(sum(row[k] * cs[k] for k in range(12)) - row[12]) for row in aug.tolist() if any(row[:12])]
    print('Lorentz conditions (each = 0):'); [print('  ', e) for e in lor]
    out['lorentz_conditions'] = [str(e) for e in lor]
    # (3) Lagrangian family
    k, A, B, C, E, D = sp.symbols('k A B C E D')
    L = (m1 * dot(V1, V1) + m2 * dot(V2, V2)) / 2 + k * (m1 * dot(V1, V1) ** 2 + m2 * dot(V2, V2) ** 2) + m1 * m2 / r \
        + (m1 * m2 / r) * (A * (dot(V1, V1) + dot(V2, V2)) + B * dot(V1, V2) + C * dot(n, V1) * dot(n, V2) + E * (dot(n, V1) ** 2 + dot(n, V2) ** 2)) \
        - D * m1 * m2 * (m1 + m2) / (2 * r ** 2)
    p1 = sp.Matrix([sp.diff(L, V1[j]) for j in range(3)]); f1 = sp.Matrix([sp.diff(L, X1[j]) for j in range(3)])
    p1_1pn = p1 - m1 * V1
    acc1 = (f1 - ddt(p1_1pn)) / m1 - FN1          # 1PN part of a_1
    lag = {}
    for par in (k, A, B, C, E, D):
        sub = {q: (1 if q == par else 0) for q in (k, A, B, C, E, D)}
        lag[str(par)] = read_coeffs(acc1.subs(sub))
        print(f'Lagrangian column d c/d{par}:', lag[str(par)])
    out['lagrangian_columns'] = {kk: [str(z) for z in v] for kk, v in lag.items()}
    json.dump(out, open('<local-path>', 'w'), indent=1)
