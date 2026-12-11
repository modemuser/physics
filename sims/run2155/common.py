"""run2155: shared exact tables. E8 side from run 2154's common (read only), M and W_12 as in run 2150."""
import sys, os, json, time, itertools, collections, importlib.util
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
import sympy as sp
from physics import e8, tick, spacetime

spec = importlib.util.spec_from_file_location('c54', os.path.join(ROOT, 'sims', 'run2154', 'common.py'))
c54 = importlib.util.module_from_spec(spec); spec.loader.exec_module(c54)
c54.HERE = HERE                                     # so that nothing is ever written into run2154
T0 = time.time()
Rt = sp.Rational
x_ = sp.symbols('x')

R, C8, TH, WT, U2, BDAY = c54.R, c54.C8, c54.TH, c54.WT, c54.U2, c54.BDAY
Ws, Cs = c54.Ws, c54.Cs
P1, P2, P3, P5 = c54.P1, c54.P2, c54.P3, c54.P5
PV4 = P1 + P2 + P3
FDAY, SIGMA = c54.FDAY, c54.SIGMA
col = c54.col
sip = c54.sip
b = col(BDAY); u2 = col(U2); th = col(TH)

# ---- V4 = b + u2 + plane of thirds; basis (b, u2, r1, r2), r1, r2 simple roots of the A2 in the plane -------------
A2ROOTS = [i for i in range(240) if P3 * col(R[i]) == col(R[i])]
assert len(A2ROOTS) == 6
r1 = col(R[A2ROOTS[0]])
r2 = [col(R[i]) for i in A2ROOTS if sip(col(R[i]), r1) == -1 and Ws * r1 == col(R[i])]
if not r2:
    r2 = [col(R[i]) for i in A2ROOTS if sip(col(R[i]), r1) == -1]
r2 = r2[0]
BV = sp.Matrix.hstack(b, u2, r1, r2)                # 8 x 4, columns the basis of V4
GV = BV.T * Cs * BV                                 # E8's form on V4 in this basis
assert GV == sp.Matrix([[30, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, -1], [0, 0, -1, 2]])
def v4c(v):
    """coordinates in (b, u2, r1, r2) of the V4 part of an 8-vector"""
    return GV.inv() * (BV.T * Cs * v)
WV = sp.Matrix.hstack(*[v4c(Ws * BV[:, j]) for j in range(4)])   # the tick on V4 in this basis
assert BV * WV == Ws * BV
E1 = sp.diag(30, 0, 0, 0); E2 = sp.diag(0, 2, 0, 0); E3 = sp.diag(0, 0, sp.Matrix([[2, -1], [-1, 2]]))
def qform(c1, c2, c3):
    return c1 * E1 + c2 * E2 + c3 * E3

# ---- M: link coordinates, Gram 1 - J ---------------------------------------------------------------------------------
GM = sp.eye(4) - sp.ones(4, 4)
TAU = sp.Matrix([1, 1, 1, 1]); DELP = sp.Matrix([1, -1, 1, -1])
S2 = sp.Matrix([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])    # twice the space parts s_i (rows)
def qM(x, y=None):
    y = x if y is None else y
    return (x.T * GM * y)[0, 0]
def Tof(x):
    return sum(x)
def space(x):
    """space part (3 numbers, cube side 1)"""
    return (S2.T * x) / 2
TARGET = sp.Poly((x_ - 1) * (x_ + 1) * (x_**2 + x_ + 1), x_)
def cp(g):
    return sp.Poly(g.charpoly(x_).as_expr(), x_)
def is_isom(g):
    return g.T * GM * g == GM
def perm_matrix(p):
    g = sp.zeros(4, 4)
    for i, j in enumerate(p):
        g[j, i] = 1
    return g
def is_sq(q):
    q = sp.Rational(q)
    if q < 0: return False
    return sp.sqrt(q).is_rational

def g_from(v1, v2, sense=1):
    """the isometry fixing v1, reversing v2, turning the orthogonal plane by a third; None if not rational"""
    assert qM(v1, v2) == 0
    N = sp.Matrix.vstack((GM * v1).T, (GM * v2).T).nullspace()
    p, q = N
    q = q - qM(p, q) / qM(p) * p
    Gp = sp.Matrix([[qM(p), 0], [0, qM(q)]])
    d = Gp.det()
    if not is_sq(d / 3) or d <= 0:
        return None
    k = sp.sqrt(d / 3)
    Jc = Gp.inv() * sp.Matrix([[0, 1], [-1, 0]]) * (k * 3)      # sqrt(det) Gp^-1 eps = sqrt3 x rational: J = Jc / sqrt3, J^2 = -1
    Rp = -sp.eye(2) / 2 + sense * Jc / 2                         # (sqrt3/2) J = Jc/2 ... Jc already carries a factor sqrt3 * sqrt3 k
    Rp = -sp.eye(2) / 2 + sense * (Gp.inv() * sp.Matrix([[0, 1], [-1, 0]]) * k * 3) / 2
    B = sp.Matrix.hstack(v1, v2, p, q)
    g = B * sp.diag(1, -1, Rp) * B.inv()
    assert is_isom(g) and cp(g) == TARGET, (g, cp(g))
    return g

def eig_parts(g):
    v1 = (g - sp.eye(4)).nullspace()[0]; v2 = (g + sp.eye(4)).nullspace()[0]
    pl = (g * g + g + sp.eye(4)).nullspace()
    prim = lambda v: v * sp.ilcm(*[sp.Rational(t).q for t in v]) / sp.igcd(*[sp.Rational(t).p * sp.ilcm(*[sp.Rational(s).q for s in v]) // sp.Rational(t).q for t in v])
    return prim(v1), prim(v2), [prim(p) for p in pl]

# ---- E12 = E8 + M and its own tick (run 2150's construction) ---------------------------------------------------------
LOOP = np.array(e8.word((4, 2, 3, 5, 1, 6, 7, 8)), dtype=np.int64)
THROW = TH @ C8
def Tmat(j):
    M = np.zeros((12, 12), dtype=object)
    M[:8, :8] = LOOP; M[8:, 8:] = np.eye(4, dtype=np.int64)
    row = np.zeros(12, dtype=object); row[:8] = -(THROW @ LOOP)
    for k in range(4):
        if k != j: row[8 + k] = 1
    H = np.zeros((12, 12), dtype=object)
    H[:8, :] = np.outer(TH, row); H[8 + j, :] = row
    return M + H
PL = np.zeros((12, 12), dtype=object)
PL[:8, :8] = np.eye(8, dtype=np.int64)
for k in range(4):
    PL[8 + (k + 1) % 4, 8 + k] = 1
W12 = sp.Matrix((PL.T @ Tmat(0)).tolist())
G12 = sp.diag(Cs, GM)
assert W12.T * G12 * W12 == G12


def jd(o):
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, np.ndarray): return o.tolist()
    if isinstance(o, sp.MatrixBase): return [[str(t) for t in o.row(i)] for i in range(o.rows)]
    return str(o)

def save(key, res):
    f = os.path.join(HERE, 'results.json')
    try: allr = json.load(open(f))
    except Exception: allr = {}
    allr[key] = res
    json.dump(allr, open(f, 'w'), indent=1, default=jd)

def log(*msg):
    print(f"[{time.time() - T0:6.1f}s]", *msg, flush=True)

def vs(v):
    return '(' + ', '.join(str(t) for t in v) + ')'
