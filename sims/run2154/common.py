"""run2154: shared tables, exact (integers and sympy rationals), built from physics/ only."""
import sys, os, json, time, itertools, collections
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
import sympy as sp
from physics import e8, tick

T0 = time.time()
R = np.array(e8.ROOTS, dtype=np.int64)
C8 = np.array(e8.CARTAN, dtype=np.int64)
PR = (R @ C8 @ R.T).astype(np.int64)
INDEX = e8.INDEX
TH = np.array(e8.THETA, dtype=np.int64)
WT = np.array(tick.tick_matrix(), dtype=np.int64)                      # W = s_theta c, standard order
CM = np.array(e8.word((4, 2, 3, 5, 1, 6, 7, 8)), dtype=np.int64)       # c, the eight reflections
idx = lambda v: INDEX[tuple(int(t) for t in v)]
WPERM = np.array([idx(WT @ R[i]) for i in range(240)])
NEG = np.array([idx(-R[i]) for i in range(240)])
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
BDAY = np.array(tick.day_vector(), dtype=np.int64)
SIGMA = (R @ C8 @ U2).astype(np.int64)
FDAY = (R @ C8 @ BDAY).astype(np.int64)
BITS = np.array([tick.bits(r) for r in e8.ROOTS])
assert (FDAY == BITS.sum(1)).all()
assert ((np.eye(8, dtype=np.int64) - np.outer(TH, TH @ C8)) @ CM == WT).all()
ip = lambda u, v: (np.asarray(u) @ C8 @ np.asarray(v))

# ---- exact projectors: P_i = (1/30) sum_t c_i(t) W^t ------------------------------------------
Ws = sp.Matrix(WT.tolist()); Cs = sp.Matrix(C8.tolist())
POW = [sp.eye(8)]
for _ in range(30):
    POW.append(Ws * POW[-1])
assert POW[30] == sp.eye(8)
def poly(coef):
    M = sp.zeros(8, 8)
    for t in range(30):
        M += sp.Rational(coef(t), 30) * POW[t]
    return M
P1 = poly(lambda t: 1)
P2 = poly(lambda t: (-1) ** t)
P3 = poly(lambda t: 2 if t % 3 == 0 else -1)
P5 = poly(lambda t: 4 if t % 5 == 0 else -1)
KK = poly(lambda t: {0: 0, 1: 5, 4: 5, 2: -5, 3: -5}[t % 5])           # sqrt5 (P5' - P5''), rational
PROJ = {'1': P1, '2': P2, '3': P3, '5': P5}
col = lambda v: sp.Matrix([int(t) for t in v])
sip = lambda u, v: (u.T * Cs * v)[0, 0]


def orbit(r):
    o = [r]
    while WPERM[o[-1]] != r:
        o.append(int(WPERM[o[-1]]))
    return o
RING = np.array([len(orbit(i)) for i in range(240)])

# ---- the eight places (run 2153) ----------------------------------------------------------------
FIVE = [i for i in range(240) if FDAY[i] == -6]
assert len(FIVE) == 5 and all(PR[i, j] == 1 for i in FIVE for j in FIVE if i != j)
JOIN = [i for i in range(240) if i not in FIVE and all(PR[i, j] == 1 for j in FIVE)]
assert len(JOIN) == 6
THREE = {0: [i for i in JOIN if SIGMA[i] == -1], 1: [i for i in JOIN if SIGMA[i] == 1]}
SETS = {s: FIVE + THREE[s] for s in (0, 1)}
for s in (0, 1):
    assert len(SETS[s]) == 8 and all(PR[i, j] == 1 for i in SETS[s] for j in SETS[s] if i != j)


def classes(s):
    """sort the 240 over the set of eight s: name -> list of root indices"""
    out = collections.defaultdict(list)
    for i in range(240):
        p = sorted(int(PR[i, j]) for j in SETS[s])
        pos, negs = p.count(1), p.count(-1)
        if 2 in p: nm = 'place'
        elif -2 in p: nm = 'opposite of a place'
        elif pos == 1 and negs == 1: nm = 'mover'
        elif pos == 3 and negs == 0: nm = 'fills three'
        elif negs == 3 and pos == 0: nm = 'against three'
        elif pos == 6: nm = 'fills six'
        elif negs == 6: nm = 'against six'
        else: raise ValueError(p)
        out[nm].append(i)
    return out


def mover_kind(i, s):
    plus = [j for j in SETS[s] if PR[i, j] == 1][0]; minus = [j for j in SETS[s] if PR[i, j] == -1][0]
    a, b = plus in FIVE, minus in FIVE
    return 'within the five' if a and b else 'within the three' if not a and not b else 'between'


# ---- integer lattice helpers --------------------------------------------------------------------
def hnf(rows):
    """basis (list of integer rows) of the lattice spanned by integer rows (row echelon by gcd steps)"""
    A = [[int(x) for x in r] for r in rows]
    n = len(A[0]) if A else 0
    out, c = [], 0
    while A and c < n:
        A = [r for r in A if any(r)]
        piv = [r for r in A if r[c] != 0]
        if not piv:
            c += 1; continue
        while len(piv) > 1:
            piv.sort(key=lambda r: abs(r[c]))
            p = piv[0]
            for r in piv[1:]:
                q = r[c] // p[c]
                for k in range(n): r[k] -= q * p[k]
            piv = [r for r in piv if r[c] != 0]
        p = piv[0]
        out.append(p[:]); A = [r for r in A if r is not p and any(r)]
        c += 1
    return out


def int_kernel(N):
    """basis of {x in Z^n : N x = 0}, N integer m x n (saturated by construction)"""
    N = [[int(x) for x in r] for r in N]
    m, n = len(N), len(N[0])
    rows = [[N[i][j] for i in range(m)] + [int(j == k) for k in range(n)] for j in range(n)]
    out, c = [], 0
    A = rows
    while c < m:
        piv = [r for r in A if r[c] != 0]
        while len(piv) > 1:
            piv.sort(key=lambda r: abs(r[c]))
            p = piv[0]
            for r in piv[1:]:
                q = r[c] // p[c]
                for k in range(m + n): r[k] -= q * p[k]
            piv = [r for r in piv if r[c] != 0]
        if piv:
            A = [r for r in A if r is not piv[0]]
        c += 1
    return [r[m:] for r in A]


def gram(B):
    B = sp.Matrix(B)
    return B * Cs * B.T


def in_lattice(B, v):
    """is integer v in the lattice with basis rows B"""
    Bm = sp.Matrix(B); G = Bm * Cs * Bm.T
    c = G.inv() * (Bm * Cs * col(v))
    return (Bm.T * c == col(v)) and all(x.is_integer for x in c)


def roots_in(B):
    return [i for i in range(240) if in_lattice(B, R[i])]


def snf_diag(B):
    from sympy.matrices.normalforms import smith_normal_form
    S = smith_normal_form(sp.Matrix(B), domain=sp.ZZ)
    return sorted(abs(int(S[i, i])) for i in range(min(S.shape)))


def jd(o):
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, np.ndarray): return o.tolist()
    return str(o)


def save(key, res):
    f = os.path.join(HERE, 'results.json')
    try:
        allr = json.load(open(f))
    except Exception:
        allr = {}
    allr[key] = res
    json.dump(allr, open(f, 'w'), indent=1, default=jd)


def log(*msg):
    print(f"[{time.time() - T0:6.1f}s]", *msg, flush=True)


def cnt(it):
    return {str(k): v for k, v in sorted(collections.Counter(it).items(), key=lambda kv: str(kv[0]))}
