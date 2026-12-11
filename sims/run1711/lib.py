"""run 1711 lib: exact forms S_N (from run 1705), operators, projectors, combinations, root subsystems."""
import sys, json, itertools, math
sys.path.insert(0, "<local-path>")
import numpy as np
import sympy as sp
from tower import e8, standard_model as sm

RUNGS = [9, 13, 18, 25, 38]
C = sp.Matrix(e8.CARTAN)
Ci = C.inv()
RO = [tuple(r) for r in e8.ROOTS]
SMB = sm.build(); COPY = SMB["COPY"]; LAB = sm.LAB
_raw = json.load(open("<local-path>"))
S = {int(k): sp.Matrix([[sp.Rational(x) for x in row] for row in v]) for k, v in _raw.items()}
O = {n: Ci * S[n] for n in RUNGS}
vec = lambda r: sp.Matrix(list(r))
MATTER = [r for r in RO if COPY.get(r) in LAB]
ci = lambda r: LAB.index(COPY[r])
T = [sum((vec(r) for r in MATTER if ci(r) == c), sp.zeros(8, 1)) / 16 for c in range(4)]
TH = vec(e8.THETA)
e = lambda i: sp.Matrix([1 if k == i - 1 else 0 for k in range(8)])

def proj(Op):
    cs = Op.columnspace()
    B = sp.Matrix.hstack(*cs)
    return B * (B.T * C * B).inv() * B.T * C, len(cs)

def kernel_roots(Sf):
    return [r for r in RO if all(x == 0 for x in (Sf * vec(r)))]

def ginv_psd(K):
    k = K.rank(); I = []
    for i in range(8):
        J_ = I + [i]
        if K.extract(J_, J_).rank() == len(J_): I = J_
        if len(I) == k: break
    G = sp.zeros(8, 8)
    Gi = K.extract(I, I).inv()
    for a, ia in enumerate(I):
        for b, ib in enumerate(I): G[ia, ib] = Gi[a, b]
    return G
def par_sum(A, B):
    return A * ginv_psd(A + B) * B

CL = [[int(C[i, j]) for j in range(8)] for i in range(8)]
def ip(a, b):
    a = list(a); b = list(b)
    return sum(a[i] * CL[i][j] * b[j] for i in range(8) for j in range(8) if CL[i][j] and a[i] and b[j])

def closure(roots):
    R = set(roots)
    ch = True
    while ch:
        ch = False
        for a in list(R):
            for b in list(R):
                v = tuple(x - ip(vec(a), vec(b)) * y for x, y in zip(a, b))  # s_b(a)
                if v not in R and v in RSET:
                    R.add(v); ch = True
    return R
RSET = set(RO)

def components(roots):
    roots = list(roots); n = len(roots); seen = set(); comps = []
    for i in range(n):
        if i in seen: continue
        st = [i]; comp = []; seen.add(i)
        while st:
            k = st.pop(); comp.append(k)
            for j in range(n):
                if j not in seen and ip(vec(roots[k]), vec(roots[j])) != 0:
                    seen.add(j); st.append(j)
        comps.append([roots[k] for k in comp])
    return comps

def rank_of(roots):
    if not roots: return 0
    return sp.Matrix([list(r) for r in roots]).rank()

def typ(comp):
    r = rank_of(comp); n = len(comp)
    if n == r * (r + 1): return "A%d" % r, math.factorial(r + 1)
    if r >= 4 and n == 2 * r * (r - 1): return "D%d" % r, 2 ** (r - 1) * math.factorial(r)
    if r == 6 and n == 72: return "E6", 51840
    if r == 7 and n == 126: return "E7", 2903040
    if r == 8 and n == 240: return "E8", 696729600
    return "?(%d,%d)" % (r, n), 0

def describe(roots):
    if not roots: return {"n": 0, "type": "none", "order": 1, "maxrank": 0}
    comps = components(roots)
    ts = [typ(c) for c in comps]; order = 1
    for _, o in ts: order *= o
    return {"n": len(roots), "type": "+".join(sorted(t for t, _ in ts)), "order": order,
            "maxrank": max(rank_of(c) for c in comps)}

T16 = [tuple(int(16 * x) for x in t) for t in T]
def three_cycle(roots, limit=300000):
    """is there g in the reflection group of roots with g t1 = t2, g t2 = t3, g t3 = t1 (as vectors)? BFS over images, integers."""
    rs = [tuple(int(x) for x in r) for r in roots]
    if tuple(int(x) for x in e(7)) in rs and tuple(int(x) for x in e(8)) in rs:
        return True, -1          # s_e7 s_e8 is a 3-cycle on t1,t2,t3 (t2 = t1 + e7, t3 = t2 + e8)
    Cr = CL
    Ca = [[sum(Cr[i][j] * a[j] for j in range(8)) for i in range(8)] for a in rs]   # C a, per root
    def refl(v, k):
        p = sum(v[i] * Ca[k][i] for i in range(8))
        return tuple(v[i] - p * rs[k][i] for i in range(8))
    start = tuple(T16); target = (T16[1], T16[2], T16[0])
    seen = {start}; fr = [start]; cnt = 0
    while fr and cnt < limit:
        nf = []
        for tup in fr:
            if tup[:3] == target: return True, len(seen)
            for k in range(len(rs)):
                new = tuple(refl(x, k) for x in tup)
                if new not in seen:
                    seen.add(new); nf.append(new); cnt += 1
        fr = nf
    if fr: return "unknown(BFS cut)", len(seen)
    return (start[:3] == target) or False, len(seen)
