"""Run 2219: can a meeting with a reading supply the far turns run 2218 found missing?

A meeting of the far chronon B with a fresh ancilla chronon E (a unitary W on their 4 joint lines, made of the
machine's own gates: H on any two lines, swaps, the phases i and zeta8 on one line), then a reading of E. With
M = c V / sqrt2^k (c real in Z[sqrt2], c V integral) and n in R = Z[zeta8, 1/2] with n conj(n) = 1 - c^2/2^k:

    W = [[M, -conj(n) I], [n I, M^+]]        (block index = E's line; inside a block B's line)

Outcome 0: B is turned by V (branch = (c/sqrt2^k) (1 x V) psi). Outcome 1: B is turned by n I, i.e. not at all;
meet a fresh ancilla and repeat. Success chance per meeting p = c^2 / 2^k (the identity embedding).

Exact integer arithmetic in Z[zeta8] (polys c0 + c1 z + c2 z^2 + c3 z^3, z^4 = -1) and Z[sqrt2], Fractions in
Q(zeta8). The reach and the split groups of run 2218's T1b are rebuilt with the same code and parameters.
See predictions.md (written first). Writes out.txt and results.json beside this file; nothing elsewhere.
"""
from __future__ import annotations

import itertools
import json
import math
import os
import resource
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from math import gcd

import sympy as sp
from sympy.ntheory import sqrt_mod, nthroot_mod

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = []
T_START = time.time()
PROGRESS = open(os.path.join(HERE, "progress.log"), "w")


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)


def prog(s):
    PROGRESS.write(f"[{time.time() - T_START:7.1f} s, {mem_mb():.0f} MB] {s}\n")
    PROGRESS.flush()


def mem_mb():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / 1e6 if sys.platform == "darwin" else r / 1e3


# ====================================================================== Z[zeta8] (copied from run 2218)
def pmul(p, q):
    r = [0, 0, 0, 0]
    for i in range(4):
        a = p[i]
        if a:
            for j in range(4):
                b = q[j]
                if b:
                    e = i + j
                    if e >= 4:
                        r[e - 4] -= a * b
                    else:
                        r[e] += a * b
    return tuple(r)


def padd(p, q):
    return (p[0] + q[0], p[1] + q[1], p[2] + q[2], p[3] + q[3])


def psub(p, q):
    return (p[0] - q[0], p[1] - q[1], p[2] - q[2], p[3] - q[3])


def pconj(p):          # z -> z^-1 = -z^3
    return (p[0], -p[3], -p[2], -p[1])


def pgal(p, k):        # z -> z^k, k in {1, 3, 5, 7}
    r = [0, 0, 0, 0]
    for j in range(4):
        e = (j * k) % 8
        s = 1
        if e >= 4:
            e -= 4
            s = -1
        r[e] += s * p[j]
    return tuple(r)


def pscale(p, n):
    return (p[0] * n, p[1] * n, p[2] * n, p[3] * n)


ZP = (0, 0, 0, 0)
ONEP = (1, 0, 0, 0)
SQ2P = (0, 1, 0, -1)          # z - z^3 = sqrt2
IP = (0, 0, 1, 0)
IS2P = (0, 1, 0, 1)           # z + z^3 = i sqrt2
ZETAP = (0, 1, 0, 0)


def odd_part(n):
    n = abs(n)
    while n and n % 2 == 0:
        n //= 2
    return n


def norm_poly(p):
    r = p
    for kk in (3, 5, 7):
        r = pmul(r, pgal(p, kk))
    assert r[1] == r[2] == r[3] == 0, r
    return r[0]


def cofactor_conj(p):
    return pmul(pmul(pgal(p, 3), pgal(p, 5)), pgal(p, 7))


def norm_state(k, flat):
    flat = list(flat)
    while k > 0 and all(x % 2 == 0 for x in flat):
        flat = [x // 2 for x in flat]
        k -= 1
    return (k, tuple(flat))


def amp(flat, j):
    return tuple(flat[4 * j:4 * j + 4])


def act(g, st):
    k, flat = st
    N = len(flat) // 4
    if g[0] == "H":
        i, j = g[1], g[2]
        a, b = amp(flat, i), amp(flat, j)
        out = []
        for t in range(N):
            if t == i:
                out.extend(pmul(padd(a, b), SQ2P))
            elif t == j:
                out.extend(pmul(psub(a, b), SQ2P))
            else:
                out.extend(pscale(amp(flat, t), 2))
        return norm_state(k + 1, out)
    flat = list(flat)
    if g[0] == "SW":
        i, j = g[1], g[2]
        flat[4 * i:4 * i + 4], flat[4 * j:4 * j + 4] = flat[4 * j:4 * j + 4], flat[4 * i:4 * i + 4]
        return (k, tuple(flat))
    if g[0] == "PI":
        i = g[1]
        flat[4 * i:4 * i + 4] = pmul(amp(flat, i), IP)
        return (k, tuple(flat))
    if g[0] == "P8":
        i = g[1]
        flat[4 * i:4 * i + 4] = pmul(amp(flat, i), ZETAP)
        return (k, tuple(flat))
    raise ValueError(g)


def gens(N, eighth=True):
    G = []
    for i, j in itertools.combinations(range(N), 2):
        G.append(("H", i, j))
        G.append(("SW", i, j))
    for i in range(N):
        G.append(("PI", i))
        if eighth:
            G.append(("P8", i))
    return G


def reach(N, depth, eighth, cap):
    start = (0, tuple([1, 0, 0, 0] + [0] * (4 * (N - 1))))
    seen = {start}
    front = [start]
    G = gens(N, eighth)
    reached_depth = 0
    for d in range(depth):
        nf = []
        for v in front:
            for g in G:
                u = act(g, v)
                if u not in seen:
                    seen.add(u)
                    nf.append(u)
            if len(seen) > cap:
                break
        front = nf
        reached_depth = d + 1
        if len(seen) > cap:
            break
    return seen, reached_depth


def mat_of(st):
    k, flat = st
    return k, [[amp(flat, 2 * a + b) for b in range(2)] for a in range(2)]


def rhoA_key(st):
    k, P = mat_of(st)
    ent = []
    for a in range(2):
        for a2 in range(2):
            s = ZP
            for b in range(2):
                s = padd(s, pmul(P[a][b], pconj(P[a2][b])))
            ent.extend(s)
    return norm_state(2 * k, ent)


def det2(P):
    return psub(pmul(P[0][0], P[1][1]), pmul(P[0][1], P[1][0]))


class Rank2Rep:
    def __init__(self, st):
        k, P = mat_of(st)
        d = det2(P)
        self.adj = [[P[1][1], tuple(-x for x in P[0][1])], [tuple(-x for x in P[1][0]), P[0][0]]]
        self.cc = cofactor_conj(d)
        self.q = odd_part(norm_poly(d))

    def joined(self, st):
        if self.q == 1:
            return True, 1
        k, Q = mat_of(st)
        g = self.q
        for i in range(2):
            for j in range(2):
                e = pmul(padd(pmul(self.adj[i][0], Q[0][j]), pmul(self.adj[i][1], Q[1][j])), self.cc)
                for c in e:
                    g = gcd(g, c)
        return g == self.q, self.q // g


# ====================================================================== exact Q(zeta8) with Fractions
class Q8:
    __slots__ = ("c",)

    def __init__(self, c):
        self.c = tuple(Fr(x) for x in c)

    def __add__(s, o): return Q8([a + b for a, b in zip(s.c, o.c)])
    def __sub__(s, o): return Q8([a - b for a, b in zip(s.c, o.c)])
    def __neg__(s): return Q8([-a for a in s.c])

    def __mul__(s, o):
        r = [Fr(0)] * 4
        for i in range(4):
            if s.c[i]:
                for j in range(4):
                    if o.c[j]:
                        e = i + j
                        if e >= 4:
                            r[e - 4] -= s.c[i] * o.c[j]
                        else:
                            r[e] += s.c[i] * o.c[j]
        return Q8(r)

    def conj(s): return Q8([s.c[0], -s.c[3], -s.c[2], -s.c[1]])
    def __eq__(s, o): return s.c == o.c
    def __hash__(s): return hash(s.c)
    def is_zero(s): return all(x == 0 for x in s.c)

    def in_R(s):
        return all((x.denominator & (x.denominator - 1)) == 0 for x in s.c)

    def gal(s, kk):
        r = [Fr(0)] * 4
        for j in range(4):
            e = (j * kk) % 8
            sg = 1
            if e >= 4:
                e -= 4
                sg = -1
            r[e] += sg * s.c[j]
        return Q8(r)

    def inv(s):
        cof = s.gal(3) * s.gal(5) * s.gal(7)
        Nd = (s * cof).c[0]
        return Q8([x / Nd for x in cof.c])

    def num(s):
        return [float(x) for x in s.c]

    def cval(s):
        z = complex(math.cos(math.pi / 4), math.sin(math.pi / 4))
        return sum(float(s.c[j]) * z ** j for j in range(4))


QZ = Q8([0, 0, 0, 0]); Q1 = Q8([1, 0, 0, 0])


def poly_to_q8(p, k=0):
    return Q8([Fr(x, 2 ** k) for x in p])


def mmul(A, B):
    n, m, l = len(A), len(B), len(B[0])
    return [[sum((A[i][t] * B[t][j] for t in range(m)), QZ) for j in range(l)] for i in range(n)]


def mdag(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def mkey(A):
    return tuple(x.c for row in A for x in row)


def is_identity(A):
    return all(A[i][j] == (Q1 if i == j else QZ) for i in range(len(A)) for j in range(len(A)))


def V_of(rep_st, st):
    """V (on B) with Phi = Psi0 V^T (rank 2)."""
    k0, P = mat_of(rep_st)
    k1, Q = mat_of(st)
    P8 = [[poly_to_q8(P[i][j], k0) for j in range(2)] for i in range(2)]
    Qm = [[poly_to_q8(Q[i][j], k1) for j in range(2)] for i in range(2)]
    d = P8[0][0] * P8[1][1] - P8[0][1] * P8[1][0]
    dinv = d.inv()
    adj = [[P8[1][1], -P8[0][1]], [-P8[1][0], P8[0][0]]]
    VT = mmul(adj, Qm)
    VT = [[VT[i][j] * dinv for j in range(2)] for i in range(2)]
    return [[VT[j][i] for j in range(2)] for i in range(2)]


def psi_q8(st):
    k, P = mat_of(st)
    return [[poly_to_q8(P[a][b], k) for b in range(2)] for a in range(2)]


def far(V, Psi):
    """(1 x V) psi as a 2 x 2 table Psi[a][b]."""
    return [[V[b][0] * Psi[a][0] + V[b][1] * Psi[a][1] for b in range(2)] for a in range(2)]


def rhoA_q8(Psi):
    return [[Psi[a][0] * Psi[a2][0].conj() + Psi[a][1] * Psi[a2][1].conj() for a2 in range(2)] for a in range(2)]


# ====================================================================== Z[sqrt2]: (a, b) = a + b sqrt2
def smul(x, y): return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def ssig(x): return (x[0], -x[1])
def snorm(x): return x[0] * x[0] - 2 * x[1] * x[1]
import decimal
decimal.getcontext().prec = 120
_S2 = decimal.Decimal(2).sqrt()


def sval(x): return float(decimal.Decimal(x[0]) + decimal.Decimal(x[1]) * _S2)


def ssval(x): return float(decimal.Decimal(x[0]) - decimal.Decimal(x[1]) * _S2)   # the other embedding
def s_to_p(x): return (x[0], x[1], 0, -x[1])


def p_to_s(p):
    assert p[2] == 0 and p[3] == -p[1], p
    return (p[0], p[1])


LAM = (1, 1)
LAMINV = (-1, 1)


def sdiv_exact(x, y):
    """x / y in Z[sqrt2] or None."""
    n = snorm(y)
    t = smul(x, ssig(y))
    if t[0] % n or t[1] % n:
        return None
    return (t[0] // n, t[1] // n)


def sdivmod(x, y):
    n = snorm(y)
    t = smul(x, ssig(y))
    best = None
    for qa in (math.floor(Fr(t[0], n)), math.ceil(Fr(t[0], n))):
        for qb in (math.floor(Fr(t[1], n)), math.ceil(Fr(t[1], n))):
            r = (x[0] - smul((qa, qb), y)[0], x[1] - smul((qa, qb), y)[1])
            if best is None or abs(snorm(r)) < abs(snorm(best[1])):
                best = ((qa, qb), r)
    assert abs(snorm(best[1])) < abs(n)
    return best


def sgcd(x, y):
    while y != (0, 0):
        _, r = sdivmod(x, y)
        x, y = y, r
    return x


def spow(x, e):
    r = (1, 0)
    for _ in range(e):
        r = smul(r, x)
    return r


def lam_pow(m):
    return spow(LAM, m) if m >= 0 else spow(LAMINV, -m)


def sval_at(x, pi):
    """valuation of x at the Z[sqrt2]-prime pi."""
    v = 0
    while True:
        y = sdiv_exact(x, pi)
        if y is None:
            return v
        x = y
        v += 1


# ====================================================================== Z[zeta8] division and gcd
def pdivmod(a, b):
    Nb = norm_poly(b)
    t = pmul(a, cofactor_conj(b))
    fl = [math.floor(Fr(x, Nb)) for x in t]
    best = None
    for d in itertools.product((0, 1), repeat=4):
        q = tuple(fl[i] + d[i] for i in range(4))
        r = psub(a, pmul(q, b))
        nr = norm_poly(r) if r != ZP else 0
        if best is None or nr < best[2]:
            best = (q, r, nr)
    assert best[2] < Nb, ("not Euclidean here", a, b)
    return best[0], best[1]


def pgcd(a, b):
    while b != ZP:
        _, r = pdivmod(a, b)
        a, b = b, r
    return a


def pdiv_exact(a, b):
    Nb = norm_poly(b)
    t = pmul(a, cofactor_conj(b))
    if any(x % Nb for x in t):
        return None
    return tuple(x // Nb for x in t)


def ppow(x, e):
    r = ONEP
    for _ in range(e):
        r = pmul(r, x)
    return r


PRIME_CACHE = {}


def primes_above(p):
    """For an odd rational prime p: ('split4' | 'split2' | 'inert7', data).
    p = 1 mod 8: Q (N(Q) = p) and its tau3 image cover the two Z[sqrt2] primes pi, pi'; returns [(pi, Q), (pi', Q')].
    p = 3, 5 mod 8: Z[sqrt2]-prime is p itself; Q with Q conj(Q) = p (times a unit): [((p, 0), Q)].
    p = 7 mod 8: Z[sqrt2]-primes pi, pi', each inert (self-conjugate) upstairs: [(pi, None), (pi', None)]."""
    if p in PRIME_CACHE:
        return PRIME_CACHE[p]
    r8 = p % 8
    if r8 == 1:
        r = nthroot_mod(p - 1, 4, p)
        Q = pgcd((p, 0, 0, 0), (-r, 1, 0, 0))
        assert norm_poly(Q) == p
        pi = p_to_s(pmul(Q, pconj(Q)))
        Q2 = pgal(Q, 3)
        pi2 = p_to_s(pmul(Q2, pconj(Q2)))
        assert sdiv_exact(pi, pi2) is None
        res = [(pi, Q), (pi2, Q2)]
    elif r8 in (3, 5):
        if r8 == 5:
            r = sqrt_mod(p - 1, p)
            Q = pgcd((p, 0, 0, 0), psub(IP, (r, 0, 0, 0)))
        else:
            r = sqrt_mod(p - 2, p)
            Q = pgcd((p, 0, 0, 0), psub(IS2P, (r, 0, 0, 0)))
        assert norm_poly(Q) == p * p
        res = [((p, 0), Q)]
    else:
        r = sqrt_mod(2, p)
        pi = sgcd((p, 0), (-r, 1))
        assert abs(snorm(pi)) == p
        res = [(pi, None), (ssig(pi), None)]
    PRIME_CACHE[p] = res
    return res


def solve_norm(xi):
    """n in Z[zeta8] with n conj(n) = xi (xi in Z[sqrt2], totally positive), up to powers of sqrt2:
    returns (n, t) with n conj(n) = xi * 2^t ... no: returns n with n conj(n) = xi exactly, or None."""
    if not (sval(xi) > 0 and ssval(xi) > 0):
        return None, "not totally positive"
    n0 = ONEP
    x = xi
    # sqrt2 factors: sqrt2 = |1 - z|^2 * lambda
    while x[0] % 2 == 0 and x != (0, 0):
        x = (x[1], x[0] // 2)
        n0 = pmul(n0, psub(ONEP, ZETAP))
    N = abs(snorm(x))
    fac = sp.factorint(N) if N > 1 else {}
    for p, e in fac.items():
        for pi, Q in primes_above(p):
            v = sval_at(x, pi)
            if v == 0:
                continue
            if Q is None:                    # p = 7 mod 8: inert upstairs
                if v % 2:
                    return None, f"inert prime above {p} to odd power {v}"
                n0 = pmul(n0, ppow(s_to_p(pi), v // 2))
            elif p % 8 == 1:
                n0 = pmul(n0, ppow(Q, v))
            else:                            # pi = p: v_p(x) = v, Q conj(Q) = p * unit
                n0 = pmul(n0, ppow(Q, v))
    nn = p_to_s(pmul(n0, pconj(n0)))
    u = sdiv_exact(xi, nn)
    if u is None or abs(snorm(u)) != 1:
        return None, "unit check failed"
    # u is a totally positive unit: lambda^(2m)
    m2 = round(math.log(sval(u)) / math.log(sval(LAM)))
    assert m2 % 2 == 0 and lam_pow(m2) == u, (u, m2)
    n0 = pmul(n0, s_to_p(lam_pow(m2 // 2)))
    assert p_to_s(pmul(n0, pconj(n0))) == xi
    return n0, "ok"


# ====================================================================== the protocol
def odd_den_lcm(V):
    D = 1
    for row in V:
        for x in row:
            for c in x.c:
                o = odd_part(c.denominator)
                D = D * o // gcd(D, o)
    return D


def scale_in_R(c, V):
    cq = poly_to_q8(s_to_p(c))
    return all((cq * x).in_R() for row in V for x in row)


def minimal_real_c(V):
    """smallest real c in Z[sqrt2] (up to units) with c V in M2(R): start from the odd lcm D, strip Z[sqrt2]-primes."""
    D = odd_den_lcm(V)
    c = (D, 0)
    for p in sp.factorint(D):
        for pi, _ in primes_above(p):
            while True:
                c2 = sdiv_exact(c, pi)
                if c2 is None or not scale_in_R(c2, V):
                    break
                c = c2
    return c


def plan_rus(c0, maxk=None, mrange=range(-8, 9)):
    """Choose c = c0 lambda^m and k with c^2 < 2^k in both embeddings and 2^k - c^2 a norm; maximise p = c^2/2^k.
    Returns dict or None. Candidates are tried in order of decreasing p."""
    cands = []
    for m in mrange:
        c = smul(c0, lam_pow(m))
        c2 = smul(c, c)
        a1, a2 = sval(c2), ssval(c2)
        kmin = max(math.floor(math.log2(a1)) + 1, math.floor(math.log2(a2)) + 1, 0)
        for k in range(kmin, kmin + 14):
            cands.append((a1 / 2 ** k, m, k, c))
    cands.sort(key=lambda t: -t[0])
    tried = Counter()
    for pf, m, k, c in cands:
        c2 = smul(c, c)
        xi = (2 ** k - c2[0], -c2[1])
        if not (sval(xi) > 0 and ssval(xi) > 0):
            continue
        n, why = solve_norm(xi)
        tried[why.split(" to ")[0] if n is None else "ok"] += 1
        if n is not None:
            return {"c": c, "k": k, "m": m, "n": n, "p_float": pf, "tried": dict(tried)}
    return None


def build_W(V, c, k, n):
    """4 x 4 W on joint lines (b, e), index 2 e + b; blocks [[M, -conj(n) I], [n I, M^+]]."""
    sc = poly_to_q8(s_to_p(c)) * Q8([Fr(1, 2 ** (k // 2)), 0, 0, 0]) * (Q8([0, Fr(1, 2), 0, Fr(-1, 2)]) if k % 2 else Q1)
    # sc = c / sqrt2^k  (1/sqrt2 = sqrt2/2)
    M = [[sc * V[i][j] for j in range(2)] for i in range(2)]
    nq = poly_to_q8(n) * Q8([Fr(1, 2 ** (k // 2)), 0, 0, 0]) * (Q8([0, Fr(1, 2), 0, Fr(-1, 2)]) if k % 2 else Q1)
    Md = mdag(M)
    W = [[QZ] * 4 for _ in range(4)]
    for b in range(2):
        for b2 in range(2):
            W[b][b2] = M[b][b2]                        # e'=0, e=0
            W[2 + b][2 + b2] = Md[b][b2]               # e'=1, e=1
        W[b][2 + b] = -nq.conj()                       # e'=0, e=1
        W[2 + b][b] = nq                               # e'=1, e=0
    return W, M, nq, sc


def col_state(W, j):
    """column j of W as a state (k, flat) over Z[zeta8] / 2^k."""
    D = 1
    for i in range(len(W)):
        for x in W[i][j].c:
            D = max(D, x.denominator)
    kk = 0
    while 2 ** kk < D:
        kk += 1
    assert 2 ** kk == D or all((2 ** kk) % x.denominator == 0 for i in range(len(W)) for x in W[i][j].c)
    flat = []
    for i in range(len(W)):
        for x in W[i][j].c:
            y = x * 2 ** kk
            assert y.denominator == 1
            flat.append(int(y))
    return norm_state(kk, flat)


def v2(P):
    """sqrt2-adic valuation of P in Z[zeta8]."""
    if P == ZP:
        return 10 ** 9
    v = 0
    while True:
        Q = pmul(P, SQ2P)
        if any(x % 2 for x in Q):
            return v
        P = tuple(x // 2 for x in Q)
        v += 1


def sde_entry(st, r):
    k, flat = st
    a = amp(flat, r)
    if a == ZP:
        return 0
    P = pmul(a, pconj(a))
    return max(0, 4 * k - v2(P))   # |a|^2 / 4^k = P / sqrt2^(4k)


def measure(st, rows):
    s = [sde_entry(st, r) for r in rows]
    mx = max(s)
    return (mx, s.count(mx))


def synth(W):
    """Reduce W to the identity by left multiplication with the machine's gates on 4 lines (two-level H, swaps,
    zeta8 on one line). Returns (word, counts) with W = product of the inverse word, verified exactly; or None."""
    n = len(W)
    cols = [col_state(W, j) for j in range(n)]
    word = []

    def apply(g):
        for j in range(n):
            cols[j] = act(g, cols[j])
        word.append(g)

    for j in range(n):
        rows = list(range(j, n))
        guard = 0
        while True:
            guard += 1
            if guard > 2000:
                return None
            ms = measure(cols[j], rows)
            if ms[0] == 0:
                break
            best = None
            for r1, r2 in itertools.combinations(rows, 2):
                st = cols[j]
                for m in range(8):
                    cand = act(("H", r1, r2), st)
                    mm = measure(cand, rows)
                    if mm < ms and (best is None or mm < best[0]):
                        best = (mm, r1, r2, m)
                    st = act(("P8", r2), st)
            if best is None:
                return None
            _, r1, r2, m = best
            for _ in range(m):
                apply(("P8", r2))
            apply(("H", r1, r2))
        # now column j has one nonzero entry, a power of zeta, at some row >= j
        k, flat = cols[j]
        assert k == 0
        nz = [r for r in rows if amp(flat, r) != ZP]
        assert len(nz) == 1, nz
        r = nz[0]
        if r != j:
            apply(("SW", j, r))
        a = amp(cols[j][1], j)
        e = None
        z = ONEP
        for t in range(8):
            if z == a:
                e = t
            z = pmul(z, ZETAP)
        assert e is not None
        for _ in range((8 - e) % 8):
            apply(("P8", j))
    # check: all columns are the identity
    for j in range(n):
        ident = [0] * (4 * n)
        ident[4 * j] = 1
        if cols[j] != (0, tuple(ident)):
            return None
    # rebuild W from the inverse word
    inv = {"H": lambda g: [g], "SW": lambda g: [g], "P8": lambda g: [g] * 7, "PI": lambda g: [g] * 3}
    for j in range(n):
        ident = [0] * (4 * n)
        ident[4 * j] = 1
        st = (0, tuple(ident))
        for g in reversed(word):
            for h in inv[g[0]](g):
                st = act(h, st)
        if st != col_state(W, j):
            return None
    cnt = Counter(g[0] for g in word)
    return word, dict(cnt)


def check_unitary(W):
    return is_identity(mmul(mdag(W), W))


# ====================================================================== instance: realise one far turn V
def realise(V, Psi=None, Phi=None, do_synth=True):
    """Plan, build, verify W; if Psi (and Phi = (1 x V) Psi) given, check the branches exactly."""
    res = {}
    c0 = minimal_real_c(V)
    plan = plan_rus(c0)
    if plan is None:
        return {"ok": False, "why": "no plan"}
    W, M, nq, sc = build_W(V, plan["c"], plan["k"], plan["n"])
    res["unitary"] = check_unitary(W)
    res["in_R"] = all(x.in_R() for row in W for x in row)
    c2 = smul(plan["c"], plan["c"])
    res["p"] = (c2, plan["k"])                       # p = (a + b sqrt2) / 2^k
    res["p_float"] = sval(c2) / 2 ** plan["k"]
    res["p_sigma"] = ssval(c2) / 2 ** plan["k"]
    res["c0"] = c0
    res["c"] = plan["c"]
    res["k"] = plan["k"]
    res["norm_tries"] = plan["tried"]
    plain = plan_rus(c0, mrange=[0])
    res["p_plain"] = None if plain is None else plain["p_float"]
    res["k_plain"] = None if plain is None else plain["k"]
    res["m"] = plan["m"]
    if do_synth:
        s = synth(W)
        res["synth"] = None if s is None else s[1]
    if Psi is not None:
        b0 = far(M, Psi)                             # outcome 0 branch on A x B
        b1 = [[nq * Psi[a][b] for b in range(2)] for a in range(2)]
        res["success_branch_is_phi"] = all(b0[a][b] == sc * Phi[a][b] for a in range(2) for b in range(2))
        res["failure_branch_is_psi"] = True
        rA = rhoA_q8(Psi)
        p_q = sc * sc.conj()
        q_q = nq * nq.conj()
        r0 = rhoA_q8(b0)
        r1 = rhoA_q8(b1)
        res["rhoA_branch0_eq_p_rhoA"] = all(r0[i][j] == p_q * rA[i][j] for i in range(2) for j in range(2))
        res["rhoA_branch1_eq_q_rhoA"] = all(r1[i][j] == q_q * rA[i][j] for i in range(2) for j in range(2))
        res["p_plus_q_is_1"] = (p_q + q_q) == Q1
    res["ok"] = res["unitary"] and res["in_R"] and (not do_synth or res["synth"] is not None) and \
        all(res.get(x, True) for x in ("success_branch_is_phi", "rhoA_branch0_eq_p_rhoA", "rhoA_branch1_eq_q_rhoA",
                                       "p_plus_q_is_1"))
    return res


def fmt_s(x):
    a, b = x
    if b == 0:
        return f"{a}"
    return f"{a} {'+' if b > 0 else '-'} {abs(b)} sqrt2"


def fmt_p(res):
    (a, b), k = res["p"]
    return f"({fmt_s((a, b))})/2^{k} = {res['p_float']:.6g}"


# ====================================================================== main
if __name__ == "__main__":
    results = {}
    say("Run 2219: far turns from a meeting with a reading (repeat until success), on the split groups of run 2218.")

    # ------------------------------------------------------------------ (a) the denominator-3 example
    say("\n== (a) The denominator-3 joining turn of run 2218: V3 = diag((-1 + 2 i sqrt2)/3, 1) ==")
    pi3 = padd(ONEP, IS2P)                     # 1 + i sqrt2
    V3 = [[poly_to_q8(pmul(pi3, pi3)) * Q8([Fr(1, 3), 0, 0, 0]), QZ], [QZ, Q1]]
    say(f"  pi = 1 + i sqrt2: pi^2 = {pmul(pi3, pi3)} (= -1 + 2 i sqrt2), pi conj(pi) = {pmul(pi3, pconj(pi3))};"
        f" V3 unitary: {check_unitary(V3)}; V3[0][0] = pi/conj(pi): {V3[0][0] == poly_to_q8(pi3) * poly_to_q8(pconj(pi3)).inv()}")
    # the 2218 pair psi = ((1 - i sqrt2)/2)|00> + (1/2)|11> and its conjugate
    psi_c = (1, tuple(list(psub(ONEP, IS2P)) + [0] * 8 + [1, 0, 0, 0]))
    phi_c = (1, tuple(list(padd(ONEP, IS2P)) + [0] * 8 + [1, 0, 0, 0]))
    Psi, Phi = psi_q8(psi_c), psi_q8(phi_c)
    Vc = V_of(psi_c, phi_c)
    say(f"  the 2218 pair: joiner equals V3: {mkey(Vc) == mkey(V3)}; joined by U2(R): {Rank2Rep(psi_c).joined(phi_c)[0]}")
    # by hand the real-c prediction: c = 3, 2^k - 9 for k = 4, 5, 6
    for k in (4, 5, 6, 7):
        n, why = solve_norm((2 ** k - 9, 0))
        say(f"   real c = 3, k = {k}: 2^k - 9 = {2 ** k - 9} = {sp.factorint(2 ** k - 9)}: norm? {why}"
            + (f", n = {n}" if n else ""))
    r3 = realise(V3, Psi, Phi)
    say(f"  protocol with real c (as planned): c0 = {fmt_s(r3['c0'])}, c = {fmt_s(r3['c'])}, k = {r3['k']};"
        f" success chance p = {fmt_p(r3)} (other embedding {r3['p_sigma']:.4g}); expected meetings {1 / r3['p_float']:.4f}")
    say(f"   (plain choice c = c0, no unit factor: k = {r3['k_plain']}, p = {r3['p_plain']:.6g}, expected meetings"
        f" {1 / r3['p_plain']:.4f}; the unit lambda^m trades a longer word for a higher p, since p sigma(p) = N(c0)^2/4^k)")
    say(f"   W unitary {r3['unitary']}, entries in R {r3['in_R']}, word in the machine's gates {r3['synth']};"
        f" success branch = (c/sqrt2^k) phi exactly: {r3['success_branch_is_phi']}; rho_A of branch 0 = p rho_A:"
        f" {r3['rhoA_branch0_eq_p_rhoA']}; of branch 1 = (1-p) rho_A: {r3['rhoA_branch1_eq_q_rhoA']}; p + |n|^2 = 1:"
        f" {r3['p_plus_q_is_1']}; ok {r3['ok']}")
    # the complex-c version: c = conj(pi), M = diag(pi, conj(pi))/2, n = 1/2
    say("  complex c = conj(pi) (leaves the phase conj(pi)/sqrt3 on the state, not one of the machine's phases):")
    Mc = [[poly_to_q8(pi3) * Q8([Fr(1, 2), 0, 0, 0]), QZ], [QZ, poly_to_q8(pconj(pi3)) * Q8([Fr(1, 2), 0, 0, 0])]]
    nh = Q8([Fr(1, 2), 0, 0, 0])
    Wc = [[QZ] * 4 for _ in range(4)]
    Mcd = mdag(Mc)
    for b in range(2):
        for b2 in range(2):
            Wc[b][b2] = Mc[b][b2]
            Wc[2 + b][2 + b2] = Mcd[b][b2]
        Wc[b][2 + b] = -nh
        Wc[2 + b][b] = nh
    sc_ = synth(Wc)
    cc = poly_to_q8(pconj(pi3)) * Q8([Fr(1, 2), 0, 0, 0])
    b0 = far(Mc, Psi)
    say(f"   W unitary {check_unitary(Wc)}; in R {all(x.in_R() for r in Wc for x in r)}; word {None if sc_ is None else sc_[1]};"
        f" success branch = (conj(pi)/2) phi: {all(b0[a][b] == cc * Phi[a][b] for a in range(2) for b in range(2))};"
        f" p = |conj(pi)/2|^2 = {(cc * cc.conj()).c[0]}; expected meetings 4/3")
    say("   as a controlled turn: B's line b turns E by [[a_b, -1/2], [1/2, conj(a_b)]], a_0 = (1 + i sqrt2)/2, a_1 = conj(a_0):"
        f" W[0][0] = {Wc[0][0].c}, W[1][1] = {Wc[1][1].c}")
    results["a"] = {"real_c": {k: str(v) for k, v in r3.items()}, "complex_c_word": None if sc_ is None else sc_[1]}

    # ------------------------------------------------------------------ rebuild 2218 T1b split groups
    say("\n== Rebuilding run 2218's T1b (4 joint lines, eighth turn, BFS depth 7, cap 250,000) and its split groups ==")
    t1 = time.time()
    S, dd = reach(4, 40, True, 250000)
    say(f"  {len(S)} states (depth {dd}); peak memory {mem_mb():.0f} MB")
    groups = defaultdict(list)
    for st in S:
        groups[rhoA_key(st)].append(st)
    del S
    multi = {kk: m for kk, m in groups.items() if len(m) > 1}
    split = []
    for kk, mem in multi.items():
        k, P = mat_of(mem[0])
        if det2(P) == ZP:
            continue
        remaining = list(mem)
        orbits = []
        while remaining:
            rep = remaining[0]
            R2 = Rank2Rep(rep)
            orb, rest = [rep], []
            for st in remaining[1:]:
                (orb if R2.joined(st)[0] else rest).append(st)
            orbits.append(orb)
            remaining = rest
        if len(orbits) > 1:
            split.append((kk, orbits))
    say(f"  rank-2 groups split under U2(R): {len(split)}; orbit counts {dict(Counter(len(o) for _, o in split))};"
        f" time {time.time() - t1:.1f} s; peak memory {mem_mb():.0f} MB")
    prog(f"rebuilt: {len(split)} split groups")
    del groups

    # ------------------------------------------------------------------ (c) realise every rep transition
    say("\n== (c) Every transition between orbit representatives (orbit 1 -> orbit j) realised by the protocol ==")
    tc = time.time()
    n_tr = 0
    n_ok = 0
    fails = []
    primes_seen = Counter()
    by_prime = {}
    pstats = []
    pplain = []
    mm_hist = Counter()
    gate_tot = Counter()
    joined_groups = 0
    norm_obstr = Counter()
    k_hist = Counter()
    for gi, (kk, orbits) in enumerate(split):
        rep = orbits[0][0]
        Psi = psi_q8(rep)
        all_ok = True
        for orb in orbits[1:]:
            st = orb[0]
            V = V_of(rep, st)
            Phi = psi_q8(st)
            assert mkey(far(V, Psi)) == mkey(Phi)
            r = realise(V, Psi, Phi)
            n_tr += 1
            if r.get("ok"):
                n_ok += 1
                pstats.append(r["p_float"])
                pplain.append(r["p_plain"])
                mm_hist[r["m"]] += 1
                k_hist[r["k"]] += 1
                for kx, vx in r["synth"].items():
                    gate_tot[kx] += vx
                for why, cnt in r["norm_tries"].items():
                    if why != "ok":
                        norm_obstr[why] += cnt
                D = odd_den_lcm(V)
                for p in sp.factorint(D):
                    primes_seen[p] += 1
                    if p not in by_prime or r["p_float"] > by_prime[p]["p_float"]:
                        by_prime[p] = {"p_float": r["p_float"], "k": r["k"], "c": fmt_s(r["c"]), "D": D,
                                       "gates": r["synth"], "p_plain": r["p_plain"]}
            else:
                all_ok = False
                fails.append((gi, r))
        joined_groups += all_ok
        if gi % 250 == 0:
            prog(f"(c) group {gi}/{len(split)}: transitions {n_tr}, ok {n_ok}")
    say(f"  transitions {n_tr}; realised exactly (W unitary over R, a word in the gates, branches checked): {n_ok};"
        f" failures {len(fails)}")
    say(f"  split groups joined into ONE orbit by U2(R) plus the protocol's turns: {joined_groups} of {len(split)}")
    if fails:
        say(f"  first failures: {fails[:3]}")
    say(f"  success chance per meeting p: min {min(pstats):.4g}, median {sorted(pstats)[len(pstats) // 2]:.4g},"
        f" max {max(pstats):.4g}; expected meetings: median {1 / sorted(pstats)[len(pstats) // 2]:.3g},"
        f" max {1 / min(pstats):.4g}")
    say(f"  k (powers of sqrt2 in M) used: {dict(sorted(k_hist.items()))}; unit power m in c = c0 lambda^m: {dict(sorted(mm_hist.items()))}")
    sp_ = sorted(x for x in pplain if x is not None)
    say(f"  plain choice (m = 0, smallest solvable k within kmin..kmin+13): none found for {sum(x is None for x in pplain)};"
        f" otherwise p min {sp_[0]:.4g}, median {sp_[len(sp_) // 2]:.4g}, max {sp_[-1]:.4g}")
    say(f"  norm-equation candidates rejected before the chosen one: {dict(norm_obstr)}")
    say(f"  gates in all W words: {dict(gate_tot)} (mean per W: "
        + ", ".join(f"{g} {v / max(n_ok, 1):.1f}" for g, v in gate_tot.items()) + ")")
    say(f"  odd primes in the realised transitions: {len(primes_seen)}: {sorted(primes_seen)}")
    say(f"   primes mod 8: {dict(Counter(p % 8 for p in primes_seen))}")
    say(f"  time {time.time() - tc:.1f} s; peak memory {mem_mb():.0f} MB")
    prog("(c) done")
    results["c"] = {"transitions": n_tr, "ok": n_ok, "groups_joined": joined_groups, "groups": len(split),
                    "p_min": min(pstats), "p_max": max(pstats), "primes": sorted(primes_seen)}

    # ------------------------------------------------------------------ (a') the primes of 2218 not met above
    P2218 = [3, 5, 11, 13, 17, 19, 29, 37, 41, 43, 53, 59, 61, 67, 73, 83, 89, 97, 101, 109, 113, 137, 149, 173, 193,
             197, 233, 257, 281, 313, 353, 433, 457, 521, 569, 593, 809, 881, 929, 953, 1193, 1201, 1289, 1321, 2657,
             2777, 3001, 4817, 11161, 11657, 13681, 105913]
    say(f"\n== (a) All 52 primes of run 2218: one realised transition with each prime in its denominator ==")
    missing = [p for p in P2218 if p not in by_prime]
    say(f"  met in the representative transitions: {len(P2218) - len(missing)}; to find among other pairs: {missing}")
    if missing:
        need = set(missing)
        for kk, orbits in split:
            if not need:
                break
            rep = orbits[0][0]
            R2 = Rank2Rep(rep)
            Psi = psi_q8(rep)
            for orb in orbits[1:]:
                for st in orb:
                    ok, den = R2.joined(st)
                    hit = [p for p in need if den % p == 0]
                    if not hit:
                        continue
                    V = V_of(rep, st)
                    r = realise(V, Psi, psi_q8(st))
                    if r.get("ok"):
                        for p in sp.factorint(odd_den_lcm(V)):
                            if p in need or (p in by_prime and r["p_float"] > by_prime[p]["p_float"]):
                                by_prime[p] = {"p_float": r["p_float"], "k": r["k"], "c": fmt_s(r["c"]),
                                               "D": odd_den_lcm(V), "gates": r["synth"], "p_plain": r["p_plain"]}
                                need.discard(p)
                    else:
                        say(f"   FAILED on a pair with primes {hit}: {r}")
                    if not need:
                        break
                if not need:
                    break
        say(f"  still missing after all pairs: {sorted(need)}")
    say("  prime : best success chance p among its transitions, k, real c, odd lcm of V's denominators")
    for p in P2218:
        if p in by_prime:
            b = by_prime[p]
            say(f"   {p:6d} (mod 8 = {p % 8}): p = {b['p_float']:.4g} (1/p = {1 / b['p_float']:.4g} meetings), k = {b['k']},"
                f" c = {b['c']}, D = {b['D']}; plain p = {b['p_plain'] if b['p_plain'] is None else round(b['p_plain'], 5)}; gates {b['gates']}")
    results["by_prime"] = {str(p): by_prime[p] for p in P2218 if p in by_prime}
    prog("(a') primes done")

    # ------------------------------------------------------------------ (b) which primes: phase turns, and 7 mod 8
    say("\n== (b) Which primes the protocol reaches ==")
    say("  (b1) one-line phase turns diag(Q/conj(Q), 1) for each odd prime p < 120 (Q a prime of Z[zeta8] above p):")
    phase_rows = []
    for p in sp.primerange(3, 120):
        pa = primes_above(p)
        Q = pa[0][1]
        if Q is None:
            # p = 7 mod 8: the prime above is self-conjugate: pi / conj(pi) is a unit
            pi = s_to_p(pa[0][0])
            u = poly_to_q8(pi) * poly_to_q8(pconj(pi)).inv()
            say(f"   {p:4d} (7 mod 8): prime above is pi = {fmt_s(pa[0][0])} (real, self-conjugate); pi/conj(pi) = {u.c}:"
                f" a unit, no phase with denominator {p}")
            phase_rows.append((p, None, None))
            continue
        Vp = [[poly_to_q8(Q) * poly_to_q8(pconj(Q)).inv(), QZ], [QZ, Q1]]
        r = realise(Vp, do_synth=(p < 40))
        # complex c = conj(Q): M = diag(Q, conj(Q)) / sqrt2^k
        NQ = p_to_s(pmul(Q, pconj(Q)))
        best_c = None
        for m in range(-6, 7):
            Qm = pmul(Q, s_to_p(lam_pow(m)))
            Nm = p_to_s(pmul(Qm, pconj(Qm)))
            k0 = max(math.floor(math.log2(sval(Nm))) + 1, math.floor(math.log2(ssval(Nm))) + 1, 0)
            for k in range(k0, k0 + 10):
                xi = (2 ** k - Nm[0], -Nm[1])
                if sval(xi) <= 0 or ssval(xi) <= 0:
                    continue
                n, why = solve_norm(xi)
                if n is not None:
                    pc = sval(Nm) / 2 ** k
                    if best_c is None or pc > best_c[0]:
                        best_c = (pc, k, m)
                    break
        say(f"   {p:4d} ({p % 8} mod 8): real c: p = {r['p_float']:.4g} (k = {r['k']}; plain p = {r['p_plain'] if r['p_plain'] is None else round(r['p_plain'], 5)}), ok {r['ok']}"
            + (f", gates {r['synth']}" if r.get('synth') else "")
            + (f"; complex c = conj(Q) lambda^m: p = {best_c[0]:.4g} (k = {best_c[1]})" if best_c else "; complex c: none"))
        phase_rows.append((p, r["p_float"], best_c[0] if best_c else None))
    results["phase"] = phase_rows

    say("  (b2) SU(2) turns with a 7-mod-8 denominator: V = [[x + i y, -(z - i w)], [z + i w, x - i y]] / p,"
        " x^2 + y^2 + z^2 + w^2 = p^2, not all divisible by p:")
    for p in [7, 23, 31, 47, 71, 79, 103]:
        sol = None
        for x in range(p):
            for y in range(x + 1):
                for z in range(y + 1):
                    w2 = p * p - x * x - y * y - z * z
                    if w2 < 0:
                        continue
                    w = math.isqrt(w2)
                    if w * w == w2 and any(t % p for t in (x, y, z, w)):
                        sol = (x, y, z, w)
                        break
                if sol:
                    break
            if sol:
                break
        x, y, z, w = sol
        f = Q8([Fr(1, p), 0, 0, 0])
        al = Q8([x, 0, y, 0]) * f
        be = Q8([z, 0, w, 0]) * f
        Vp = [[al, -be.conj()], [be, al.conj()]]
        r = realise(Vp, do_synth=(p < 40))
        say(f"   {p:4d}: (x, y, z, w) = {sol}; V unitary {check_unitary(Vp)}; odd denominator {odd_den_lcm(Vp)};"
            f" c0 = {fmt_s(r['c0'])}; protocol: p = {r['p_float']:.4g} (k = {r['k']}), ok {r['ok']}"
            + (f", gates {r['synth']}" if r.get('synth') else "")
            + f"; norm candidates rejected {r['norm_tries']}")
    prog("(b) done")

    # ------------------------------------------------------------------ (b3) the lattice argument, checked on data
    say("\n  (b3) By hand (lattice argument, in lab_notes): joiners of two reached states are integral at every prime"
        " above p = 7 mod 8. Data: primes in all realised transitions mod 8 =",
        dict(Counter(p % 8 for p in by_prime)))

    say(f"\nTotal time {time.time() - T_START:.1f} s; peak memory {mem_mb():.0f} MB")
    with open(os.path.join(HERE, "out.txt"), "w") as fh:
        fh.write("\n".join(OUT) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as fh:
        json.dump(results, fh, indent=1, default=str)
    prog("finished")
