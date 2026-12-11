"""Run 2000: Lead B (B1, B2, B3) -- the ladders the structure makes, the lambda^(n-3) / plastic roots,
and exact Q(lambda_n) rapidity differences across n = 12, 13, 14, 18, 25, 38.
Reuses Field, storey, analyse, compute, exact_turns from sims/run1998/run.py and sims/run1996/run.py.
Exact integer / Fraction arithmetic modulo the Salem factor; mpmath 70 dps for display and pre-screens only.
src/python/physics/ strictly read-only."""
import sys
sys.dont_write_bytecode = True

import os
import json
import math
import time
import itertools
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
import sympy as sp
import mpmath as mp

import physics.spacetime as ST
import physics.tick as Tk
import physics.labels as Lb
from physics.e8 import ROOTS, CARTAN, THETA, inner, neg

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
x = sp.symbols('x')
R = list(ROOTS)
Rs = set(R)
R_IDX = {r: i for i, r in enumerate(R)}
STD = list(Tk.STANDARD_ORDER)
LOG = []


def say(*a):
    s = ' '.join(str(t) for t in a)
    print(s)
    LOG.append(s)
    sys.stdout.flush()


def nf(v, d=10):
    return mp.nstr(v, d)


# ------------------------------------------------------------------ storey, orders, field (run 1996/1998 + exact Q(lambda) division)
def storey(n):
    k = n - 8
    C = sp.Matrix(ST.cartan(n))
    L = ST.null_links(n)
    Bm = sp.zeros(n, n)
    for i in range(8):
        Bm[i, i] = 1
    for j in range(k):
        for i in range(n):
            Bm[i, 8 + j] = L[j][i]
    assert abs(Bm.det()) == 1
    G = Bm.T * C * Bm
    assert (G[:8, :8] == sp.Matrix(CARTAN.tolist())
            and G[:8, 8:].is_zero_matrix
            and G[8:, 8:] == sp.Matrix(k, k, lambda i, j: 0 if i == j else -1))
    Bi = Bm.inv()
    Sx = {}
    for node in range(1, n + 1):
        e = sp.zeros(n, 1)
        e[node - 1] = 1
        Sx[node] = np.array((Bi * (sp.eye(n) - e * (e.T * C)) * Bm).tolist(), dtype=object)

    def word(order):
        M = np.array(sp.eye(n).tolist(), dtype=object)
        for i in order:
            M = Sx[9 if i == 0 else i].dot(M)
        return M

    return dict(n=n, k=k, G=np.array(G.tolist(), dtype=object), word=word)


def orders(n):
    up = list(range(10, n + 1))
    dn = up[::-1]
    return {
        'c': STD + up,
        "c'": STD + dn,
        'b': dn + STD,
        'lit': list(range(n, 0, -1)),
        'bip': [1, 4, 6, 8] + [j for j in range(10, n + 1, 2)] + [2, 3, 5, 7] + [j for j in range(9, n + 1, 2)],
    }


ORDTXT = {
    'c': 'c   = tick(std) then s_10..s_n',
    "c'": "c'  = tick(std) then s_n..s_10",
    'b': 'b   = s_n..s_10 then tick(std)',
    'lit': 'lit = s_n first .. s_1 last',
    'bip': 'bip = bipartite',
}


def _poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def _poly_divmod_q(a, b):
    a = _poly_trim([Fr(v) for v in a])
    b = _poly_trim([Fr(v) for v in b])
    if not b:
        raise ZeroDivisionError("zero polynomial divisor")
    if len(a) < len(b):
        return [], a
    q = [Fr(0)] * (len(a) - len(b) + 1)
    r = list(a)
    lc = b[-1]
    while len(r) >= len(b):
        deg = len(r) - len(b)
        coef = r[-1] / lc
        q[deg] = coef
        for i, bv in enumerate(b):
            r[deg + i] -= coef * bv
        r = _poly_trim(r)
    return _poly_trim(q), r


def _poly_xgcd_q(a, b):
    """Return (g, s, t) over Q with s*a + t*b = g, g monic."""
    r0, r1 = _poly_trim([Fr(v) for v in a]), _poly_trim([Fr(v) for v in b])
    s0, s1 = [Fr(1)], []
    t0, t1 = [], [Fr(1)]
    while r1:
        q, r2 = _poly_divmod_q(r0, r1)
        # s0 - q*s1
        qs1 = [Fr(0)] * (len(q) + len(s1) - 1) if q and s1 else []
        for i, u in enumerate(q):
            for j, v in enumerate(s1):
                qs1[i + j] += u * v
        qt1 = [Fr(0)] * (len(q) + len(t1) - 1) if q and t1 else []
        for i, u in enumerate(q):
            for j, v in enumerate(t1):
                qt1[i + j] += u * v
        m_s = max(len(s0), len(qs1))
        s2 = [(s0[i] if i < len(s0) else Fr(0)) - (qs1[i] if i < len(qs1) else Fr(0)) for i in range(m_s)]
        m_t = max(len(t0), len(qt1))
        t2 = [(t0[i] if i < len(t0) else Fr(0)) - (qt1[i] if i < len(qt1) else Fr(0)) for i in range(m_t)]
        r0, r1 = r1, r2
        s0, s1 = s1, _poly_trim(s2)
        t0, t1 = t1, _poly_trim(t2)
    if r0:
        inv_lc = Fr(1) / r0[-1]
        r0 = [v * inv_lc for v in r0]
        s0 = [v * inv_lc for v in s0]
        t0 = [v * inv_lc for v in t0]
    return r0, s0, t0


class Field:
    def __init__(self, S):
        self.S = S
        self.d = len(S) - 1
        assert S[-1] == 1 and S[0] == 1
        inv = self.red([-c for c in S[1:]])
        assert self.mul(inv, self.red([0, 1])) == self.red([1])
        self.ipw = [self.red([1])]
        for _ in range(self.d - 1):
            self.ipw.append(self.mul(self.ipw[-1], inv))
        self.inv = inv
        self._pow_cache = {0: self.red([1]), 1: self.red([0, 1]), -1: inv}

    def red(self, p):
        p = list(p)
        while len(p) > self.d:
            c = p.pop()
            if c:
                for i in range(self.d):
                    p[len(p) - self.d + i] -= c * self.S[i]
        return p + [0] * (self.d - len(p))

    def mul(self, a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    out[i + j] += u * v
        return self.red(out)

    def lampow(self, r):
        if r in self._pow_cache:
            return self._pow_cache[r]
        if r == 0:
            return self._pow_cache[0]
        base = self._pow_cache[1] if r > 0 else self.inv
        # binary exponentiation
        res = self._pow_cache[0]
        cur = base
        e = abs(r)
        while e:
            if e & 1:
                res = self.mul(res, cur)
            e >>= 1
            if e:
                cur = self.mul(cur, cur)
        self._pow_cache[r] = res
        return res

    def sig(self, p):
        out = [0] * self.d
        for i, c in enumerate(p):
            if c:
                for j in range(self.d):
                    out[j] += c * self.ipw[i][j]
        return out

    def pow_int(self, a, k):
        assert k >= 0
        res = self.red([1])
        cur = self.red(a)
        while k:
            if k & 1:
                res = self.mul(res, cur)
            k >>= 1
            if k:
                cur = self.mul(cur, cur)
        return res

    # Exact Q(lambda_n) Fraction methods
    def red_q(self, p):
        p = [Fr(v) for v in p]
        while len(p) > self.d:
            c = p.pop()
            if c:
                for i in range(self.d):
                    p[len(p) - self.d + i] -= c * self.S[i]
        return p + [Fr(0)] * (self.d - len(p))

    def mul_q(self, a, b):
        out = [Fr(0)] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    out[i + j] += u * v
        return self.red_q(out)

    def inv_q(self, a):
        g, s, _ = _poly_xgcd_q(a, self.S)
        assert g == [Fr(1)], f"Non-invertible element mod S: gcd={g}"
        return self.red_q(s)

    def div_q(self, a, b):
        return self.mul_q(a, self.inv_q(b))

    def pow_q(self, a, k):
        if k == 0:
            return [Fr(1)] + [Fr(0)] * (self.d - 1)
        if k < 0:
            a = self.inv_q(a)
            k = -k
        res = [Fr(1)] + [Fr(0)] * (self.d - 1)
        cur = self.red_q(a)
        while k:
            if k & 1:
                res = self.mul_q(res, cur)
            k >>= 1
            if k:
                cur = self.mul_q(cur, cur)
        return res


def ev(p, lam):
    return mp.polyval([mp.mpf(int(c)) for c in reversed(p)], lam)


def ev_q(p, lam):
    return mp.polyval([mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in reversed(p)], lam)


def analyse(n, T, G, cached=None):
    if cached is None:
        P = sp.Poly(sp.Matrix(T.tolist()).charpoly(x).as_expr(), x)
        fac = sp.factor_list(P.as_expr())[1]
        cyc, sal = [], []
        for f, e in fac:
            fp = sp.Poly(f, x)
            rts = fp.nroots(n=30)
            (sal if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts) else cyc).append((fp, e))
        assert len(sal) == 1 and sal[0][1] == 1
        Sp = sal[0][0]
        S = [int(c) for c in reversed(Sp.all_coeffs())]
        d = len(S) - 1
        assert S == S[::-1]
        Cy = sp.Poly(1, x)
        for f, e in cyc:
            Cy = Cy * f**e
        cy = [int(c) for c in reversed(Cy.all_coeffs())]
        F = Field(S)
        Dp = sp.rem(Cy.as_expr() * sp.diff(Sp.as_expr(), x), Sp.as_expr(), x)
        Dc = [int(c) for c in reversed(sp.Poly(Dp, x).all_coeffs())]
        Dc = Dc + [0] * (d - len(Dc))
        lam = mp.findroot(
            lambda z: ev(S, z),
            max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20),
            tol=mp.mpf(10)**(-60),
        )
        cached = dict(
            P=P,
            cycl=[(str(f.as_expr()), e) for f, e in cyc],
            Sp=Sp,
            S=S,
            d=d,
            cy=cy,
            F=F,
            D=Dc,
            lam=lam,
        )
    else:
        # Verify T has the exact same characteristic polynomial
        P_T = sp.Poly(sp.Matrix(T.tolist()).charpoly(x).as_expr(), x)
        assert P_T == cached['P'], "Conjugate Coxeter elements must share charpoly"

    S, d, cy, F, Dc = cached['S'], cached['d'], cached['cy'], cached['F'], cached['D']
    I = np.array(sp.eye(n).tolist(), dtype=object)
    pw = [I]
    for _ in range(max(d, len(cy))):
        pw.append(T.dot(pw[-1]))
    CyT = sum((cy[i] * pw[i] for i in range(len(cy))), I * 0)
    M = [CyT.dot(pw[kk]) for kk in range(d)]
    A = [sum((S[kk + m + 1] * M[kk] for kk in range(d - m)), I * 0) for m in range(d)]
    for i in range(8, 10):
        for j in range(n):
            assert [int(T[i, :].dot(A[m][:, j])) for m in range(d)] == F.red([0] + [int(A[m][i, j]) for m in range(d)])
    assert [int(sum(A[m][i, i] for i in range(n))) for m in range(d)] == Dc
    out = dict(cached)
    out['A'] = A
    return out


# ------------------------------------------------------------------ labels
old = {r: Lb.old_label(r) for r in R}
tk = {r: Lb.tick_frame_label(r) for r in R}
matter = Lb.matter_roots()
C8 = np.array(CARTAN.tolist(), dtype=object)
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}


def places(r):
    l = tk[r].generation
    if l is None:
        return None
    return frozenset([l[1]]) if l[0] == '1' else frozenset(l[1]) if l[0] == '2' else None


def pn(p):
    return ''.join(PN[i] for i in sorted(p)) if p else '-'


def place_label(r):
    l = tk[r].generation
    if l is None:
        return '-'
    if l[0] == '1':
        return PN[l[1]]
    if l[0] == '2':
        return ''.join(PN[i] for i in sorted(l[1]))
    if l[0] == 'r':
        return f"{PN[l[1]]}-{PN[l[2]]}"
    return str(l)


def place_sort_key(r):
    l = tk[r].generation
    if l is None:
        return (3,)
    if l[0] == '1':
        return (0, PLACE_ORDER[PN[l[1]]])
    if l[0] == '2':
        return (1,) + tuple(sorted(PLACE_ORDER[PN[i]] for i in l[1]))
    if l[0] == 'r':
        return (2, l[1], l[2])
    return (4,)


def cstate(r):
    y = Lb._y(r, Lb.CS5)
    return tuple(y[i] - sum(y[:3]) / 3 for i in range(3))


W = Tk.tick_matrix(STD)
Wp = [np.eye(8, dtype=np.int64)]
for _ in range(30):
    Wp.append(W @ Wp[-1])


def act(M, r):
    return tuple(int(v) for v in M @ np.array(r, dtype=np.int64))


bits = {r: Tk.bits(r) for r in R}


def sto(r):
    return max(i + 1 for i in range(8) if r[i] != 0)


# W^6 orbits (44 orbits of 5 + 20 fixed)
seen_orb = set()
ORB = []
for r in R:
    if r in seen_orb:
        continue
    o = [r]
    yy = act(Wp[6], r)
    while yy != r:
        o.append(yy)
        yy = act(Wp[6], yy)
    seen_orb.update(o)
    ORB.append(o)
ORB5 = [o for o in ORB if len(o) == 5]
ORB1 = [o[0] for o in ORB if len(o) == 1]

# Canonical place order 1, 2, 3, 4, X for single-place orbits, and canonical pairing for 2-place orbits
PLACE_ORDER = {'1': 0, '2': 1, '3': 2, '4': 3, 'X': 4}

# Older states on the four copies
BYOLD = defaultdict(dict)
for r in matter:
    l = old[r]
    if l.generation > 0:
        BYOLD[(l.kind, str(l.colour), str(l.T3))][l.generation] = r


def compute(n, name, order, st, cached_an=None):
    G = st['G']
    T = st['word'](order)
    assert (T.T.dot(G).dot(T) == G).all()
    an = analyse(n, T, G, cached=cached_an)
    F, A, D, lam, d = an['F'], an['A'], an['D'], an['lam'], an['d']
    mu_ = 1 / lam
    Dp, Dm = ev(D, lam), ev(D, mu_)

    def Ncol(z, j):
        return [ev([int(A[m][i, j]) for m in range(d)], z) for i in range(n)]

    cp, cm = Ncol(lam, 8), Ncol(mu_, 8)
    up = [v / cp[8] for v in cp]
    um = [v / cm[8] for v in cm]
    Gf = lambda u, v: sum(u[i] * mp.mpf(int(G[i, j])) * v[j] for i in range(n) for j in range(n) if G[i, j] != 0)
    upum = Gf(up, um)
    rows = [[int(A[m][8, j]) for j in range(8)] for m in range(d)]
    num = {r: [sum(rows[m][j] * r[j] for j in range(8)) for m in range(d)] for r in R}
    snum = {r: F.sig(num[r]) for r in R}
    A8 = [A[m][:8, :8] for m in range(d)]
    q = {}
    for r in R:
        a = np.array(r, dtype=object)
        Ca = C8.dot(a)
        q[r] = [int(Ca.dot(A8[m]).dot(a)) for m in range(d)]
    sD = F.sig(D)
    kp = {r: ev(num[r], lam) / Dp for r in R}
    km = {r: ev(num[r], mu_) / Dm for r in R}
    mu2 = {r: 2 * ev(q[r], lam) / Dp for r in R}
    y = {r: mp.log(abs(kp[r] / km[r])) / 2 for r in R}
    fixed = all(F.mul(q[r], sD) == F.mul(F.sig(q[r]), D) for r in R)
    idn = max(abs(mu2[r] - 2 * kp[r] * km[r] * upum) for r in R)
    assert fixed and idn < mp.mpf(10)**(-45)
    return dict(
        n=n, name=name, T=T, G=G, F=F, A=A, D=D, lam=lam, d=d,
        up=up, um=um, upum=upum, num=num, snum=snum, q=q, kp=kp, km=km,
        mu2=mu2, y=y, Dp=Dp, Dm=Dm, cycl=an['cycl'], Sp=an['Sp'], S=an['S'], P=an['P'],
        an_cached=dict(P=an['P'], cycl=an['cycl'], Sp=an['Sp'], S=an['S'], d=an['d'],
                       cy=an['cy'], F=an['F'], D=an['D'], lam=an['lam']),
        _y_cache={},
        _r_val={},
        _r_inv={},
    )


def exact_turns(X, a, b):
    """2 (y_a - y_b) / ln lambda as exact int t if num_a sig(num_b) = +- lambda^t sig(num_a) num_b."""
    F = X['F']
    lam = X['lam']
    t = 2 * (X['y'][a] - X['y'][b]) / mp.log(lam)
    ti = int(mp.nint(t))
    if abs(t - ti) > mp.mpf(10)**(-30):
        return None
    lhs = F.mul(X['num'][a], X['snum'][b])
    rhs = F.mul(F.lampow(ti), F.mul(X['snum'][a], X['num'][b]))
    if lhs == rhs or lhs == [-v for v in rhs]:
        return ti
    return None


def exact_kp_power(X, a, b):
    """If k+(a) / k+(b) == s * lambda^r exactly in Q(lambda), return (s, r), else None."""
    F = X['F']
    lam = X['lam']
    ratio = X['kp'][a] / X['kp'][b]
    s = 1 if ratio > 0 else -1
    r_est = mp.log(abs(ratio)) / mp.log(lam)
    ri = int(mp.nint(r_est))
    if abs(r_est - ri) > mp.mpf(10)**(-30):
        return None
    lhs = X['num'][a]
    rhs = F.mul(F.lampow(ri), X['num'][b])
    if lhs == [s * v for v in rhs]:
        return (s, ri)
    return None


def _get_r_val(X, r):
    if r not in X['_r_val']:
        F = X['F']
        X['_r_val'][r] = F.div_q(X['num'][r], X['snum'][r])
    return X['_r_val'][r]


def _get_r_inv(X, r):
    if r not in X['_r_inv']:
        F = X['F']
        X['_r_inv'][r] = F.div_q(X['snum'][r], X['num'][r])
    return X['_r_inv'][r]


def exact_y_ratio_q(X, a, b, need_R=False):
    """Classify (y_a - y_b)/ln(lam) and optionally compute exact R_ab = (k+(a)*k-(b)) / (k-(a)*k+(b)) in Q(lambda_n)."""
    cache = X['_y_cache']
    if (a, b) in cache:
        R_ab, turns_d, mk, fr = cache[(a, b)]
        if not need_R or R_ab is not None:
            return R_ab, turns_d, mk, fr

    F = X['F']
    lam = X['lam']
    R_ab = None
    if need_R:
        R_ab = F.mul_q(_get_r_val(X, a), _get_r_inv(X, b))
        val_q = ev_q(R_ab, lam)
        val_d = (X['kp'][a] * X['km'][b]) / (X['km'][a] * X['kp'][b])
        assert abs(val_q - val_d) < mp.mpf(10)**(-45) * max(mp.mpf(1), abs(val_d))

    turns_d = (X['y'][a] - X['y'][b]) / mp.log(lam)
    # Test whole/half turns first via integer polynomial identity
    t2 = exact_turns(X, a, b)
    if t2 is not None:
        if t2 % 2 == 0:
            kind_mark = 'W'
            exact_frac = Fr(t2 // 2, 1)
        else:
            kind_mark = 'H'
            exact_frac = Fr(t2, 2)
        res = (R_ab, turns_d, kind_mark, exact_frac)
        cache[(a, b)] = res
        return res

    # Test simple rational fractions p/q (q in 3..12) using integer polynomial powers
    num_ab = None
    den_ab = None
    for q_den in (3, 4, 5, 6, 8, 10, 12):
        p_est = turns_d * q_den
        pi = int(mp.nint(p_est))
        if abs(p_est - pi) < mp.mpf(10)**(-25):
            if num_ab is None:
                num_ab = F.mul(X['num'][a], X['snum'][b])
                den_ab = F.mul(X['snum'][a], X['num'][b])
            lhs = F.pow_int(num_ab, q_den)
            rhs = F.mul(F.lampow(2 * pi), F.pow_int(den_ab, q_den))
            if lhs == rhs or lhs == [-v for v in rhs]:
                fr = Fr(pi, q_den)
                kind_mark = 'Q' if fr.denominator == 4 else f'S:{fr}'
                res = (R_ab, turns_d, kind_mark, fr)
                cache[(a, b)] = res
                return res

    # Check if R_ab is purely rational: num_ab proportional to den_ab over Q
    if R_ab is not None:
        if all(v == 0 for v in R_ab[1:]):
            res = (R_ab, turns_d, f'rat:{R_ab[0]}', None)
            cache[(a, b)] = res
            return res
    else:
        val_d = (X['kp'][a] * X['km'][b]) / (X['km'][a] * X['kp'][b])
        if abs(val_d - mp.nint(val_d)) < mp.mpf(10)**(-25):
            if num_ab is None:
                num_ab = F.mul(X['num'][a], X['snum'][b])
                den_ab = F.mul(X['snum'][a], X['num'][b])
            # check integer proportionality
            nz = next((i for i, v in enumerate(den_ab) if v != 0), None)
            if nz is not None and all(num_ab[i] * den_ab[nz] == num_ab[nz] * den_ab[i] for i in range(len(num_ab))):
                c0 = Fr(num_ab[nz], den_ab[nz])
                res = (R_ab, turns_d, f'rat:{c0}', None)
                cache[(a, b)] = res
                return res

    res = (R_ab, turns_d, '', None)
    cache[(a, b)] = res
    return res


def fmt_q_vec(vec, max_terms=None):
    """Format exact Q(lambda) vector concisely."""
    # Check if +- lambda^k for small k
    nz = [(i, v) for i, v in enumerate(vec) if v != 0]
    if not nz:
        return "0"
    if len(nz) == 1 and abs(nz[0][1]) == 1:
        sgn = "-" if nz[0][1] < 0 else ""
        i = nz[0][0]
        return f"{sgn}1" if i == 0 else (f"{sgn}L" if i == 1 else f"{sgn}L^{i}")
    parts = []
    for i, v in nz:
        if max_terms and len(parts) >= max_terms:
            parts.append("...")
            break
        sv = str(v) if v.denominator == 1 else f"{v.numerator}/{v.denominator}"
        if i == 0:
            parts.append(sv)
        elif i == 1:
            parts.append(f"{sv}*L" if abs(v) != 1 else ("L" if v == 1 else "-L"))
        else:
            parts.append(f"{sv}*L^{i}" if abs(v) != 1 else (f"L^{i}" if v == 1 else f"-L^{i}"))
    return " + ".join(parts).replace(" + -", " - ")


def vec_to_json(vec):
    return [str(v) for v in vec]


# ================================================================== MAIN
t_start = time.time()
NS = [12, 13, 14, 18, 25, 38]
ORD_NAMES = ['c', "c'", 'b', 'lit', 'bip']

say("Run 2000: Lead B (B1, B2, B3) -- Ladders, lambda^(n-3) / plastic roots, and exact Q(lambda_n) log ratios")
say(f"Storeys: {NS}; Orders: {ORD_NAMES}")
say(f"W^6 orbits: {len(ORB5)} orbits of 5 (220 roots) + {len(ORB1)} fixed roots = {5*len(ORB5) + len(ORB1)}")
say("Fixed W^6 roots kinds: " + str(dict(Counter(tk[r].kind for r in ORB1))))
say("ORB5 kinds: " + str(dict(Counter(tk[o[0]].kind for o in ORB5))))

# Check W action on the 20 fixed roots (ORB1)
w_orbs_fixed = []
seen_f = set()
for r in ORB1:
    if r in seen_f:
        continue
    o = [r]
    cur = act(W, r)
    while cur != r:
        o.append(cur)
        cur = act(W, cur)
    seen_f.update(o)
    w_orbs_fixed.append(o)
say("W-orbits inside the 20 W^6-fixed roots (lengths): " + str(Counter(len(o) for o in w_orbs_fixed)))
for o in w_orbs_fixed:
    say(f"  fixed W-orbit len {len(o)}: kind={tk[o[0]].kind}, sto={[sto(v) for v in o]}, (E,Q)={Tk.counts(o[0])}, f={Tk.day_sum(o[0])}")

# Compute all (n, order)
XS = {}
for n in NS:
    st = storey(n)
    cached_an = None
    for name in ORD_NAMES:
        order = orders(n)[name]
        X = compute(n, name, order, st, cached_an=cached_an)
        if cached_an is None:
            cached_an = X['an_cached']
        XS[(n, name)] = X
    say(f"Computed E{n} (Salem deg d={XS[(n,'c')]['d']}, cycl={XS[(n,'c')]['cycl']}, lam={nf(XS[(n,'c')]['lam'], 18)}, <u+,u->={nf(XS[(n,'c')]['upum'], 12)}) in {time.time()-t_start:.1f}s")

OUT = {'storeys': NS, 'orders': ORD_NAMES, 'meta': {}, 'B1': {}, 'B2': {}, 'B3': {}}
for n in NS:
    X = XS[(n, 'c')]
    OUT['meta'][str(n)] = dict(
        d=X['d'],
        cycl=X['cycl'],
        S=X['S'],
        D=X['D'],
        lam=nf(X['lam'], 30),
        upum=nf(X['upum'], 20),
    )

# ================================================================== B1
say("\n" + "=" * 110)
say("B1. THE e^c THEOREM AND EVERY OTHER KIND WITH AN EXACT LADDER IN k+ OR y")

# First check E8 action & fed link for each order at E12
say("\nB1.0. Action of each order T on E8 roots at E12:")
for name in ORD_NAMES:
    X = XS[(12, name)]
    T = X['T']
    e8_maps = Counter()
    fed = Counter()
    for r in R:
        v = T[:, :8].dot(np.array(r, dtype=object))
        e8_part = tuple(int(t) for t in v[:8])
        lk = tuple(int(t) for t in v[8:])
        e8_maps['==W' if e8_part == act(W, r) else '!=W'] += 1
        if any(lk):
            nz = [(idx + 1, val) for idx, val in enumerate(lk) if val != 0]
            fed[tuple(nz)] += 1
    say(f"  order {name:3s}: T(r)|_E8 == W(r) count={dict(e8_maps)}; fed link tuples (count): {dict(list(fed.items())[:6])} (distinct {len(fed)})")
    # Check root-by-root relation between kp(name) and kp('c')
    Xc = XS[(12, 'c')]
    ratios_to_c = set()
    for r in R:
        rat = X['kp'][r] / Xc['kp'][r]
        ratios_to_c.add(nf(rat, 25))
    say(f"    distinct k+(order)/k+(c) over 240 roots at E12: {len(ratios_to_c)} (sample: {sorted(ratios_to_c)[:4]})")

# B1.1 e^c exact theorem
say("\nB1.1. Exact theorem for e^c (and ebar) across storeys and orders:")
ec_roots = sorted([r for r in R if tk[r].kind == 'e^c'], key=sto)
ebar_roots = sorted([r for r in R if tk[r].kind == 'ebar'], key=sto)
say("  e^c roots sorted by storey:")
for r in ec_roots:
    t0 = min(t for t in range(1, 31) if bits[r][t % 30] != 0)
    nxt = act(Wp[6], r)
    say(f"    sto={sto(r)} place={pn(places(r))} t0={t0} g_t0={bits[r][t0]} (E,Q)={Tk.counts(r)} f={Tk.day_sum(r)} "
        f"W^6->sto={sto(nxt)} place={pn(places(nxt))} old=({old[r].kind}, gen={old[r].generation}) bits1..10={[bits[r][t] for t in range(1, 11)]}")
say("  ebar roots sorted by storey:")
for r in ebar_roots:
    t0 = min(t for t in range(1, 31) if bits[r][t % 30] != 0)
    say(f"    sto={sto(r)} place={pn(places(r))} t0={t0} g_t0={bits[r][t0]} old=({old[r].kind}, gen={old[r].generation})")

b1_ec = {}
for n in NS:
    b1_ec[str(n)] = {}
    for name in ORD_NAMES:
        X = XS[(n, name)]
        F = X['F']
        lam = X['lam']
        # check consecutive W^6 steps on e^c (sorted by storey 4..8)
        kp_steps = [exact_kp_power(X, ec_roots[i + 1], ec_roots[i]) for i in range(4)]
        y_steps = [exact_turns(X, ec_roots[i + 1], ec_roots[i]) for i in range(4)]
        mu_vals = {tuple(X['q'][r]) for r in ec_roots}
        # check closed form in c / c' / b if kappa exists
        closed_ok = None
        eps_sign = None
        if name in ('c', "c'", 'b'):
            # check if T(a) = W a + g_k(a) * v_L or similar
            # Direct check: (lam^5 - 1) num[r] == eps * lam^(8-s) * numk?
            # Actually check if kp(s)/kp(4) == lam^(-(s-4))
            pass
        # Also check closed form in c:
        if name == 'c':
            T = X['T']
            fed = Counter()
            for r in R:
                v = T[:, :8].dot(np.array(r, dtype=object))
                for jx, t in enumerate(v[8:]):
                    if t:
                        fed[(jx + 1, int(t) // bits[r][1])] += 1
            (jf, sg), = list(fed)
            numk = [sg * int(X['A'][m][8, 8 + jf - 1]) for m in range(X['d'])]
            L5m1 = list(F.lampow(5))
            L5m1[0] -= 1
            eps_set = set()
            for r in ec_roots:
                s = sto(r)
                lhs = F.mul(L5m1, X['num'][r])
                rhs = F.mul(numk, F.lampow(8 - s))
                if lhs == rhs:
                    eps_set.add(1)
                elif lhs == [-v for v in rhs]:
                    eps_set.add(-1)
                else:
                    eps_set.add(None)
            closed_ok = (len(eps_set) == 1 and None not in eps_set)
            eps_sign = list(eps_set)[0] if closed_ok else None

        b1_ec[str(n)][name] = dict(
            kp_steps=[list(v) if v else None for v in kp_steps],
            y_half_turns=y_steps,
            distinct_mu2=len(mu_vals),
            mu2_vals=sorted(nf(X['mu2'][ec_roots[i]], 10) for i in range(5)) if len(mu_vals) > 1 else [nf(X['mu2'][ec_roots[0]], 12)],
            closed_ok=closed_ok,
            eps=eps_sign,
        )
        if n in (12, 38):
            say(f"  E{n} {name:3s}: e^c kp_steps(s->s+1)={kp_steps} | y_2turns={y_steps} | distinct_mu2={len(mu_vals)} | closed_ok={closed_ok} eps={eps_sign}")
OUT['B1']['ec'] = b1_ec

# B1.2 Exhaustive search for EVERY kind with ANY exact ladder in k+ or y
# Define what we search:
# (A) Tick's labels:
#     1. Along each W^6-orbit of length 5 (44 orbits):
#        - consecutive W^6 steps o[i] -> o[(i+1)%5]
#        - all pairs sorted by y (is the orbit sorted by y an arithmetic progression of >=3, >=4, or 5 places?)
#        - all subsets of >=3 roots in the orbit forming a geometric k+ ladder or arithmetic y ladder
#     2. Across ALL roots of each tick kind (including the 20 fixed nu^c/singlet roots!):
#        - under W (the single tick!), W^2, W^3, W^5, W^6, W^10, W^15, or ANY pair (a, b) of the same kind
# (B) Older labels:
#     For each of the 16 states across copies 1,2,3,4 (and by kind across all colours of that kind):
#        - exact k+ ratio +-lambda^r for any pair (i, j)
#        - exact y difference (p/q) ln lambda for any pair (i, j)
#        - all 3-copy or 4-copy equal-step ladders

say("\nB1.2. Tick labels: exhaustive ladder search across all 14 kinds (44 W^6-orbits + 20 fixed singlets):")
tick_kinds = sorted({tk[r].kind for r in R})


def find_arith_ladders_from_pairs(roots_list, val_fn, exact_step_fn):
    """Given a list of roots, find longest arithmetic chains (len >= 3) under exact_step_fn(b, a)."""
    # Group exact steps by step value
    edges_by_step = defaultdict(list)
    for a in roots_list:
        for b in roots_list:
            if a == b:
                continue
            st_val = exact_step_fn(b, a)
            if st_val is not None:
                edges_by_step[st_val].append((a, b))
    chains = []
    for st_val, eds in edges_by_step.items():
        # ignore 0 step unless noted separately
        adj = defaultdict(list)
        for a, b in eds:
            adj[a].append(b)
        # find simple paths of length >= 2 (i.e. >= 3 nodes)
        for start in adj:
            stack = [[start]]
            while stack:
                path = stack.pop()
                last = path[-1]
                extended = False
                for nxt in adj.get(last, []):
                    if nxt not in path:
                        stack.append(path + [nxt])
                        extended = True
                if not extended and len(path) >= 3:
                    chains.append((st_val, path))
    return chains, edges_by_step


b1_tick_summary = {}
for n in NS:
    b1_tick_summary[str(n)] = {}
    for name in ORD_NAMES:
        X = XS[(n, name)]
        # Within each W^6-orbit of length 5:
        orb_kp_hits = defaultdict(Counter)   # kind -> Counter of (s, r) on consecutive W^6 steps
        orb_y_hits = defaultdict(Counter)    # kind -> Counter of half-turn/simple steps on consecutive W^6 steps
        orb_kp_chains = defaultdict(list)    # kind -> list of chain lengths & steps inside an orbit
        orb_y_chains = defaultdict(list)
        all_pair_kp = defaultdict(Counter)   # kind -> all ordered pairs (i != j) inside one W^6 orbit
        all_pair_y = defaultdict(Counter)

        for o in ORB5:
            kk = tk[o[0]].kind
            for i in range(5):
                a, b = o[i], o[(i + 1) % 5]
                kp_r = exact_kp_power(X, b, a)
                if kp_r is not None:
                    orb_kp_hits[kk][kp_r] += 1
                _, _, mk, fr = exact_y_ratio_q(X, b, a)
                if fr is not None:
                    orb_y_hits[kk][(mk, str(fr))] += 1
            for i in range(5):
                for j in range(5):
                    if i == j:
                        continue
                    kp_r = exact_kp_power(X, o[j], o[i])
                    if kp_r is not None:
                        all_pair_kp[kk][kp_r] += 1
                    _, _, mk, fr = exact_y_ratio_q(X, o[j], o[i])
                    if fr is not None:
                        all_pair_y[kk][(mk, str(fr))] += 1

            # Chains of len >= 3 inside this orbit (nonzero step)
            ch_kp, _ = find_arith_ladders_from_pairs(
                o, lambda r: X['kp'][r],
                lambda b, a: (lambda v: v if (v is not None and v[1] != 0) else None)(exact_kp_power(X, b, a))
            )
            for st_v, path in ch_kp:
                orb_kp_chains[kk].append((len(path), st_v, [pn(places(v)) for v in path]))

            ch_y, _ = find_arith_ladders_from_pairs(
                o, lambda r: X['y'][r],
                lambda b, a: (lambda res: res[3] if (res[3] is not None and res[3] != 0) else None)(exact_y_ratio_q(X, b, a))
            )
            for st_v, path in ch_y:
                orb_y_chains[kk].append((len(path), str(st_v), [pn(places(v)) for v in path]))

        # Also check the 20 W^6-fixed roots (X, gluon, W) as a set
        fixed_ch_kp, _ = find_arith_ladders_from_pairs(
            ORB1, lambda r: X['kp'][r],
            lambda b, a: (lambda v: v if (v is not None and v[1] != 0) else None)(exact_kp_power(X, b, a))
        )
        fixed_ch_y, _ = find_arith_ladders_from_pairs(
            ORB1, lambda r: X['y'][r],
            lambda b, a: (lambda res: res[3] if (res[3] is not None and res[3] != 0) else None)(exact_y_ratio_q(X, b, a))
        )
        # Deduplicate maximal chains by length and step
        b1_tick_summary[str(n)][name] = dict(
            consec_kp={k: {str(kv): cv for kv, cv in v.items()} for k, v in orb_kp_hits.items()},
            consec_y={k: {str(kv): cv for kv, cv in v.items()} for k, v in orb_y_hits.items()},
            orb_kp_chains={k: Counter((ln, stv) for ln, stv, _ in v) for k, v in orb_kp_chains.items()},
            orb_y_chains={k: Counter((ln, stv) for ln, stv, _ in v) for k, v in orb_y_chains.items()},
            fixed20_kp_chains=Counter((len(path), stv) for stv, path in fixed_ch_kp),
            fixed20_y_chains=Counter((len(path), str(stv)) for stv, path in fixed_ch_y),
        )

# Print detailed B1.2 summary for E12 (all orders) and check storey invariance (E12..E38)
say("\n  Summary at E12 across all 5 orders (tick labels, consecutive W^6 steps & chains of >=3 places in an orbit):")
for name in ORD_NAMES:
    d12 = b1_tick_summary['12'][name]
    say(f"  -- Order {name} --")
    say(f"     consecutive W^6 exact k+ steps: {d12['consec_kp']}")
    say(f"     consecutive W^6 exact y  steps: {d12['consec_y']}")
    say(f"     W^6-orbit k+ chains (len >= 3): { {k: dict(v) for k, v in d12['orb_kp_chains'].items()} }")
    say(f"     W^6-orbit y  chains (len >= 3): { {k: dict(v) for k, v in d12['orb_y_chains'].items()} }")
    say(f"     20 W^6-fixed roots (X,gluon,W) k+ chains: {dict(d12['fixed20_kp_chains'])} ; y chains: {dict(d12['fixed20_y_chains'])}")

# Check which kinds have chains across storeys E12, 13, 14, 18, 25, 38
say("\n  Storey comparison (E12, 13, 14, 18, 25, 38) for tick-label chains of length >= 3:")
for name in ORD_NAMES:
    say(f"  -- Order {name} across storeys --")
    for n in NS:
        dn = b1_tick_summary[str(n)][name]
        kp_c = {k: dict(v) for k, v in dn['orb_kp_chains'].items()}
        y_c = {k: dict(v) for k, v in dn['orb_y_chains'].items()}
        skp = dict(dn['fixed20_kp_chains'])
        sy = dict(dn['fixed20_y_chains'])
        say(f"     E{n:2d}: orb_kp={kp_c} | orb_y={y_c} | fixed20_kp={skp} | fixed20_y={sy}")

# Inspect the 20 W^6-fixed roots (X, gluon, W) in detail at E12 order c
say("\n  Detailed inspection of the 20 W^6-fixed roots (X, gluon, W) in E12 order c:")
Xc12 = XS[(12, 'c')]
for idx, o in enumerate(w_orbs_fixed):
    say(f"    W-orbit {idx} (len {len(o)}):")
    for r in o:
        t0 = min((t for t in range(1, 31) if bits[r][t % 30] != 0), default=None)
        kp_to_next = exact_kp_power(Xc12, act(W, r), r)
        _, _, mk, fr = exact_y_ratio_q(Xc12, act(W, r), r)
        say(f"      sto={sto(r)} t0={t0} kp={nf(Xc12['kp'][r], 8)} y/lnL={nf(Xc12['y'][r]/mp.log(Xc12['lam']), 6)} "
            f"mu2={nf(Xc12['mu2'][r], 8)} | W-step kp={kp_to_next} y=({mk},{fr}) | bits1..15={[bits[r][t] for t in range(1,16)]}")

# Wait: also check ALL 44 ORB5 orbits to see which ones are nu^c/singlet vs other kinds, and print any orbit with chains in k+ or y at E12 order c!
say("\n  All tick-label orbits with k+ or y chains of len >= 3 at E12 order c (explicit place sequence):")
for o in ORB5:
    kk = tk[o[0]].kind
    ch_kp, _ = find_arith_ladders_from_pairs(
        o, lambda r: Xc12['kp'][r],
        lambda b, a: (lambda v: v if (v is not None and v[1] != 0) else None)(exact_kp_power(Xc12, b, a))
    )
    ch_y, _ = find_arith_ladders_from_pairs(
        o, lambda r: Xc12['y'][r],
        lambda b, a: (lambda res: res[3] if (res[3] is not None and res[3] != 0) else None)(exact_y_ratio_q(Xc12, b, a))
    )
    if ch_kp or ch_y:
        # filter maximal chains (or longest per sign/step)
        kp_info = [(len(p), stv, [place_label(v) for v in p], [sto(v) for v in p]) for stv, p in ch_kp if stv[1] > 0 or len(p) >= 3]
        y_info = [(len(p), str(stv), [place_label(v) for v in p], [sto(v) for v in p]) for stv, p in ch_y if stv > 0]
        say(f"    {kk:12s} T3={str(tk[o[0]].T3):4s} places={[place_label(v) for v in o]} | kp_chains={kp_info[:2]} | y_chains(pos)={y_info[:4]}")

# B1.3 Older labels: exhaustive search across all 16 states, all 6 storeys, all 5 orders
say("\nB1.3. Older labels: exhaustive exact k+ and y ladders across copies 1..4 (all 6 storeys, all 5 orders):")
b1_old = {}
for n in NS:
    b1_old[str(n)] = {}
    for name in ORD_NAMES:
        X = XS[(n, name)]
        kp_pair_hits = []
        y_ladders_3 = []
        y_ladders_4 = []
        y_pair_hits = Counter()
        for key in sorted(BYOLD):
            rr = BYOLD[key]
            # all ordered pairs (i < j)
            for i, j in itertools.combinations((1, 2, 3, 4), 2):
                kp_r = exact_kp_power(X, rr[j], rr[i])
                if kp_r is not None:
                    kp_pair_hits.append((f"{key[0]} {key[1]}", (i, j), kp_r))
                _, _, mk, fr = exact_y_ratio_q(X, rr[j], rr[i])
                if fr is not None:
                    y_pair_hits[(mk, str(fr))] += 1
            # check any 3-copy triple (a,b,c) for equal step y_b - y_a == y_c - y_b
            for trip in itertools.permutations((1, 2, 3, 4), 3):
                # keep increasing or canonical: require trip[0] < trip[2] so we don't duplicate reversed
                if trip[0] > trip[2]:
                    continue
                _, _, mk1, fr1 = exact_y_ratio_q(X, rr[trip[1]], rr[trip[0]])
                _, _, mk2, fr2 = exact_y_ratio_q(X, rr[trip[2]], rr[trip[1]])
                if fr1 is not None and fr2 is not None and fr1 == fr2:
                    y_ladders_3.append((f"{key[0]} {key[1]}", trip, str(fr1)))
            # check 4-copy equal step
            for perm in itertools.permutations((1, 2, 3, 4), 4):
                if perm[0] > perm[3]:
                    continue
                frs = [exact_y_ratio_q(X, rr[perm[m + 1]], rr[perm[m]])[3] for m in range(3)]
                if all(f is not None for f in frs) and frs[0] == frs[1] == frs[2]:
                    y_ladders_4.append((f"{key[0]} {key[1]}", perm, str(frs[0])))

        b1_old[str(n)][name] = dict(
            kp_pair_hits=kp_pair_hits,
            y_pair_hits={str(k): v for k, v in y_pair_hits.items()},
            y_ladders_3=y_ladders_3,
            y_ladders_4=y_ladders_4,
        )
        say(f"  E{n:2d} {name:3s}: kp_hits={len(kp_pair_hits)} {kp_pair_hits[:4]} | y_3copy_ladders={len(y_ladders_3)} {y_ladders_3} | y_4copy={y_ladders_4}")
OUT['B1']['old'] = b1_old

# Convert Counter objects in b1_tick_summary to plain dicts for JSON
for n_k in b1_tick_summary:
    for ord_k in b1_tick_summary[n_k]:
        for subk in ('orb_kp_chains', 'orb_y_chains'):
            b1_tick_summary[n_k][ord_k][subk] = {
                kk: {str(k2): v2 for k2, v2 in vv.items()}
                for kk, vv in b1_tick_summary[n_k][ord_k][subk].items()
            }
        for subk in ('fixed20_kp_chains', 'fixed20_y_chains'):
            b1_tick_summary[n_k][ord_k][subk] = {
                str(k2): v2 for k2, v2 in b1_tick_summary[n_k][ord_k][subk].items()
            }
OUT['B1']['tick'] = b1_tick_summary


# ================================================================== B2
say("\n" + "=" * 110)
say("B2. THE STEP lambda^(n-3) AND THE 30 PLASTIC-DIVISIBLE ROOTS")

xs = sp.symbols('x')
plastic_poly = sp.Poly(xs**3 - xs - 1, xs)
recip_plastic = sp.Poly(xs**3 + xs**2 - 1, xs)


def Bpoly(r, bit_dict=bits):
    return sp.Poly(sum(bit_dict[r][t % 30] * xs**(30 - t) for t in range(1, 31)), xs)


div_plastic = [r for r in R if sp.rem(Bpoly(r).as_expr(), xs**3 - xs - 1, xs) == 0]
div_recip = [r for r in R if sp.rem(Bpoly(r).as_expr(), xs**3 + xs**2 - 1, xs) == 0]
say(f"Roots divisible by x^3 - x - 1 (order c): {len(div_plastic)}")
say(f"Roots divisible by x^3 + x^2 - 1 (order c): {len(div_recip)}")
say(f"Overlap between the two sets of 30: {len(set(div_plastic) & set(div_recip))}")

# Check the 20 steps lambda^(n-3) in order c
steps_n3 = []
for o in ORB5:
    for i in range(5):
        a, b = o[i], o[(i + 1) % 5]
        p_a = Bpoly(a)
        p_b = Bpoly(b)
        if (p_a * recip_plastic + p_b * sp.Poly(xs, xs) * plastic_poly).is_zero:
            steps_n3.append((a, b))
say(f"Pairs (a, b = W^6 a) satisfying B_a(x)(x^3+x^2-1) + B_b(x) x (x^3-x-1) = 0: {len(steps_n3)}")

this20 = [a for a, b in steps_n3]
next20 = [b for a, b in steps_n3]
other10 = [r for r in div_plastic if r not in set(this20)]
say(f"Partition of the 30 plastic-divisible roots: this20={len(this20)}, other10={len(other10)}")
say(f"Overlap of next20 with div_recip: {len(set(next20) & set(div_recip))} of 20")

# Verify in Q(lambda_n) that ALL 20 steps have exact k+(b)/k+(a) = +lambda^(n-3) AND y(b)-y(a) = (n-3) ln lambda AND mu^2(b) = mu^2(a)
# AND checkCRY-1211 polynomial identity (x-1)P_n(x) = x^(n-2)(x^3-x-1) + (x^3+x^2-1)
say("\nVerification of CRY-1211 identity and exact lambda^(n-3) steps across n = 12, 13, 14, 18, 25, 38:")
for n in NS:
    X = XS[(n, 'c')]
    P_expr = X['P'].as_expr()
    id_lhs = sp.expand((xs - 1) * P_expr)
    id_rhs = sp.expand(xs**(n - 2) * (xs**3 - xs - 1) + (xs**3 + xs**2 - 1))
    assert id_lhs == id_rhs, f"CRY-1211 failed at n={n}"
    ok_kp = all(exact_kp_power(X, b, a) == (1, n - 3) for a, b in steps_n3)
    ok_y = all(exact_turns(X, b, a) == 2 * (n - 3) for a, b in steps_n3)
    ok_mu = all(X['q'][b] == X['q'][a] for a, b in steps_n3)
    # Count ALL steps in ORB5 with exact k+ power == (1, n-3)
    all_n3_c = sum(1 for o in ORB5 for i in range(5) if exact_kp_power(X, o[(i + 1) % 5], o[i]) == (1, n - 3))
    say(f"  E{n:2d}: CRY-1211 identity holds={id_lhs == id_rhs} | 20 steps kp=lam^{n-3}:{ok_kp}, y={n-3} turns:{ok_y}, mu2 eq:{ok_mu} | total ORB5 steps at lam^{n-3}: {all_n3_c}")

# Check other orders for plastic-divisible roots and lambda^(n-3) steps
say("\nOther orders (c', b, lit, bip) at E12, E13, E38: any lambda^(n-3) steps or x^3-x-1 bit polynomials?")
b2_orders = {}
for name in ORD_NAMES:
    if name in ('c', "c'", 'b'):
        # check T's E8 bit polynomial
        T12 = XS[(12, name)]['T']
    # Count exact kp steps == (+1, n-3) in ORB5 (and also under T_order^6? Wait: places are W^6 of STD!)
    for n in (12, 13, 38):
        X = XS[(n, name)]
        cnt_n3 = sum(1 for o in ORB5 for i in range(5) if exact_kp_power(X, o[(i + 1) % 5], o[i]) == (1, n - 3))
        cnt_any_kp = Counter()
        for o in ORB5:
            for i in range(5):
                res = exact_kp_power(X, o[(i + 1) % 5], o[i])
                if res is not None:
                    cnt_any_kp[res] += 1
        b2_orders[f"E{n} {name}"] = dict(n3_in_ORB5=cnt_n3, all_kp_in_ORB5={str(k): v for k, v in cnt_any_kp.items()})
        say(f"  E{n:2d} {name:3s}: lambda^(n-3) steps in ORB5 = {cnt_n3} ; all exact k+ steps in ORB5 = {dict(cnt_any_kp)}")

# Also check if lit or bip has its OWN tick matrix W_ord with bit polynomial divisible by x^3-x-1
for name in ('lit', 'bip'):
    ord8 = [i for i in orders(12)[name] if i <= 9]
    ord8 = [0 if i == 9 else i for i in ord8]
    Word = Tk.tick_matrix(ord8)
    bits_ord = {r: Tk.bits(r, ord8) for r in R}
    dp_ord = [r for r in R if sp.rem(Bpoly(r, bits_ord).as_expr(), xs**3 - xs - 1, xs) == 0]
    say(f"  Own-tick W_{name} (order {ord8}): roots with (x^3-x-1) | B_r(x): {len(dp_ord)}")

# Characterize the 30 plastic-divisible roots, the 20 'this' roots, and the 10 'other' roots
say("\nDetailed characterization of the 30 plastic-divisible roots:")


def char_set(label, rset):
    rk = sp.Matrix([list(r) for r in rset]).rank()
    closed_neg = set(rset) == {neg(r) for r in rset}
    inners = dict(sorted(Counter(inner(a, b) for a in rset for b in rset).items()))
    tk_kinds = dict(Counter(tk[r].kind for r in rset))
    tk_places = dict(Counter(pn(places(r)) for r in rset))
    tk_t3 = dict(Counter(str(tk[r].T3) for r in rset))
    old_kinds = dict(Counter(old[r].kind for r in rset))
    old_gens = dict(Counter(old[r].generation for r in rset))
    stos = dict(sorted(Counter(sto(r) for r in rset).items()))
    eqs = dict(Counter(Tk.counts(r) for r in rset))
    fs = dict(sorted(Counter(Tk.day_sum(r) for r in rset).items()))
    say(f"  {label} ({len(rset)} roots): rank={rk}, closed_neg={closed_neg}")
    say(f"    inner products: {inners}")
    say(f"    tick kinds: {tk_kinds}")
    say(f"    tick places: {tk_places} | T3: {tk_t3}")
    say(f"    older kinds: {old_kinds} | older gen: {old_gens}")
    say(f"    storeys: {stos} | (E,Q): {eqs} | f: {fs}")
    return dict(count=len(rset), rank=rk, closed_neg=closed_neg, inners=inners,
                tk_kinds=tk_kinds, tk_places=tk_places, old_kinds=old_kinds,
                old_gens={str(k): v for k, v in old_gens.items()}, storeys=stos, eqs={str(k): v for k, v in eqs.items()}, fs=fs)


c30 = char_set("All 30 plastic-divisible", div_plastic)
c20 = char_set("The 20 'this' roots (lambda^(n-3) steps)", this20)
c10 = char_set("The other 10 plastic-divisible roots", other10)

# Check root subsystem structure of the 30 roots: closed under sum when inner == -1?
s30 = set(div_plastic)
closed_sum = all((tuple(a[i] + b[i] for i in range(8)) in s30) for a in div_plastic for b in div_plastic if inner(a, b) == -1)
say(f"  Are the 30 roots closed under root addition (inner=-1)? {closed_sum}")
# Check connected components / simple roots of the 30 (using positive roots or graph of inner == 1)
# Also inspect the quotients Q_r(x) = B_r(x) / (x^3 - x - 1) and why 20 step by lambda^(n-3) and 10 do not!
say("\n  Polynomial quotients Q_r(x) = B_r(x) / (x^3 - x - 1) and W^6 action on all 30 roots:")
for idx, r in enumerate(div_plastic):
    B_expr = Bpoly(r).as_expr()
    Q_expr, rem_expr = sp.div(B_expr, xs**3 - xs - 1, xs)
    assert rem_expr == 0
    Q_poly = sp.Poly(Q_expr, xs)
    in_20 = r in set(this20)
    nxt = act(Wp[6], r)
    # Check exact kp ratio nxt/r at E12
    kp_nxt = exact_kp_power(XS[(12, 'c')], nxt, r)
    _, _, mk_nxt, fr_nxt = exact_y_ratio_q(XS[(12, 'c')], nxt, r)
    g_head = [bits[r][t] for t in range(1, 7)]
    g_tail = [bits[r][t % 30] for t in range(25, 31)]
    # Print one of each opposite pair (or all 15 pairs)
    if r < neg(r):
        say(f"    pair ({idx:2d}): {'THIS20' if in_20 else 'OTH10 '} | tk={tk[r].kind:5s} pl={pn(places(r)):2s} sto={sto(r)} old=({old[r].kind},{old[r].generation}) "
            f"| g1..6={g_head} g25..30={g_tail} | W^6->kp={kp_nxt} y=({mk_nxt},{fr_nxt}) | Q(0)={Q_poly.eval(0)} Q_deg={Q_poly.degree()} Q={sp.factor(Q_expr)}")

# Also check W-orbits of the 30 roots!
say("\n  W-orbit membership of the 30 plastic-divisible roots and the 20 'this' roots:")
w_orbs_all = []
seen_w = set()
for r in R:
    if r in seen_w:
        continue
    o = [r]
    cur = act(W, r)
    while cur != r:
        o.append(cur)
        cur = act(W, cur)
    seen_w.update(o)
    w_orbs_all.append(o)

for idx, o in enumerate(w_orbs_all):
    in_30 = [i for i, v in enumerate(o) if v in s30]
    in_20 = [i for i, v in enumerate(o) if v in set(this20)]
    in_rec = [i for i, v in enumerate(o) if v in set(div_recip)]
    if in_30 or in_rec:
        say(f"    W-orbit {idx:2d} (len {len(o):2d}, f={Tk.day_sum(o[0]):+2d}, EQ={Tk.counts(o[0])}): "
            f"idx_30={in_30} idx_20={in_20} idx_recip={in_rec}")

# Check algebraic reason for other10 vs this20:
# Notice g_t(W^6 r) = g_{t+6}(r). Look at g_1..g_6 and g_25..g_30!
# Let's check exact relation between B_{W^6 r}(x) and x^6 B_r(x) mod (x^30 - 1)
say("\n  Exact bit-shift check for this20 vs other10:")
for label, grp_roots in [("this20", this20[:2]), ("other10", other10[:4])]:
    for r in grp_roots:
        nxt = act(Wp[6], r)
        # B_{W^6 r}(x) - x^6 B_r(x) = -(x^30 - 1) * H(x) where H(x) = sum_{t=1..6} g_t(r) x^(6-t)
        H_poly = sum(bits[r][t] * xs**(6 - t) for t in range(1, 7))
        diff_check = sp.expand(Bpoly(nxt).as_expr() - xs**6 * Bpoly(r).as_expr() + (xs**30 - 1) * H_poly)
        assert diff_check == 0
        # Check what B_r(x) mod (x^3+x^2-1) or B_nxt(x) mod (x^3+x^2-1) is!
        rem_nxt_rec = sp.rem(Bpoly(nxt).as_expr(), xs**3 + xs**2 - 1, xs)
        rem_nxt_pl = sp.rem(Bpoly(nxt).as_expr(), xs**3 - xs - 1, xs)
        say(f"    {label}: {r} pl={pn(places(r))} g1..6={[bits[r][t] for t in range(1,7)]} | B_nxt mod (x^3+x^2-1) = {rem_nxt_rec} | B_nxt mod (x^3-x-1) = {rem_nxt_pl}")

# Behavior of mu^2, k+, k-, y_sym of the 30 plastic-divisible roots as n grows 12 -> 38
say("\n  mu^2, k+, k-, y_sym scaling of the 30 plastic-divisible roots from E12 to E38 (order c):")
# Group the 30 roots by their autocorrelation (or mu^2 class at E38)
mu38_classes = defaultdict(list)
X38 = XS[(38, 'c')]
for r in div_plastic:
    mu38_classes[tuple(X38['q'][r])].append(r)
say(f"  Distinct mu^2 classes among the 30 roots at E38: {len(mu38_classes)} (sizes: {[len(v) for v in mu38_classes.values()]})")

b2_mu2_growth = []
for cls_idx, (qk, rlist) in enumerate(sorted(mu38_classes.items(), key=lambda t: float(X38['mu2'][t[1][0]]))):
    rep = rlist[0]
    in20 = sum(1 for v in rlist if v in set(this20))
    row_cls = dict(
        class_idx=cls_idx,
        count=len(rlist),
        in_this20=in20,
        rep_tk=f"{tk[rep].kind} pl={pn(places(rep))} T3={tk[rep].T3}",
        rep_old=f"{old[rep].kind} gen={old[rep].generation}",
        sto=sto(rep),
        by_n={}
    )
    say(f"  Class {cls_idx} ({len(rlist)} roots, {in20} in this20): rep={row_cls['rep_tk']} | old={row_cls['rep_old']} | sto={sto(rep)}")
    for n in NS:
        X = XS[(n, 'c')]
        lam = X['lam']
        m2 = X['mu2'][rep]
        kpv = X['kp'][rep]
        kmv = X['km'][rep]
        ysym = X['y'][rep] / mp.log(lam) + mp.mpf(n - 9) / 2
        scaled_nm3 = m2 * lam**(n - 3)
        scaled_n = m2 * lam**n
        row_cls['by_n'][str(n)] = dict(
            mu2=nf(m2, 14), kp=nf(kpv, 12), km=nf(kmv, 12),
            ysym_turns=nf(ysym, 10),
            mu2_lam_nm3=nf(scaled_nm3, 10),
            mu2_lam_n=nf(scaled_n, 10),
        )
        say(f"    E{n:2d}: mu2={nf(m2, 10):>14s} | kp={nf(kpv, 8):>12s} | km={nf(kmv, 8):>12s} | y_sym={nf(ysym, 7):>10s} | mu2*lam^(n-3)={nf(scaled_nm3, 8)} | mu2*lam^n={nf(scaled_n, 8)}")
    b2_mu2_growth.append(row_cls)

# Also print kappa_n and <u+, u-> scaling across n for algebraic comparison!
say("\n  Storey constants across n = 12..38 (order c): kappa_n, sigma(kappa_n), <u+,u->, lam^3 - lam - 1:")
for n in NS:
    X = XS[(n, 'c')]
    lam = X['lam']
    T = X['T']
    fed = Counter()
    for r in R:
        v = T[:, :8].dot(np.array(r, dtype=object))
        for jx, t in enumerate(v[8:]):
            if t:
                fed[(jx + 1, int(t) // bits[r][1])] += 1
    (jf, sg), = list(fed)
    numk = [sg * int(X['A'][m][8, 8 + jf - 1]) for m in range(X['d'])]
    kap = ev(numk, lam) / X['Dp']
    kapm = ev(numk, 1 / lam) / X['Dm']
    pl_val = lam**3 - lam - 1
    say(f"  E{n:2d}: lam={nf(lam, 14)} | kap={nf(kap, 10)} (kap*lam^(n-3)={nf(kap*lam**(n-3), 8)}) | sig(kap)={nf(kapm, 10)} | <u+,u->={nf(X['upum'], 10)} (<u+,u->/lam^n={nf(X['upum']/lam**n, 8)}) | (lam^3-lam-1)*lam^(n-2)={nf(pl_val*lam**(n-2), 10)}")

OUT['B2']['n_30'] = len(div_plastic)
OUT['B2']['n_20'] = len(this20)
OUT['B2']['char30'] = c30
OUT['B2']['char20'] = c20
OUT['B2']['char10'] = c10
OUT['B2']['orders'] = b2_orders
OUT['B2']['mu2_growth'] = b2_mu2_growth


# ================================================================== B3
say("\n" + "=" * 110)
say("B3. IN LOGS: y_i - y_j IN TURNS AT n = 12, 13, 14, 18, 25, 38 AS EXACT ELEMENTS OF Q(lambda_n) + DIGITS")
say("  Notation: R_{ji} = (k+(j) k-(i)) / (k-(j) k+(i)) = +- e^(2(y_j - y_i)) in Q(lambda_n);")
say("  y_j - y_i in turns = (1/2) ln|R_{ji}| / ln(lambda_n). Marks: [W] whole, [H] half, [Q] quarter, [S:p/q] other simple rational.")

b3_data = {'older': {}, 'tick': {}}

# Older labels: 16 positive-copy states, 6 pairs (i < j)
for n in NS:
    X = XS[(n, 'c')]
    say(f"\n--- B3 OLDER LABELS, E{n} (order c, d={X['d']}) ---")
    n_rows = []
    mark_counts = Counter()
    for key in sorted(BYOLD):
        rr = BYOLD[key]
        kind, col, t3 = key
        for i, j in itertools.combinations((1, 2, 3, 4), 2):
            R_ji, td, mk, fr = exact_y_ratio_q(X, rr[j], rr[i], need_R=True)
            if mk:
                mark_counts[mk] += 1
            tag = f"[{mk}]" if mk else ""
            say(f"  {kind:4s} col={col:8s} T3={t3:4s} ({i}->{j}): dy={nf(td, 14):>19s} {tag:5s} | R_{j}{i} = {fmt_q_vec(R_ji)}")
            n_rows.append(dict(
                kind=kind, colour=col, T3=t3, pair=[i, j],
                dy_turns=nf(td, 20), mark=mk, exact_turns=str(fr) if fr is not None else None,
                R_exact_vec=vec_to_json(R_ji),
            ))
    say(f"  Summary E{n} older (96 pairs): exact marks = {dict(mark_counts)}")
    b3_data['older'][str(n)] = n_rows

# Tick labels: group the 44 ORB5 orbits into 22 opposite pairs (o, -o) because y(-a) = y(a) and R_{-b,-a} = R_{b,a}!
# Check explicitly that y(-r) == y(r) and num(-r) == -num(r) so R_{-b,-a} == R_{b,a}
canon_orbs = []
seen_orb_pair = set()
for o in ORB5:
    if any(v in seen_orb_pair for v in o):
        continue
    neg_o = [neg(v) for v in o]
    # find which ORB5 corresponds to neg_o
    for v in o:
        seen_orb_pair.add(v)
        seen_orb_pair.add(neg(v))
    # pick representative with positive T3, or if T3==0 pick 'e^c'/'u^c'/'d^c'/'nu^c/singlet'
    o_opp = next(oo for oo in ORB5 if neg(o[0]) in oo)
    # canonical choice: prefer non-'bar' kind and positive T3
    k0, k1 = tk[o[0]].kind, tk[o_opp[0]].kind
    if ('bar' in k0 and 'bar' not in k1) or (k0 == k1 and tk[o[0]].T3 < tk[o_opp[0]].T3):
        rep_o, opp_o = o_opp, o
    else:
        rep_o, opp_o = o, o_opp
    # Verify exact equality of R on rep_o and opp_o
    for a, b in zip(rep_o, opp_o):
        assert R_IDX[neg(a)] == R_IDX[b] or neg(a) in opp_o
    canon_orbs.append((rep_o, opp_o))

canon_orbs.sort(key=lambda pair: (tk[pair[0][0]].kind, str(tk[pair[0][0]].T3), str(cstate(pair[0][0])), place_label(pair[0][0])))
say(f"\nTick labels: {len(canon_orbs)} canonical opposite-pair orbits of 5 places (representing all 44 ORB5 = 220 roots; opposite orbit has identical y and R_ji).")

# Helper to order the 5 elements of an orbit canonically by place label (1,2,3,4,X or 12,13,... or r)
def sort_orbit_by_place(o):
    return sorted(o, key=place_sort_key)


for n in NS:
    X = XS[(n, 'c')]
    say(f"\n--- B3 TICK LABELS, E{n} (order c, d={X['d']}) ---")
    n_rows = []
    mark_counts = Counter()
    for rep_o, opp_o in canon_orbs:
        so = sort_orbit_by_place(rep_o)
        kk = tk[so[0]].kind
        kk_opp = tk[opp_o[0]].kind
        t3 = str(tk[so[0]].T3)
        col = str(tuple(str(c) for c in cstate(so[0])))
        # verify opposite orbit has identical R_{ji} (elementwise opposite -so[i])
        opp_so = [neg(r) for r in so]
        assert set(opp_so) == set(opp_o)
        for i, j in itertools.combinations(range(5), 2):
            pi_lbl = place_label(so[i])
            pj_lbl = place_label(so[j])
            R_ji, td, mk, fr = exact_y_ratio_q(X, so[j], so[i], need_R=True)
            # confirm opp orbit has exact same R_ji
            R_ji_opp, _, _, _ = exact_y_ratio_q(X, opp_so[j], opp_so[i], need_R=True)
            assert R_ji == R_ji_opp
            if mk:
                mark_counts[mk] += 1
            tag = f"[{mk}]" if mk else ""
            say(f"  {kk:12s} (/{kk_opp:7s}) T3={t3:4s} {pi_lbl:2s}->{pj_lbl:2s}: dy={nf(td, 14):>19s} {tag:5s} | R = {fmt_q_vec(R_ji)}")
            n_rows.append(dict(
                kind=kk, opp_kind=kk_opp, T3=t3, colour=col,
                places=[pi_lbl, pj_lbl],
                dy_turns=nf(td, 20), mark=mk, exact_turns=str(fr) if fr is not None else None,
                R_exact_vec=vec_to_json(R_ji),
            ))
    say(f"  Summary E{n} tick (220 canonical pairs = 440 total): exact marks = {dict(mark_counts)}")
    b3_data['tick'][str(n)] = n_rows

# Also summarize B3 exact marks in the other orders (c', b, lit, bip) across all 6 storeys
say("\n--- B3 OTHER ORDERS SUMMARY (exact whole/half/quarter/simple counts across all 6 storeys) ---")
b3_orders = {}
for n in NS:
    b3_orders[str(n)] = {}
    for name in ORD_NAMES:
        X = XS[(n, name)]
        mc_old = Counter()
        for key in sorted(BYOLD):
            rr = BYOLD[key]
            for i, j in itertools.combinations((1, 2, 3, 4), 2):
                _, _, mk, _ = exact_y_ratio_q(X, rr[j], rr[i])
                if mk:
                    mc_old[mk] += 1
        mc_tick = Counter()
        for rep_o, _ in canon_orbs:
            so = sort_orbit_by_place(rep_o)
            for i, j in itertools.combinations(range(5), 2):
                _, _, mk, _ = exact_y_ratio_q(X, so[j], so[i])
                if mk:
                    mc_tick[mk] += 1
        b3_orders[str(n)][name] = dict(older=dict(mc_old), tick=dict(mc_tick))
        say(f"  E{n:2d} {name:3s}: older exact={dict(mc_old)} | tick exact={dict(mc_tick)}")
b3_data['orders_summary'] = b3_orders
OUT['B3'] = b3_data

out_path = os.path.join(HERE, 'out.txt')
res_path = os.path.join(HERE, 'results.json')
with open(out_path, 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(res_path, 'w') as f:
    json.dump(OUT, f, indent=1)

say(f"\nDone in {time.time() - t_start:.2f}s. Wrote out.txt ({len(LOG)} lines) and results.json.")
