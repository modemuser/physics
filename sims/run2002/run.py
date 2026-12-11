"""Run 2002: Lead D -- Generation beside colour at E13 (D1, D2, D3).
Exact arithmetic (integers, Fractions, sympy, Q(lambda_n) polynomials modulo Salem factor);
mpmath 70 dps only for display. src/python/physics/ strictly read-only.
"""
import sys
sys.dont_write_bytecode = True

import os
import json
import itertools
from fractions import Fraction as Fr
from collections import Counter, defaultdict
from functools import reduce
from math import gcd, lcm

import numpy as np
import sympy as sp
import mpmath as mp

import physics.e8 as E8
import physics.spacetime as ST
import physics.tick as Tk
import physics.labels as Lb
import physics.frame as Fm

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
x = sp.symbols('x')

R = [tuple(int(v) for v in r) for r in E8.ROOTS]
IDX = {r: i for i, r in enumerate(R)}
C8 = sp.Matrix(E8.CARTAN.tolist())
STD = list(Tk.STANDARD_ORDER)
Wstd = sp.Matrix(Tk.tick_matrix(STD).tolist())

LOG = []
def say(*args):
    s = " ".join(str(a) for a in args)
    print(s)
    LOG.append(s)
    sys.stdout.flush()

def nf(v, d=8):
    return mp.nstr(v, d)

# --------------------------------------------------------------------- helpers from run1994 & run1998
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
    assert G[:8, :8] == C8 and G[:8, 8:].is_zero_matrix
    assert G[8:, 8:] == sp.Matrix(k, k, lambda i, j: 0 if i == j else -1)
    Bi = Bm.inv()
    Sx = {}
    for node in range(1, n + 1):
        e = sp.zeros(n, 1)
        e[node - 1] = 1
        Sx[node] = Bi * (sp.eye(n) - e * (e.T * C)) * Bm
    def word(order):
        M = sp.eye(n)
        for i in order:
            M = Sx[9 if i == 0 else i] * M
        return M
    return dict(n=n, k=k, C=C, G=G, Bm=Bm, Bi=Bi, Sx=Sx, word=word)

def orders(n):
    up = list(range(10, n + 1))
    dn = up[::-1]
    return {
        "c": STD + up,
        "c'": STD + dn,
        "b": dn + STD,
        "lit": list(range(n, 0, -1)),
        "bip": [1, 4, 6, 8] + [j for j in range(10, n + 1, 2)] + [2, 3, 5, 7] + [j for j in range(9, n + 1, 2)],
    }

def polyat(p, T):
    M = sp.zeros(*T.shape)
    for c_ in p.all_coeffs():
        M = M * T + c_ * sp.eye(T.shape[0])
    return M

def int_kernel(M):
    r, n = M.shape
    A = [[int(M[i, j]) for j in range(n)] for i in range(r)]
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    col = 0
    for i in range(r):
        while True:
            nz = [j for j in range(col, n) if A[i][j] != 0]
            if len(nz) <= 1:
                break
            nz.sort(key=lambda j: abs(A[i][j]))
            p = nz[0]
            for j in nz[1:]:
                q = A[i][j] // A[i][p]
                for row in A:
                    row[j] -= q * row[p]
                for row in U:
                    row[j] -= q * row[p]
        nz = [j for j in range(col, n) if A[i][j] != 0]
        if nz:
            p = nz[0]
            if p != col:
                for row in A:
                    row[col], row[p] = row[p], row[col]
                for row in U:
                    row[col], row[p] = row[p], row[col]
            col += 1
    K = sp.Matrix([[U[i][j] for j in range(col, n)] for i in range(n)])
    assert (M * K).is_zero_matrix
    return K

def posdef(Gm):
    return all(Gm[:i, :i].det() > 0 for i in range(1, Gm.shape[0] + 1))

def short_basis(K, G, rng=3):
    d = K.shape[1]
    Gk = K.T * G * K
    best = None
    mins = []
    Gl = [[int(Gk[i, j]) for j in range(d)] for i in range(d)]
    for co in itertools.product(range(-rng, rng + 1), repeat=d):
        if not any(co):
            continue
        nn = sum(co[i] * Gl[i][j] * co[j] for i in range(d) for j in range(d))
        if best is None or nn < best:
            best, mins = nn, [co]
        elif nn == best:
            mins.append(co)
    return best, mins

# Tick ring projections
def projections(W):
    I = sp.eye(8)
    Wp = [I]
    for _ in range(30):
        Wp.append(W * Wp[-1])
    assert Wp[30] == I
    P = {
        "1": sum(Wp[:30], sp.zeros(8)) / 30,
        "2": (I - Wp[15]) / 2,
        "3": (2 * I - Wp[10] - Wp[20]) / 3,
        "5": (4 * I - Wp[6] - Wp[12] - Wp[18] - Wp[24]) / 5,
    }
    assert sum(P.values(), sp.zeros(8)) == I
    return P

PR = projections(Wstd)
def ringparts(e):
    return [sp.Rational((PR[a] * e).dot(C8 * (PR[a] * e))) for a in ("1", "2", "3", "5")]

# Field Q(lambda_n) for exact k+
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
    def sig(self, p):
        out = [0] * self.d
        for i, c in enumerate(p):
            if c:
                for j in range(self.d):
                    out[j] += c * self.ipw[i][j]
        return out

def ev(p, lam):
    return mp.polyval([mp.mpf(int(c)) for c in reversed(p)], lam)

def salem_kplus_setup(n, T):
    P = sp.Poly(T.charpoly(x).as_expr(), x)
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
    Cy = sp.Poly(1, x)
    for f, e in cyc:
        Cy = Cy * f**e
    cy = [int(c) for c in reversed(Cy.all_coeffs())]
    F = Field(S)
    Tn = np.array(T.tolist(), dtype=object)
    I = np.array(sp.eye(n).tolist(), dtype=object)
    pw = [I]
    for _ in range(max(d, len(cy))):
        pw.append(Tn.dot(pw[-1]))
    CyT = sum((cy[i] * pw[i] for i in range(len(cy))), I * 0)
    M = [CyT.dot(pw[kk]) for kk in range(d)]
    A = [sum((S[kk + m + 1] * M[kk] for kk in range(d - m)), I * 0) for m in range(d)]
    Dp = sp.rem(Cy.as_expr() * sp.diff(Sp.as_expr(), x), Sp.as_expr(), x)
    Dc = [int(c) for c in reversed(sp.Poly(Dp, x).all_coeffs())]
    Dc = Dc + [0] * (d - len(Dc))
    lam = mp.findroot(
        lambda z: ev(S, z),
        max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20),
        tol=mp.mpf(10)**(-60),
    )
    Dval = ev(Dc, lam)
    rows = [[int(A[m][8, j]) for j in range(8)] for m in range(d)]
    def kp_poly(vec8):
        return [sum(rows[m][j] * int(vec8[j]) for j in range(8)) for m in range(d)]
    def kp_num(vec8):
        p = kp_poly(vec8)
        return ev(p, lam) / Dval
    return dict(Sp=Sp, S=S, D=Dc, F=F, lam=lam, Dval=Dval, kp_poly=kp_poly, kp_num=kp_num)

# --------------------------------------------------------------------- labels
old = {r: Lb.old_label(r) for r in R}
tk = {r: Lb.tick_frame_label(r) for r in R}
matter = [r for r in R if old[r].generation is not None]
pos_matter = [r for r in matter if old[r].generation > 0]
assert len(matter) == 128 and len(pos_matter) == 64

PN = {0: "1", 1: "2", 2: "3", 3: "4", 4: "X"}
def places(r):
    l = tk[r].generation
    if l is None:
        return "-"
    if l[0] == "1":
        return PN[l[1]] + ("+" if l[2] > 0 else "-")
    if l[0] == "2":
        return "".join(PN[i] for i in sorted(l[1])) + ("+" if l[2] > 0 else "-")
    return "r" + PN[l[1]] + PN[l[2]]

# Older label linear basis (Y, T3, p1, p3, B-L, c6, c7, c8)
def BLk(l):
    kd = l.kind
    sg = -1 if kd.startswith("-") else 1
    kd = kd.lstrip("-")
    base = {"u": Fr(1, 3), "d": Fr(1, 3), "u^c": Fr(-1, 3), "d^c": Fr(-1, 3),
            "e": -1, "nu": -1, "e^c": 1, "nu^c": 1}.get(kd)
    return None if base is None else sg * base

cols = sp.symbols("x1:9")
solB = list(sp.linsolve(
    (sp.Matrix([list(r) for r in matter]),
     sp.Matrix([sp.Rational(BLk(old[r]).numerator, BLk(old[r]).denominator) for r in matter])),
    list(cols),
))
rowBL = list(solB[0])
rowY = [0] * 8
rowY[4] = 1
rowY[3] = sp.Rational(-5, 6)
def unit(i):
    v = [0] * 8
    v[i] = 1
    return v

FUN = sp.Matrix([rowY, list(C8[1, :] / 2), list(C8[0, :]), list(C8[2, :]), rowBL, unit(5), unit(6), unit(7)])
FN = ["Y", "T3", "p1", "p3", "B-L", "c6", "c7", "c8"]
assert FUN.rank() == 8

# Check that FUN gives exact older labels on all 128 matter roots
for r in matter:
    vals = FUN * sp.Matrix(r)
    assert vals[0] == sp.Rational(old[r].Y.numerator, old[r].Y.denominator)
    assert vals[1] == sp.Rational(old[r].T3.numerator, old[r].T3.denominator)
    assert (int(vals[2]), int(vals[3])) == old[r].colour
    assert vals[4] == sp.Rational(BLk(old[r]).numerator, BLk(old[r]).denominator)
    assert (int(vals[5]), int(vals[6]), int(vals[7])) == (r[5], r[6], r[7])

A3 = sp.Matrix.hstack(sp.Matrix(unit(6)), sp.Matrix(unit(7)), sp.Matrix(E8.THETA))
PA3 = A3 * (A3.T * C8 * A3).inv() * A3.T * C8
C2 = sp.Matrix.hstack(sp.Matrix(unit(0)), sp.Matrix(unit(2)))
PC2 = C2 * (C2.T * C8 * C2).inv() * C2.T * C8

results = {"D1": {}, "D2": {}, "D3": {}}

# ===================================================================== D1
say("=====================================================================")
say("D1: Period-8 bits at E13 across reflection orders (c, c', b, lit, bip)")
say("=====================================================================")

st13 = storey(13)
st12 = storey(12)
ords13 = orders(13)
ords12 = orders(12)
A_roots = sp.Matrix([[r[i] for r in R] for i in range(8)] + [[0] * 240 for _ in range(5)])  # 13 x 240

ph8 = sp.Poly(sp.cyclotomic_poly(8, x), x)
ph2 = sp.Poly(sp.cyclotomic_poly(2, x), x)

def analyse_order_E13(name, ord_seq):
    T = st13["word"](ord_seq)
    Ti = T.inv()
    G = st13["G"]
    assert T.T * G * T == G
    chi = sp.Poly(T.charpoly(x).as_expr(), x)
    q8, rem8 = sp.div(chi, ph8)
    assert rem8.is_zero and not sp.div(q8, ph8)[1].is_zero
    v8 = sp.Poly(sp.invert(q8.as_expr(), ph8.as_expr(), x), x)
    P8 = polyat(v8 * q8, T)
    assert P8 * P8 == P8 and P8 * T == T * P8 and P8.rank() == 4
    K8 = int_kernel(polyat(ph8, T))
    Gk8 = K8.T * G * K8
    assert Gk8.det() == 196 and posdef(Gk8)

    best, mins = short_basis(K8, G, rng=3)
    assert best == 4 and len(mins) == 8
    # Choose canonical x0 in the 8-element orbit: if possible pick the one matching run1994 or lex smallest E8 part
    cands = [K8 * sp.Matrix(co) for co in mins]
    # For order 'c', pick run1994's x0 if present, else pick by deterministic rule
    run1994_x0 = sp.Matrix([-2,-3,-5,-6,-5,-4,-2,-1, 0,-1,0,0,0])
    if name == "c" and run1994_x0 in cands:
        x0 = run1994_x0
    else:
        x0 = min(cands, key=lambda v: tuple(int(z) for z in v))

    orb = [x0]
    for _ in range(7):
        orb.append(Ti * orb[-1])
    assert Ti * orb[-1] == x0
    assert len({tuple(o) for o in orb}) == 8

    # Period-2 line too (for D3 cross-check)
    K2 = int_kernel(polyat(ph2, T))
    u2 = K2[:, 0]
    if u2[8] > 0:
        u2 = -u2

    E = [o[:8, :] for o in orb[:4]]  # e_0..e_3
    Mb = sp.Matrix.vstack(*[(o.T * G * A_roots) for o in orb])  # 8 x 240
    PA = P8 * A_roots

    # Express g_t in older-label basis
    forms_str = []
    co_mat = []
    for t, e in enumerate(E):
        row = e.T * C8
        co = FUN.T.solve(row.T)
        co_mat.append([Fr(co[i].p, co[i].q) for i in range(8)])
        s_form = " + ".join(f"({co[i]}) {FN[i]}" for i in range(8) if co[i] != 0)
        forms_str.append(s_form)

    # Matrices on colour (p1, p3) = cols 2,3 and generation (c6, c7, c8) = cols 5,6,7
    M_col = sp.Matrix([[co_mat[t][2], co_mat[t][3]] for t in range(4)])
    M_gen = sp.Matrix([[co_mat[t][5], co_mat[t][6], co_mat[t][7]] for t in range(4)])
    # Also inner products with alpha_7, alpha_8, theta
    a78th = [[int(e.dot(C8 * A3[:, j])) for j in range(3)] for e in E]
    # Squared length splits: in A3 (gen chain) vs D5; in C2 (colour) vs rest
    len_splits = [
        (sp.Rational((PA3 * e).dot(C8 * PA3 * e)),
         sp.Rational(((sp.eye(8) - PA3) * e).dot(C8 * (sp.eye(8) - PA3) * e)))
        for e in E
    ]
    col_splits = [
        (sp.Rational((PC2 * e).dot(C8 * PC2 * e)),
         sp.Rational(((sp.eye(8) - PC2) * e).dot(C8 * (sp.eye(8) - PC2) * e)))
        for e in E
    ]
    ring_splits = [ringparts(e) for e in E]

    # Blind roots and |P8 a|^2 multiset
    blind = [R[j] for j in range(240) if PA[:, j].is_zero_matrix]
    norms = Counter(sp.Rational((PA[:, j].T * G * PA[:, j])[0]) for j in range(240))
    energies = Counter(sum(int(Mb[t, j])**2 for t in range(4)) for j in range(240))

    # Difference between generations for older e, and difference e - d
    def bits_of(r):
        j = IDX[r]
        return tuple(int(Mb[t, j]) for t in range(4))

    gen_diffs_e = []
    for g in (1, 2, 3):
        r_hi = [r for r in matter if old[r].kind == "e" and old[r].generation == g + 1][0]
        r_lo = [r for r in matter if old[r].kind == "e" and old[r].generation == g][0]
        gen_diffs_e.append(tuple(a - b for a, b in zip(bits_of(r_hi), bits_of(r_lo))))

    # Check if generation-dependent difference between e and d exists
    ed_diffs = []
    for g in (1, 2, 3, 4):
        ra = [r for r in matter if old[r].kind == "e" and old[r].generation == g]
        rb = [r for r in matter if old[r].kind == "d" and old[r].generation == g]
        ed_diffs.append(sorted({tuple(a - b for a, b in zip(bits_of(p), bits_of(q))) for p in ra for q in rb}))
    ed_same = all(d == ed_diffs[0] for d in ed_diffs)

    # Check tick's e^c energies at the 5 places
    ec_tick = {places(r): (bits_of(r), sum(v*v for v in bits_of(r))) for r in R if tk[r].kind == "e^c"}

    # Check the "same shape as colour" property across all cyclic shifts / sign choices of x0
    # Wait: choosing another shortest vector x0' in orb U (-orb) shifts t -> (t + k) mod 8 and possibly flips sign.
    # For (g_t, g_{t+1}), check whether there exist t0 in 0..3 and signs eps0, eps1 in {+1, -1}
    # and colour coordinates vs generation coordinates matching:
    # In c: g_0 = -p3 - c6 + c7, g_1 = -p1 - c7 + c8 (generation enters with (-1, +1) on (c6,c7) and (c7,c8),
    # beside (-p3, -p1), and g_3 has zero on (c6, c7, c8)).
    # More generally, let's check:
    # (a) How many of the 4 forms have zero (c6, c7, c8) part (like g_3)?
    zero_gen_forms = [t for t in range(4) if M_gen[t, :] == sp.Matrix([[0, 0, 0]])]
    # (b) Rank of M_gen and M_col
    # (c) Does there exist a shift/sign of x0 where two consecutive forms have ONLY 1 colour coeff (each a distinct p_i)
    #     and ONLY a single generation step (c6-c7 or c7-c8) and 0 on Y, T3, B-L?
    pure_col_gen_bits = []
    for t in range(4):
        row = co_mat[t]
        if row[0] == 0 and row[1] == 0 and row[4] == 0:
            pure_col_gen_bits.append((t, row))

    return dict(
        name=name, order=ord_seq, T=T, G=G, P8=P8, K8=K8, Gk8=Gk8, x0=x0, orb=orb, u2=u2,
        E=E, E_set=frozenset(tuple(int(z) for z in s * e) for e in E for s in (1, -1)),
        Mb=Mb, forms_str=forms_str, co_mat=co_mat, M_col=M_col, M_gen=M_gen,
        a78th=a78th, len_splits=len_splits, col_splits=col_splits, ring_splits=ring_splits,
        blind=blind, norms=norms, energies=energies, gen_diffs_e=gen_diffs_e,
        ed_same=ed_same, ec_tick=ec_tick, zero_gen_forms=zero_gen_forms,
        pure_col_gen_bits=pure_col_gen_bits,
    )

D1_data = {}
for nm, seq in ords13.items():
    D1_data[nm] = analyse_order_E13(nm, seq)

for nm in ("c", "c'", "b", "lit", "bip"):
    d = D1_data[nm]
    say(f"\n--- Order {nm}: {d['order']} ---")
    say("  x0 =", list(d["x0"]))
    for t in range(4):
        say(f"  e_{t} = {list(d['E'][t])}  |gen|^2={d['len_splits'][t][0]} |D5|^2={d['len_splits'][t][1]}  ring(1,2,3,5)={d['ring_splits'][t]}")
    say("  Forms in older labels:")
    for t in range(4):
        say(f"    g_{t} = {d['forms_str'][t]}")
    say(f"  rank(M_gen) = {d['M_gen'].rank()}, rank(M_col) = {d['M_col'].rank()}, forms with zero (c6,c7,c8) = {d['zero_gen_forms']}")
    say(f"  forms free of (Y, T3, B-L) = {[t for t, _ in d['pure_col_gen_bits']]}")
    say(f"  <e_t, (alpha7, alpha8, theta)> = {d['a78th']}")
    say(f"  gen diffs (2-1, 3-2, 4-3) for e = {d['gen_diffs_e']}; e-d identical across 4 gens: {d['ed_same']}")
    say(f"  blind roots count = {len(d['blind'])}; |P8 a|^2 values = {len(d['norms'])}; sum(g^2) dist = {dict(sorted(d['energies'].items()))}")
    say(f"  tick e^c (bits, energy) = {dict(sorted(d['ec_tick'].items()))}")

# Compare E8-part sets and subspaces across the 5 orders
say("\n--- Cross-order comparison of E8 parts {+-e_t} and span(e_0..e_3) ---")
for n1, n2 in itertools.combinations(["c", "c'", "b", "lit", "bip"], 2):
    d1, d2 = D1_data[n1], D1_data[n2]
    same_set = (d1["E_set"] == d2["E_set"])
    span1 = sp.Matrix.hstack(*d1["E"])
    span2 = sp.Matrix.hstack(*d2["E"])
    same_span = (sp.Matrix.hstack(span1, span2).rank() == 4)
    same_norms = (d1["norms"] == d2["norms"])
    same_en = (d1["energies"] == d2["energies"])
    say(f"  {n1:3s} vs {n2:3s}: same {{+-e_t}} = {str(same_set):5s} | same 4-span in E8 = {str(same_span):5s} | same |P8 a|^2 multiset = {str(same_norms):5s} | same energy multiset = {same_en}")

# Check ALL 24 permutations of (10,11,12,13) after STD and before STD
say("\n--- All 24 permutations of (10,11,12,13) after STD (and before STD) ---")
perm_classes = defaultdict(list)
for p in itertools.permutations([10, 11, 12, 13]):
    dp = analyse_order_E13("STD+" + str(p), STD + list(p))
    sig = (tuple(sorted(dp["E_set"])), dp["M_gen"].rank(), tuple(dp["zero_gen_forms"]), len(dp["blind"]))
    perm_classes[sig].append(("after", p, dp))
    dp2 = analyse_order_E13(str(p) + "+STD", list(p) + STD)
    sig2 = (tuple(sorted(dp2["E_set"])), dp2["M_gen"].rank(), tuple(dp2["zero_gen_forms"]), len(dp2["blind"]))
    perm_classes[sig2].append(("before", p, dp2))

say(f"  Total 48 orders (STD+perm and perm+STD) fall into {len(perm_classes)} distinct {{+-e_t}} classes:")
for idx_c, (sig, items) in enumerate(perm_classes.items()):
    sample = items[0][2]
    ex_names = [(w, p) for w, p, _ in items[:4]]
    say(f"    Class {idx_c+1} ({len(items)} orders, e.g. {ex_names}): rank(M_gen)={sig[1]}, zero_gen={sig[2]}, blind={sig[3]}, pure_(col,gen)={[t for t,_ in sample['pure_col_gen_bits']]}")
    for t in range(4):
        say(f"      g_{t} = {sample['forms_str'][t]}")

results["D1"] = {
    nm: {
        "order": D1_data[nm]["order"],
        "x0": [int(v) for v in D1_data[nm]["x0"]],
        "e_vectors": [[int(v) for v in e] for e in D1_data[nm]["E"]],
        "forms": D1_data[nm]["forms_str"],
        "M_gen_rank": int(D1_data[nm]["M_gen"].rank()),
        "M_col_rank": int(D1_data[nm]["M_col"].rank()),
        "zero_gen_forms": D1_data[nm]["zero_gen_forms"],
        "pure_col_gen_forms": [t for t, _ in D1_data[nm]["pure_col_gen_bits"]],
        "blind_count": len(D1_data[nm]["blind"]),
        "norms_dist": {str(k): int(v) for k, v in sorted(D1_data[nm]["norms"].items())},
        "energy_dist": {str(k): int(v) for k, v in sorted(D1_data[nm]["energies"].items())},
    }
    for nm in ("c", "c'", "b", "lit", "bip")
}
results["D1"]["perm_48_classes_count"] = len(perm_classes)

# ===================================================================== D2
say("\n=====================================================================")
say("D2: Generation-free sets of matter roots at E13")
say("=====================================================================")

# First verify exact equivalence:
# For a vector v in R^8, when are its period-8 bits invariant under generation reflections (alpha_7, alpha_8, theta),
# and when do the (c6, c7, c8) coefficients of g_0..g_3 vanish?
for nm in ("c", "c'", "b", "lit", "bip"):
    d = D1_data[nm]
    # Matrix of g_t(s_g a) - g_t(a) = -<a, g> g_t(g) for g in (alpha_7, alpha_8, theta)
    # Rows = t (0..3), Cols = g in (alpha_7, alpha_8, theta)
    G_a3 = sp.Matrix(d["a78th"])
    say(f"  Order {nm:3s}: rank of M_gen on (c6,c7,c8) = {d['M_gen'].rank()}, rank of g_t on (alpha_7,alpha_8,theta) = {G_a3.rank()}")
    assert d["M_gen"].rank() == 3 and G_a3.rank() == 3

say("  Since rank(M_gen) = 3 and rank(g_t on A3) = 3 in ALL FIVE orders, a set S has period-8 bits")
say("  free of (c6, c7, c8) [equivalently, invariant under s_alpha7, s_alpha8, s_theta] IF AND ONLY IF")
say("  sum_{r in S} (c6(r), c7(r), c8(r)) = (0, 0, 0) (the same set condition in all five orders).")

# Precompute k+ at E12 (c) and E13 (c, c', b, lit, bip)
kp_setup = {
    "E12_c": salem_kplus_setup(12, st12["word"](ords12["c"])),
    "E13_c": salem_kplus_setup(13, st13["word"](ords13["c"])),
    "E13_c'": salem_kplus_setup(13, st13["word"](ords13["c'"])),
    "E13_lit": salem_kplus_setup(13, st13["word"](ords13["lit"])),
    "E13_bip": salem_kplus_setup(13, st13["word"](ords13["bip"])),
}

# Check small sets of matter roots (128 matter roots; and 64 positive-copy matter roots)
def c678(r):
    return (r[5], r[6], r[7])

# Size 1
sz1 = [r for r in matter if c678(r) == (0, 0, 0)]
say(f"\n  Size 1 (of 128 matter): {len(sz1)} sets")

# Size 2
sz2_all = [(r1, r2) for r1, r2 in itertools.combinations(matter, 2) if tuple(a + b for a, b in zip(c678(r1), c678(r2))) == (0, 0, 0)]
sz2_pos = [(r1, r2) for r1, r2 in itertools.combinations(pos_matter, 2) if tuple(a + b for a, b in zip(c678(r1), c678(r2))) == (0, 0, 0)]
say(f"  Size 2: {len(sz2_all)} pairs among 128 matter roots ({len(sz2_pos)} among 64 positive-copy roots)")
pair_copy_counts = Counter(tuple(sorted((old[a].generation, old[b].generation))) for a, b in sz2_all)
say(f"    copy pairs in size 2: {dict(sorted(pair_copy_counts.items()))}")

# Size 3 (exhaustive over all C(128, 3) = 341,376 triples!)
sz3_all = []
sz3_zero_p8 = []  # also check if any triple has ALL 4 period-8 bits = 0 in order c!
Mb_c = D1_data["c"]["Mb"]
bits_c = {r: tuple(int(Mb_c[t, IDX[r]]) for t in range(4)) for r in R}
for r1, r2, r3 in itertools.combinations(matter, 3):
    if tuple(a + b + c_ for a, b, c_ in zip(c678(r1), c678(r2), c678(r3))) == (0, 0, 0):
        sz3_all.append((r1, r2, r3))
    if all(bits_c[r1][t] + bits_c[r2][t] + bits_c[r3][t] == 0 for t in range(4)):
        sz3_zero_p8.append((r1, r2, r3))
say(f"  Size 3 (all 341,376 triples of 128 matter): c678-free = {len(sz3_all)} (0 as proved: c6 is odd on all 128)")
say(f"  Size 3 with total period-8 bits (g_0..g_3) = (0,0,0,0) in order 'c': {len(sz3_zero_p8)} triples")
if sz3_zero_p8:
    sz3_pos_zero_p8 = [tr for tr in sz3_zero_p8 if all(old[r].generation > 0 for r in tr)]
    say(f"    of which positive-copy only: {len(sz3_pos_zero_p8)}")
    if sz3_pos_zero_p8:
        gen_sets_3 = Counter(tuple(sorted(old[r].generation for r in tr)) for tr in sz3_pos_zero_p8)
        say(f"    positive-copy generation multisets among P8-zero triples: {dict(sorted(gen_sets_3.items()))}")

# Size 4: find ALL copy multisets of 4 from {+-1, +-2, +-3, +-4} summing to (0,0,0) in (c6,c7,c8)
copylist = [1, 2, 3, 4, -1, -2, -3, -4]
copy_c678 = {k: tuple(k // abs(k) * v for v in Lb.COPYLAB[abs(k)]) for k in copylist}
valid_ms4 = []
for ms in itertools.combinations_with_replacement(copylist, 4):
    if tuple(sum(copy_c678[k][j] for k in ms) for j in range(3)) == (0, 0, 0):
        valid_ms4.append(ms)
say(f"\n  Size 4: valid copy multisets summing to c678=(0,0,0) among {{+-1..+-4}}: {valid_ms4}")

# Enumerate positive-copy quadruples (1, 2, 3, 4)
by_copy = {k: [r for r in matter if old[r].generation == k] for k in copylist}
quads_1234 = list(itertools.product(by_copy[1], by_copy[2], by_copy[3], by_copy[4]))
say(f"  Positive-copy quadruples (1,2,3,4): {len(quads_1234)} sets (every one has c678 sum = (0,0,0))")

# Helper for E12 frame, spatial part, m^2, k+
fr12 = {r: Fm.frame(r) for r in R}
def vec_sum(vs):
    return tuple(sum(v[i] for v in vs) for i in range(len(vs[0])))

def spat_part(f):
    T = sum(f)
    return tuple(Fr(4 * x - T, 4) for x in f)

def m2_of(f):
    T = sum(f)
    return T * T - sum(x * x for x in f)

# Check Size 2 pairs
pair_spat_zero = 0
pair_m2_vals = Counter()
pair_same_state_opposite = []  # r1, r2 with r2 = -r1 vs same kind/colour/T3? Wait: copy -k has opposite kind/colour/T3 for -r1
pair_same_spatial_zero_T = 0
for r1, r2 in sz2_all:
    f = vec_sum([fr12[r1], fr12[r2]])
    sp_ = spat_part(f)
    if all(v == 0 for v in sp_):
        pair_spat_zero += 1
    m2v = m2_of(f)
    pair_m2_vals[m2v] += 1
    if sum(f) == 0:
        pair_same_spatial_zero_T += 1

say(f"\n  --- Size 2 (1024 pairs of copies (+k, -k)) ---")
say(f"    E12 frame spatial part == 0 on {pair_spat_zero} of {len(sz2_all)} pairs")
say(f"    m^2 = (3/4) T^2: min={min(pair_m2_vals)}, max={max(pair_m2_vals)}, zero={pair_m2_vals[0]}, values={sorted(pair_m2_vals)[:10]}.. (total {len(pair_m2_vals)} values)")
# Colourless pairs among sz2_all
sz2_colless = [(r1, r2) for r1, r2 in sz2_all if tuple(a + b for a, b in zip(E8.labels_p(r1)[:1] + E8.labels_p(r1)[2:3], E8.labels_p(r2)[:1] + E8.labels_p(r2)[2:3])) == (0, 0)]
say(f"    colourless pairs among the 1024: {len(sz2_colless)} (note: r2 = -r1 is 64 of them, with v=0, m^2=0, k+=0)")
# Sample pair k+ values (same state with opposite copy? Wait: copy k and -k: r2 = -r1 has all charges negated; what about e_k + (-nu_k) etc?)
# Check for k+(r1 + r2) free of c6, c7, c8
kp13 = kp_setup["E13_c"]
kp12 = kp_setup["E12_c"]
# Verify k+ on any c678-free sum depends only on D5 charges (Y, T3, p1, p3, B-L)
pair_kp_zero_13 = sum(1 for r1, r2 in sz2_all if kp13["kp_poly"](vec_sum([r1, r2])) == [0] * 8)
say(f"    pairs with exact k+ = 0 at E13(c): {pair_kp_zero_13} (64 are r2=-r1; any others? {pair_kp_zero_13 - 64})")

# Check Size 4 (1, 2, 3, 4): all 65,536 quadruples
q_spat_zero = 0
q_T_vals = Counter()
q_m2_vals = Counter()
q_colless_m2 = Counter()
q_same_kind_col_T3 = []
q_p8_zero = []

# Pre-index by (kind, colour, T3) for the 16 states across copies 1..4
by_state = defaultdict(dict)
for r in pos_matter:
    l = old[r]
    by_state[(l.kind, l.colour, l.T3)][l.generation] = r
assert len(by_state) == 16

for q in quads_1234:
    f = vec_sum([fr12[r] for r in q])
    if all(v == 0 for v in spat_part(f)):
        q_spat_zero += 1
    Tv = sum(f)
    m2v = m2_of(f)
    q_T_vals[Tv] += 1
    q_m2_vals[m2v] += 1
    p1_sum = sum(E8.labels_p(r)[0] for r in q)
    p3_sum = sum(E8.labels_p(r)[2] for r in q)
    if (p1_sum, p3_sum) == (0, 0):
        q_colless_m2[m2v] += 1
    s_vec = vec_sum(q)
    if Mb_c[:, IDX[q[0]]] * 0 == Mb_c[:, 0] * 0:  # dummy true
        if all(sum(int(Mb_c[t, IDX[r]]) for r in q) == 0 for t in range(4)):
            q_p8_zero.append(q)

say(f"\n  --- Size 4: all 65,536 quadruples (1, 2, 3, 4) ---")
say(f"    E12 frame spatial part == 0 on {q_spat_zero} of {len(quads_1234)} quadruples (ALL pure time: m^2 = (3/4) T^2)!")
say(f"    distinct T values: {len(q_T_vals)}, min={min(q_T_vals)}, max={max(q_T_vals)}, T=0 count: {q_T_vals[0]}")
say(f"    m^2 values: min={min(q_m2_vals)}, max={max(q_m2_vals)}, m^2=0 count: {q_m2_vals[0]}, all >= 0: {all(k >= 0 for k in q_m2_vals)}")
say(f"    colourless quadruples (p1=p3=0): {sum(q_colless_m2.values())} sets; m^2=0 count: {q_colless_m2[0]}, m^2 range: [{min(q_colless_m2)}, {max(q_colless_m2)}]")
say(f"    quadruples with total period-8 bits == 0 in order 'c': {len(q_p8_zero)}")

# Also check the 16 same-state quadruples (same kind, colour, T3 across copies 1,2,3,4)
say("\n  --- The 16 same-state 4-generation quadruples (one state across copies 1, 2, 3, 4) ---")
same_state_table = []
for key in sorted(by_state, key=lambda k: (k[0], str(k[1]), k[2])):
    q = tuple(by_state[key][g] for g in (1, 2, 3, 4))
    s_vec = vec_sum(q)
    f = vec_sum([fr12[r] for r in q])
    Tv = sum(f)
    m2v = m2_of(f)
    assert f == (Tv // 4, Tv // 4, Tv // 4, Tv // 4) and m2v == Fr(3 * Tv * Tv, 4)
    k12 = kp_setup["E12_c"]["kp_num"](s_vec)
    k13 = kp_setup["E13_c"]["kp_num"](s_vec)
    k13_p = kp_setup["E13_c'"]["kp_num"](s_vec)
    k13_lit = kp_setup["E13_lit"]["kp_num"](s_vec)
    k13_bip = kp_setup["E13_bip"]["kp_num"](s_vec)
    p8_bits = tuple(sum(int(Mb_c[t, IDX[r]]) for r in q) for t in range(4))
    same_state_table.append((key, Tv, int(m2v), p8_bits, k12, k13, k13_p, k13_lit, k13_bip))
    say(f"    {key[0]:4s} col={str(key[1]):7s} T3={str(key[2]):4s} | frame={f} T={Tv:4d} m2={int(m2v):4d} | g_8={p8_bits} | k+(E12c)={nf(k12,7)} k+(E13c)={nf(k13,7)} k+(E13lit)={nf(k13_lit,7)}")

# Note: check whether k+(1+2+3+4) = 4 k+(D5-part) where D5-part has (c6,c7,c8)=0
# Let's check what vector s_vec = r1 + r2 + r3 + r4 is in D5!
# Since r_g = r_1 + carrier_g (with carrier_1 = 0, and r_1 + (r_1+c_2) + (r_1+c_3) + (r_1+c_4) = 4 r_1 + c_2+c_3+c_4):
# Wait: what is c_2 + c_3 + c_4?
# In older labels, let's check what 4*r_1 + c_2 + c_3 + c_4 is in E8 simple roots!
r_e1 = by_state[("e", (0, 0), Fr(-1, 2))][1]
r_e2 = by_state[("e", (0, 0), Fr(-1, 2))][2]
r_e3 = by_state[("e", (0, 0), Fr(-1, 2))][3]
r_e4 = by_state[("e", (0, 0), Fr(-1, 2))][4]
sum_e = vec_sum([r_e1, r_e2, r_e3, r_e4])
say(f"\n  Sum vector of 4 copies of e = {sum_e} (note c6=c7=c8=0, in D5! Squared norm = {E8.inner(sum_e, sum_e)})")

# What about the OTHER 4-copy multisets (two pairs (+k1,-k1,+k2,-k2))? Check their spatial parts
# Since every root in copy +k has spatial part S_k and in copy -k has -S_k, ANY pair (+k, -k) has spatial sum 0,
# so ANY (+k1,-k1,+k2,-k2) ALSO has spatial part 0!
# What about (-1, -2, -3, -4)? Opposite signs, also spatial part 0!
# Let's verify for a sample or all other valid copy multisets:
other_ms_spat_ok = True
for ms in valid_ms4:
    if ms == (1, 2, 3, 4) or ms == (-4, -3, -2, -1):
        continue
    # ms is (+k1, -k1, +k2, -k2)
    # Pick first root of each copy in ms to verify, and note algebraically spatial part depends only on copy!
    q_ex = [by_copy[k][0] for k in ms]
    f = vec_sum([fr12[r] for r in q_ex])
    other_ms_spat_ok &= all(v == 0 for v in spat_part(f))
say(f"  Other valid size-4 copy multisets (+k1,-k1,+k2,-k2) also have spatial part == 0: {other_ms_spat_ok}")

# Also check: what about period-8 bits in tick_frame_label? Are there 3-place or 5-place sets?
# Let's check for completeness: in tick's labels, e^c has 5 places (1,2,3,4,X). What is the sum of the 5 e^c?
ec_roots = [r for r in R if tk[r].kind == "e^c"]
sum_ec5 = vec_sum(ec_roots)
say(f"  Tick labels note: sum of all 5 e^c roots = {sum_ec5}, bits at E13(c) = {tuple(sum(int(Mb_c[t, IDX[r]]) for r in ec_roots) for t in range(4))}")

results["D2"] = {
    "size1_c678_free": len(sz1),
    "size2_c678_free": len(sz2_all),
    "size2_pos_c678_free": len(sz2_pos),
    "size2_copy_pairs": {str(k): int(v) for k, v in pair_copy_counts.items()},
    "size2_spat_zero": pair_spat_zero,
    "size3_c678_free": len(sz3_all),
    "size3_p8_zero_in_c": len(sz3_zero_p8),
    "size4_valid_copy_multisets": [list(ms) for ms in valid_ms4],
    "size4_1234_count": len(quads_1234),
    "size4_1234_spat_zero": q_spat_zero,
    "size4_1234_m2_min": int(min(q_m2_vals)),
    "size4_1234_m2_max": int(max(q_m2_vals)),
    "size4_1234_m2_zero_count": int(q_m2_vals[0]),
    "size4_1234_colless_count": int(sum(q_colless_m2.values())),
    "size4_1234_p8_zero_count": len(q_p8_zero),
    "same_state_16": [
        {
            "kind": k[0], "colour": str(k[1]), "T3": str(k[2]),
            "T": int(Tv), "m2": int(m2v), "g_8_c": list(p8b),
            "kp_E12_c": nf(k12, 12), "kp_E13_c": nf(k13, 12),
            "kp_E13_cp": nf(k13p, 12), "kp_E13_lit": nf(k13l, 12), "kp_E13_bip": nf(k13b, 12),
        }
        for (k, Tv, m2v, p8b, k12, k13, k13p, k13l, k13b) in same_state_table
    ],
}

# ===================================================================== D3
say("\n=====================================================================")
say("D3: Label-free characterization of the 6 blind roots at E13")
say("=====================================================================")

blind_c = D1_data["c"]["blind"]
# Sort into 3 opposite pairs by taking positive roots (first nonzero > 0, or storey)
pos_blind = sorted([r for r in blind_c if sum(r) > 0], key=lambda r: max(i + 1 for i in range(8) if r[i] != 0))
assert len(pos_blind) == 3 and all(E8.neg(r) in blind_c for r in pos_blind)

say("  The 3 positive blind roots in order 'c' (sorted by storey):")
b_vec = Tk.day_vector(STD)
u2_vec = tuple(int(v) for v in D1_data["c"]["u2"][:8])
w4 = E8.hub_weight()

blind_details = []
for r in pos_blind:
    sto = max(i + 1 for i in range(8) if r[i] != 0)
    p_labels = E8.labels_p(r)
    ip_theta = E8.inner(r, E8.THETA)
    ip_b = E8.inner(r, b_vec)
    ip_u2 = E8.inner(r, u2_vec)
    ip_w4 = E8.inner(r, w4)
    bts = Tk.bits(r)
    eq = Tk.counts(r)
    # Period under Wstd
    cur = E8.act(np.array(Wstd.tolist(), dtype=np.int64), r)
    per = 1
    while cur != r:
        cur = E8.act(np.array(Wstd.tolist(), dtype=np.int64), cur)
        per += 1
    # Ring parts under Wstd
    rp = ringparts(sp.Matrix(r))
    # W^6 orbit
    W6 = np.linalg.matrix_power(np.array(Wstd.tolist(), dtype=np.int64), 6)
    orb6 = [r]
    nxt = E8.act(W6, r)
    while nxt != r:
        orb6.append(nxt)
        nxt = E8.act(W6, nxt)
    # E12 frame, T, m^2
    fr = Fm.frame(r)
    Tv = Fm.own_time(fr)
    m2v = Fm.interval(fr) * (-1)  # wait: Fm.interval returns <v,v> = -m^2, so m^2 = 2*e2 = -<v,v>
    # k+ at E13(c) and E12(c)
    kp13_v = kp_setup["E13_c"]["kp_num"](r)
    kp12_v = kp_setup["E12_c"]["kp_num"](r)
    # old & tick labels for reference only (kept separate from label-free characterization)
    ol = old[r]
    tl = tk[r]
    say(f"    r = {r}  (storey={sto}, sum={sum(r)})")
    say(f"      <r, alpha_1..8> = {p_labels}, <r, theta> = {ip_theta}, <r, b> = {ip_b}, <r, u2> = {ip_u2}, <r, omega_4> = {ip_w4}")
    say(f"      tick: (E,Q)={eq}, W-period={per}, W^6-orbit len={len(orb6)}, ring parts(1,2,3,5)={rp}")
    say(f"      bits = {bts}")
    say(f"      E12 frame={fr}, T={Tv}, m^2={m2v}, k+(E12c)={nf(kp12_v, 8)}, k+(E13c)={nf(kp13_v, 8)}")
    say(f"      [labels for reference: old=({ol.kind}, gen={ol.generation}, col={ol.colour}); tick=({tl.kind}, place={places(r)}, col={tl.colour}, T3={tl.T3})]")
    blind_details.append(dict(
        root=list(r), storey=sto, p_labels=list(p_labels), ip_theta=ip_theta, ip_b=ip_b,
        ip_u2=ip_u2, ip_w4=int(ip_w4), E=eq[0], Q=eq[1], W_period=per, W6_len=len(orb6),
        ring_parts=[str(v) for v in rp], bits=list(bts), frame=list(fr), T=Tv, m2=m2v,
        kp_E12=nf(kp12_v, 10), kp_E13=nf(kp13_v, 10),
        old_ref=(ol.kind, ol.generation, list(ol.colour)),
        tick_ref=(tl.kind, places(r), str(tl.colour), str(tl.T3)),
    ))

# Gram matrix of the 3 positive blind roots
G_blind = [[E8.inner(a, b) for b in pos_blind] for a in pos_blind]
say(f"\n  Gram matrix of the 3 positive blind roots: {G_blind}  (subsystem = 3 A_1)")

# Check their W^6 orbits! Are all three in the SAME W^6 orbit or DIFFERENT ones?
W6_mat = np.linalg.matrix_power(np.array(Wstd.tolist(), dtype=np.int64), 6)
w6_orbs = []
for r in pos_blind:
    o = [r]
    cur = E8.act(W6_mat, r)
    while cur != r:
        o.append(cur)
        cur = E8.act(W6_mat, cur)
    w6_orbs.append(frozenset(o))
say(f"  Are all 3 in the same W^6 orbit? {len(set(w6_orbs)) == 1} (number of distinct W^6 orbits: {len(set(w6_orbs))})")
# Check W-orbits of the 3 blind roots!
w_mat = np.array(Wstd.tolist(), dtype=np.int64)
w_orbs = []
for r in pos_blind:
    o = [r]
    cur = E8.act(w_mat, r)
    while cur != r:
        o.append(cur)
        cur = E8.act(w_mat, cur)
    w_orbs.append(frozenset(o))
say(f"  Number of distinct W-orbits among the 3: {len(set(w_orbs))} (sizes: {[len(o) for o in w_orbs]})")
if len(set(w_orbs)) == 1:
    say("  ALL 3 pairs lie in the SAME 30-element W-orbit! Let's check their positions along this W-orbit!")
    o0 = []
    cur = pos_blind[0]
    for t in range(30):
        o0.append(cur)
        cur = E8.act(w_mat, cur)
    pos_in_o = {r: [i for i, v in enumerate(o0) if v == r or v == E8.neg(r)] for r in pos_blind}
    say(f"    Positions of +-r_k in the W-orbit starting at r_1 (storey 6): {pos_in_o}")
    # Also check how many blind roots are in this W-orbit (of 30 roots)
    in_o0 = [v for v in o0 if v in set(blind_c)]
    say(f"    Blind roots inside this 30-element W-orbit: {len(in_o0)} of 6! (i.e. ALL 6 lie in one W-orbit!)")
    # Wait: let's inspect ALL 30 roots in this W-orbit!
    say("    Ticks along this W-orbit (index t, storey, in_blind, tick_kind, place, old_kind, old_gen):")
    for t in range(30):
        vt = o0[t]
        sto_t = max(i + 1 for i in range(8) if vt[i] != 0)
        in_b = vt in set(blind_c)
        if in_b or t in (0, 6, 12, 18, 24, 15):
            say(f"      t={t:2d}: sto={sto_t} blind={str(in_b):5s} tick=({tk[vt].kind:4s},{places(vt):4s}) old=({old[vt].kind:5s}, gen={str(old[vt].generation):4s})")

# Orthogonal complement of the 6 blind roots in R(E8)
perp_blind = [r for r in R if all(E8.inner(r, b) == 0 for b in pos_blind)]
say(f"\n  Roots in E8 orthogonal to all 6 blind roots: {len(perp_blind)} roots")
# Check connected components / Cartan type of perp_blind (dimension 5, rank 5)
# Wait: orthogonal complement of 3 A_1 in E8 has rank 5; what root system of rank 5 has that many roots?
# D5 has 40 roots, A5 has 30, D4+A1 has 24+2=26, A4+A1 has 20+2=22, D3+2A1=...
# Find simple roots or check components of perp_blind
perp_pos = [r for r in perp_blind if sum(r) > 0]  # wait: sum(r) could be 0? No, every E8 root has all coords >=0 or all <=0!
assert all(all(c >= 0 for c in r) or all(c <= 0 for c in r) for r in R)
perp_pos = [r for r in perp_blind if all(c >= 0 for c in r)]
# Simple roots of perp_blind: positive roots in perp_blind that are not sums of two positive roots in perp_blind
perp_pos_set = set(perp_pos)
simple_perp = [r for r in perp_pos if not any(tuple(r[i] - q[i] for i in range(8)) in perp_pos_set for q in perp_pos if q != r)]
G_perp_simple = [[E8.inner(a, b) for b in simple_perp] for a in simple_perp]
say(f"  Simple roots of perp(blind) in E8: {len(simple_perp)} roots, Cartan matrix = {G_perp_simple}")
say(f"  (Check: D5 has 40 roots, D4+A1 has 26, A5 has 30, A4+A1 has 22, A3+2A1 has 16, etc.)")

# Also check: what is the subspace spanned by (e_0, e_1, e_2, e_3) and its orthogonal complement?
# Note that perp(blind) has rank 5 and 26 roots, whereas {e_0..e_3}^perp has dim 4 and ONLY 6 roots (the 6 blind roots)!
E_mat = sp.Matrix.hstack(*D1_data["c"]["E"])
K_e_perp = (E_mat.T * C8).nullspace()
say(f"  dim({{e_0..e_3}}^perp in E8) = {len(K_e_perp)}; roots of E8 in it = {len(blind_c)} (just the 3 A_1!)")

# Check blind roots across all 5 orders!
say("\n  Blind roots across all 5 orders (c, c', b, lit, bip):")
for nm in ("c", "c'", "b", "lit", "bip"):
    bl = D1_data[nm]["blind"]
    pbl = sorted([r for r in bl if all(c >= 0 for c in r)], key=lambda r: max(i + 1 for i in range(8) if r[i] != 0))
    Gbl = [[E8.inner(a, b) for b in pbl] for a in pbl]
    stos = [max(i + 1 for i in range(8) if r[i] != 0) for r in pbl]
    olds = [(old[r].kind, old[r].generation, old[r].colour) for r in pbl]
    tks = [(tk[r].kind, places(r), str(tk[r].colour), str(tk[r].T3)) for r in pbl]
    say(f"    {nm:3s}: {len(bl)} roots ({len(pbl)} pos); Gram={Gbl}; storeys={stos}")
    say(f"         old={olds}")
    say(f"         tick={tks}")

# Uniqueness search: among ALL 3 A_1 subsystems of E8, how many satisfy simple label-free invariants of blind_c?
pos_R = [r for r in R if all(c >= 0 for c in r)]  # 120 positive roots
orth_adj = {r: [q for q in pos_R if q > r and E8.inner(r, q) == 0] for r in pos_R}
all_3A1 = []
for r1 in pos_R:
    for r2 in orth_adj[r1]:
        s2 = set(orth_adj[r2])
        for r3 in orth_adj[r1]:
            if r3 > r2 and r3 in s2:
                all_3A1.append((r1, r2, r3))
say(f"\n  Total 3 A_1 subsystems in E8: {len(all_3A1)}")

# Filter by label-free invariants of blind_c:
# 1. Storeys == {6, 7, 8}
sto_of = {r: max(i + 1 for i in range(8) if r[i] != 0) for r in pos_R}
eq_of = {r: Tk.counts(r) for r in pos_R}
f_of = {r: E8.inner(r, b_vec) for r in pos_R}
u2_of = {r: E8.inner(r, u2_vec) for r in pos_R}
th_of = {r: E8.inner(r, E8.THETA) for r in pos_R}

# Map each root to its W-orbit index and W^6-orbit index
w_orb_id = {}
oid = 0
seen_w = set()
for r in R:
    if r in seen_w:
        continue
    cur = r
    while cur not in seen_w:
        seen_w.add(cur)
        w_orb_id[cur] = oid
        cur = E8.act(w_mat, cur)
    oid += 1

w6_orb_id = {}
oid6 = 0
seen_w6 = set()
for r in R:
    if r in seen_w6:
        continue
    cur = r
    while cur not in seen_w6:
        seen_w6.add(cur)
        w6_orb_id[cur] = oid6
        cur = E8.act(W6_mat, cur)
    oid6 += 1

f_sto = [t for t in all_3A1 if sorted(sto_of[r] for r in t) == [6, 7, 8]]
f_eq18 = [t for t in all_3A1 if all(eq_of[r] == (18, 12) for r in t)]
f_sto_eq18 = [t for t in f_sto if all(eq_of[r] == (18, 12) for r in t)]
say(f"  W-orbit IDs of +pos_blind: {[w_orb_id[r] for r in pos_blind]}, of -pos_blind: {[w_orb_id[E8.neg(r)] for r in pos_blind]}")
say(f"  W^6-orbit IDs of +pos_blind: {[w6_orb_id[r] for r in pos_blind]}, of -pos_blind: {[w6_orb_id[E8.neg(r)] for r in pos_blind]}")
our_w_orb = w_orb_id[pos_blind[0]]

in_same_w = [t for t in all_3A1 if len({w_orb_id[r] for r in t}) == 1]
in_our_w = [t for t in all_3A1 if all(w_orb_id[r] == our_w_orb for r in t)]
in_sto_and_same_w = [t for t in f_sto if len({w_orb_id[r] for r in t}) == 1]
in_sto_eq18_same_w = [t for t in f_sto_eq18 if len({w_orb_id[r] for r in t}) == 1]
in_u2_zero = [t for t in all_3A1 if all(u2_of[r] == 0 for r in t)]
in_sto_u2_zero = [t for t in f_sto if all(u2_of[r] == 0 for r in t)]

# Consecutive triples {r, W r, W^2 r} up to signs that form a 3 A_1
consec_3A1 = []
for r in pos_R:
    r1 = E8.act(w_mat, r)
    r2 = E8.act(w_mat, r1)
    if E8.inner(r, r1) == 0 and E8.inner(r, r2) == 0 and E8.inner(r1, r2) == 0:
        # map to positive representatives
        ps = tuple(sorted(v if all(c >= 0 for c in v) else E8.neg(v) for v in (r, r1, r2)))
        consec_3A1.append((r, ps))
consec_unique = sorted({ps for _, ps in consec_3A1})
consec_sto = [ps for ps in consec_unique if sorted(sto_of[v] for v in ps) == [6, 7, 8]]
consec_u2 = [ps for ps in consec_unique if all(u2_of[v] == 0 for v in ps)]

# All W-orbits of size 15 with (E,Q) = (18,12)
w15_1812 = sorted({w_orb_id[r] for r in pos_R if eq_of[r] == (18, 12) and sum(1 for q in R if w_orb_id[q] == w_orb_id[r]) == 15})
say(f"  All W-orbits of size 15 with (E,Q)=(18,12): {w15_1812} (count={len(w15_1812)}; note + and - are opposite 15-orbits)")
say(f"    3 A_1 with storeys (6,7,8): {len(f_sto)}")
say(f"    3 A_1 with (E,Q)=(18,12): {len(f_eq18)}")
say(f"    3 A_1 with storeys (6,7,8) & (E,Q)=(18,12): {len(f_sto_eq18)}")
say(f"    3 A_1 inside a single W-orbit: {len(in_same_w)}")
say(f"    3 A_1 inside THIS 15-element W-orbit: {len(in_our_w)}")
say(f"    3 A_1 with storeys (6,7,8) inside a single W-orbit: {len(in_sto_and_same_w)}")
say(f"    3 A_1 with storeys (6,7,8) & (E,Q)=(18,12) inside a single W-orbit: {len(in_sto_eq18_same_w)}")
say(f"    3 A_1 with <r, u2> = 0: {len(in_u2_zero)}; with storeys (6,7,8) & <r, u2> = 0: {len(in_sto_u2_zero)}")
say(f"    3 A_1 formed by 3 consecutive W-steps {{+-r, +-Wr, +-W^2 r}}: {len(consec_unique)} (details: {[(ps, [sto_of[v] for v in ps], [eq_of[v] for v in ps], [u2_of[v] for v in ps]) for ps in consec_unique]})")
say(f"    Consecutive W-steps 3 A_1 with storeys (6,7,8): {len(consec_sto)}; with <r, u2>=0: {len(consec_u2)}")

# Also check in lit and bip: are the 3 positive blind roots consecutive under W_order = T_order[:8]?
for nm in ("lit", "bip"):
    W_ord = sp.eye(8)
    for idx_n in ords13[nm]:
        if idx_n <= 9:
            W_ord = sp.Matrix(E8.S[0 if idx_n == 9 else idx_n].tolist()) * W_ord
    W_ord_np = np.array(W_ord.tolist(), dtype=np.int64)
    pbl = sorted([r for r in D1_data[nm]["blind"] if all(c >= 0 for c in r)], key=lambda r: max(i + 1 for i in range(8) if r[i] != 0))
    # check W_ord orbit of pbl[0]
    o_nm = [pbl[0]]
    cur = E8.act(W_ord_np, pbl[0])
    while cur != pbl[0] and len(o_nm) <= 35:
        o_nm.append(cur)
        cur = E8.act(W_ord_np, cur)
    pos_nm = {r: [i for i, v in enumerate(o_nm) if v == r or v == E8.neg(r)] for r in pbl}
    say(f"  Order {nm}: E8-part W_{nm} orbit of first blind root has length {len(o_nm)}; positions of all 3 blind pairs in it = {pos_nm}")

# Check inner products of blind_c with the 5 added nodes / E13 period-8 vectors
# Wait: in E13(c), what IS the orthogonal complement of V_8(E13) inside E8?
# Look at what makes a root r have P8 r = 0 in order c:
# g_0(r) = 0, g_1(r) = 0, g_2(r) = 0, g_3(r) = 0.
# Check the 4 equations on simple roots c_1..c_8 directly!
E_mat_c = sp.Matrix.hstack(*D1_data["c"]["E"])
say("\n  Label-free simple-root equations for P_8(r) = 0 in order 'c' (<r, e_t> = 0, t=0..3):")
for t in range(4):
    row_p = (D1_data["c"]["E"][t].T * C8).tolist()[0]
    say(f"    g_{t}(r) = sum_k ({row_p[0]}, {row_p[1]}, {row_p[2]}, {row_p[3]}, {row_p[4]}, {row_p[5]}, {row_p[6]}, {row_p[7]})_k c_k = {row_p}")
# Compute RREF of (E_mat_c.T * C8)
rref_eq, pivs = (E_mat_c.T * C8).rref()
say(f"  RREF of <r, e_t> = 0 (pivots {pivs}): {rref_eq.tolist()}")

results["D3"] = {
    "blind_pos_c": blind_details,
    "gram_3A1": G_blind,
    "perp_roots_count": len(perp_blind),
    "perp_cartan": G_perp_simple,
    "all_in_one_W_orbit": len(set(w_orbs)) == 1,
    "all_in_one_W6_orbit": len(set(w6_orbs)) == 1,
    "all_3A1_count": len(all_3A1),
    "unique_filters": {
        "storeys_678": len(f_sto),
        "EQ_18_12": len(f_eq18),
        "storeys_678_EQ_18_12": len(f_sto_eq18),
        "single_W_orbit": len(in_same_w),
        "our_15_W_orbit": len(in_our_w),
        "storeys_678_and_single_W_orbit": len(in_sto_and_same_w),
        "storeys_678_EQ1812_single_W": len(in_sto_eq18_same_w),
        "u2_zero": len(in_u2_zero),
        "storeys_678_u2_zero": len(in_sto_u2_zero),
        "consec_W_steps_3A1": len(consec_unique),
        "consec_W_steps_3A1_sto678": len(consec_sto),
        "consec_W_steps_3A1_u2_zero": len(consec_u2),
    },
    "blind_across_orders": {
        nm: {
            "count": len(D1_data[nm]["blind"]),
            "storeys_pos": sorted([max(i + 1 for i in range(8) if r[i] != 0) for r in D1_data[nm]["blind"] if all(c >= 0 for c in r)]),
            "gram_pos": [[E8.inner(a, b) for b in sorted([r for r in D1_data[nm]["blind"] if all(c >= 0 for c in r)])]
                         for a in sorted([r for r in D1_data[nm]["blind"] if all(c >= 0 for c in r)])],
        }
        for nm in ("c", "c'", "b", "lit", "bip")
    },
}

with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(LOG) + "\n")
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(results, f, indent=2)

say("\nSaved out.txt and results.json successfully.")
