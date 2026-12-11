import sys
sys.dont_write_bytecode = True

import os, itertools
import numpy as np
import sympy as sp
from fractions import Fraction as Fr
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, ROOT)

from physics import e8, tick, labels
from physics.e8 import ROOTS, CARTAN, neg, inner

LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s)
    LOG.append(s)

def add(a, b): return tuple(x + y for x, y in zip(a, b))

TL = {r: labels.tick_frame_label(r) for r in ROOTS}
PN = ['1', '2', '3', '4', 'X']
IDX = {n: i for i, n in enumerate(PN)}

def places(r):
    tl = TL[r].generation
    if tl is None: return ()
    if tl[0] == '1': return (PN[tl[1]],)
    if tl[0] == '2': return tuple(sorted((PN[i] for i in tl[1]), key=IDX.get))
    return (PN[tl[1]], PN[tl[2]])

def cls(r):
    k = TL[r].kind
    return 'gauge' if k in ('W', 'X', 'gluon') else 'mover' if k == 'nu^c/singlet' else 'matter'

SHORT = {'e^c': 'e', 'ebar': 'eb', 'L': 'L', 'Lbar': 'Lb', 'Q': 'Q', 'Qbar': 'Qb',
         'u^c': 'uc', 'ubar(u)': 'ub', 'd^c': 'dc', 'dbar': 'db', 'nu^c/singlet': 'N'}
def nm(r):
    k = TL[r].kind
    if k in ('W', 'X', 'gluon'): return k
    p = places(r)
    if k == 'nu^c/singlet': return 'N' + p[0] + '>' + p[1]
    s = SHORT[k]
    if k in ('L', 'Lbar'): s += '0' if TL[r].charge == 0 else ('-' if TL[r].charge < 0 else '+')
    return s + ''.join(p)

def ckey(r):
    y = labels._y(r, labels.CS5)[:3]
    m = sum(y) / 3
    return tuple(int(3 * (x - m)) for x in y)

COLS3 = sorted(set(ckey(r) for r in ROOTS if TL[r].kind == 'Q'))
C0 = (0, 0, 0)
C1 = COLS3[0]
PAIRS = [tuple(c) for c in itertools.combinations(PN, 2)]
MOV = {places(r): r for r in ROOTS if cls(r) == 'mover'}
L0 = {places(r): r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == 0}
LB0 = {p: neg(r) for p, r in L0.items()}
PAIRS_M1 = [(a, b) for a in ROOTS for b in ROOTS if inner(a, b) == -1]

ADJ = [(i, j) for i in range(8) for j in range(8) if i != j and CARTAN[i][j] == -1]
first = [(i, j) for (i, j) in ADJ if i < j]
def eps(a, b):
    n = sum(a[i] * b[i] for i in range(8)) + sum(a[i] * b[j] for i, j in first)
    return -1 if n % 2 else 1

def sgm(r): return eps(r, neg(r))

class Lift:
    def __init__(self, img): self.img = img
    def __mul__(self, o): return Lift({r: (c * self.img[w][0], self.img[w][1]) for r, (c, w) in o.img.items()})
    def is_one(self): return all(c == 1 and w == r for r, (c, w) in self.img.items())
    def order(self, cap=100):
        X = self
        for n in range(1, cap):
            if X.is_one(): return n
            X = self * X
        raise ValueError
    def perm_order(self, cap=100):
        X = self
        for n in range(1, cap):
            if all(w == r for r, (c, w) in X.img.items()): return n
            X = self * X
        raise ValueError
    def apply(self, vec):
        out = defaultdict(int)
        for r, v in vec.items():
            c, w = self.img[r]
            out[w] += c * v
        return dict(out)

def tits(beta):
    sb, nb, img = sgm(beta), neg(beta), {}
    for g in ROOTS:
        ip = inner(g, beta)
        if ip == 0: img[g] = (1, g)
        elif abs(ip) == 2: img[g] = (-sb, neg(g))
        elif ip == -1: img[g] = (eps(beta, g), add(g, beta))
        else: img[g] = (-sb * eps(nb, g), add(g, nb))
    return Lift(img)

def mirror(i, j): return tits(MOV[(i, j)])

# Full 248 representation
RI = {r: i for i, r in enumerate(ROOTS)}
I248 = np.eye(248, dtype=np.int64)
def ad_root(b):
    A = np.zeros((248, 248), dtype=np.int64)
    for g in ROOTS:
        ip = inner(g, b)
        if ip == -1: A[RI[add(g, b)], RI[g]] = eps(b, g)
        elif ip == -2:
            for i in range(8): A[240 + i, RI[g]] = sgm(b) * b[i]
    cb = CARTAN.dot(np.array(b))
    for i in range(8): A[RI[b], 240 + i] = -int(cb[i])
    return A

def expn(A):
    A2 = A @ A
    assert not (A @ A2).any() and not (A2 % 2).any()
    return I248 + A + A2 // 2

def lift_mat248(p, q):
    b = MOV[(p, q)]
    Ae = ad_root(b)
    Af = sgm(b) * ad_root(neg(b))
    return expn(Ae) @ expn(-Af) @ expn(Ae)

N12 = lift_mat248('1', '2')
N23 = lift_mat248('2', '3')
P3M = N12 @ N23
L3 = mirror('1', '2') * mirror('2', '3')

# Check 248 action matches L3 on roots and check exact order on 248!
ok_roots = all(P3M[RI[L3.img[g][1]], RI[g]] == L3.img[g][0] and np.count_nonzero(P3M[:, RI[g]]) == 1 for g in ROOTS)
ord_root = L3.order()
perm_ord = L3.perm_order()
P_cur = P3M.copy()
ord_248 = None
for k in range(1, 20):
    if np.array_equal(P_cur, I248):
        ord_248 = k
        break
    P_cur = P3M @ P_cur

say("=== X1: Lift the turn of three P3 = n_{1~2} o n_{2~3} ===")
say(f"248 matrix agrees with L3 on all 240 roots: {ok_roots}")
say(f"perm_order on roots: {perm_ord}, lifted order on roots: {ord_root}, lifted order on 248 (incl. Cartan): {ord_248}")

# Check (L3^3) signs across all 240 roots and Cartan
L3_3 = L3 * L3 * L3
neg_roots = [r for r in ROOTS if L3_3.img[r][0] == -1]
say(f"roots with (P3_lift)^3 = -1: {len(neg_roots)} (of 240); kinds: {Counter(TL[r].kind for r in neg_roots)}")
say("Cartan 8x8 action of P3M (eigenvalues / charpoly):", sp.factor(sp.Matrix(P3M[240:, 240:].tolist()).charpoly(sp.Symbol('x')).as_expr()))

def rou(m, k): return sp.nsimplify(sp.cos(2 * sp.pi * sp.Rational(k, m)) + sp.I * sp.sin(2 * sp.pi * sp.Rational(k, m)))

def sector_basis(L, m, states):
    out, seen = [], set()
    for r in states:
        if r in seen: continue
        orb = []
        x = r
        while x not in orb:
            orb.append(x)
            x = L.img[x][1]
        seen |= set(orb)
        for k in range(m):
            lam = rou(m, k)
            acc = defaultdict(int)
            cur = {r: sp.Integer(1)}
            for j in range(m):
                for y, cf in cur.items():
                    acc[y] += lam ** (-j) * cf / m
                cur = L.apply(cur)
            v = {y: sp.nsimplify(sp.expand(cf)) for y, cf in acc.items()}
            v = {y: cf for y, cf in v.items() if cf != 0}
            if v:
                nrm = sp.sqrt(sp.nsimplify(sp.expand(sum(cf * sp.conjugate(cf) for cf in v.values()))))
                out.append((lam, {y: sp.nsimplify(sp.expand(cf / nrm)) for y, cf in v.items()}))
    return out

QU = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
UC = sorted([neg(r) for r in ROOTS if TL[r].kind == 'ubar(u)' and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
QD = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
DC = sorted([neg(r) for r in ROOTS if TL[r].kind == 'dbar' and TL[r].charge == Fr(-1, 3) and ckey(r) == C1], key=lambda r: [IDX[p] for p in places(r)])
EC = [r for r in ROOTS if TL[r].kind == 'e^c']
EC = sorted(EC, key=lambda r: IDX[places(r)[0]])
LM = sorted([neg(r) for r in ROOTS if TL[r].kind == 'Lbar' and TL[r].charge == Fr(1)], key=lambda r: [IDX[p] for p in places(r)])

for name, st in [('Q (up)', QU), ('u^c', UC), ('e^c', EC), ('Q (down)', QD), ('d^c', DC), ('L^-', LM)]:
    sb = sector_basis(L3, ord_root, st)
    cnt = Counter(sp.nsimplify(lam) for lam, _ in sb)
    say(f"  sectors on {name} (dim {len(st)}): {dict((str(k), v) for k, v in cnt.items())}")
    for lam, vec in sb:
        say(f"    lam={lam}: {[(nm(y), str(c)) for y, c in vec.items()]}")

def form(rows, cols, phi):
    F = sp.zeros(len(rows), len(cols))
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if inner(a, b) == -1:
                r = neg(add(a, b))
                if r in phi:
                    F[i, j] = eps(a, b) * sgm(r) * phi[r]
    return F

def conj_field(phi):
    return {neg(r): -sgm(r) * v for r, v in phi.items()}

v_, m12_, m23_, m31_ = sp.symbols('v m12 m23 m31', real=True)
phi_full = {
    LB0[('4', 'X')]: v_,
    MOV[('1', '2')]: m12_, MOV[('2', '1')]: -sgm(MOV[('1', '2')]) * m12_,
    MOV[('2', '3')]: m23_, MOV[('3', '2')]: -sgm(MOV[('2', '3')]) * m23_,
    MOV[('3', '1')]: m31_, MOV[('1', '3')]: -sgm(MOV[('3', '1')]) * m31_,
}
# Wait: does any mover directly appear in form(QU, UC), form(QD, DC), form(EC, LM)?
Yu = form(QU, UC, phi_full)
Yd = form(QD, DC, conj_field(phi_full))
Ye = form(EC, LM, conj_field(phi_full))

say("\n=== Direct bilinear Yukawas with phi = {Lbar0(4X): v, triangle movers: m12, m23, m31} ===")
say("Up (5x5 Q x u^c):")
for i in range(5): say(" ", [str(x) for x in Yu.row(i)])
say("Down (5x10 Q x d^c):")
for i in range(5): say(" ", [str(x) for x in Yd.row(i)])
say("Lepton (5x10 e^c x L^-):")
for i in range(5): say(" ", [str(x) for x in Ye.row(i)])

def proj(F, rows, cols, rvecs, cvecs):
    ri = {r: i for i, r in enumerate(rows)}
    ci = {r: i for i, r in enumerate(cols)}
    M = sp.zeros(len(rvecs), len(cvecs))
    for p, (_, rv) in enumerate(rvecs):
        for q, (_, cu) in enumerate(cvecs):
            s = sum(sp.conjugate(cv) * F[ri[x], ci[y]] * cu_val
                    for x, cv in rv.items()
                    for y, cu_val in cu.items()
                    if F[ri[x], ci[y]] != 0)
            M[p, q] = sp.nsimplify(sp.expand(s))
    return M

# Project onto L3 eigenbasis (all eigenvalues) on {1,2,3} three-generations vs full!
sQ = sector_basis(L3, ord_root, QU)
sU = sector_basis(L3, ord_root, UC)
sQD = sector_basis(L3, ord_root, QD)
sDC = sector_basis(L3, ord_root, DC)
sEC = sector_basis(L3, ord_root, EC)
sLM = sector_basis(L3, ord_root, LM)

say("\n=== Yukawa tables in the lifted P3 eigenbasis ===")
for name, rows, cols, F, sr, sc in [
    ("Up", QU, UC, Yu, sQ, sU),
    ("Down", QD, DC, Yd, sQD, sDC),
    ("Lepton", EC, LM, Ye, sEC, sLM),
]:
    M = proj(F, rows, cols, sr, sc)
    say(f"{name} projected ({M.rows}x{M.cols}):")
    for i in range(M.rows):
        row = [str(sp.nsimplify(x)) for x in M.row(i)]
        if any(x != '0' for x in row):
            say(f"  row {i} (lam={sr[i][0]}): {row}")
    # Also check M * M.H eigenvalues
    G = (M * M.H).applyfunc(lambda t: sp.nsimplify(sp.expand(t)))
    cp = sp.factor(G.charpoly(sp.Symbol('x')).as_expr())
    say(f"  {name} M M^H charpoly: {cp}")

# Check the 3x3 blocks on generations 1, 2, 3 (in place basis and in P3 eigenbasis)
# Also check adjoint commutator of triangle movers H_tri = m12 E_{1>2} + ... on Lbar0[(4,X)]!
say("\n=== Effect of triangle movers in the adjoint [ad(H_tri), H_4X] ===")
def ad_bracket_phi(phi_m, phi_h):
    # [sum_a c_a E_a, sum_b d_b E_b]
    out = defaultdict(sp.Expr)
    for a, ca in phi_m.items():
        for b, db in phi_h.items():
            if inner(a, b) == -1:
                c = add(a, b)
                out[c] = sp.expand(out[c] + eps(a, b) * ca * db)
    return {k: sp.simplify(val) for k, val in out.items() if sp.simplify(val) != 0}

phi_mov = {k: val for k, val in phi_full.items() if k != LB0[('4', 'X')]}
phi_4X = {LB0[('4', 'X')]: v_}
comm1 = ad_bracket_phi(phi_mov, phi_4X)
say("Bracket [H_mov_tri, E_{LB0(4X)}]:", {nm(k): str(val) for k, val in comm1.items()})

# Fix: pick the actual {12, 13, 23} triangle five-bars (NOT DC[:3] which lexicographically includes 14!)
DC_tri = [r for r in DC if set(places(r)).issubset({'1', '2', '3'})]
LM_tri = [r for r in LM if set(places(r)).issubset({'1', '2', '3'})]

# Check vector-like mover couplings Q x Qbar, u^c x ubar, e^c x ebar, d^c x dbar, L^- x L^+
QB = sorted([neg(r) for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
U_opp = sorted([r for r in ROOTS if TL[r].kind == 'ubar(u)' and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
EB = sorted([neg(r) for r in ROOTS if TL[r].kind == 'e^c'], key=lambda r: IDX[places(r)[0]])
phi_mov_only = {k: val for k, val in phi_full.items() if k != LB0[('4', 'X')]}
say("\n=== Mover (N_{1>2}, N_{2>3}, N_{3>1}) vector-like 3x3 blocks on {1,2,3} ===")
for label, rlist, clist in [
    ("Q x Qbar (1,2,3)", QU[:3], QB[:3]),
    ("uc x ubar (1,2,3)", UC[:3], U_opp[:3]),
    ("ec x ebar (1,2,3)", EC[:3], EB[:3]),
]:
    Mv = form(rlist, clist, phi_mov_only)[:3, :3]
    say(f"  {label}: {[ [str(x) for x in Mv.row(i)] for i in range(3) ]}")

# Now test triangle neutral Higgs amounts (a12, a23, a13) on LB0[(12),(23),(13)] together with v on LB0[(4,X)]!
a12_, a23_, a13_ = sp.symbols('a12 a23 a13', real=True)
phi_tri_L0 = {
    LB0[('4', 'X')]: v_,
    LB0[('1', '2')]: a12_,
    LB0[('2', '3')]: a23_,
    LB0[('1', '3')]: a13_,
}
Yu_L0 = form(QU, UC, phi_tri_L0)
Yd_L0 = form(QD, DC, conj_field(phi_tri_L0))
Ye_L0 = form(EC, LM, conj_field(phi_tri_L0))

def is_circ(X):
    return (sp.simplify(X[0,0]-X[1,1])==0 and sp.simplify(X[1,1]-X[2,2])==0 and
            sp.simplify(X[0,1]-X[1,2])==0 and sp.simplify(X[1,2]-X[2,0])==0 and
            sp.simplify(X[0,2]-X[1,0])==0 and sp.simplify(X[1,0]-X[2,1])==0)

say("\n=== Unprojected 3x3 blocks on {1,2,3} (with v on LB0(4X) only) ===")
Yu3 = Yu[:3, :3]
dc_idx = [DC.index(r) for r in DC_tri]
lm_idx = [LM.index(r) for r in LM_tri]
Yd3 = Yd[:3, dc_idx]
Ye3 = Ye[:3, lm_idx]
for label, blk, cnames in [
    ("Up (Q_{1,2,3} x u^c_{1,2,3})", Yu3, ["uc1", "uc2", "uc3"]),
    ("Down (Q_{1,2,3} x d^c_{12,13,23})", Yd3, ["".join(places(r)) for r in DC_tri]),
    ("Lepton (e^c_{1,2,3} x L^-_{12,13,23})", Ye3, ["".join(places(r)) for r in LM_tri]),
]:
    say(f"{label} (cols {cnames}):")
    for i in range(3):
        say(" ", [str(x) for x in blk.row(i)])
    G = (blk * blk.H).applyfunc(lambda t: sp.simplify(sp.expand(t)))
    say("  M M^H =", G.tolist())
    say(f"  is_circ(M)={is_circ(blk)}, is_circ(M M^H)={is_circ(G)}")

say("\n=== Unprojected & P3-projected tables with triangle Lbar0 amounts (a12, a23, a13) + v on LB0(4X) ===")
for name, rows, cols, F, sr, sc in [
    ("Up_L0", QU, UC, Yu_L0, sQ, sU),
    ("Down_L0", QD, DC, Yd_L0, sQD, sDC),
    ("Lepton_L0", EC, LM, Ye_L0, sEC, sLM),
]:
    M = proj(F, rows, cols, sr, sc)
    say(f"{name} projected ({M.rows}x{M.cols}):")
    for i in range(M.rows):
        row = [str(sp.nsimplify(x)) for x in M.row(i)]
        if any(x != '0' for x in row):
            say(f"  row {i} (lam={sr[i][0]}): {row}")
    # Also 3x3 block in place basis (symmetric case a12=a23=a13=a)
    if name == "Up_L0":
        blk = F[:3, :3]
    elif name == "Down_L0":
        blk = F[:3, dc_idx]
    else:
        blk = F[:3, lm_idx]
    say(f"  {name} 3x3 on {{1,2,3}} (general a12,a23,a13): {[ [str(x) for x in blk.row(i)] for i in range(3) ]}")
    a_ = sp.Symbol('a', real=True)
    blk_sym = blk.subs({a12_: a_, a23_: a_, a13_: a_})
    G_sym = (blk_sym * blk_sym.H).applyfunc(lambda t: sp.simplify(sp.expand(t)))
    say(f"  {name} at a12=a23=a13=a: is_circ(M)={is_circ(blk_sym)}, is_circ(M M^H)={is_circ(G_sym)}, evals={sp.factor(G_sym.charpoly(sp.Symbol('x')).as_expr())}")
    # Test sector eigenvalues in lifted P3 basis at a12=a23=a13=a
    G_full = (M * M.H).applyfunc(lambda t: sp.nsimplify(sp.expand(t))).subs({a12_: a_, a23_: a_, a13_: a_})
    say(f"  {name} full P3-projected M M^H charpoly at a12=a23=a13=a: {sp.factor(G_full.charpoly(sp.Symbol('x')).as_expr())}")

with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(LOG) + "\n")
print("Wrote", os.path.join(HERE, "out.txt"))
