import sys
sys.dont_write_bytecode = True

import os, itertools
import sympy as sp
from fractions import Fraction as Fr
from collections import defaultdict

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

def ckey(r):
    y = labels._y(r, labels.CS5)[:3]
    m = sum(y) / 3
    return tuple(int(3 * (x - m)) for x in y)

C1 = sorted(set(ckey(r) for r in ROOTS if TL[r].kind == 'Q'))[0]
MOV = {places(r): r for r in ROOTS if cls(r) == 'mover'}
L0 = {places(r): r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == 0}
LB0 = {p: neg(r) for p, r in L0.items()}

ADJ = [(i, j) for i in range(8) for j in range(8) if i != j and CARTAN[i][j] == -1]
first = [(i, j) for (i, j) in ADJ if i < j]
def eps(a, b):
    n = sum(a[i] * b[i] for i in range(8)) + sum(a[i] * b[j] for i, j in first)
    return -1 if n % 2 else 1
def sgm(r): return eps(r, neg(r))

# Day vector b: day_sum(r) = -inner(r, b) in physics.tick!
# Verify directly what b_cartan vector in root-basis gives inner(r, b) = -tick.day_sum(r)
W = tick.tick_matrix()
theta = e8.THETA
b_dual = [0] * 8
cur = list(theta)
# Wait: tick.day_sum(r) = sum_t inner(W^t r, theta) = sum_t inner(r, W^{-t} theta)
# Let's check directly using tick.day_sum on the 8 simple roots!
simple_roots = [tuple(1 if j == i else 0 for j in range(8)) for i in range(8)]
day_on_simple = [-tick.day_sum(sr) for sr in simple_roots]
say("=== X2: Amount y along day vector b ===")
say("<alpha_i, b> = -day_sum(alpha_i) on simple roots:", day_on_simple)

def bdot(r):
    # Linear combination of simple roots -> <r, b> = -tick.day_sum(r)
    return -tick.day_sum(r)

QU = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
UC = sorted([neg(r) for r in ROOTS if TL[r].kind == 'ubar(u)' and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
QD = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
DC = sorted([neg(r) for r in ROOTS if TL[r].kind == 'dbar' and TL[r].charge == Fr(-1, 3) and ckey(r) == C1], key=lambda r: [IDX[p] for p in places(r)])
EC = sorted([r for r in ROOTS if TL[r].kind == 'e^c'], key=lambda r: IDX[places(r)[0]])
LM = sorted([neg(r) for r in ROOTS if TL[r].kind == 'Lbar' and TL[r].charge == Fr(1)], key=lambda r: [IDX[p] for p in places(r)])

say("\nDay-vector pairings <r, b> = -day_sum(r):")
say("  QU (1,2,3,4,X):", [(places(r)[0], bdot(r)) for r in QU])
say("  UC (1,2,3,4,X):", [(places(neg(r))[0], bdot(r)) for r in UC])
say("  QD (1,2,3,4,X):", [(places(r)[0], bdot(r)) for r in QD])
say("  DC (pairs):", [(places(neg(r)), bdot(r)) for r in DC])
say("  EC (1,2,3,4,X):", [(places(r)[0], bdot(r)) for r in EC])
say("  LM (pairs):", [(places(neg(r)), bdot(r)) for r in LM])
say("  LB0 (pairs):", [(p, bdot(r)) for p, r in sorted(LB0.items())])
say("  MOV (pairs):", [(p, bdot(r)) for p, r in sorted(MOV.items())])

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
    return {neg(r): -sgm(r) * val for r, val in phi.items()}

a_, b_, c_, v_, y_, m_ = sp.symbols('a b c v y m', real=True)

# Match M1 sign convention: upM a b c = !![0, c, -b; -c, 0, -a; b, a, 0] has null vector v = (-a, b, c)!
# Note form gives [[0, a12, -a13], [-a12, 0, -a23], [a13, a23, 0]], so set a12 = c, a13 = b, a23 = a!
phi0 = {
    LB0[('1', '2')]: c_,
    LB0[('1', '3')]: b_,
    LB0[('2', '3')]: a_,
    LB0[('4', 'X')]: v_,
}
M0_up = form(QU[:3], UC[:3], phi0)
say("\n=== Test 1: Unperturbed M0_up matching M1 sign convention on {1,2,3} ===")
say("M0_up =", M0_up.tolist())
vvec = sp.Matrix([-a_, b_, c_])
say("M0_up * (-a, b, c)^T =", (M0_up * vvec).tolist())

# 2A. Adjoint action of y*H_b on phi: Phi(y) = exp(y * ad H_b)(phi0) to O(y^2)
phi_adj_y = {
    r: val * (1 + y_ * bdot(r) + sp.Rational(1, 2) * y_**2 * bdot(r)**2)
    for r, val in phi0.items()
}
Mu_adj = form(QU[:3], UC[:3], phi_adj_y)
say("\n=== Test 2A: Adjoint exp(y ad H_b)(phi0) to O(y^2) ===")
say("Mu_adj =", Mu_adj.tolist())
say("Mu_adj is antisymmetric:", Mu_adj + Mu_adj.T == sp.zeros(3, 3))
say("det(Mu_adj) =", sp.simplify(Mu_adj.det()))

# 2B. Asymmetric fermion weight action:
# Suppose H_b shifts row states Q and col states uc asymmetrically (e.g. bilinear with weight factor on one hand vs exp(y H_b))
# Wait: what is det(M(y)) if Q states transform by exp(y H_b) and uc by exp(-y H_b) or both by (1 + y H_b)?
# First check linear shift: M + y * S_lin + y^2 * S_quad where Q_i -> (1 + y wQ_i + ...) Q_i and uc_j -> (1 + y wU_j + ...) uc_j?
# Wait: if you rescale Q_i -> exp(y wQ_i) Q_i and uc_j -> exp(y wU_j) uc_j, the matrix is D_Q * M0 * D_U whose det is det(D_Q)*det(M0)*det(D_U) = 0 identically!
# What if the bilinear itself acquires a commutator [y H_b, ...], OR what if there is a Cartan background y H_b in the 248 (like M1b / 248 adjoint)?
# Let's check BOTH:
#   (i) On the 248: in ad(X)^2 where X = E_phi + y H_b + m E_mov!
#   (ii) Also check what happens in Q x uc if M_eff = ad(X)^2 or second-order Yukawa-Cartan term sum_r [E_a, [H_b, E_r]] vs [H_b, [E_a, E_r]]!
say("\n=== Test 2B: 248 bracket combinations involving H_b, phi0 (LB0), and mover ===")
# Compute direct 248 matrices for X = phi0(LB0) + y*H_b + m*(E_{4>X} or E_{1>2})!
# Notice H_b is diagonal on every root: [H_b, E_r] = bdot(r) E_r.
# So between Q_i and uc_j:
#   - [phi, uc_j] lands in Qbar (-Q_k): no direct H_b entry between Q and uc!
#   - What about [H_b, E_r] acting in Q_i x uc_j through a mover m (say N_{1>2}, N_{2>3}, N_{1>3} or N_{4>X})?!
#     Wait: MOV has Y = 0, LB0 has Y = -1/2, L0 has Y = +1/2!
#     Check: [MOV, LB0] gives LB0! And [H_b, MOV] = bdot(MOV) * MOV!
#     What about second-order seesaw in 248 on (Q, Qbar, uc, ubar) or (Q, uc) via mover + joining root + H_b?
#     Check ALL pairs (a in QU, b in UC) and how X = Phi + y*H_b + m*E_mov links them at order 1, 2, 3 in ad(X)!

RI = {r: i for i, r in enumerate(ROOTS)}
def ad_sym(terms_roots, coeff_H=0):
    # Symbolic 248 matrix? Too large for full 248 sympy det, so evaluate bracket algebra directly on the 248 basis!
    pass

# Let's compute algebraically every root path of length <= 3 from UC[:3] (or QU[:3]) to QU[:3] (or UC[:3])
# using edges {LB0(12,13,23,4X), L0(12,13,23,4X), MOV(all), H_b}!
# Specifically: weight step of H_b is 0 (diagonal with weight bdot(root)), LB0 has weight (-1/2 in Y), MOV has 0 in Y!
# Wait: what IS b_Y, Y(root) on QU, UC, LB0, MOV?
# QU has Y = 1/6, UC has Y = -2/3, so -Q_i = Qbar has Y = -1/6, -uc_j = ubar has Y = +2/3.
# Notice: E_{Q_i} has r in QU (Y = +1/6); E_{uc_j} has r in UC = {-r' for r' in ubar} so Y = +2/3?!
# Wait check Y = -labels._y(r) vs +labels._y(r) on QU, UC, LB0, MOV:
say("Y hypercharge check:")
say("  Y(QU[0]):", TL[QU[0]].charge, labels._y(QU[0], labels.CS5))
say("  Y(UC[0]):", inner(UC[0], UC[0]), [labels._y(UC[0], labels.CS5)[k] for k in range(5)])
say("  Y(LB0(12)):", [labels._y(LB0[('1','2')], labels.CS5)[k] for k in range(5)])
say("  Y(MOV(12)):", [labels._y(MOV[('1','2')], labels.CS5)[k] for k in range(5)])

# Wait: what is the commutator expansion for M(y) when we take:
# Case 1 (exact in 248!): Turn of the three places + joining root on {4,X} + mover + Cartan y*H_b!
# Specifically, in CRY-1730 / M1 / run 1968:
# Suppose the background field in the Lie algebra is F = phi_LB0 + m*phi_MOV + y*H_b, or look at exp(y ad H_b) or (ad H_b) on M:
# Wait: what IS ad(F)^k evaluated between rows QU[:3] and cols UC[:3]?
# Since QU has Y=+1/6 and neg(UC) has Y=-2/3, neg(QU) has Y=-1/6, so <QU_i, neg(UC_j)> or bracket [E_{-QU_i}, E_{...}, E_{UC_j}] requires net delta_Y = +1/6 - (-2/3)? Wait:
# Check: QU_i + UC_j = -LB0_k (exact root identity: QU_i + UC_j + LB0_k = 0!).
# Therefore inside the Lie algebra:
#   - [E_{LB0}, E_{UC_j}] lands in E_{-QU_i} (dual to QU_i)!
#   - With y * H_b: a path of length 2 from UC_j to -QU_i via LB0 and H_b is:
#     (a) H_b then LB0: [E_{LB0}, [y H_b, E_{UC_j}]] = y * bdot(UC_j) * [E_{LB0}, E_{UC_j}]
#     (b) LB0 then H_b: [y H_b, [E_{LB0}, E_{UC_j}]] = y * bdot(-QU_i) * [E_{LB0}, E_{UC_j}]
#     (c) or from exp(y ad H_b)(LB0): [exp(y ad H_b) E_{LB0}, E_{UC_j}] = exp(y bdot(LB0)) * [E_{LB0}, E_{UC_j}]!
#   Wait! Look at (a)+(b) and (c) AND also paths of length 3 using MOV + LB0 + H_b AND using (phi + y*H_b) inside (Q, uc) Dirac/2-step matrix!
# Let's compute ALL of them explicitly!

# Let D_Q = diag(bdot(r) for r in QU[:3]), D_U = diag(bdot(r) for r in UC[:3]), D_Qb = diag(bdot(neg(r)) for r in QU[:3]) = -D_Q!
DQ = sp.diag(*[bdot(r) for r in QU[:3]])
DU = sp.diag(*[bdot(r) for r in UC[:3]])
say("\n=== Exact 3x3 terms up to O(y^2) in {1,2,3} ===")
say("DQ = diag(<Q_i, b>):", [DQ[i, i] for i in range(3)])
say("DU = diag(<uc_j, b>):", [DU[i, i] for i in range(3)])

# Check identity: bdot(QU_i) + bdot(UC_j) = -bdot(LB0_k) whenever QU_i + UC_j = -LB0_k:
# Compare symmetric vs antisymmetric part of (i) DQ*M0 + M0*DU, (ii) DQ*M0 - M0*DU, (iii) exp(y ad_Hb) on phi, (iv) ad_Hb acting symmetrically (DQ*M0 + M0*DQ? Wait!)
for name, M1, M2 in [
    ("exp(y ad H_b) on Phi (i.e. phi_r -> exp(y <r,b>) phi_r)",
     DQ * M0_up + M0_up * DU,  # wait check sign: <LB0, b> = -(<Q, b> + <uc, b>)
     sp.Rational(1, 2) * (DQ**2 * M0_up + 2 * DQ * M0_up * DU + M0_up * DU**2)),
    ("One-sided Q weight: exp(y H_b) on Q only: M0 + y DQ*M0 + y^2/2 DQ^2*M0",
     DQ * M0_up,
     sp.Rational(1, 2) * DQ**2 * M0_up),
    ("One-sided uc weight: exp(y H_b) on uc only: M0 + y M0*DU + y^2/2 M0*DU^2",
     M0_up * DU,
     sp.Rational(1, 2) * M0_up * DU**2),
    ("Commutator weight [H_b, .] asymmetric sign: (DQ*M0 - M0*DU)",
     DQ * M0_up - M0_up * DU,
     sp.Rational(1, 2) * (DQ**2 * M0_up - 2 * DQ * M0_up * DU + M0_up * DU**2)),
]:
    say(f"\n--- {name} ---")
    S1_sym = sp.simplify((M1 + M1.T) / 2)
    S1_anti = sp.simplify((M1 - M1.T) / 2)
    S2_sym = sp.simplify((M2 + M2.T) / 2)
    vSv1 = sp.factor((vvec.T * M1 * vvec)[0, 0])
    vSv2 = sp.factor((vvec.T * M2 * vvec)[0, 0])
    Mtot = M0_up + y_ * M1 + y_**2 * M2
    dt = sp.factor(sp.series(Mtot.det(), y_, 0, 4).removeO())
    say("  M1 =", M1.tolist())
    say("  sym(M1) =", S1_sym.tolist(), " (is symmetric?", M1 == M1.T, ", is antisym?", M1 == -M1.T, ")")
    say("  v^T M1 v =", vSv1)
    say("  M2 =", M2.tolist())
    say("  sym(M2) =", S2_sym.tolist())
    say("  v^T M2 v =", vSv2)
    say("  det(M0 + y*M1 + y^2*M2) to O(y^3) =", dt)

# Now ALSO check what happens on the KEPT SECTORS (run 1968: mirrors + joining root v + y*H_b) AND in Down/Lepton!
#Wait: what if H_b ALSO mixes Q_i with Q_j?! No, H_b is diagonal in the root basis!
# Wait: what DOES lift the zero in M1 + y S from the E8 root lattice when combined with joining root v and mover m?
# Check Class C or 1-mirror kept sectors {(1~2), (3~4), X} or {1,2,3} + mover + v + y*H_b!!
#Wait: look at a single mover m (say N_{4>X}, N_{1>2}, or N_{3>4}):
# Can a mover + joining root + y*H_b couple QU[:3] and UC[:3] at higher order, OR in the 4x4 / 5x5 block?
say("\n=== Full 5x5 Up, 5x10 Down, 5x10 Lepton with phi0 (a,b,c,v) under exp(y ad H_b)(phi0) ===")
phi0_full = {
    LB0[('1', '2')]: c_,
    LB0[('1', '3')]: b_,
    LB0[('2', '3')]: a_,
    LB0[('4', 'X')]: v_,
}
# Also check exact 248 adjoint commutator path: [E_m, [H_b, E_r]] and [[H_b, Phi], MOV]
say("\n=== 248 bracket [H_b, E_MOV] and [E_{MOV(p>q)}, E_{LB0(r,s)}] check ===")
for p, q in [('1','2'), ('2','3'), ('3','1'), ('4','X')]:
    mvec = MOV[(p, q)]
    hits = []
    for pp, r0 in sorted(LB0.items()):
        if inner(mvec, r0) == -1:
            summed = add(mvec, r0)
            hits.append((pp, bdot(r0), bdot(summed)))
    say(f"  MOV({p}>{q}) bdot={bdot(mvec)}, pairs with LB0:", hits)
for ymode, label in [
    ("exp_phi", "Phi_eff -> exp(y ad H_b)(Phi_eff) (Lbar0 has <r,b>=+3, L0 has <r,b>=-3)"),
    ("exp_Q", "Left state -> exp(y <L, b>) L (Q has +1, e^c has +6)"),
]:
    say(f"\nMode: {label}")
    for name, rows, cols, is_conj in [
        ("Up (5x5)", QU, UC, False),
        ("Down (5x10)", QD, DC, True),
        ("Lepton (5x10)", EC, LM, True),
    ]:
        base_phi = conj_field(phi0_full) if is_conj else phi0_full
        F0 = form(rows, cols, base_phi)
        if ymode == "exp_phi":
            phiy = {r: val * (1 + y_ * bdot(r) + sp.Rational(1, 2) * y_**2 * bdot(r)**2) for r, val in base_phi.items()}
            Fy = form(rows, cols, phiy)
        else:
            Fy = sp.zeros(len(rows), len(cols))
            for i, ra in enumerate(rows):
                fac = 1 + y_ * bdot(ra) + sp.Rational(1, 2) * y_**2 * bdot(ra)**2
                for j in range(len(cols)):
                    Fy[i, j] = sp.expand(F0[i, j] * fac)
        if name == "Up (5x5)":
            F3 = Fy[:3, :3]
            say(f"  Up 3x3: {F3.tolist()}")
            say(f"  Up 3x3 det: {sp.factor(F3.det())}")
            say(f"  Up 5x5 det (even for n=5): {sp.factor(Fy.det())}")
        else:
            F_y1 = Fy.applyfunc(lambda e: sp.expand(e).coeff(y_, 1))
            F_y2 = Fy.applyfunc(lambda e: sp.expand(e).coeff(y_, 2))
            say(f"  {name} order 1 nonzero count: {sum(1 for x in F_y1 if x != 0)}, order 2 nonzero count: {sum(1 for x in F_y2 if x != 0)}")
            subcols = [i for i, rc in enumerate(cols) if set(places(neg(rc))).issubset({'1', '2', '3'})]
            Fsub = Fy[:3, subcols]
            say(f"  {name} {{1,2,3}} x {{12,13,23}} 3x3: {Fsub.tolist()}")
            say(f"  {name} {{1,2,3}} x {{12,13,23}} det: {sp.factor(Fsub.det())}")

with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(LOG) + "\n")
print("Wrote", os.path.join(HERE, "out.txt"))
