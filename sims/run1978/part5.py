"""Run 1978, question 5 (the part of run.py that crashed on a sympy sum; redone here and extended). Exact."""
import sys; sys.dont_write_bytecode = True
import json, numpy as np, sympy as sp
from fractions import Fraction as Fr
import physics.tick as Tk, physics.labels as Lb
from physics.e8 import ROOTS, inner, CARTAN, S, THETA, I8
Cm = CARTAN.astype(np.int64); th = np.array(THETA)
b = np.array(Tk.day_vector(), dtype=np.int64); C4 = Tk.turn_of_four().astype(np.int64)
inv = lambda M: np.rint(np.linalg.inv(M)).astype(np.int64)
gN = np.array(json.load(open('sims/run1937/results.json'))['gN_matrix'], dtype=np.int64); gNi = inv(gN)
RS = {tuple(r) for r in ROOTS}
five = [I8[4], I8[4] + I8[5], I8[4] + I8[5] + I8[6], I8[4] + I8[5] + I8[6] + I8[7], I8[4] + I8[5] + I8[6] + I8[7] - th]
nm = ['X', '1', '2', '3', '4']
P = lambda *a: print(*a, flush=True)
P("older five o_X=a5, o_1=a5+a6, o_2=a5+a6+a7, o_3=a5+..+a8, o_4=o_3-theta; Gram (2 on the diagonal, 1 off):", [[inner(a, c) for c in five] for a in five][0])
P("<b, o_k> =", [inner(b, x) for x in five], "  (older day vector b)")
for k, x in enumerate(five):
    im = C4 @ x; where = [nm[j] for j, c in enumerate(five) if (c == im).all()]
    P(f"  C4 o_{nm[k]} = {tuple(int(v) for v in im)}  is a root: {tuple(im) in RS}  in the five: {where}  products with the five: {[inner(im, c) for c in five]}")
P("C4 on the A3 plane of nodes 7, 8, theta: pairings of o_k with a7, a8, -theta:", [[inner(x, a) for a in (I8[6], I8[7], -th)] for x in five])
# y from the A3 plane
A3 = [I8[6], I8[7], -th]; Ga = sp.Matrix([[inner(a, c) for c in A3] for a in A3]); fb = sp.Matrix([inner(b, a) for a in A3]); coef = Ga.inv() * fb
yv = sp.zeros(8, 1)
for j in range(3): yv += coef[j] * sp.Matrix([int(v) for v in A3[j]])
P("projection of b on the A3 plane: coefficients on (a7, a8, -theta) =", list(coef), "; vector =", [str(v) for v in yv], "; squared length =", (fb.T * Ga.inv() * fb)[0])
P("   = |rho(A3)|^2 = 3*4*5/12 = 5 because <b, a7> = <b, a8> = <b, -theta> = -1  (b has day sum -1 on each simple root of the A3: those are the three roots of the product s_7 s_8 s_theta; <b,theta> = +1 is the normalisation of physics.tick.day_vector)")
P("   compare y of run.py (4y/4):", [str(Fr(int(v), 4)) for v in (3*0+np.array([12, 18, 24, 36, 30, 24, 12, 4]))])
# the five roots and the A3: orthogonality
P("<o_k, a7>, <o_k, a8>, <o_k, theta> for the five:", [(inner(x, I8[6]), inner(x, I8[7]), inner(x, th)) for x in five])
# tick-space chi (sum = -b) and the maps
chi = [gNi @ x for x in five]; P("tick chi = gN^-1 o_k: sum =", tuple(int(v) for v in sum(chi)), "= -b:", bool((sum(chi) == -b).all()))
C4p = gNi @ C4 @ gN
cs = [np.array(c) for c in Lb.CS5]; cb = [np.array(c) for c in Lb.CSB5]
for name, Cx in (("C4 (older turn)", C4), ("C4' = gN^-1 C4 gN", C4p), ("gN C4 gN^-1", gN @ C4 @ gNi)):
    ims = [Cx @ x for x in chi]
    P(f"  {name}: fixes b {bool((Cx @ b == b).all())}; on the five chi (tick space): images in the five as", [next((nm[j] for j, c in enumerate(chi) if (c == im).all()), None) for im in ims],
      "; on c_i (SU(5) five of CS5):", [next((j for j, c in enumerate(cs) if (c == Cx @ x).all()), None) for x in cs], "; on the ring c'_a:", [next((j for j, c in enumerate(cb) if (c == Cx @ x).all()), None) for x in cb])
# the six turns: what each does to the five older chi
import itertools
gens = [S[7], S[8], S[0]]; grp = {I8.tobytes(): I8.copy()}; fr_ = [I8.copy()]
while fr_:
    new = []
    for g in fr_:
        for s_ in gens:
            h = s_ @ g
            if h.tobytes() not in grp: grp[h.tobytes()] = h; new.append(h)
    fr_ = new
def order(M):
    X = M.copy()
    for n in range(1, 50):
        if (X == I8).all(): return n
        X = M @ X
for g in [g for g in grp.values() if order(g) == 4]:
    P("  one of the six: fixed chi among the five:", [nm[k] for k, x in enumerate(five) if (g @ x == x).all()], "; images of o_1..o_4 are roots in the five:", [next((nm[j] for j, c in enumerate(five) if (c == g @ x).all()), '-') for x in five])
# the ladder reading: the five chi in the days of a root
P("sin^2 = |y|^2 / |b|^2 = 5/30 = 1/6;  cos^2 = 25/30 = 5/6;  tan^2 = 1/5")
