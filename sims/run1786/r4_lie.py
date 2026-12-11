"""Run 1786, reading 4 (and 7's E8 side): Lie-theory numbers, the day vector b against rho, the E8 part W of the nine-turn,
E8's Coxeter element, and the joining roots in W's eigenvectors (exact where integer; eigen numerics in double precision)."""
import sys, math, cmath
sys.path.insert(0, '<local-path>')
from base import *
from common import C8
import numpy as np
from fractions import Fraction as Fr
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
C = np.array(C8, float)
f = lambda v: pair8(Tvec, v)
R = list(roots)
say("|b|^2 =", pair8(Tvec, Tvec), "; sum over 240 of f^2 =", sum(f(v)**2 for v in R), "; mean", Fr(sum(f(v)**2 for v in R), 240),
    "; mean f^2/|b|^2 =", Fr(sum(f(v)**2 for v in R), 240*30), "; rms(f)/|b| =", math.sqrt(sum(f(v)**2 for v in R)/240/30))
H = list(higgs); NEU = list(NEUTRAL)
for nm, vs in (("24 Higgs-shaped", H), ("12 neutral", NEU), ("6 joining (up+down)", [RPLUS[(1,2)], RPLUS[(1,3)], RPLUS[(2,3)], RMINUS[(3,4)], RMINUS[(2,4)], RMINUS[(1,4)]])):
    fs = [f(v) for v in vs]; m = Fr(sum(fs), len(fs)); var = Fr(sum(x*x for x in fs), len(fs)) - m*m
    say(f"{nm}: f = {sorted(fs)}; mean {m}; variance {var}; sum f^2 {sum(x*x for x in fs)}")
say("up sides F = (1,0,-1): variance 2/3; down (3,2,1): variance 2/3; uniform on {0,..,N-1}: (N^2-1)/12 -> N = 3 gives 2/3 (the triangle's own)")
# rho
Ci = np.linalg.inv(C); rho = Ci @ np.ones(8)
rhoF = [Fr(x).limit_denominator(1000) for x in rho]
r2 = Fr(sum(rhoF[i]*C8[i][j]*rhoF[j] for i in range(8) for j in range(8)))
say("rho (simple-root coords) =", [str(x) for x in rhoF], "; |rho|^2 =", r2, "; strange formula h dim/12 = 30*248/12 =", Fr(30*248, 12),
    "; |rho|^2/(h dim) =", r2/(30*248), "; |rho|/(h sqrt8) =", math.sqrt(float(r2))/(30*math.sqrt(8)), "= sqrt((h+1)/(12h)) =", math.sqrt(31/360))
bF = [Fr(x) for x in Tvec]
br = sum(bF[i]*C8[i][j]*rhoF[j] for i in range(8) for j in range(8))
say("<b, rho> =", br, "(height of b); |b|^2 |rho|^2 =", 30*r2, "; cos(b, rho) =", float(br)/math.sqrt(30*float(r2)))
say("b - 2 rho/h: norm", float(sum((bF[i]-2*rhoF[i]/30)*C8[i][j]*(bF[j]-2*rhoF[j]/30) for i in range(8) for j in range(8))))
say("b as a weight (Dynkin labels <b, alpha_i>):", [pair8(Tvec, unit(8, i)) for i in range(8)])
# W: the E8 part of the hub nine-turn
hs = hub_signs(); order = order_from_orient(hs)
say("hub order of the nine mirrors:", order)
def Wmap(v):
    w = T9(order, tuple(v) + (0,)); return tuple(w[a] - w[8]*theta[a] for a in range(8))
Wm = np.array([Wmap(unit(8, i)) for i in range(8)], float).T      # columns = images of simple roots
ev = np.linalg.eigvals(Wm)
angs = sorted(round(cmath.phase(x)/(2*math.pi)*30, 6) for x in ev)
say("W (E8 part of the nine-turn): eigenvalues as thirtieths of a turn:", angs, "; |ev|:", sorted(set(round(abs(x), 9) for x in ev)))
o = next(k for k in range(1, 200) if np.allclose(np.linalg.matrix_power(Wm, k), np.eye(8)))
say("order of W:", o)
# E8's Coxeter element (product of the 8 simple reflections, in node order)
def cox(v):
    for i in range(8): v = refl_node(i, v)
    return v
Cx = np.array([cox(unit(8, i)) for i in range(8)], float).T
evc = np.linalg.eigvals(Cx)
say("E8 Coxeter element (s1...s8): eigenvalues as thirtieths:", sorted(round(cmath.phase(x)/(2*math.pi)*30, 6) for x in evc))
# W's fixed vector and b
null = np.linalg.svd(Wm - np.eye(8))[2][-1]
say("W's fixed direction (simple-root coords, scaled):", np.round(null/null[np.argmax(abs(null))]*float(Tvec[np.argmax(abs(null))]), 6), "; Tvec:", Tvec)
# amplitudes of the joining roots in W's eigenvectors (W is orthogonal for the form; use the Cartan form)
# orthonormal basis for the form: C = L L^T; x -> L^T x
L = np.linalg.cholesky(C); Wo = L.T @ Wm @ np.linalg.inv(L.T)
say("W orthogonal in the form's basis:", np.allclose(Wo.T @ Wo, np.eye(8)))
evo, Vo = np.linalg.eig(Wo)
JOIN = {'u12': RPLUS[(1,2)], 'u13': RPLUS[(1,3)], 'u23': RPLUS[(2,3)], 'd12': RMINUS[(3,4)], 'd13': RMINUS[(2,4)], 'd23': RMINUS[(1,4)]}
say("amplitudes |<v_m, r>|^2 / |r|^2 of the joining roots in W's eigenvectors (m = thirtieths):")
for nm, r in JOIN.items():
    x = L.T @ np.array(r, float)
    amps = {round(cmath.phase(evo[k])/(2*math.pi)*30, 3): abs(np.vdot(Vo[:, k], x))**2/2 for k in range(8)}
    say(f"   {nm} (f = {f(r)}):", {k: round(v, 6) for k, v in sorted(amps.items())})
open('<local-path>', 'w').write("\n".join(out) + "\n")
