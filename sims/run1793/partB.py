"""Run 1793 part B.
B1: the quarter turn of the E8 tick W (period 30): J(W) = (1/15) sum_{n odd} cot(n pi/30) W^n, exactly, off m = 0, 15;
    the quarter turn is 7.5 ticks; on each plane m it is W^(15/(2m)) mode by mode.
B3: c_a = (1 - e^{-i tau})/(tau sqrt12) = (i/sqrt12) / [i tau/(1 - e^{-i tau})]: exact form; scored with run 1784's scorer (P and W),
    and its neighbours (i/sqrt12) conj(EM), (i/sqrt12) e^{-i pi/30} (the lead c_0).
B5: the Gauss sum i sqrt3 at E12 (Milgram's quarter turn from the signature) noted exactly.
Exact with sympy; scores numeric."""
import sys, math, cmath, json
import numpy as np, sympy as sp
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
lines = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); lines.append(s)

# ---------- B1
from base import *
from common import C8
hs = hub_signs(); order = order_from_orient(hs)
def Wmap(v):
    w = T9(order, tuple(v) + (0,)); return tuple(w[a] - w[8]*theta[a] for a in range(8))
Wm = np.array([Wmap(unit(8, i)) for i in range(8)], float).T
C = np.array(C8, float); L = np.linalg.cholesky(C); Wo = L.T@Wm@np.linalg.inv(L.T)     # orthogonal in the form's basis
say("B1. E8 tick W: orthogonal in the form's basis", np.allclose(Wo.T@Wo, np.eye(8)), "; W^30 = 1:", np.allclose(np.linalg.matrix_power(Wo, 30), np.eye(8)))
A = (Wo - Wo.T)/2; w, U = np.linalg.eigh(-A@A); s = np.sqrt(np.clip(w, 0, None)); keep = s > 1e-6
J = A@((U[:, keep]*(1/s[keep]))@U[:, keep].T); P = U[:, keep]@U[:, keep].T
Jser = sum(1/15*(1/math.tan(n*math.pi/30))*np.linalg.matrix_power(Wo, n) for n in range(1, 30, 2))
say(f"   quarter turn J(W): rank {int(keep.sum())} of 8 (no i on m = 0, the day vector b, and m = 15); |J^2 + P| {np.abs(J@J + P).max():.1e}")
say(f"   |J - (1/15) sum_(n odd < 30) cot(n pi/30) W^n| = {np.abs(J - Jser).max():.1e}  (exact finite sum of whole ticks)")
# exact: sum_{n odd} (1/15) cot(n pi/30) e^{i 2 pi m n/30} = i sgn(sin(2 pi m/30)) for m != 0, 15
nn = sp.symbols('n')
for m in (6, 10, 12, 15, 0):
    val = sum(sp.Rational(1, 15)*sp.cot(sp.pi*k/30)*sp.exp(sp.I*2*sp.pi*m*k/30) for k in range(1, 30, 2))
    say(f"   m = {m:2d}: (1/15) sum cot(n pi/30) e^(2 pi i m n/30) = {sp.N(val, 15)}")
say("   the quarter turn of mode m as a power of the tick: W^(15/(2m)) on m = 6, 10, 12: 1.25, 0.75, 0.625 ticks (mod 30/m); never a whole number of ticks;"
    " for the whole day's turn (the slowest mode, one turn a day) a quarter turn is 7.5 ticks.")

# ---------- B3
tau = 2*sp.pi/30
EM = sp.I*tau/(1 - sp.exp(-sp.I*tau))
say("\nB3. Euler-Maclaurin factor EM = i tau/(1 - e^{-i tau}) = sum over whole ticks / integral over the smooth angle")
EMform = (tau/2)/sp.sin(tau/2)*sp.exp(sp.I*tau/2)
say("   EM - (tau/2)/sin(tau/2) e^{i tau/2} =", sp.simplify(sp.expand_complex(EM - EMform)))
c0 = sp.I/sp.sqrt(12)*sp.exp(-sp.I*sp.pi/30)
ca = (1 - sp.exp(-sp.I*tau))/(tau*sp.sqrt(12))          # = (i/sqrt12)/EM : chord of one tick / arc / sqrt12
cb = sp.I/sp.sqrt(12)*sp.conjugate(EM)                    # = (i/sqrt12) conj(EM) (run 1786's 6b up to conjugation)
say("   c_a = (1 - e^{-i tau})/(tau sqrt12) equals (i/sqrt12)/EM:", sp.simplify(sp.expand_complex(ca - sp.I/sp.sqrt(12)/EM)) == 0)
say("   c_a = (2 sin(pi/30)/(tau sqrt12)) e^{i(pi/2 - pi/30)} :", sp.simplify(sp.expand_complex(ca - 2*sp.sin(sp.pi/30)/(tau*sp.sqrt(12))*sp.exp(sp.I*(sp.pi/2 - sp.pi/30)))) == 0)
cands = {'c0 (the lead)': c0, 'c_a = chord/arc/sqrt12 = (i/sqrt12)/EM': ca, 'c_b = (i/sqrt12) conj(EM)': cb}
from lib84 import both, F_U, F_D
res = {}
for nm, cc in cands.items():
    z = complex(sp.N(cc, 20))
    hu = np.array([1 + z*F for F in F_U]); hd = np.array([1 + z*F for F in F_D])
    W_, P_ = both(hu, hd)
    say(f"   {nm}: c = {z.real:.6f}{z.imag:+.6f}i, |c| = {abs(z):.6f}, arg = {cmath.phase(z):.6f} (pi/2 - pi/30 = {math.pi/2 - math.pi/30:.6f});"
        f" in window (angle +-0.002, |c| 0.284..0.291): {abs(cmath.phase(z) - (math.pi/2 - math.pi/30)) < 0.002 and 0.284 <= abs(z) <= 0.291};"
        f" P chi2 {P_['chi2']:.3f} (max {P_['maxres']:.2f}); W chi2 {W_['chi2']:.3f}")
    res[nm] = dict(c=[z.real, z.imag], P=P_['chi2'], Pmax=P_['maxres'], W=W_['chi2'])
say("   exact moduli: |c_a| = sin(pi/30)/(pi/30)/sqrt12 =", sp.N(sp.Abs(ca), 12), "; |c_b| = (pi/30)/sin(pi/30)/sqrt12 =", sp.N(sp.Abs(cb), 12),
    "; |c0| = 1/sqrt12 =", sp.N(1/sp.sqrt(12), 12))
say("   the chord reading: 1 - e^{-i tau} is the step from the radius after one tick back to the start; per smooth angle tau it is"
    " (whole-tick difference)/(smooth derivative) = 1/EM times i.")

# ---------- B5
say("\nB5. E12's glue: Gauss sum 1 + 2 e^{2 pi i/3} =", sp.nsimplify(sp.expand_complex(1 + 2*sp.exp(2*sp.pi*sp.I/3))),
    "; Milgram: Gamma/sqrt|D| = e^{2 pi i sigma/8}, sigma = 10 (mod 8 = 2): e^{i pi/2} = i: a quarter turn from the signature (11,1) of E12")
json.dump(res, open('<local-path>', 'w'), indent=1)
open('<local-path>', 'w').write("\n".join(lines) + "\n")
