"""Run 1786, part 0: the electron with c0 exactly (numeric, double precision; closed forms where said)."""
import sys, math, cmath
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
import numpy as np
from lib84 import electron_checks, SR_E, F_D, F_U
from lib83 import electron, ME, MMU, MTAU, RAT_E
from lib import Mz, lb, SR

c0 = 1j/math.sqrt(12)*cmath.exp(-1j*math.pi/30)
SIG = dict(e=1.5e-13, mu=2.3e-6, tau=0.09)    # MeV, PDG (from memory; m_tau 1776.93(9))
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)

def masses_MeV(z):
    m = lb(Mz(z))[1]                         # squares of eigenvalues, ascending
    return m/m[2]*MTAU                       # tau held
def report(tag, z):
    S, R = SR(z); m = masses_MeV(z); sq = np.sqrt(lb(Mz(z))[1]); Q = float(np.sum(sq**2)/np.sum(sq)**2)
    ev = np.linalg.eigvalsh(Mz(z))
    say(f"{tag}: S = {S:.7f} (S_e {SR_E[0]:.7f}, dS {S-SR_E[0]:+.3e}); R = {R:.7f} (R_e {SR_E[1]:.7f}, dR {R-SR_E[1]:+.3e})")
    say(f"   eigenvalues {np.round(ev, 6)}; Koide Q (of masses) = {Q:.7f}")
    say(f"   m_e = {m[0]:.6f} MeV (meas {ME:.6f}; diff {m[0]-ME:+.4e} MeV = {(m[0]-ME)/ME*100:+.3f} %),"
        f" m_mu = {m[1]:.4f} (meas {MMU:.4f}; diff {m[1]-MMU:+.4e} MeV = {(m[1]-MMU)/MMU*100:+.3f} %) [m_tau held]")
    # in sigmas: the ratios are limited by m_tau: d(m_e/m_tau) etc.; express as the m_tau that would be needed and as plain sigmas
    say(f"   in measurement errors: m_e {(m[0]-ME)/SIG['e']:.3e} sigma, m_mu {(m[1]-MMU)/SIG['mu']:.3e} sigma;"
        f" with m_tau's error as the only one: m_e/m_tau off by {((m[0]/MTAU)/(ME/MTAU)-1)/(SIG['tau']/MTAU):.1f} sigma(tau),"
        f" m_mu/m_tau by {((m[1]/MTAU)/(MMU/MTAU)-1)/(SIG['tau']/MTAU):.1f} sigma(tau)")
    return m

hd = 1 + c0*F_D
say("c0 =", c0, "|c0| =", abs(c0), "arg c0 =", cmath.phase(c0), "= 2 pi *", cmath.phase(c0)/(2*math.pi)*30, "/30")
say("down amounts (edges order) h_d =", np.round(hd, 6), "; sum |h_d|^2 =", float(np.sum(np.abs(hd)**2)),
    "(closed form 3 + 12 Re c0 + 14 |c0|^2 =", 3 + 12*c0.real + 14*abs(c0)**2, ")")
say("\n(a) size 1, (A, delta) = (sqrt2, 2/9):")
za = (1/math.sqrt(2))*cmath.exp(-2j/9)*hd
report("   ", za)
say("   run 1784 electron_checks:", electron_checks(hd, 1.0))

say("\n(b) free size p (h = p(1 + c0 F)), p from S_e (Koide's Q as the hop share):")
p = math.sqrt(SR_E[0]/float(np.sum(np.abs(za)**2)))
say("   p =", p)
report("   ", p*za)
# also the p that holds R alone
from scipy.optimize import brentq
Rf = lambda q: SR(q*za)[1] - SR_E[1]
pR = brentq(Rf, 0.3, 2.0); say("   p holding R alone:", pR, "; S there:", SR(pR*za)[0])
report("   (p from R)", pR*za)

say("\n(c) the electron's own (A, delta) free, amounts 1 + c0 F_d (closed form, as lib83.sector_solutions):")
SS = float(np.sum(np.abs(hd)**2)); P = complex(np.prod(hd))
s = math.sqrt(SR_E[0]/SS); A = 2*s
x = SR_E[1]/(s**3*abs(P)); say(f"   A = {A:.7f} (sqrt2 = {math.sqrt(2):.7f}; A^2 = {A*A:.7f}); cos argument {x:.7f}; arg P = {cmath.phase(P):.7f}")
sols = []
for sg in (1, -1):
    for k in range(3):
        d = (cmath.phase(P) - sg*math.acos(x) + 2*math.pi*k)/3
        d = (d + math.pi) % (2*math.pi) - math.pi
        sols.append(d)
sols.sort(key=lambda d: abs(d - 2/9))
for d in sols:
    z = s*cmath.exp(-1j*d)*hd
    ev = np.linalg.eigvalsh(Mz(z))
    say(f"   delta = {d:+.7f} (2/9 = {2/9:.7f}; diff {d-2/9:+.5f}; diff mod 2pi/3 {((d-2/9+math.pi/3)%(2*math.pi/3))-math.pi/3:+.5f}); eigenvalues {np.round(ev,5)}")
dbest = sols[0]
report("   best", s*cmath.exp(-1j*dbest)*hd)
say(f"   distance from (sqrt2, 2/9): dA = {A-math.sqrt(2):+.6f} ({(A/math.sqrt(2)-1)*100:+.3f} %), d delta = {dbest-2/9:+.6f} rad")
# what the bare circulant needs for comparison: (sqrt2, 2/9) on equal amounts
report("\n   reference: equal amounts (sqrt2, 2/9)", (1/math.sqrt(2))*cmath.exp(-2j/9)*np.ones(3))
open('<local-path>', 'w').write("\n".join(out) + "\n")
