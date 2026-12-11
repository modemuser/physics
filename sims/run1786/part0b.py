"""Run 1786, part 0b: the electron with c0 on its sign-flipped branch (lightest eigenvalue negative), size p free (numeric)."""
import sys, math, cmath
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import numpy as np
from lib83 import SR_from_masses, ME, MMU, MTAU, F_D
from lib import Mz, lb, SR
from scipy.optimize import brentq
c0 = 1j/math.sqrt(12)*cmath.exp(-1j*math.pi/30)
hd = 1 + c0*F_D; base = (1/math.sqrt(2))*cmath.exp(-2j/9)*hd
lines = []
for br, sg in (('+++', (1, 1, 1)), ('-++', (-1, 1, 1))):
    S0, R0, lam = SR_from_masses([ME/MTAU, MMU/MTAU, 1], sg)
    p = math.sqrt(S0/float(np.sum(np.abs(base)**2))); S, R = SR(p*base)
    m = lb(Mz(p*base))[1]; m = m/m[2]*MTAU
    lines.append(f"branch {br}: (S_e, R_e) = ({S0:.6f}, {R0:.6f}); p from S = {p:.6f}; R there {R:.6f} (dR {R-R0:+.5f}); m_e {m[0]:.5f} MeV, m_mu {m[1]:.4f} MeV")
print("\n".join(lines)); open('part0b_output.txt', 'w').write("\n".join(lines) + "\n")
