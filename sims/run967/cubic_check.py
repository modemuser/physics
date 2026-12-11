"""Run 967, theorem 6 (numeric): the leading cubic term of the lazy Green's function.
Prediction (from the second-order axis expansion and Gamma integrals):
  r*Gz(x) - 1/pi = (3 - 5*S4/r^4) / (16*pi*r^2) + O(r^-4),   S4 = sum x_i^4.
Axis: -1/(8 pi) = -0.03979; diagonal: +1/(12 pi) = +0.02653.
Gz is summed exactly to M steps; the tail uses the continuum (pi t)^{-3/2} e^{-r^2/t}."""
import numpy as np
from math import erf, sqrt, pi
from scipy.special import gammaln

def Gz(x, M=2_000_000):
    n = np.arange(max(1, max(abs(v) for v in x)), M + 1, dtype=float)
    s = np.exp(sum(gammaln(2*n+1) - gammaln(n+abs(v)+1) - gammaln(n-abs(v)+1) - n*np.log(4) for v in x)).sum()
    r = sqrt(sum(v*v for v in x))
    return s + erf(r / sqrt(M)) / (pi * r)

def pred(x):
    r2 = sum(v*v for v in x); s4 = sum(v**4 for v in x)
    return (3 - 5*s4/r2**2) / (16*pi)

rows = []
for d in [(1,0,0), (1,1,0), (1,1,1), (2,1,0), (3,2,1)]:
    for m in [4, 8, 16, 32, 64]:
        x = tuple(m*v for v in d); r = sqrt(sum(v*v for v in x))
        dev = r*Gz(x) - 1/pi
        rows.append((d, x, r, dev*r*r, pred(x), (dev*r*r - pred(x))*r*r))
        print(f"dir={d!s:10} r={r:8.3f}  r^2*dev={dev*r*r:+.6f}  pred={pred(x):+.6f}  (diff)*r^2={rows[-1][-1]:+.4f}")
