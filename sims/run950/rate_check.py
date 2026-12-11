"""Run 950: numeric check of |x|*Gz(x) - 1/pi against the Lean rate bound C950/|x|.
Gz(x) = sum_n prod_i C(2n, n+x_i)/4^n (lazy walk, coin flips), summed exactly to M steps,
tail by the local CLT (pi n)^(-3/2) e^{-r^2/n} integrated from M to infinity."""
import math
import numpy as np
from math import erf, sqrt, pi

def logp(n, k):  # log C(2n, n+k) - n log 4, vectorised over n
    return (np.vectorize(math.lgamma)(2*n+1) - np.vectorize(math.lgamma)(n+k+1)
            - np.vectorize(math.lgamma)(n-k+1) - n*math.log(4))

def Gz(x, M=400000):
    r2 = sum(v*v for v in x)
    n = np.arange(max(abs(v) for v in x), M + 1, dtype=float)
    n = n[n >= 1] if all(v == 0 for v in x) is False else n
    s = np.exp(sum(logp(n, abs(v)) for v in x)).sum()
    if all(v == 0 for v in x): s += 0  # n = 0 term is 1 only at the origin
    # tail: int_M^inf (pi t)^{-3/2} e^{-r2/t} dt = erf(r/sqrt(M)) / (pi r)  (r > 0)
    r = sqrt(r2)
    tail = erf(r / sqrt(M)) / (pi * r)
    return s + tail

C950 = 3456 * sqrt(6) + 16 / pi
print(f"C950 = {C950:.2f}")
for x in [(2,0,0), (5,0,0), (10,0,0), (20,0,0), (40,0,0), (3,3,3), (10,10,10)]:
    r = sqrt(sum(v*v for v in x))
    g = Gz(x)
    d = r * g - 1 / pi
    print(f"x={x!s:12} |x|={r:7.3f}  |x|Gz={r*g:.6f}  dev={d:+.2e}  dev*|x|^2={d*r**2:+.4f}  bound={C950/r:.1f}")
