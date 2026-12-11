"""Run 933 side check: BCC Green's function G(x) = sum_n P^n(0,x), steps (±1,±1,±1) each 1/8.
The walk is three independent 1D simple walks, so P^n(0,x) = prod_i C(n,(n+x_i)/2)/2^n."""
import numpy as np
from scipy.special import gammaln
N = 4_000_000
n = np.arange(N, dtype=np.float64)
def p1(k):  # 1D n-step prob of displacement k, vector over n
    k = abs(k); out = np.zeros(N); ok = (n >= k) & ((n - k) % 2 == 0)
    m = n[ok]; out[ok] = np.exp(gammaln(m+1) - gammaln((m+k)/2+1) - gammaln((m-k)/2+1) - m*np.log(2))
    return out
def G(x):
    terms = p1(x[0]) * p1(x[1]) * p1(x[2])
    # tail beyond N: terms ~ 8 (2 pi n)^(-3/2) on half the n's -> 4 (2pi)^(-3/2) * 2/sqrt(N)
    return terms.sum() + 4 * (2*np.pi)**-1.5 * 2 / np.sqrt(N)
if __name__ == "__main__":
  print("G(0) =", G((0,0,0)), " (Watson BCC integral 1.3932039297)")
  for x in [(2,0,0),(4,4,4),(10,0,0),(10,10,10),(20,0,0),(16,8,0),(40,0,0),(30,30,30),(60,20,0)]:
      r = np.sqrt(sum(t*t for t in x)); g = G(x)
      print(x, "G=%.6f  G*r=%.6f  (2/pi=%.6f)" % (g, g*r, 2/np.pi))
