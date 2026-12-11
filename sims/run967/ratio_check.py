# check: -k²/n + k²/(2n²) - k⁴/n³ <= log(C(2n,n+k)/C(2n,n)) <= -k²/n + k²/(2n²)  for 2k <= n
from math import lgamma
worst_lo, worst_hi = 1e9, 1e9
for n in range(1, 3000):
    for k in range(0, n // 2 + 1):
        L = lgamma(2*n+1) - lgamma(n+k+1) - lgamma(n-k+1) - (lgamma(2*n+1) - 2*lgamma(n+1))
        main = -k*k/n + k*k/(2*n*n)
        worst_hi = min(worst_hi, main - L)              # must be >= 0
        worst_lo = min(worst_lo, L - (main - k**4/n**3))  # must be >= 0
print("upper slack min", worst_hi, " lower slack min", worst_lo)
