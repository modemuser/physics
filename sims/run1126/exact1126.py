"""Run 1126: d_j[(N^3/L)(d_jF_i - d_iF_j)] on the exact turning body's offsets, at 40 digits."""
import mpmath as mp
mp.mp.dps = 40; X0 = [mp.mpf("1.3"), mp.mpf("-0.7"), mp.mpf("0.9")]
def setup(M):
    r = lambda x: mp.sqrt(x[0] ** 2 + x[1] ** 2 + x[2] ** 2); u = lambda x: M / (2 * r(x)); L = lambda x: (1 + u(x)) ** 2; Nn = lambda x: (1 - u(x)) / (1 + u(x))
    K = [lambda x: -x[1] / r(x) ** 3, lambda x: x[0] / r(x) ** 3, lambda x: mp.mpf(0)]
    F = [lambda x, i=i: -2 * K[i](x) / (L(x) * Nn(x) ** 2) for i in range(3)]         # -4 F_1 / (L N^2), F_1 = K/2 (J = 1)
    return L, Nn, F
def dd(f, n): return mp.diff(lambda *a: f(list(a)), tuple(X0), tuple(n))
def unit(j): n = [0, 0, 0]; n[j] = 1; return n
def residual(M, pw_N, pw_L):
    L, Nn, F = setup(M); w = lambda x: Nn(x) ** pw_N / L(x) ** pw_L; out = []; size = 0
    for i in range(3):
        tot = 0
        for j in range(3):
            flux = lambda x, i=i, j=j: w(x) * (mp.diff(lambda *a: F[i](list(a)), tuple(x), tuple(unit(j))) - mp.diff(lambda *a: F[j](list(a)), tuple(x), tuple(unit(i))))
            t = dd(flux, unit(j)); tot += t; size = max(size, abs(t))
        out.append(abs(tot))
    return max(out), size
for M in ("0.1", "0.6"):
    for name, a, b in (("N^3 / L", 3, 1), ("N^2 / L", 2, 1), ("N^3 / L^2", 3, 2), ("1 (no weight)", 0, 0)):
        res, size = residual(mp.mpf(M), a, b); print("M = %s, weight %-14s largest left over %.2e; largest single term %.2e; ratio %.1e" % (M, name, float(res), float(size), float(res / size)), flush=True)
