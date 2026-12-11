"""Run 1129: two shares with their own strengths (see lab_notes.md)."""
import mpmath as mp
mp.mp.dps = 40
P1 = [mp.mpf(-10), mp.mpf(0), mp.mpf(0)]; P2 = [mp.mpf(10), mp.mpf(0), mp.mpf(0)]; d = mp.mpf(20)
def dist(x, p): return mp.sqrt(sum((x[i] - p[i]) ** 2 for i in range(3)))
def check(b1, b2, c1, c2, X0):
    psi = lambda x: 1 + b1 / (2 * dist(x, P1)) + b2 / (2 * dist(x, P2)); Nf = lambda x: (1 - c1 / (2 * dist(x, P1)) - c2 / (2 * dist(x, P2))) / psi(x)
    g = lambda x: psi(x) ** 4            # space metric g x delta
    def dd(f, n): return mp.diff(lambda *a: f(list(a)), tuple(X0), tuple(n))
    def e(j): n = [0, 0, 0]; n[j] = 1; return n
    # curvature scalar of g delta in 3 dimensions: R = -2 lap(ln g)/g - (1/2) |grad ln g|^2 / g
    lg = lambda x: mp.log(g(x)); lap = sum(dd(lg, [2 if k == j else 0 for k in range(3)]) for j in range(3)); gr2 = sum(dd(lg, e(j)) ** 2 for j in range(3)); R = (-2 * lap - gr2 / 2) / g(X0)
    # Laplacian of N in that space: g^(-3/2) d_i ( g^(1/2) d_i N )
    flux = [lambda x, j=j: mp.sqrt(g(x)) * mp.diff(lambda *a: Nf(list(a)), tuple(x), tuple(e(j))) for j in range(3)]; LN = sum(dd(flux[j], e(j)) for j in range(3)) / g(X0) ** mp.mpf(1.5)
    size = abs(dd(lg, [2, 0, 0])) / g(X0); return abs(R), abs(LN), size
X0 = [mp.mpf("1.3"), mp.mpf("4.7"), mp.mpf("-2.9")]
print("T1. two bodies, four strengths chosen freely")
for st in ((1, 0.7, 1, 0.7), (1, 0.7, 0.4, 1.3), (2.5, 0.2, 0.9, 3.1)):
    R, LN, size = check(*[mp.mpf(str(s)) for s in st], X0); print("   strengths b %s, c %s: curvature scalar %.1e; Laplacian of the clock %.1e (single terms about %.1e)" % (st[:2], st[2:], float(R), float(LN), float(size)))
print("T2. two bodies M = 1, 0.7, 20 apart, strengths solved")
M1, M2 = mp.mpf(1), mp.mpf("0.7"); b1, b2, c1, c2 = M1, M2, M1, M2
for _ in range(200):
    ps1 = 1 + b2 / (2 * d); ps2 = 1 + b1 / (2 * d); N1 = (1 - c2 / (2 * d)) / ps1; N2 = (1 - c1 / (2 * d)) / ps2; b1, b2, c1, c2 = M1 / ps1, M2 / ps2, M1 * N1 / ps1, M2 * N2 / ps2
a1, a2 = M1, M2
for _ in range(200): a1, a2 = M1 / (1 + a2 / (2 * d)) ** 2, M2 / (1 + a1 / (2 * d)) ** 2
U1 = M2 / d; U2 = M1 / d
print("   body 1 (others' potential %.4f): b/M - 1 = %.5f (half: %.5f); c/M - 1 = %.5f (three halves: %.5f); one field: a/M - 1 = %.5f (all: %.5f)" % (float(U1), float(b1 / M1 - 1), float(-U1 / 2), float(c1 / M1 - 1), float(-1.5 * U1), float(a1 / M1 - 1), float(-U1)))
print("   far ruler's mass b1 + b2 = %.6f; M1 + M2 - M1 M2/d = %.6f. Mean of clock's and ruler's = %.6f; one field's a1 + a2 = %.6f; M1 + M2 - 2 M1 M2/d = %.6f" % (float(b1 + b2), float(M1 + M2 - M1 * M2 / d), float((b1 + b2 + c1 + c2) / 2), float(a1 + a2), float(M1 + M2 - 2 * M1 * M2 / d)))
print("   (b + c)/2 against one field's a: body 1 %.2e, body 2 %.2e apart (relative)" % (float(abs((b1 + c1) / 2 / a1 - 1)), float(abs((b2 + c2) / 2 / a2 - 1))))
print("T3. one field (shares 1 +- u at the body): (b + c)/2 over M/(1+u)^2 - 1: " + ", ".join("%.1e" % float(((1 / (1 + u) + (1 - u) / (1 + u) ** 2) / 2) / (1 / (1 + u) ** 2) - 1) for u in (mp.mpf("0.05"), mp.mpf("0.3"), mp.mpf("0.7"))))
print("T4. alpha + omega - 1 at places near body 1")
for rr in (2, 5, 10):
    x = [P1[0], mp.mpf(rr), mp.mpf(0)]; val = (b1 - c1) / (4 * dist(x, P1)) + (b2 - c2) / (4 * dist(x, P2)); print("   %2d from body 1: %.3e; M1 M2/(4 d r) = %.3e; the field U there %.3f, U^2 %.3e" % (rr, float(val), float(M1 * M2 / (4 * d * rr)), float(M1 / rr + M2 / dist(x, P2)), float((M1 / rr + M2 / dist(x, P2)) ** 2)))
