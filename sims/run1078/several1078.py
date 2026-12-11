"""Run 1078: several directions at one site (see lab_notes.md)."""
import io, contextlib, json, math, os, sys
import numpy as np
from scipy.linalg import expm
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1077"))
with contextlib.redirect_stdout(io.StringIO()):
    import reading1077 as R, pair1077 as Pm
TS = R.TS; rng = np.random.default_rng(2); mu = 0.3; OUT = {}
print("A. directions nested round the dwell")
I3 = np.eye(3)
for a in (0.0, 0.25):
    Dw = lambda sg: expm(-1j * sg * a * TS("x", "o"))
    for name, bs in (("two at right angles", [0.2 * I3[0], 0.15 * I3[1]]), ("three axes", [0.2 * I3[0], 0.15 * I3[1], 0.1 * I3[2]]), ("two, not at right angles", [0.2 * I3[0], 0.15 * (I3[0] + I3[1]) / math.sqrt(2)])):
        def fl(sg, bs=bs, Dw=Dw):
            L = np.eye(4, dtype=complex)
            for b in bs: L = L @ expm(-1j * sg * R.Gb(b) / 2)
            Rr = np.eye(4, dtype=complex)
            for b in bs[::-1]: Rr = Rr @ expm(-1j * sg * R.Gb(b) / 2)
            return L @ Dw(sg) @ Rr
        sp = max(abs(np.diff(R.energies(rng.uniform(-1, 1, 3), mu, fl))[0]) for _ in range(300))
        spl = max(abs(np.diff(R.energies(0.02 * rng.normal(size=3), mu, fl))[0]) for _ in range(100))
        E0 = R.energies((0, 0, 0), mu, fl).mean()
        OUT["A_%.2f_%s" % (a, name)] = [sp, spl, math.sin(E0) - math.cos(a) * math.sin(mu)]
        print("  dwell %.2f, %s: spin states differ by up to %.1e (momenta up to 1), %.1e (long waves); rest: %+.1e" % (a, name, sp, spl, math.sin(E0) - math.cos(a) * math.sin(mu)))
print("B. no dwell: the pair carries the whole ruler")
w = [0, 0, 0]
for _ in range(200):
    A = rng.uniform(0, 1.5); ax = rng.normal(size=3); ax /= np.linalg.norm(ax); cp, cm = A * ax, np.zeros(3)
    K = Pm.K_of(cp, cm); w[0] = max(w[0], np.abs(K - math.cos(A / 2) ** 2 * np.eye(3)).max())
    fl = lambda sg: expm(-1j * sg * Pm.Gpair(cp, cm)); p = rng.uniform(-math.pi, math.pi, 3); E = R.energies(p, mu, fl); r, q = R.qr(p)
    w[1] = max(w[1], abs(E[1] - E[0])); w[2] = max(w[2], abs(math.sin(E.mean()) ** 2 - (math.sin(mu) ** 2 * r * r + math.cos(A / 2) ** 2 * (q @ q))))
print("  B2. a turn on one sign only (200 cases): K - cos^2(A/2) 1 at most %.1e; spin states differ by at most %.1e; law sin^2 mu r^2 + cos^2(A/2)|q|^2 off by %.1e" % tuple(w)); OUT["B2"] = w
print("  B1. against the adopted step, field U, mass m: rest energy and speed of light")
for U in (0.02, 0.1):
    for m in (0.05, 0.3, 1.0):
        u = U / 2; N, L = (1 - u) / (1 + u), (1 + u) ** 2
        ad = lambda p: math.asin(min(1.0, (N / L) * math.sqrt(1 - (math.cos(m * L) * R.qr(p)[0]) ** 2)))
        nw = lambda p: math.asin(math.sqrt(math.sin(m * N) ** 2 * R.qr(p)[0] ** 2 + (N / L) ** 2 * (1 - R.qr(p)[0] ** 2)))
        h = 0.01; pp = np.array([h, 0, 0]); z = np.zeros(3)
        ca = (ad(pp) ** 2 - ad(z) ** 2) / h ** 2; cn = (nw(pp) ** 2 - nw(z) ** 2) / h ** 2
        big = np.array([0.4, 0.3, 0.2])
        OUT["B1_%g_%g" % (U, m)] = [ad(z), nw(z), ca, cn, ad(big), nw(big)]
        print("    U %.2f, m %.2f: rest energy adopted %.6f, this %.6f, m N = %.6f; E^2 per p^2 adopted %.5f, this %.5f, (N/L)^2 = %.5f; at p = (0.4, 0.3, 0.2): %.5f against %.5f"
              % (U, m, ad(z), nw(z), m * N, ca, cn, (N / L) ** 2, ad(big), nw(big)))
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "res_several.json"), "w"), indent=1)
