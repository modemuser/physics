"""Run 1077, third round: (a) with the dwell, which flips keep the spin states the same; (b) directions that change
from step to step; (c) the step written on a pair of quaternions, without unit lengths (the form for Lean)."""
import io, contextlib, json, math, os, itertools
import numpy as np
from scipy.linalg import expm
with contextlib.redirect_stdout(io.StringIO()):
    import reading1077 as R
HERE = os.path.dirname(os.path.abspath(__file__)); TS = R.TS; rng = np.random.default_rng(5); mu = 0.3; a = 0.25; OUT = {}
Dw = lambda sg: expm(-1j * sg * a * TS("x", "o"))
print("(a) with the dwell (0.25): each of the 15 flips in two halves round the dwell, angle 0.2; largest difference of the spin states over 200 momenta; rest energy")
for t in "oxyz":
    for s in "oxyz":
        if t == s == "o": continue
        G = 0.2 * TS(t, s); fl = lambda sg: expm(-1j * sg * G / 2) @ Dw(sg) @ expm(-1j * sg * G / 2)
        sp = max(abs(np.diff(R.energies(rng.uniform(-math.pi, math.pi, 3), mu, fl))[0]) for _ in range(200))
        E0 = R.energies((0, 0, 0), mu, fl).mean(); OUT["a_" + t + s] = [sp, math.sin(E0) - math.cos(a) * math.sin(mu)]
        print("   tau_%s sigma_%s: spin states differ by up to %.1e; sin E at rest minus cos a sin mu: %+.1e" % (t, s, sp, math.sin(E0) - math.cos(a) * math.sin(mu)))
print("(a2) tau_y (c + sigma.b), halves round the dwell: law?")
c, b = 0.15, np.array([0.2, -0.1, 0.25]); nb = np.linalg.norm(b); bh = b / nb
G = c * TS("y", "o") + R.Gb(b); fl = lambda sg: expm(-1j * sg * G / 2) @ Dw(sg) @ expm(-1j * sg * G / 2); w = [0, 0, 0]
for _ in range(300):
    p = rng.uniform(-math.pi, math.pi, 3); E = R.energies(p, mu, fl); r, q = R.qr(p); qp = q @ bh
    along = (math.cos(c) ** 2 * math.cos(nb) ** 2 + math.sin(c) ** 2 * math.sin(nb) ** 2)   # guess: mean of cos^2(c+b), cos^2(c-b)
    law1 = math.cos(a) ** 2 * (math.sin(mu) ** 2 * r * r + math.cos(c) ** 2 * (q @ q) - (math.cos(c) ** 2 - math.cos(c + nb) * math.cos(c - nb)) * 0 - (math.sin(nb) ** 2) * qp ** 2 * math.cos(2 * c) ** 0)
    w[0] = max(w[0], abs(E[1] - E[0])); w[1] = max(w[1], abs(math.sin(E.mean()) ** 2 - law1))
print("   spin states differ by up to %.1e; against cos^2 a (sin^2 mu r^2 + cos^2 c |q|^2 - sin^2|b| (q.b^)^2): %.1e" % (w[0], w[1])); OUT["a2"] = w
print("(b) the direction changes from pair of steps to pair of steps (b1, b1, b2, b2), with the dwell")
def four_steps(p, b1, b2):
    mh = expm(-1j * mu / 2 * TS("y", "o")); mv = R.move(p)
    W = lambda sg, b: mh @ expm(-1j * sg * R.Gb(b) / 2) @ Dw(sg) @ expm(-1j * sg * R.Gb(b) / 2) @ mh @ mv
    return W(-1, b2) @ W(+1, b2) @ W(-1, b1) @ W(+1, b1)
def Efour(p, b1, b2):
    ev = np.linalg.eigvals(four_steps(p, b1, b2)); return np.sort(-np.angle(ev) / 4)[2:]
for b1, b2 in (([0.1, 0, 0], [0, 0.1, 0]), ([0.2, 0, 0], [0, 0.1, 0.1]), ([0.05, 0.02, 0], [0.01, -0.04, 0.03])):
    b1, b2 = np.array(b1), np.array(b2); h = 0.02; I = np.eye(3)
    S = lambda b: math.sin(np.linalg.norm(b)) ** 2 * np.outer(b, b) / (b @ b)
    Kav = np.eye(3) - (S(b1) + S(b2)) / 2
    f = lambda p: float((np.sin(Efour(p, b1, b2)) ** 2).mean()); f0 = f(np.zeros(3)); g = np.zeros((3, 3))
    for i in range(3): g[i, i] = (f(h * I[i]) + f(-h * I[i]) - 2 * f0) / (2 * h * h)
    for i, j in ((0, 1), (0, 2), (1, 2)): g[i, j] = g[j, i] = (f(h * (I[i] + I[j])) + f(-h * (I[i] + I[j])) - f(h * (I[i] - I[j])) - f(-h * (I[i] - I[j]))) / (8 * h * h)
    want = math.cos(a) ** 2 * (Kav - math.sin(mu) ** 2 * np.eye(3))      # from sin^2 mu r^2 + q.K.q with r^2 = 1 - |q|^2
    sp = max(abs(np.diff(Efour(h * np.array(d, float), b1, b2))[0]) for d in itertools.product((-1, 0, 1), repeat=3))
    sp2 = max(abs(np.diff(Efour(rng.uniform(-1, 1, 3), b1, b2))[0]) for _ in range(200))
    OUT["b_%s_%s" % (b1.tolist(), b2.tolist())] = [float(np.abs(g - want).max()), sp, sp2, f0 - (math.cos(a) * math.sin(mu)) ** 2]
    print("   b1 %s, b2 %s: long waves against the mean of the two rulers: largest difference %.1e (the two rulers differ by %.1e); spin states differ by %.1e at long waves, up to %.1e at momenta up to 1; rest: %+.1e"
          % (b1, b2, np.abs(g - want).max(), np.abs(S(b1) - S(b2)).max(), sp, sp2, f0 - (math.cos(a) * math.sin(mu)) ** 2))
print("(c) the step on a pair of quaternions, lengths not one: T x + T^c x = kappa x ?")
def qm(x, y):
    a1, b1, c1, d1 = x; a2, b2, c2, d2 = y
    return np.array([a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2, a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2])
cj = lambda x: x * np.array([1, -1, -1, -1])
def Wq(sg, x, ep, rho, ca, sa, r, q):
    xp, xm = x; yp, ym = r * xp + qm(q, xm), r * xm + qm(q, xp)                 # the move
    e, eb = ep, cj(ep); rp, rm = (rho, cj(rho)) if sg > 0 else (cj(rho), rho)
    yp, ym = qm(yp, eb), qm(ym, e)                                             # half the mass flip
    yp, ym = qm(rp, yp), qm(rm, ym)                                            # half the direction
    yp, ym = ca * yp - sg * sa * ym, ca * ym + sg * sa * yp                    # the dwell
    yp, ym = qm(rp, yp), qm(rm, ym)
    return qm(yp, eb), qm(ym, e)
def Wqc(sg, x, ep, rho, ca, sa, r, q):
    """the same factors conjugated, in the reverse order (the inverse when the lengths are one)"""
    xp, xm = x; e, eb = ep, cj(ep); rp, rm = (cj(rho), rho) if sg > 0 else (rho, cj(rho))
    yp, ym = qm(xp, e), qm(xm, eb)
    yp, ym = qm(rp, yp), qm(rm, ym)
    yp, ym = ca * yp + sg * sa * ym, ca * ym - sg * sa * yp
    yp, ym = qm(rp, yp), qm(rm, ym)
    yp, ym = qm(yp, e), qm(ym, eb)
    return r * yp - qm(q, ym), r * ym - qm(q, yp)
worst = 0.0; worst_unit = 0.0
for trial in range(40):
    unit = trial >= 20
    ep = np.array([rng.normal(), rng.normal(), 0, 0]); rho = rng.normal(size=4); ca, sa, r = rng.normal(size=3); q = np.concatenate([[0], rng.normal(size=3)])
    if unit:
        ep /= np.linalg.norm(ep); rho /= np.linalg.norm(rho); n_ = math.hypot(ca, sa); ca, sa = ca / n_, sa / n_; n_ = math.sqrt(r * r + q @ q); r, q = r / n_, q / n_
    x = (rng.normal(size=4), rng.normal(size=4)); args = (ep, rho, ca, sa, r, q)
    Tx = Wq(-1, Wq(+1, x, *args), *args); Tcx = Wqc(+1, Wqc(-1, x, *args), *args)
    c_, s_ = ep[0], ep[1]; al, n = rho[0], rho[1:]; Ne, Nr, Na, Nm = c_*c_ + s_*s_, rho @ rho, ca*ca + sa*sa, r*r + q @ q
    kappa = 2 * Ne**4 * Nr**4 * Na**2 * Nm**2 - 4 * ca*ca * Na * Nm * Nr**2 * (4 * c_*c_ * s_*s_ * Ne**2 * r*r * Nr**2 + Ne**4 * ((q @ q) * Nr**2 - 4 * al*al * (n @ q[1:])**2 * Nr))
    err = max(np.abs(Tx[0] + Tcx[0] - kappa * x[0]).max(), np.abs(Tx[1] + Tcx[1] - kappa * x[1]).max()) / max(1.0, abs(kappa))
    if unit: worst_unit = max(worst_unit, err)
    else: worst = max(worst, err)
    if trial == 20:
        back = Wqc(+1, Wqc(-1, Tx, *args), *args); print("   lengths one: T^c T x = x to %.1e" % max(np.abs(back[0] - x[0]).max(), np.abs(back[1] - x[1]).max()))
print("   T x + T^c x = kappa x: with lengths one off by %.1e; with any lengths (my guess for the degrees) off by %.1e" % (worst_unit, worst)); OUT["c"] = [worst_unit, worst]
json.dump(OUT, open(os.path.join(HERE, "res_quat.json"), "w"), indent=1)
