"""Run 935 baseline (comparison only): geodesics of the counts' metric ds^2 = -N(U)^2 c^2 dt^2 + L(U)^2 dx^2,
U = M/r (far field of run 933), c = sqrt(3). Also the clock-only metric (L = 1) for comparison.
Light: rays of the optical metric n = L/N. Massive: proper-time Hamiltonian, H = 1/2(p^2/L^2 - E^2/(N^2 c^2)).
"""
import numpy as np
from scipy.integrate import solve_ivp

C = np.sqrt(3.0)


def NL(r, M, ruler=True):
    U = M / r
    N = (1 - U / 2) / (1 + U / 2)
    L = (1 + U / 2) ** 2 if ruler else np.ones_like(U)
    # d/dr
    dU = -M / r ** 2
    dN = (-0.5 * (1 + U / 2) - 0.5 * (1 - U / 2)) / (1 + U / 2) ** 2 * dU
    dL = (1 + U / 2) * dU if ruler else 0.0 * dU
    return N, L, dN, dL


def deflection(M, b, ruler=True, X=None):
    """Total light deflection for a ray from x = -X to +X at impact parameter b (2D, z = 0)."""
    X = X or 2e4 * max(b, 1.0)

    def rhs(s, y):
        x, yy, px, py = y
        r = np.hypot(x, yy)
        N, L, dN, dL = NL(r, M, ruler)
        n = L / N
        dn = (dL * N - L * dN) / N ** 2
        g = dn / n / r
        return [px / n ** 2, py / n ** 2, g * x, g * yy]

    N0, L0, _, _ = NL(np.hypot(X, b), M, ruler)
    n0 = L0 / N0
    ev = lambda s, y: y[0] - X
    ev.terminal = True
    sol = solve_ivp(rhs, [0, 10 * X], [-X, b, n0, 0.0], rtol=1e-12, atol=1e-12, events=ev, method="DOP853")
    px, py = sol.y[2, -1], sol.y[3, -1]
    # remaining deflection beyond +-X is (4M/X)*(b/X)/2-ish; correct with the leading far-tail
    a = -np.arctan2(py, px)
    tail = 2 * (2 if ruler else 1) * M / X * 0  # X = 2e4 b: tail ~ kM b/X^2, negligible
    return a + tail


def orbit(M, a, e=0.2, ruler=True, norbits=6):
    """Start at apoapsis ra = a(1+e) with the Newtonian apoapsis speed; integrate in proper time.
    Returns measured a, e, perihelion advance per orbit, radial period in coordinate time."""
    ra = a * (1 + e)
    GM = M * C ** 2
    va = np.sqrt(GM / a * (1 - e) / (1 + e))       # coordinate speed (Newtonian)
    N, L, _, _ = NL(ra, M, ruler)
    # local proper speed beta = L*va/(N*c); gamma; u = dx/dtau = gamma * va / N... (coordinate per proper time)
    beta = L * va / (N * C)
    gam = 1 / np.sqrt(1 - beta ** 2)
    E = gam * N * C ** 2                           # conserved E = N^2 c^2 dt/dtau
    dtdtau = E / (N ** 2 * C ** 2)
    p = L ** 2 * va * dtdtau                       # p = L^2 dx/dtau (tangential)

    def rhs(tau, y):
        x, yy, px, py, t = y
        r = np.hypot(x, yy)
        N, L, dN, dL = NL(r, M, ruler)
        p2 = px * px + py * py
        f = (p2 / L ** 3) * dL - (E ** 2 / (C ** 2 * N ** 3)) * dN
        return [px / L ** 2, py / L ** 2, f * x / r, f * yy / r, E / (N ** 2 * C ** 2)]

    def peri(tau, y):  # radial velocity zero, going from inward to outward: x.p crosses 0 upward
        return y[0] * y[2] + y[1] * y[3]
    peri.direction = 1
    Tn = 2 * np.pi * np.sqrt(a ** 3 / GM)
    sol = solve_ivp(rhs, [0, norbits * Tn * 1.2], [ra, 0.0, 0.0, p, 0.0], rtol=1e-12, atol=1e-10,
                    events=peri, method="DOP853")
    ye = sol.y_events[0]
    ang = np.arctan2(ye[:, 1], ye[:, 0])
    adv = np.angle(np.exp(1j * np.diff(ang)))   # advance per radial period, wrapped to (-pi, pi]
    tp = ye[:, 4]
    r = np.hypot(sol.y[0], sol.y[1])
    rmin, rmax = r.min(), r.max()
    am = 0.5 * (rmin + rmax); em = (rmax - rmin) / (rmax + rmin)
    return dict(a=float(am), e=float(em), adv=float(adv.mean()), adv_sd=float(adv.std()),
                period=float(np.diff(tp).mean()), n=int(len(adv)))


def baseline(Ms=(0.382, 0.764)):
    out = dict(light=[], orbit=[])
    for M in Ms:
        for ruler in (True, False):
            for b in (6, 8, 12, 16, 24, 32, 48, 64, 128, 256):
                al = deflection(M, b, ruler)
                out["light"].append(dict(M=M, ruler=ruler, b=b, alpha=float(al), kappa=float(al * b / M)))
            for a in (16, 24, 32, 48, 64, 128, 256):
                o = orbit(M, a, ruler=ruler)
                o.update(M=M, ruler=ruler, a0=a,
                         kappa_p=float(o["adv"] / (np.pi * M / (o["a"] * (1 - o["e"] ** 2)))),
                         kepler=float(o["period"] ** 2 * M * C ** 2 / (4 * np.pi ** 2 * o["a"] ** 3)))
                out["orbit"].append(o)
    return out


def fit_k(xs, ks):
    """kappa(x) = k0 + k1*x, x = M/b or M/a: extrapolate to the weak-field limit."""
    xs, ks = np.asarray(xs), np.asarray(ks)
    A = np.c_[np.ones_like(xs), xs, xs ** 2]
    coef, res, *_ = np.linalg.lstsq(A, ks, rcond=None)
    return float(coef[0]), float(coef[1])


if __name__ == "__main__":
    import json, time, os
    t0 = time.time()
    o = baseline()
    for M in (0.382, 0.764):
        for ruler in (True, False):
            L = [x for x in o["light"] if x["M"] == M and x["ruler"] == ruler]
            Ob = [x for x in o["orbit"] if x["M"] == M and x["ruler"] == ruler]
            print(f"M={M} ruler={ruler}")
            print("  light kappa(b):", " ".join(f"{x['b']}:{x['kappa']:.4f}" for x in L),
                  " -> weak limit", fit_k([M / x["b"] for x in L], [x["kappa"] for x in L]))
            print("  peri kappa(a):", " ".join(f"{x['a0']}:{x['kappa_p']:.4f}" for x in Ob),
                  " -> weak limit", fit_k([M / x["a"] for x in Ob], [x["kappa_p"] for x in Ob]))
            print("  kepler T^2 Mc^2/(4pi^2 a^3):", " ".join(f"{x['a0']}:{x['kepler']:.5f}" for x in Ob), " -> weak limit", fit_k([M / x["a"] for x in Ob], [x["kepler"] for x in Ob]),
                  " slope dlogT/dloga (a>=64):", np.polyfit(np.log([x["a"] for x in Ob if x["a0"]>=64]), np.log([x["period"] for x in Ob if x["a0"]>=64]), 1)[0])
    print(f"{time.time()-t0:.1f}s")
    here = os.path.dirname(os.path.abspath(__file__))
    json.dump(o, open(os.path.join(here, "results", "baseline.json"), "w"))
