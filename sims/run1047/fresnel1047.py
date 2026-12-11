"""Run 1047: light slowed by a dwell on a ring with links that offset the step count (see lab_notes.md)."""
import json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
N = 400; x = np.arange(N)


def flips(R, L, mu, th, sign):
    """half the mass flip, the dwell flip by sign x theta, half the mass flip; sign may differ from site to site"""
    c, s = np.cos(mu / 2), np.sin(mu / 2); R, L = c * R - s * L, s * R + c * L
    ct, st = np.cos(th), np.sin(th) * sign; R, L = ct * R + 1j * st * L, ct * L + 1j * st * R
    return c * R - s * L, s * R + c * L


def run(R, L, mu, th, steps, cuts, track=True):
    cuts = sorted(cuts); T = np.zeros(N, int)
    for j in cuts:
        T[j:] += 1                                           # sites from j on are one step later
    wait = {j: 0j for j in cuts}; hist = []; cons = []
    for k in range(steps):
        sg = 1 - 2 * ((k + T) % 2)
        Rf, Lf = flips(R, L, mu, th, sg); Rn = np.roll(Rf, 1); Ln = np.roll(Lf, -1)
        for j in cuts:
            Rn[j] = wait[j]; wait[j] = Rf[j - 1]             # the R that crosses waits one step in the link
        sg2 = 1 - 2 * ((k + 1 + T) % 2)
        for j in cuts:                                       # the L that crosses the other way comes one step early
            _, lf = flips(Rn[j:j + 1], Ln[j:j + 1], mu, th, sg2[j:j + 1]); Ln[j - 1] = lf[0]
        R, L = Rn, Ln
        rho = np.abs(R) ** 2 + np.abs(L) ** 2
        for j in cuts:
            rho[j - 1] -= abs(L[j - 1]) ** 2
        cons.append(rho.sum() + sum(abs(v) ** 2 for v in wait.values()))
        if track:
            hist.append(np.angle((rho * np.exp(2j * np.pi * x / N)).sum()))
    return R, L, np.array(cons), np.array(hist)


def step_k(k, mu, th, sign):
    c, s = np.cos(mu / 2), np.sin(mu / 2); Fm = np.array([[c, -s], [s, c]]); Gd = np.array([[np.cos(th), 1j * sign * np.sin(th)], [1j * sign * np.sin(th), np.cos(th)]])
    return np.diag([np.exp(-1j * k), np.exp(1j * k)]) @ Fm @ Gd @ Fm


def law(p, mu, th):
    return np.arcsin(np.cos(th) * np.sin(np.arccos(np.cos(mu) * np.cos(p))))


def packet(p, mu, th, width=12.0):
    env = np.exp(-((x - N // 2) ** 2) / (4 * width ** 2)); k = 2 * np.pi * np.fft.fftfreq(N); pk = np.fft.fft(env * np.exp(1j * p * x)); Rk = np.zeros(N, complex); Lk = np.zeros(N, complex); ws = np.abs(pk) ** 2
    for n in range(N):
        if ws[n] < 1e-14 * ws.max():
            continue
        T2 = step_k(k[n], mu, th, -1) @ step_k(k[n], mu, th, 1); ev, vec = np.linalg.eig(T2); E = law(k[n], mu, th)
        j = np.argmin(np.abs(np.angle(ev * np.exp(2j * E)))); v = vec[:, j]; v = v * np.exp(-1j * np.angle(v[np.argmax(np.abs(v))])); Rk[n], Lk[n] = pk[n] * v
    R = np.fft.ifft(Rk); L = np.fft.ifft(Lk); nrm = np.sqrt((np.abs(R) ** 2 + np.abs(L) ** 2).sum())
    speed = float((ws * np.gradient(law(k, mu, th), k[1] - k[0])[np.argsort(np.argsort(k))] if False else 0).sum()) if False else None
    return R / nrm, L / nrm


def lap(p, mu, th, cuts):
    R, L = packet(p, mu, th); h = 1e-5; v = (law(p + h, mu, th) - law(p - h, mu, th)) / (2 * h)
    _, _, cons, a = run(R, L, mu, th, int(1.25 * N / abs(v)), cuts); a = np.unwrap(a); a -= a[0]
    # the dwell makes the centre wobble from step to step: use even steps only
    ae = a[1::2]; te = np.arange(1, len(a), 2) + 1; sgn = np.sign(ae[-1]); i = np.argmax(sgn * ae >= 2 * np.pi)
    return te[i - 1] + (sgn * 2 * np.pi - ae[i - 1]) / (ae[i] - ae[i - 1]) * (te[i] - te[i - 1]), np.ptp(cons[4:]) / cons[4]


th = 0.45; cuts = [50, 150, 250, 350]
rng = np.random.default_rng(47); R0 = rng.standard_normal(N) + 1j * rng.standard_normal(N); L0 = rng.standard_normal(N) + 1j * rng.standard_normal(N)
_, _, cons, _ = run(R0, L0, 0.3, th, 2000, cuts, False); OUT["F1"] = float(np.ptp(cons[4:]) / cons[4])
print("F1: the kept sum, random start, 2000 steps, four links: swing %.1e of its size" % OUT["F1"])
rows = {}
for mu in (0.0, 0.3):
    for p in (0.3, -0.3):
        t0, _ = lap(p, mu, th, []); t1, _ = lap(p, mu, th, cuts); v0 = N / t0; v1 = N / t1
        rows[f"mu{mu} p{p}"] = (float(t0), float(t1), float(t1 - t0), float(v1 - v0))
        print("F2: mass %.1f, going %s: lap %.2f steps plain, %.2f with four links: %+.3f steps; speed %.4f -> %.4f (change %+.5f; -+ speed^2 x a = %.5f)" %
              (mu, "+" if p > 0 else "-", t0, t1, t1 - t0, abs(v0), abs(v1), abs(v1) - abs(v0), v0 * v0 * 0.01))
OUT["F2"] = rows
print("F3: the body's own tilt p/E against its speed (adopted step, from the law)")
for mu, thh in ((0.3, 0.0), (0.3, 0.45), (0.05, 0.45), (1.0, 0.0)):
    out = []
    for p in (0.05, 0.2, 0.5):
        h = 1e-6; out.append((p / law(p, mu, thh), (law(p + h, mu, thh) - law(p - h, mu, thh)) / (2 * h)))
    print("   mass %.2f, dwell %.2f: p = 0.05, 0.2, 0.5: tilt / speed  " % (mu, thh) + "  ".join("%.4f / %.4f" % o for o in out))
U = np.array([1e-3, 1e-2, 0.05]); c = (1 - U / 2) / (1 + U / 2) ** 3
print("   1 - c^2 with paper I's clock and ruler, over 4U, at U = 0.001, 0.01, 0.05: " + " ".join("%.4f" % v for v in (1 - c * c) / (4 * U)))
json.dump(OUT, open(os.path.join(HERE, "res_fresnel.json"), "w"), indent=1)
