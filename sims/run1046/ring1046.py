"""Run 1046: a ring whose step count does not close (see lab_notes.md)."""
import json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
N = 400


def run(R, L, mu, steps, cut, track=False):
    """the plain walk on a ring; with `cut`, the link from N-1 to 0 delays an R by one step and brings an L one step early"""
    c, s = np.cos(mu), np.sin(mu); wait = 0.0 + 0j; hist = []; x = np.arange(N); cons = []
    for k in range(steps):
        Rf = c * R - s * L; Lf = s * R + c * L                 # the flip at every site
        Rn = np.roll(Rf, 1); Ln = np.roll(Lf, -1)               # the move: R to x+1, L to x-1
        if cut:
            Rn[0] = wait; wait = Rf[N - 1]                      # the R that crosses waits one step in the link
            Lf0_next = s * Rn[0] + c * Ln[0]                    # what site 0 sends back at the next step, taken now
            Ln[N - 1] = Lf0_next
        R, L = Rn, Ln
        if track:
            rho = np.abs(R) ** 2 + np.abs(L) ** 2
            if cut:
                rho = rho.copy(); rho[N - 1] -= abs(L[N - 1]) ** 2
            hist.append(np.angle((rho * np.exp(2j * np.pi * x / N)).sum()))
        cons.append((np.abs(R) ** 2 + np.abs(L) ** 2).sum() + (abs(wait) ** 2 - abs(L[N - 1]) ** 2 if cut else 0.0))
    return R, L, np.array(cons), np.array(hist)


x = np.arange(N); env = np.exp(-((x - N // 2) ** 2) / (4 * 12.0 ** 2)); env /= np.sqrt((env ** 2).sum())
# H1
rng = np.random.default_rng(46); R0 = rng.standard_normal(N) + 1j * rng.standard_normal(N); L0 = rng.standard_normal(N) + 1j * rng.standard_normal(N)
_, _, cons, _ = run(R0, L0, 0.3, 2000, True)
OUT["H1"] = float(np.ptp(cons[2:]) / cons[2]); print("H1: the kept sum over 2000 steps, random start, mass 0.3: swing %.1e of its size" % OUT["H1"])
# H2
res = {}
for name, (R, L) in (("R", (env * np.exp(0.6j * x), 0 * env)), ("L", (0 * env, env * np.exp(-0.6j * x)))):
    for cut in (False, True):
        best = None
        for T in (N - 1, N, N + 1):
            Rt, Lt, _, _ = run(R + 0j, L + 0j, 0.0, T, cut); d = max(np.abs(Rt - R).max(), np.abs(Lt - L).max())
            if best is None or d < best[1]:
                best = (T, d)
        res[f"{name} cut={cut}"] = best; print("H2: light, a packet of %s, %s: back in its place after %d steps (difference of shape %.1e)" % (name, "special link" if cut else "plain ring", *best))
OUT["H2"] = {k: (int(v[0]), float(v[1])) for k, v in res.items()}
# H3
print("H3: matter, time for the centre to go once round")


def lap(mu, p, cut):
    c, s = np.cos(mu), np.sin(mu)
    # a packet of the positive-phase waves at momentum p: at each k the eigenvector of the step
    k = 2 * np.pi * np.fft.fftfreq(N); psi_k = np.fft.fft(env * np.exp(1j * p * x)); Rk = np.zeros(N, complex); Lk = np.zeros(N, complex)
    for n in range(N):
        M = np.array([[np.exp(-1j * k[n]) * c, -np.exp(-1j * k[n]) * s], [np.exp(1j * k[n]) * s, np.exp(1j * k[n]) * c]])
        ev, vec = np.linalg.eig(M); j = np.argmin(np.angle(ev)) if True else 0      # the wave with phase e^{-iE}, E > 0
        v = vec[:, j] * np.exp(-1j * np.angle(vec[np.argmax(np.abs(vec[:, j])), j])); Rk[n], Lk[n] = psi_k[n] * v
    R = np.fft.ifft(Rk); L = np.fft.ifft(Lk); nrm = np.sqrt((np.abs(R) ** 2 + np.abs(L) ** 2).sum()); R /= nrm; L /= nrm
    T = int(3.2 * N / max(abs(np.sin(p)) / np.sqrt(np.sin(mu) ** 2 + np.sin(p) ** 2 * np.cos(mu) ** 2), 0.05)) if mu > 0 else 3 * N
    _, _, _, th = run(R, L, mu, T, cut, True); th = np.unwrap(th); th -= th[0]; sgn = np.sign(th[-1]); target = sgn * 2 * np.pi
    i = np.argmax(sgn * th >= 2 * np.pi); return (i - 1) + (target - th[i - 1]) / (th[i] - th[i - 1]) + 1, sgn


rows = {}
for mu in (0.1, 0.3):
    for p in (0.6, -0.6):
        t0, s0 = lap(mu, p, False); t1, s1 = lap(mu, p, True)
        rows[f"mu{mu} p{p}"] = (float(t0), float(t1), float(t1 - t0))
        print("   mass %.1f, going %s: plain ring %.2f steps, with the special link %.2f: difference %+.3f" % (mu, "+" if s0 > 0 else "-", t0, t1, t1 - t0))
OUT["H3"] = rows
json.dump(OUT, open(os.path.join(HERE, "res_ring.json"), "w"), indent=1)
