"""Run 1075: energy of body and field with the body's energy taken from the step itself (see lab_notes.md)."""
import os, sys, json, math, time
import numpy as np
import scipy.linalg as sl
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
sys_case = sys.argv[1]; sys.argv = [sys.argv[0]]
import adopted1023 as A
n, m, U0, T, width, g = 256, 0.2, 0.002, 200, 20.0, 3e-7      # first try: 384 sites, 300 steps, both cases in one job: cut off by the ten-minute limit
CASE = sys_case; x = np.arange(n) - n // 2
sgf = np.where(np.arange(n) % 2 == 0, 1.0, -1.0); RES = {}
C = lambda f: f / 2 + (np.roll(f, 1, axis=0) + np.roll(f, -1, axis=0)) / 4
Av = lambda f: (np.roll(f, 1) + np.roll(f, -1)) / 2

def stepT(R, L, V, amounts=True):
    """R, L may be (n,) or (n, k): the sites are the first axis"""
    ex = (lambda q: q[:, None]) if R.ndim == 2 else (lambda q: q)
    u = V / 2; mu = ex(m * (1 + u) ** 2); c = np.minimum(A.cl(V), 1.0); sn = np.sqrt(1 - c * c); th = ex(sgf * np.arccos(c))
    s = None
    if amounts:
        o1 = 2 * np.real(np.conj(R) * L)
    R, L = A.flip_x(R, L, mu / 2)
    if amounts:
        od = 2 * np.imag(np.conj(R) * L)
    R, L = A.flip_y(R, L, th)
    if amounts:
        o2 = 2 * np.real(np.conj(R) * L)
    R, L = A.flip_x(R, L, mu / 2)
    if amounts:
        s = -m * (1 + u) * (o1 + o2) / 2 + sgf * A.dcl(V) * od / sn
    return np.roll(R, 1, axis=0), np.roll(L, -1, axis=0), s

I2 = np.eye(2 * n, dtype=complex)
def energy(R, L, V):
    """<psi| i log T(V) |psi> with T as a matrix"""
    Rb, Lb, _ = stepT(I2[:n], I2[n:], V, False); Tm = np.vstack([Rb, Lb])
    Tri, Q = sl.schur(Tm, output="complex"); lam = np.diag(Tri); E = -np.angle(lam * lam) / 2; c = Q.conj().T @ np.concatenate([R, L])      # from two ticks: the same for lambda and -lambda
    wgt = np.abs(c) ** 2
    return float((wgt * E).sum()), float(wgt[E < 0].sum()), float(np.abs(Tri - np.diag(np.diag(Tri))).max())

def body():
    R, L = A.packet1(m, U0, 0.0, n // 2, n, width); V0 = np.full(n, U0); R1, L1 = A.step1(R, L, V0, m, +1)
    PK = 2 * np.pi * np.fft.fftfreq(n); ph = np.exp(1j * A.E1(PK, m, U0))
    R1 = np.fft.ifft(ph * np.fft.fft(R1)); L1 = np.fft.ifft(ph * np.fft.fft(L1))
    ev = (np.arange(n) % 2 == 0); R = np.where(ev, R, R1); L = np.where(ev, L, L1)
    nrm = math.sqrt(float((abs(R) ** 2 + abs(L) ** 2).sum())); return R / nrm, L / nrm

for name, bw in [c for c in (("slow", 30.0), ("fast", 10.0)) if c[0] == CASE]:
    t0 = time.time(); R, L = body(); bump = 0.5 * U0 * np.exp(-(x - 60) ** 2 / (2 * bw ** 2)); Uold = U0 + bump; Ucur = Uold.copy(); rec = []
    for t in range(T):
        V = C(Ucur); eps, other, offd = energy(R, L, V)
        R1, L1, s = stepT(R, L, V); w = C(s)
        Unew = 2 * Av(Ucur) - Uold + 2 * g * w
        ov = np.vdot(R, R1) + np.vdot(L, L1)
        Ef = float((Unew ** 2 + Ucur ** 2 - 2 * Unew * Av(Ucur)).sum()) / (4 * g)
        rec.append((t, eps, -math.atan2(ov.imag, ov.real), Ef, float((w * (Unew - Ucur)).sum()), float((w * (Ucur - Uold)).sum()), other, offd))
        R, L, Uold, Ucur = R1, L1, Ucur, Unew
    rec = np.array(rec); eps = rec[:, 1]; p1 = rec[:, 2]; Ef = rec[:, 3]; a = rec[:, 4]; b = rec[:, 5]
    tot_exact = eps + Ef - a / 2; tot_read = p1 + Ef - a / 2
    r = (eps[1:] - eps[:-1]) + (a[:-1] + b[1:]) / 2; cum = np.cumsum(r)
    late = slice(2, None); dE = np.abs(eps[late] - eps[2]).max()
    dx = np.abs(tot_exact[late] - tot_exact[2]).max(); dr = np.abs(tot_read[late] - tot_read[2]).max()
    RES[name] = dict(dE=float(dE), exact=float(dx), read=float(dr), other=float(rec[:, 6].max()), offdiag=float(rec[:, 7].max()), r_max=float(np.abs(r).max()), cum_end=float(cum[-1]), cum_max=float(np.abs(cum).max()))
    print("%s bump (width %g): body's energy %.8f, changes by at most %.3e  (%.0f s; weight at negative energy at most %.1e; the step is diagonal to %.1e)" % (name, bw, eps[2], dE, time.time() - t0, rec[:, 6].max(), rec[:, 7].max()))
    print("   total with the energy from the step: changes by at most %.3e (%.2e of that); with the overlap reading %.3e (%.2e)" % (dx, dx / dE, dr, dr / dE))
    print("   the boundary term r: largest in one step %.2e; its sum at steps 30, 60, 90, 120, 160, 199: " % np.abs(r).max() + " ".join("%+.2e" % cum[i] for i in (29, 59, 89, 119, 159, 198)))
    print("   total (from the step) minus its start at the same steps: " + " ".join("%+.2e" % (tot_exact[i] - tot_exact[2]) for i in (30, 60, 90, 120, 160, 199)))
    print("   overlap reading minus the energy from the step, at the same steps: " + " ".join("%+.3e" % (p1[i] - eps[i]) for i in (30, 60, 90, 120, 160, 199)), flush=True)
json.dump(RES, open(os.path.join(HERE, f"res_exact2_{CASE}.json"), "w"), indent=1)
