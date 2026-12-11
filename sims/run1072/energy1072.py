"""Run 1072: body energy plus field energy for the body on both sublattices joined to its field (see lab_notes.md)."""
import os, sys, json, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
sys.argv = [sys.argv[0]]
import adopted1023 as A
n, m, U0, T, width = 8192, 0.2, 0.002, 3000, 40.0; x = np.arange(n) - n // 2
sgf = np.where(np.arange(n) % 2 == 0, 1.0, -1.0); RES = {}
C = lambda f: f / 2 + (np.roll(f, 1) + np.roll(f, -1)) / 4
Av = lambda f: (np.roll(f, 1) + np.roll(f, -1)) / 2

def stepT(R, L, V):
    u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(A.cl(V), 1.0); sn = np.sqrt(1 - c * c)
    o1 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    od = 2 * np.imag(np.conj(R) * L); R, L = A.flip_y(R, L, sgf * np.arccos(c))
    o2 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    return np.roll(R, 1), np.roll(L, -1), -m * (1 + u) * (o1 + o2) / 2 + sgf * A.dcl(V) * od / sn

def body():
    R, L = A.packet1(m, U0, 0.0, n // 2, n, width)                       # a state of the pair of old steps, + first
    V0 = np.full(n, U0); R1, L1 = A.step1(R, L, V0, m, +1)               # one old step on: lands on the other sublattice
    PK = 2 * np.pi * np.fft.fftfreq(n); ph = np.exp(1j * A.E1(PK, m, U0))
    R1 = np.fft.ifft(ph * np.fft.fft(R1)); L1 = np.fft.ifft(ph * np.fft.fft(L1))
    ev = (np.arange(n) % 2 == 0); R = np.where(ev, R, R1); L = np.where(ev, L, L1)
    nrm = math.sqrt(float((abs(R) ** 2 + abs(L) ** 2).sum())); return R / nrm, L / nrm

for g in (1e-6, 3e-7, 1e-7):
    R, L = body(); bump = 0.5 * U0 * np.exp(-(x - 200) ** 2 / (2 * 60.0 ** 2)); Uold = U0 + bump; Ucur = Uold.copy(); rec = []
    for t in range(T):
        R1, L1, s = stepT(R, L, C(Ucur)); w = C(s)
        Unew = 2 * Av(Ucur) - Uold + 2 * g * w
        ov = np.vdot(R, R1) + np.vdot(L, L1)
        Ef = float((Unew ** 2 + Ucur ** 2 - 2 * Unew * Av(Ucur)).sum()) / (4 * g)
        rec.append((t, -ov.imag, -math.atan2(ov.imag, ov.real), Ef, float(w.sum()), float(-w[w < 0].sum() / abs(w.sum()))))
        R, L, Uold, Ucur = R1, L1, Ucur, Unew
    rec = np.array(rec); late = slice(5, None)
    dEb = np.abs(rec[late, 1] - rec[5, 1]).max(); tot1 = rec[late, 1] + rec[late, 3]; tot2 = rec[late, 2] + rec[late, 3]
    d1 = np.abs(tot1 - tot1[0]).max(); d2 = np.abs(tot2 - tot2[0]).max(); dEf = np.abs(rec[late, 3] - rec[5, 3]).max()
    RES[str(g)] = dict(dEb=float(dEb), dEf=float(dEf), drift_im=float(d1), drift_arg=float(d2), neg=float(rec[:, 5].mean()))
    print("g %g: body energy %.6f, changes by at most %.3e; field energy changes by at most %.3e" % (g, rec[5, 1], dEb, dEf))
    print("   body (Im form) + field changes by at most %.3e = %.2e of the body's change; with the arg form %.3e = %.2e" % (d1, d1 / dEb, d2, d2 / dEb))
    print("   arg form: total at the same steps minus its start: " + " ".join("%+.2e" % (tot2[i] - tot2[0]) for i in (0, 745, 1495, 2245, 2994)) + "; body change over field change: Im form %.5f, arg form %.5f (cos of the phase: %.5f)" % (-(rec[-1, 1] - rec[5, 1]) / (rec[-1, 3] - rec[5, 3]), -(rec[-1, 2] - rec[5, 2]) / (rec[-1, 3] - rec[5, 3]), math.cos(rec[5, 2])))
    print("   total at steps 5, 750, 1500, 2250, 2999 minus its start: " + " ".join("%+.2e" % (tot1[i] - tot1[0]) for i in (0, 745, 1495, 2245, 2994)) + "; negative share of what is written %.1e" % rec[:, 5].mean(), flush=True)
json.dump(RES, open(os.path.join(HERE, "res_energy.json"), "w"), indent=1)
