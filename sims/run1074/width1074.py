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

def body(width):
    R, L = A.packet1(m, U0, 0.0, n // 2, n, width)
    V0 = np.full(n, U0); R1, L1 = A.step1(R, L, V0, m, +1)
    PK = 2 * np.pi * np.fft.fftfreq(n); ph = np.exp(1j * A.E1(PK, m, U0))
    R1 = np.fft.ifft(ph * np.fft.fft(R1)); L1 = np.fft.ifft(ph * np.fft.fft(L1))
    ev = (np.arange(n) % 2 == 0); R = np.where(ev, R, R1); L = np.where(ev, L, L1)
    nrm = math.sqrt(float((abs(R) ** 2 + abs(L) ** 2).sum())); return R / nrm, L / nrm

g = 3e-7
for width in (40.0, 20.0, 10.0):
    R, L = body(width); bump = 0.5 * U0 * np.exp(-(x - 200) ** 2 / (2 * 60.0 ** 2)); Uold = U0 + bump; Ucur = Uold.copy(); rec = []; prev = None
    for t in range(T):
        R1, L1, s = stepT(R, L, C(Ucur)); w = C(s)
        Unew = 2 * Av(Ucur) - Uold + 2 * g * w
        ov = np.vdot(R, R1) + np.vdot(L, L1); p1 = -math.atan2(ov.imag, ov.real)
        p2 = float("nan")
        if prev is not None:
            o2 = np.vdot(prev[0], R1) + np.vdot(prev[1], L1); p2 = -math.atan2(o2.imag, o2.real)
        Ef = float((Unew ** 2 + Ucur ** 2 - 2 * Unew * Av(Ucur)).sum()) / (4 * g)
        rec.append((t, p1, p2, Ef, float((w * (Unew - Ucur)).sum())))
        prev = (R, L); R, L, Uold, Ucur = R1, L1, Ucur, Unew
    rec = np.array(rec)
    # the two-step overlap spans steps t-1..t+1; pair it with the mean of the two one-step phases around step t
    p1m = 0.5 * (rec[1:, 1] + rec[:-1, 1]); better = (8 * p1m - rec[1:, 2]) / 6
    Efm = 0.5 * (rec[1:, 3] + rec[:-1, 3]); am = 0.5 * (rec[1:, 4] + rec[:-1, 4])
    late = slice(5, None)
    one = (p1m + Efm - am / 2)[late]; two = (better + Efm - am / 2)[late]; dEb = np.abs(p1m[late] - p1m[5]).max()
    d1 = np.abs(one - one[0]).max(); d2 = np.abs(two - two[0]).max()
    RES[str(width)] = dict(dEb=float(dEb), one=float(d1), two=float(d2), offset=float((better - p1m)[late].mean()))
    print("width %2.0f (mass x width %.0f): body's energy changes by %.3e; total with the one-step reading changes by %.3e (%.2e of that), with the two-step reading %.3e (%.2e); the two readings differ by %.3e on average" % (width, m * width, dEb, d1, d1 / dEb, d2, d2 / dEb, RES[str(width)]["offset"]))
    print("   one-step, total minus start at steps 500, 1000, 2000, 2990: " + " ".join("%+.2e" % (one[i] - one[0]) for i in (495, 995, 1995, 2985)) + ";  two-step: " + " ".join("%+.2e" % (two[i] - two[0]) for i in (495, 995, 1995, 2985)), flush=True)
json.dump(RES, open(os.path.join(HERE, "res_width.json"), "w"), indent=1)
