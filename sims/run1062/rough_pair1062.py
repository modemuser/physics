"""Run 1062: how much of the field sits at the shortest wavelengths, for step and beat_read."""
import math, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "beat1062.py")).read().split("OUT = {}")[0])
def rough(U):
    a = np.abs(np.fft.fft(U)) ** 2; return float(a[np.abs(PK) > np.pi / 2].sum() / a.sum())
for rule in ("pair",):
    specs = [(0.0, 0.1, N // 2 - 1000), (0.2, 0.0, N // 2)]; th0 = math.acos(c0)
    bodies = [list(packet(m, th0, p0, x)) + [m] for m, p0, x in specs]; Uold = np.zeros(N); Ucur = Uold.copy(); out = []; last = None
    for beat in range(1200):
        Uread = Ucur; src = np.zeros(N)
        for sg in (1, -1):
            new = []; s = np.zeros(N)
            for (R, L, m) in bodies:
                th, dth = angles(Uread if rule == "beat_read" else Ucur, m, sg); s += -dth * 2 * np.real(np.conj(R) * L); new.append(list(step(R, L, th)) + [m])
            bodies = new
            src += s
            if rule == "step":
                Unew = np.roll(Ucur, 1) + np.roll(Ucur, -1) - Uold + 2 * g * s; Uold, Ucur = Ucur, Unew
            if rule == "pair":
                w = 0 * s if last is None else 0.5 * (s + last); last = s
                Unew = np.roll(Ucur, 1) + np.roll(Ucur, -1) - Uold + 2 * g * w; Uold, Ucur = Ucur, Unew
            if rule == "beat":
                Unew = np.roll(Ucur, 1) + np.roll(Ucur, -1) - Uold + 2 * g * (src if sg == -1 else 0 * s); Uold, Ucur = Ucur, Unew
        if rule == "beat_read":
            U1 = np.roll(Uread, 1) + np.roll(Uread, -1) - Uold + 2 * g * src; U2 = np.roll(U1, 1) + np.roll(U1, -1) - Uread; Uold, Ucur = U1, U2
        if beat in (100, 300, 600, 900, 1199):
            amp = sum(np.abs(np.fft.fft(b[0])) ** 2 + np.abs(np.fft.fft(b[1])) ** 2 for b in bodies); ra = float(amp[np.abs(PK) > np.pi / 2].sum() / amp.sum())
            out.append("beat %d: field %.1e, amplitudes %.1e" % (beat, rough(Ucur), ra))
    print(rule, "share at wavelengths under 4 sites:", "; ".join(out), flush=True)
