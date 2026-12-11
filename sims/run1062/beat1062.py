"""Run 1062: momentum of body plus field for four ways of reading and writing (see lab_notes.md)."""
import json, math, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
N, WIDTH, g = 16384, 300.0, 1e-4
PK = 2 * np.pi * np.fft.fftfreq(N); c0 = math.cos(0.05); t_end = 2400

def angles(U, m, sg):
    u = U / 2; psi = 1 + u
    ratio = np.minimum(c0 * (1 - u) / psi ** 3, 1.0)
    dthr = -(c0 * (u - 2) / psi ** 4) / np.sqrt(1 - ratio ** 2)
    return m * (1 - u) / psi + sg * np.arccos(ratio), -m / psi ** 2 + sg * dthr

def step(R, L, th):
    c, s = np.cos(th), np.sin(th)
    return np.roll(c * R - 1j * s * L, 1), np.roll(-1j * s * R + c * L, -1)

def W1(p, th):
    c, s = math.cos(th), math.sin(th)
    return np.array([[np.exp(-1j * p) * c, -1j * np.exp(-1j * p) * s], [-1j * np.exp(1j * p) * s, np.exp(1j * p) * c]])

def packet(mu, theta, p0, centre):
    env = np.exp(-0.5 * ((((PK - p0 + np.pi) % (2 * np.pi)) - np.pi) * WIDTH) ** 2)
    R = np.zeros(N, complex); L = np.zeros(N, complex)
    for i in np.nonzero(env > 1e-14)[0]:
        p = PK[i]
        w, v = np.linalg.eig(W1(p, mu - theta) @ W1(p, mu + theta)); k = int(np.argmin(np.angle(w)))
        j = 0 if abs(v[0, k]) > 1e-9 else 1
        u = v[:, k] / (v[j, k] / abs(v[j, k])); ph = np.exp(-1j * p * centre)
        R[i] = env[i] * u[0] * ph; L[i] = env[i] * u[1] * ph
    R = np.fft.ifft(R); L = np.fft.ifft(L); n = math.sqrt(float((abs(R) ** 2 + abs(L) ** 2).sum()))
    return R / n, L / n

def momentum(R, L):
    a = np.abs(np.fft.fft(R)) ** 2 + np.abs(np.fft.fft(L)) ** 2
    return float((PK * a).sum() / a.sum())

def D(f):
    return np.real(np.fft.ifft(1j * PK * np.fft.fft(f)))

OUT = {}
for rule in ("step", "beat", "beat_read", "pair"):
    specs = [(0.0, 0.1, N // 2 - 1000), (0.2, 0.0, N // 2)]; th0 = math.acos(c0)
    bodies = [list(packet(m, th0, p0, x)) + [m] for m, p0, x in specs]
    Uold = np.zeros(N); Ucur = Uold.copy(); rec = []; prev = [None, None]; held = np.zeros(N); negs = []; tots = []
    P0 = [momentum(b[0], b[1]) for b in bodies]
    for t in range(t_end + 1):
        sg = 1 if t % 2 == 0 else -1
        if rule == "beat_read":
            if sg == 1:
                Uread = Ucur
            src_field = Uread
        else:
            src_field = Ucur
        s = np.zeros(N); new = []
        for i, (R, L, m) in enumerate(bodies):
            th, dth = angles(src_field, m, sg); ov = 2 * np.real(np.conj(R) * L)
            if rule == "pair":
                _, dth_other = angles(Ucur, m, -sg); po = ov if prev[i] is None else prev[i]
                s += -0.5 * (dth * ov + dth_other * po)
            else:
                s += -dth * ov
            prev[i] = ov; new.append(list(step(R, L, th)) + [m])
        bodies = new
        if rule in ("step", "pair"):
            Unew = np.roll(Ucur, 1) + np.roll(Ucur, -1) - Uold + 2 * g * s
            Pf = -float((Unew * D(Ucur)).sum()) / (2 * g); Uold, Ucur = Ucur, Unew; done = True; written = s
        elif rule == "beat":
            if sg == 1:
                held = s; src = np.zeros(N); done = False
            else:
                src = held + s; done = True; written = src
            Unew = np.roll(Ucur, 1) + np.roll(Ucur, -1) - Uold + 2 * g * src
            Pf = -float((Unew * D(Ucur)).sum()) / (2 * g); Uold, Ucur = Ucur, Unew
        else:                                   # beat_read: both field steps are taken after the body's two steps
            if sg == 1:
                held = s; done = False
            else:
                src = held + s; written = src
                U1 = np.roll(Uread, 1) + np.roll(Uread, -1) - Uold + 2 * g * src
                U2 = np.roll(U1, 1) + np.roll(U1, -1) - Uread
                Pf = -float((U2 * D(U1)).sum()) / (2 * g); Uold, Ucur = U1, U2; done = True
        if done:
            Pb = [momentum(b[0], b[1]) for b in bodies]
            rec.append((t, Pb[0], Pb[1], Pb[0] + Pb[1] + Pf))
            if t > 800 and t < 1600:
                T = written.sum(); negs.append(float(-written[written < 0].sum() / T) if T > 0 else float("nan")); tots.append(float(T))
    rec = np.array(rec)
    moved = max(np.abs(rec[:, 1] - P0[0]).max(), np.abs(rec[:, 2] - P0[1]).max())
    drift = np.abs(rec[:, 3] - rec[0, 3]).max() / moved
    OUT[rule] = dict(moved=float(moved), drift=float(drift), P1_end=float(rec[-1, 1]), P2_end=float(rec[-1, 2]), neg=float(np.nanmean(negs)), total=float(np.mean(tots)))
    print("%-9s momentum moved %.5e; total changes by at most %.2e of it; bodies at the end %.6f %.6f; negative share of what is written %.3e (written per record %.4f)"
          % (rule, moved, drift, rec[-1, 1], rec[-1, 2], OUT[rule]["neg"], OUT[rule]["total"]), flush=True)
json.dump(OUT, open(os.path.join(HERE, "res_beat.json"), "w"), indent=1)
