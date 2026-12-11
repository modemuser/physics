"""Run 1063: the quaternion step of run 1041 joined to its own field (see lab_notes.md). usage: joined1063.py [background]"""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); R41 = os.path.join(HERE, "..", "run1041")
bg = float(sys.argv[1]) if len(sys.argv) > 1 else 0.02
base = open(os.path.join(R41, "lattice1041.py")).read().split("rng = np.random.default_rng(41)")[0]
exec(base.replace("N = 32; m = 0.3", "N = 64; m = 0.3"))
g, T, width = 0.3, 80, 5.0; sigma = float(sys.argv[2]) if len(sys.argv) > 2 else 0.0
KX = 2 * np.pi * np.fft.fftfreq(N)[:, None, None]

def D(f):
    return np.real(np.fft.ifftn(1j * KX * np.fft.fftn(f)))

def avg8(U):
    return sum(np.roll(U, shift=(e[0], e[1], e[2]), axis=(0, 1, 2)) for e in STEPS) / 8

def body_momentum(phi):
    a = (np.abs(np.fft.fftn(phi, axes=(1, 2, 3))) ** 2).sum(axis=0)
    return float((KX * a).sum() / a.sum())

def rough(f, axes=None):
    a = np.abs(np.fft.fftn(f, axes=axes)) ** 2 if axes else np.abs(np.fft.fftn(f - f.mean())) ** 2
    if axes:
        a = a.sum(axis=0)
    kk = 2 * np.pi * np.fft.fftfreq(N); K = np.maximum(np.maximum(np.abs(kk)[:, None, None], np.abs(kk)[None, :, None]), np.abs(kk)[None, None, :])
    return float(a[K > np.pi / 2].sum() / a.sum())

KK2 = (2 * np.pi * np.fft.fftfreq(N)) ** 2; G = np.exp(-0.5 * sigma ** 2 * (KK2[:, None, None] + KK2[None, :, None] + KK2[None, None, :]))
C = lambda f: np.real(np.fft.ifftn(G * np.fft.fftn(f))) if sigma > 0 else f
phi, wts, _ = packet(bg, width)
x = np.arange(N); d = lambda c: (x - c + N // 2) % N - N // 2
X, Y, Z = np.meshgrid(d(8), d(0), d(0), indexing="ij")
U0 = bg * (1 + 0.5 * np.exp(-(X ** 2 + Y ** 2 + Z ** 2) / (2 * 6.0 ** 2)))
Uold = U0.copy(); Ucur = U0.copy(); rec = []
P_start = body_momentum(phi)
for t in range(T):
    phi, s = step(phi, C(Ucur), want_amounts=True); s = C(s)
    Unew = 2 * avg8(Ucur) - Uold + 2 * g * s
    Pf = -float((Unew * D(Ucur)).sum()) / (2 * g); Pb = body_momentum(phi)
    rec.append((t, Pb, Pf, Pb + Pf, float(s.sum()), float(-s[s < 0].sum() / s.sum()), rough(Unew), rough(phi, axes=(1, 2, 3)), float(Unew.min())))
    Uold, Ucur = Ucur, Unew
    if t % 20 == 19:
        print("step %2d: body %+.6e field %+.6e total %+.12e; written %.5f; negative share %.2e; rough field %.1e amplitudes %.1e" % (t, Pb, Pf, Pb + Pf, rec[-1][4], rec[-1][5], rec[-1][6], rec[-1][7]), flush=True)
rec = np.array(rec); moved = np.abs(rec[:, 1] - P_start).max(); drift = np.abs(rec[:, 3] - rec[0, 3]).max() / moved
alt = np.abs(np.diff(rec[20:, 4])).max() / rec[20:, 4].mean()
print("sigma %g, " % sigma + "background %g: momentum the body gains at most %.4e; total changes by at most %.2e of it" % (bg, moved, drift))
print("   written per step between %.5f and %.5f (after step 20); largest change from one step to the next %.2e of the mean" % (rec[20:, 4].min(), rec[20:, 4].max(), alt))
print("   negative share: mean %.3e, largest %.3e; least field value %.5f; weight of the packet in the mode k = 0: %.2f" % (rec[:, 5].mean(), rec[:, 5].max(), rec[:, 8].min(), wts[0, 0, 0]))
json.dump(dict(bg=bg, moved=float(moved), drift=float(drift), alt=float(alt), rec=rec.tolist()), open(os.path.join(HERE, f"res_coarse_{sigma:g}.json"), "w"))
