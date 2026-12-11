"""Runs 988-989: follow-ups to 984 and 986.
  988 clump  does a ball of matter settle? M(t) for several switch-on times and c2
  989 hop    one-cell matter that jumps, read through the kernel (avgL twice); and matter that slides (k shared
             linearly between two neighbouring cells)
usage: follow988.py what    (what = clump | hop)"""
import sys, os, json, math, time
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run981"))
from wave981 import avgL
N, T = 192, 90
here = os.path.dirname(os.path.abspath(__file__)); what = sys.argv[1]; OUT = {}; LINES = []
def say(s):
    print(s, flush=True); LINES.append(s)
    open(os.path.join(here, f"dashboard_{what}.html"), "w").write("<meta http-equiv='refresh' content='5'><body style='font-family:monospace;margin:2em'><pre>" + "\n".join(LINES) + "</pre></body>")
def rampf(n, tr): return 1.0 if n >= tr else float(np.sin(0.5 * np.pi * n / tr) ** 2)
def sim(c2, tr, matter):
    tau = np.ones((N, N, N)); old = tau.copy(); Qt = []
    for n in range(T):
        A = avgL(tau); new = 2 * tau - old + c2 * (A - tau); a = rampf(n, tr); q = 0.0
        for idx, kv in matter(n):
            new[idx] -= c2 * a * kv * A[idx]; q += float((2 * a * kv * A[idx]).sum())
        Qt.append(q); old, tau = tau, new
    return tau, Qt
if what == "clump":
    def ball(R):
        a = np.arange(-R, R + 1); X, Y, Z = np.meshgrid(a, a, a, indexing="ij"); m = X * X + Y * Y + Z * Z <= R * R
        return (X[m] % N, Y[m] % N, Z[m] % N)
    for R, k, Mref in ((4, 0.5, 6.614), (4, 0.99, 7.064), (6, 0.5, 10.821)):
        idx = ball(R); kv = np.full(len(idx[0]), k)
        for c2, tr in ((4.0, 24), (4.0, 60), (3.9, 24), (3.9, 60), (3.0, 24)):
            tau, Qt = sim(c2, tr, lambda n: [(idx, kv)])
            Ms = [Qt[i] / math.pi / Mref for i in (59, 65, 71, 77, 83, 89)]
            OUT[f"R{R}_k{k}_c{c2}_ramp{tr}"] = dict(M_over_static=Ms, tau_min=float(tau.min()), tau_max=float(tau.max()))
            say(f"988 ball R={R} k={k} c2={c2} ramp={tr}: M/M_static at t=60,66,...,90: " + " ".join(f"{m:8.4f}" for m in Ms) + f"   tau in [{tau.min():.3f}, {tau.max():.3f}]")
else:
    pt = lambda c: (np.array([c % N]), np.array([0]), np.array([0]))
    for mode in ("jump", "slide"):
        for c2 in (4.0, 3.99, 3.9):
            v = 0.3; xf = int(round(v * T / 2)); x0 = xf - v * T
            def matter(n):
                x = x0 + v * n
                if mode == "jump":
                    return [(pt(int(round(x))), np.array([0.5]))]
                f = x - math.floor(x); i = int(math.floor(x))
                return [(pt(i), np.array([0.5 * (1 - f)])), (pt(i + 1), np.array([0.5 * f]))]
            tau, Qt = sim(c2, 24, matter)
            U = 2 - 2 * tau; F = avgL(avgL(U)); Qm = float(np.mean(Qt[-20:])); M = Qm / math.pi
            rows = [dict(d=d, raw=[float(d * U[(xf + d) % N, 0, 0] / M), float(d * U[(xf - d) % N, 0, 0] / M), float(d * U[xf % N, d, 0] / M)],
                         filt=[float(d * F[(xf + d) % N, 0, 0] / M), float(d * F[(xf - d) % N, 0, 0] / M), float(d * F[xf % N, d, 0] / M)]) for d in (12, 16, 24)]
            OUT[f"{mode}_c{c2}"] = dict(Q_min=min(Qt[-20:]), Q_max=max(Qt[-20:]), Q_mean=Qm, rows=rows, tau_min=float(tau.min()), tau_max=float(tau.max()))
            say(f"989 {mode} c2={c2} v=0.3: Q last 20 ticks {min(Qt[-20:]):.4f}..{max(Qt[-20:]):.4f}; tau in [{tau.min():.2f}, {tau.max():.2f}]")
            for r in rows:
                say(f"      d={r['d']}: raw ahead/behind/side {r['raw'][0]:9.3f} {r['raw'][1]:9.3f} {r['raw'][2]:9.3f}   through the kernel {r['filt'][0]:7.4f} {r['filt'][1]:7.4f} {r['filt'][2]:7.4f}   (wave: 1, 1, 1.0483)")
json.dump(OUT, open(os.path.join(here, f"res_follow_{what}.json"), "w"), indent=1)
say("done")
