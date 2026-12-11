"""Run 991: do clumps settle? Long runs in a box with absorbing edges (a sponge that pulls tau back to 1 in the outer
SP cells, on both time levels). Lazy-kernel wave, matter switched on over TR ticks.
Run 992: two bodies moving together (blobs, sigma = 1, K = 0.5 each), separation 8 across or along the motion:
their shielding deficit against the same pair at rest.
usage: long991.py clump | pair"""
import sys, os, json, math
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run981"))
from wave981 import avgL, blob
here = os.path.dirname(os.path.abspath(__file__)); what = sys.argv[1]; OUT = {}; LINES = []
def say(s):
    print(s, flush=True); LINES.append(s)
    open(os.path.join(here, f"dashboard_{what}.html"), "w").write("<meta http-equiv='refresh' content='5'><body style='font-family:monospace;margin:2em'><pre>" + "\n".join(LINES) + "</pre></body>")
def rampf(n, tr): return 1.0 if n >= tr else float(np.sin(0.5 * np.pi * n / tr) ** 2)
if what == "clump":
    N, T, SP = 128, 700, 20
    a = np.arange(N); dist = np.minimum(a, N - 1 - a)           # box edges at index 0 and N-1; matter at the centre
    m1 = np.where(dist < SP, 1 - 0.15 * ((SP - dist) / SP) ** 2, 1.0)
    mask = m1[:, None, None] * m1[None, :, None] * m1[None, None, :]
    c = N // 2
    def ball(R):
        b = np.arange(-R, R + 1); X, Y, Z = np.meshgrid(b, b, b, indexing="ij"); m = X * X + Y * Y + Z * Z <= R * R
        return (X[m] + c, Y[m] + c, Z[m] + c)
    for R, k, c2, tr in ((4, 0.5, 4.0, 24), (4, 0.99, 4.0, 24), (6, 0.5, 4.0, 24), (6, 0.5, 3.9, 24), (6, 0.5, 4.0, 120), (4, 0.99, 4.0, 120)):
        idx = ball(R); tau = np.ones((N, N, N)); old = tau.copy(); Q = []
        for n in range(T):
            A = avgL(tau); new = 2 * tau - old + c2 * (A - tau); ra = rampf(n, tr)
            new[idx] -= c2 * ra * k * A[idx]; Q.append(float((2 * ra * k * A[idx]).sum()) / math.pi)
            new = 1 + (new - 1) * mask; tau_d = 1 + (tau - 1) * mask
            old, tau = tau_d, new
        Q = np.array(Q); wins = [(100, 160), (200, 260), (300, 360), (400, 460), (500, 560), (640, 700)]
        mean = float(Q[500:].mean())
        amp = [float((Q[a_:b_].max() - Q[a_:b_].min()) / 2 / mean) for a_, b_ in wins]
        OUT[f"R{R}_k{k}_c{c2}_ramp{tr}"] = dict(mean_late=mean, rel_amp=amp, M_series=Q[::10].tolist(), tau_min=float(tau.min()), tau_max=float(tau.max()))
        say(f"991 ball R={R} k={k} c2={c2} switch-on {tr}: late mean M = {mean:.4f};  half swing / mean in windows t=100-160, 200-260, 300-360, 400-460, 500-560, 640-700: "
            + " ".join(f"{x:.5f}" for x in amp) + f";  tau in [{tau.min():.3f}, {tau.max():.3f}]")
else:
    N, T, TR, sg, K, sep = 192, 90, 24, 1.0, 0.5, 8
    def run(v, offs):
        xf = int(round(v * T / 2)); x0 = xf - v * T
        tau = np.ones((N, N, N)); old = tau.copy(); Qs = None
        for n in range(T):
            A = avgL(tau); new = 2 * tau - old + 4 * (A - tau); ra = rampf(n, TR); x = x0 + v * n; Qs = []
            for (ox, oy) in offs:
                idx, kv = blob((x + ox, float(oy), 0.0), sg, K, N)
                new[idx] -= 4 * ra * kv * A[idx]; Qs.append(float((2 * ra * kv * A[idx]).sum()))
            old, tau = tau, new
        return Qs
    for v in (0.0, 0.3, 0.6):
        single = run(v, [(0, 0)])[0]
        across = run(v, [(0, 0), (0, sep)]); along = run(v, [(0, 0), (sep, 0)])
        g = 1 / math.sqrt(1 - v * v)
        OUT[f"v{v}"] = dict(single=single, across=across, along=along)
        say(f"992 v={v}: single Q {single:.6f};  pair across the motion: Q {across[0]:.6f}, {across[1]:.6f}, deficit per body {single - across[0]:.6f};"
            f"  pair along the motion: Q rear {along[0]:.6f}, front {along[1]:.6f}, deficits {single - along[0]:.6f}, {single - along[1]:.6f}   (1/sqrt(1-v^2) = {g:.4f})")
    d0 = OUT["v0.0"]["single"] - OUT["v0.0"]["across"][0]
    for v in (0.3, 0.6):
        o = OUT[f"v{v}"]
        say(f"992 v={v}: deficit / deficit at rest:  across {(o['single'] - o['across'][0]) / d0:.4f};  along, rear {(o['single'] - o['along'][0]) / d0:.4f}, front {(o['single'] - o['along'][1]) / d0:.4f};"
            f"   scalar wave expects {1 / math.sqrt(1 - v * v):.4f} across and 1 along (times Q(v)/Q(0) = {o['single'] / OUT['v0.0']['single']:.4f})")
json.dump(OUT, open(os.path.join(here, f"res_{what}.json"), "w"), indent=1)
say("done")
