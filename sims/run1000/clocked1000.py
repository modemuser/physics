"""Run 1000: the clocked conversion rule (a tick converts with chance k*lambda/eta) in the lazy-kernel wave.
  cells   one cell at rest, k = 0.1 ... 1: source strength, ticks left on the cell, against the absorber rule
  clump   solid balls at rest (slow switch-on)
  move    a blob in motion: field pattern and source strength against speed
  stab    closed box, abrupt switch-on, c2 = 3.99 and 4
  pair    two blobs at rest: reduction of one source per unit of the other's potential
Rules: absorber (chance k); clocked (k*lambda/eta with eta read on the cell); clockedK (eta read through the kernel).
usage: clocked1000.py cells|clump|move|stab|pair"""
import sys, os, json, math
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run981"))
from wave981 import avgL, blob
here = os.path.dirname(os.path.abspath(__file__)); what = sys.argv[1]; OUT = {}; LINES = []
def say(s):
    print(s, flush=True); LINES.append(s)
    open(os.path.join(here, f"dashboard_{what}.html"), "w").write("<meta http-equiv='refresh' content='5'><body style='font-family:monospace;margin:2em'><pre>" + "\n".join(LINES) + "</pre></body>")
def rampf(n, tr): return 1.0 if n >= tr else float(np.sin(0.5 * np.pi * n / tr) ** 2)
def sim(N, T, tr, matter, rule="clockedK", c2=4.0, track=None):
    tau = np.ones((N, N, N)); old = tau.copy(); Qt = []
    for n in range(T):
        A = avgL(tau); new = 2 * tau - old + c2 * (A - tau); ra = rampf(n, tr); q = 0.0
        for idx, kv in matter(n):
            keff = kv / (2 - tau[idx]) if rule == "clocked" else kv / (2 - A[idx]) if rule == "clockedK" else kv
            new[idx] -= c2 * ra * keff * A[idx]; q += float((2 * ra * keff * A[idx]).sum())
        Qt.append(q); old, tau = tau, new
        if track is not None: track(n, tau)
    return tau, np.array(Qt)
G0 = 1.3932039297
if what == "cells":
    N, T = 192, 90
    for K in (0.1, 0.5, 2.0, 8.0):
        for rule in ("absorber", "clocked", "clockedK"):
            tau, Qt = sim(N, T, 30, lambda n: [blob((0.0, 0.0, 0.0), 1.0, K, N)], rule=rule)
            OUT[f"K{K}_{rule}"] = dict(Q=float(Qt[-1]), tau_centre=float(tau[0, 0, 0]), tau_min=float(tau.min()), tau_max=float(tau.max()),
                          rU=[float(d * (2 - 2 * tau[d, 0, 0]) / (Qt[-1] / math.pi)) for d in (8, 16, 32)])
            say(f"1000 blob K={K} {rule:8s}: Q = {Qt[-1]:.6f}; ticks at the centre {tau[0,0,0]:.4f}; tau in [{tau.min():.4f}, {tau.max():.4f}]; "
                f"d*U/(Q/pi) at d = 8, 16, 32: " + ", ".join(f"{x:.4f}" for x in OUT[f"K{K}_{rule}"]["rU"]) + f"; Q change over the last 10 ticks {abs(Qt[-1] - Qt[-11]):.1e}")
elif what == "pair":
    N, T = 192, 90
    for K in (0.02, 0.1, 0.5, 2.0):
        for rule in ("absorber", "clockedK"):
            tau1, Q1 = sim(N, T, 30, lambda n: [blob((0.0, 0.0, 0.0), 1.5, K, N)], rule=rule)
            tau2, Q2 = sim(N, T, 30, lambda n: [blob((0.0, 0.0, 0.0), 1.5, K, N), blob((8.0, 0.0, 0.0), 1.5, K, N)], rule=rule)
            Uo = 2 - 2 * tau1[8, 0, 0]; frac = (Q1[-1] - Q2[-1] / 2) / Q1[-1] / Uo
            sh = 1 - Q1[-1] / (2 * K)
            OUT[f"K{K}_{rule}"] = dict(Q_single=float(Q1[-1]), Q_each=float(Q2[-1] / 2), U_other=float(Uo), frac=float(frac))
            say(f"1000 pair K={K} {rule:8s}: Q single {Q1[-1]:.6f}, each in the pair {Q2[-1] / 2:.6f}; (relative reduction)/U_other = {frac:.4f}; 1 - Q/2K = {sh:.4f}")
elif what == "clump":
    N, T = 192, 90
    for R, k in ((4, 0.5), (4, 1.0), (6, 0.5)):
        a = np.arange(-R, R + 1); X, Y, Z = np.meshgrid(a, a, a, indexing="ij"); m = X * X + Y * Y + Z * Z <= R * R
        idx = (X[m] % N, Y[m] % N, Z[m] % N); kv = np.full(int(m.sum()), k)
        for rule in ("absorber", "clockedK"):
            tau, Qt = sim(N, T, 60, lambda n: [(idx, kv)], rule=rule)
            M = Qt / math.pi
            OUT[f"R{R}_k{k}_{rule}"] = dict(M_last=[float(x) for x in M[-19::6]], tau_centre=float(tau[0, 0, 0]), tau_min=float(tau.min()))
            say(f"1000 ball R={R} k={k} {rule:8s}: M at t = 72, 78, 84, 90: " + " ".join(f"{x:.4f}" for x in M[-19::6]) + f"; M/(R+1/2) = {M[-1] / (R + 0.5):.4f}; "
                f"ticks at the centre {tau[0,0,0]:.3e}, minimum {tau.min():.3e}")
elif what == "move":
    N, T = 192, 90
    Q0 = None
    for v in (0.0, 0.3, 0.6):
        xf = int(round(v * T / 2)); x0 = xf - v * T
        tau, Qt = sim(N, T, 24, lambda n: [blob((x0 + v * n, 0.0, 0.0), 1.0, 0.5, N)])
        U = 2 - 2 * tau; M = Qt[-1] / math.pi; d = 16
        if v == 0.0: Q0 = Qt[-1]
        OUT[v] = dict(Q=float(Qt[-1]), ahead=float(d * U[(xf + d) % N, 0, 0] / M), behind=float(d * U[(xf - d) % N, 0, 0] / M), side=float(d * U[xf % N, d, 0] / M))
        say(f"1000 moving blob v={v}: Q = {Qt[-1]:.6f} (ratio to rest {Qt[-1] / Q0:.5f}; energy would need {1 / math.sqrt(1 - v * v):.5f}); "
            f"d*U/(Q/pi) at 16: ahead {OUT[v]['ahead']:.4f}, behind {OUT[v]['behind']:.4f}, side {OUT[v]['side']:.4f} (wave: 1, 1, {1 / math.sqrt(1 - v * v):.4f}); "
            f"Q swing over the last 20 ticks {Qt[-20:].max() - Qt[-20:].min():.1e}")
else:
    N, T = 48, 6000
    pt = (np.array([0]), np.array([0]), np.array([0])); sx = (-1.0) ** np.arange(N)
    for c2, tr in ((3.99, 1), (4.0, 30), (4.0, 1)):
        rec = []
        def track(n, tau):
            if n + 1 in (100, 1000, 3000, 6000):
                rec.append((n + 1, float(np.abs(tau - 1).max()), float(tau.min()), float(abs(np.einsum("i,ijk->", sx, tau)))))
        tau, Qt = sim(N, T, tr, lambda n: [(pt, np.array([0.5]))], c2=c2, track=track)
        OUT[f"c{c2}_ramp{tr}"] = rec
        say(f"1000 closed box, c2={c2}, switch-on {tr}: (t, max|tau-1|, min tau, alternating mode): " + "; ".join(f"({t}, {a:.3f}, {b:.3f}, {c:.2f})" for t, a, b, c in rec))
json.dump(OUT, open(os.path.join(here, f"res_{what}.json"), "w"), indent=1, default=float)
say("done")
