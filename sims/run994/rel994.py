"""Run 994: a body passes a body at rest. Does the shielding of the resting body follow the moving one's field?
Run 995: a source whose strength pulsates. Does the change travel outward at speed one?
Lazy-kernel wave, c2 = 4, blobs of width 1 (run 981 engine).   usage: rel994.py flyby | pulse"""
import sys, os, json, math
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run981"))
from wave981 import avgL, blob
here = os.path.dirname(os.path.abspath(__file__)); what = sys.argv[1]; OUT = {}; LINES = []
def say(s):
    print(s, flush=True); LINES.append(s)
    open(os.path.join(here, f"dashboard_{what}.html"), "w").write("<meta http-equiv='refresh' content='5'><body style='font-family:monospace;margin:2em'><pre>" + "\n".join(LINES) + "</pre></body>")
def rampf(n, tr): return 1.0 if n >= tr else float(np.sin(0.5 * np.pi * n / tr) ** 2)
N = 192
if what == "flyby":
    T, TR, K, b = 110, 24, 0.5, 8
    def run(v, with_mover):
        tau = np.ones((N, N, N)); old = tau.copy(); Qs = []; Qm = []
        x0 = -v * 70.0                                   # closest approach at tick 70
        for n in range(T):
            A = avgL(tau); new = 2 * tau - old + 4 * (A - tau); ra = rampf(n, TR)
            idx, kv = blob((0.0, 0.0, 0.0), 1.0, K, N)
            new[idx] -= 4 * ra * kv * A[idx]; Qs.append(float((2 * ra * kv * A[idx]).sum()))
            if with_mover:
                idx, kv = blob((x0 + v * n, float(b), 0.0), 1.0, K, N)
                new[idx] -= 4 * ra * kv * A[idx]; Qm.append(float((2 * ra * kv * A[idx]).sum()))
            old, tau = tau, new
        return np.array(Qs), np.array(Qm)
    Qalone, _ = run(0.0, False)
    for v in (0.3, 0.6):
        Qs, Qm = run(v, True)
        g = 1 / math.sqrt(1 - v * v); rows = []
        for n in (40, 50, 60, 65, 70, 75, 80, 90, 100):
            xi = v * (n - 70)                              # mover's x minus the rest body's x
            pred_now = (Qm[n] / math.pi) / math.sqrt(xi * xi + (1 - v * v) * b * b)     # field of the mover at the rest body
            deficit = Qalone[n] - Qs[n]
            # static calibration: deficit = c * U_other, with c from the pair at rest (run 992: 0.016621 at U = Q/(pi*8))
            rows.append(dict(t=n, xi=xi, deficit=float(deficit), U_mover=float(pred_now)))
        c = [r["deficit"] / r["U_mover"] for r in rows]
        OUT[f"v{v}"] = dict(rows=rows, ratio=c)
        say(f"994 fly-by v={v}, impact parameter {b}: deficit of the resting body / field of the mover at it (wave formula), at t = 40..100:")
        say("      " + "  ".join(f"t={r['t']}: {x:.4f}" for r, x in zip(rows, c)) + f"     (pair at rest, run 992: {0.016621 / (0.906599 / math.pi / 8):.4f})")
else:
    T, TR, K, P = 150, 24, 0.5, 20.0
    tau = np.ones((N, N, N)); old = tau.copy(); rec = {d: [] for d in (10, 20, 30, 40)}; Qt = []
    for n in range(T):
        A = avgL(tau); new = 2 * tau - old + 4 * (A - tau); ra = rampf(n, TR)
        kk = K * (1 + 0.2 * math.sin(2 * math.pi * n / P)) if n >= TR else K
        idx, kv = blob((0.0, 0.0, 0.0), 1.0, kk, N)
        new[idx] -= 4 * ra * kv * A[idx]; Qt.append(float((2 * ra * kv * A[idx]).sum()))
        old, tau = tau, new
        for d in rec: rec[d].append(float(d * (2 - 2 * tau[d, 0, 0])))
    Qt = np.array(Qt); t = np.arange(T)
    def phase_amp(y, lo, hi):
        w = 2 * math.pi / P; tt = t[lo:hi]; yy = np.array(y[lo:hi]); yy = yy - yy.mean()
        a = 2 * np.mean(yy * np.sin(w * tt)); bq = 2 * np.mean(yy * np.cos(w * tt))
        return math.atan2(bq, a), math.hypot(a, bq)
    phQ, aQ = phase_amp(Qt / math.pi, 70, 150)
    say(f"995 pulsating source, period {P}: Q/pi swings by {aQ:.5f} about {np.mean(Qt[70:]) / math.pi:.5f}")
    for d in rec:
        lo = max(70, d + 30)
        ph, am = phase_amp(rec[d], lo, lo + 60 if lo + 60 <= T else T)
        lag = ((phQ - ph) % (2 * math.pi)) / (2 * math.pi) * P
        OUT[d] = dict(lag=lag, amp=am)
        say(f"      d={d}: d*U swings by {am:.5f} (ratio to source {am / aQ:.4f}); lag behind the source {lag:.2f} ticks, modulo {P:.0f}  (speed one: {d % P:.2f})")
json.dump(OUT, open(os.path.join(here, f"res_{what}.json"), "w"), indent=1)
say("done")
