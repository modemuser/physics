"""Runs 984-987: four open boxes for the lazy-kernel wave, one engine (rule of run 981).
  984 hop    one-cell matter that jumps from cell to cell (k = 0.5), c2 = 4 and 3.99
  985 diag   blob moving along the body diagonal (1,1,1)/sqrt 3
  986 clump  solid balls and strong matter at rest, against the static values
  987 qv     source strength against speed for several blobs
usage: batch984.py [N T t_ramp]"""
import sys, os, json, time, math
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run981"))
from wave981 import avgL, ramp, blob
N, T, TR = (int(a) for a in sys.argv[1:4]) if len(sys.argv) > 3 else (192, 84, 24)
only = sys.argv[4].split(",") if len(sys.argv) > 4 else ["hop", "diag", "clump", "qv"]
here = os.path.dirname(os.path.abspath(__file__))
OUT = {}; LOGLINES = []
sx = (-1.0) ** np.arange(N)

def say(s):
    print(s, flush=True); LOGLINES.append(s)
    with open(os.path.join(here, "dashboard.html"), "w") as fh:
        fh.write("<meta http-equiv='refresh' content='5'><body style='font-family:monospace;max-width:1000px;margin:2em auto'>"
                 f"<h3>Runs 984-987 (N={N}, T={T}, ramp={TR})</h3><pre>" + "\n".join(LOGLINES) + "</pre></body>")

def sim(c2, matter, T=T):
    tau = np.ones((N, N, N)); old = tau.copy(); Qt = []; alt = []
    t0 = time.time()
    for n in range(T):
        A = avgL(tau)
        new = 2 * tau - old + c2 * (A - tau)
        a = ramp(n, TR); q = 0.0
        for idx, kv in matter(n):
            new[idx] -= c2 * a * kv * A[idx]
            q += float((2 * a * kv * A[idx]).sum())
        Qt.append(q)
        old, tau = tau, new
        if n % 6 == 5:
            alt.append(float(abs(np.einsum("i,ijk->", sx, tau))))
    return tau, Qt, alt, (time.time() - t0) / T

def point(c):
    return (np.array([c[0] % N]), np.array([c[1] % N]), np.array([c[2] % N]))

# ---------------------------------------------------------------- 984: hopping one-cell matter
if "hop" in only:
    for c2 in (4.0, 3.99):
        for v in (0.3, 0.6):
            xf = int(round(v * T / 2)); x0 = xf - v * T
            tau, Qt, alt, spt = sim(c2, lambda n: [(point((int(round(x0 + v * n)), 0, 0)), np.array([0.5]))])
            U = 2 - 2 * tau; Qm = float(np.mean(Qt[-20:]))
            rows = [dict(d=d, ahead=float(d * U[(xf + d) % N, 0, 0] / (Qm / math.pi)), behind=float(d * U[(xf - d) % N, 0, 0] / (Qm / math.pi)),
                         side=float(d * U[xf % N, d, 0] / (Qm / math.pi))) for d in (8, 12, 16, 24)]
            OUT[f"hop_c{c2}_v{v}"] = dict(c2=c2, v=v, Q_mean=Qm, Q_min=min(Qt[-20:]), Q_max=max(Qt[-20:]), alt=alt, rows=rows, s_per_tick=spt,
                                          tau_min=float(tau.min()), tau_max=float(tau.max()))
            say(f"984 hop c2={c2} v={v}: {spt:.3f} s/tick; Q last 20 ticks {min(Qt[-20:]):.4f}..{max(Qt[-20:]):.4f} (mean {Qm:.4f}); "
                f"tau in [{tau.min():.3f}, {tau.max():.3f}]; alt mode at t=T/2, T: {alt[len(alt)//2]:.2f}, {alt[-1]:.2f}")
            for r in rows:
                say(f"      d={r['d']:2d}  d*U/(Q/pi): ahead {r['ahead']:.4f}  behind {r['behind']:.4f}  side {r['side']:.4f}   (wave: 1, 1, {1/math.sqrt(1-v*v):.4f})")

# ---------------------------------------------------------------- 985: body diagonal
if "diag" in only:
    for v in (0.3, 0.5, 0.7, 0.85):
        u = v / math.sqrt(3); xf = int(round(u * T / 2)); x0 = xf - u * T
        tau, Qt, alt, spt = sim(4.0, lambda n: [blob((x0 + u * n,) * 3, 1.5, 0.5, N)])
        U = 2 - 2 * tau; M = Qt[-1] / math.pi; rows = []
        for j in (4, 6, 8, 12, 16):
            if (xf + j) + 4 >= N // 2: continue
            rows.append(dict(j=j, r=j * math.sqrt(3), ahead=float(j * math.sqrt(3) * U[(xf + j) % N, (xf + j) % N, (xf + j) % N] / M),
                             behind=float(j * math.sqrt(3) * U[(xf - j) % N, (xf - j) % N, (xf - j) % N] / M),
                             side=float(j * math.sqrt(2) * U[(xf + j) % N, (xf - j) % N, xf % N] / M)))
        OUT[f"diag_v{v}"] = dict(v=v, Q=Qt[-1], Q_min=min(Qt[-20:]), Q_max=max(Qt[-20:]), rows=rows)
        say(f"985 diag v={v}: Q {Qt[-1]:.5f} (last 20: {min(Qt[-20:]):.5f}..{max(Qt[-20:]):.5f}); tau in [{tau.min():.3f}, {tau.max():.3f}]")
        for r in rows:
            say(f"      r={r['r']:5.1f}  r*U/(Q/pi): ahead {r['ahead']:.4f}  behind {r['behind']:.4f}   side(r={r['j']*math.sqrt(2):.1f}) {r['side']:.4f}   (wave: 1, 1, {1/math.sqrt(1-v*v):.4f})")

# ---------------------------------------------------------------- 986: clumps and strong matter at rest
if "clump" in only:
    G0 = 1.3932039297
    def ball(R):
        a = np.arange(-R, R + 1); X, Y, Z = np.meshgrid(a, a, a, indexing="ij"); m = X * X + Y * Y + Z * Z <= R * R
        return (X[m] % N, Y[m] % N, Z[m] % N), int(m.sum())
    cases = [("cell k=0.99", point((0, 0, 0)), 0.99, 2 * 0.99 / (1 + 0.99 * (G0 - 1)) / math.pi),
             ("cell k=1", point((0, 0, 0)), 1.0, 2 / G0 / math.pi)]
    for R, k, Mref in ((4, 0.5, 6.614), (4, 0.99, 7.064), (6, 0.5, 10.821)):
        idx, ncell = ball(R); cases.append((f"ball R={R} k={k} ({ncell} cells)", idx, k, Mref))
    for name, idx, k, Mref in cases:
        kv = np.full(len(idx[0]), k)
        tau, Qt, alt, spt = sim(4.0, lambda n: [(idx, kv)])
        M = Qt[-1] / math.pi; U = 2 - 2 * tau
        OUT["clump " + name] = dict(M=M, M_static=Mref, ratio=M / Mref, M_Tminus20=Qt[-21] / math.pi, U_centre=float(U[0, 0, 0]),
                                    tau_min=float(tau.min()), tau_max=float(tau.max()), farU=float(40 * U[40, 0, 0] / M))
        say(f"986 {name}: M = Q/pi = {M:.4f} (20 ticks earlier {Qt[-21] / math.pi:.4f}); static value {Mref:.4f}; ratio {M / Mref:.5f}; "
            f"2-U at centre {2 - U[0, 0, 0]:.3e}; tau in [{tau.min():.4f}, {tau.max():.4f}]; 40*U(40)/M = {40 * U[40, 0, 0] / M:.4f}")

# ---------------------------------------------------------------- 987: source strength against speed
if "qv" in only:
    for K, sg in ((0.1, 1.5), (0.5, 1.5), (2.0, 1.5), (0.5, 1.0), (0.5, 2.5)):
        Q = {}
        for v in (0.0, 0.3, 0.6):
            xf = int(round(v * T / 2)); x0 = xf - v * T
            tau, Qt, alt, spt = sim(4.0, lambda n: [blob((x0 + v * n, 0.0, 0.0), sg, K, N)])
            Q[v] = Qt[-1]
        sh = 1 - Q[0.0] / (2 * K)
        c3 = (1 - Q[0.3] / Q[0.0]) / 0.09; c6 = (1 - Q[0.6] / Q[0.0]) / 0.36
        OUT[f"qv_K{K}_s{sg}"] = dict(K=K, sigma=sg, Q=Q, shielding=sh, coef_v03=c3, coef_v06=c6)
        say(f"987 K={K} sigma={sg}: Q(0)={Q[0.0]:.6f}  self-shielding 1-Q/2K = {sh:.4f};  (1-Q(v)/Q(0))/v^2 = {c3:.4f} (v=0.3), {c6:.4f} (v=0.6);  coef/shielding = {c3 / sh:.3f}, {c6 / sh:.3f}")
json.dump(OUT, open(os.path.join(here, f"res_{'_'.join(only)}.json"), "w"), indent=1, default=float)
say("done")
