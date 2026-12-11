"""Run 979: the LAZY-KERNEL wave. Same coin-flip kernel as the paper's lazy walk, run as a second-order
(Chebyshev) recurrence, one step per tick:

    phi(t+1) = 2 (2 avgL - 1) phi(t) - phi(t-1) + s(t),     avgL_k = prod_i cos^2(k_i / 2).

Static limit: 4 (1 - avgL) phi = s, i.e. phi = s Gz / 4 with Gz the lazy walk's Green's function (the one in the
Lean chain), so 4 pi r phi -> 1 with no sublattice copies. Dispersion: cos w = 2 prod cos^2(k_i/2) - 1; on an axis
w = k exactly. Moving POINT source (no spreading), sin^2 switch-on, no wrap, same low-pass readout as run 977.
Variant: the source moves along the face diagonal (1,1,0)/sqrt 2; readout along (1,1,0), against it, and
sideways along (1,-1,0). Distances are j*sqrt(2).
usage: diag979.py N T t_ramp v tag
"""
import sys, time, json, os
import numpy as np

N, T, t_ramp, v = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
tag = sys.argv[5]
h = 1.0
here = os.path.dirname(os.path.abspath(__file__))
kx = 2 * np.pi * np.fft.fftfreq(N); kz = 2 * np.pi * np.fft.rfftfreq(N)
A = (np.cos(kx / 2) ** 2)[:, None, None] * (np.cos(kx / 2) ** 2)[None, :, None] * (np.cos(kz / 2) ** 2)[None, None, :]
C = 2 * (2 * A - 1)
K = 1.0
del A
filt = (np.cos(kx / 2) ** 2)[:, None, None] * (np.cos(kx / 2) ** 2)[None, :, None] * (np.cos(kz / 2) ** 2)[None, None, :]

nsteps = int(round(T / h))
u = v / np.sqrt(2)                          # speed along each of x and y
xf = int(round(u * T / 2))                 # final position (xf, xf, 0), integer
x0 = xf - u * T
ramp = lambda t: 1.0 if t >= t_ramp else np.sin(0.5 * np.pi * t / t_ramp) ** 2
cur = np.zeros((N, N, N // 2 + 1), complex)
old = np.zeros_like(cur)
ds = [4, 6, 8, 12, 16, 20, 24, 28]

def readout():
    phi = np.fft.irfftn(cur * filt, s=(N, N, N), axes=(0, 1, 2))
    rows = []
    for d in ds:
        r = d * np.sqrt(2)
        rows.append(dict(d=d, ahead=float(4 * np.pi * r * phi[(xf + d) % N, (xf + d) % N, 0]),
                         behind=float(4 * np.pi * r * phi[(xf - d) % N, (xf - d) % N, 0]),
                         side=float(4 * np.pi * r * phi[(xf + d) % N, (xf - d) % N, 0])))
    return rows

def dashboard(step, t, sec_per_step, rows):
    eta = sec_per_step * (nsteps - step)
    body = "".join(f"<tr><td>{r['d']}</td><td>{r['ahead']:.4f}</td><td>{r['behind']:.4f}</td><td>{r['side']:.4f}</td></tr>" for r in rows)
    html = (f"<meta http-equiv='refresh' content='5'><body style='font-family:sans-serif;max-width:640px;margin:2em auto'>"
            f"<h3>Run 979 (lazy-kernel wave) &middot; {tag}</h3><p>N = {N}, v = {v}, T = {T}, ramp = {t_ramp}, h = {h}</p>"
            f"<p>step {step} / {nsteps} (t = {t:.1f}) &middot; {sec_per_step:.3f} s per step &middot; about {eta:.0f} s left</p>"
            f"<p>4&pi;d&middot;&phi; at the latest readout (1 = unit static field)</p>"
            f"<table border='1' cellpadding='5' style='border-collapse:collapse'><tr><th>d</th><th>ahead</th><th>behind</th><th>side</th></tr>{body}</table></body>")
    with open(os.path.join(here, f"dashboard_{tag}.html"), "w") as fh:
        fh.write(html)

t0 = time.time(); rows = []; log = []
for n in range(nsteps):
    t = n * h
    ph = np.exp(-1j * kx * (x0 + u * t))
    new = C * cur - old
    new += ramp(t) * (ph[:, None, None] * ph[None, :, None])
    old, cur = cur, new
    if n == 9:
        print(f"[{tag}] {(time.time() - t0) / 10:.3f} s per step measured over the first 10; {nsteps} steps", flush=True)
    if (n + 1) % max(1, nsteps // 8) == 0 or n + 1 == nsteps:
        rows = readout()
        log.append(dict(t=(n + 1) * h, rows=rows))
        dashboard(n + 1, (n + 1) * h, (time.time() - t0) / (n + 1), rows)
res = dict(N=N, T=T, t_ramp=t_ramp, h=h, v=v, xf=xf, seconds=time.time() - t0, final=rows, log=log)
json.dump(res, open(os.path.join(here, f"res_{tag}.json"), "w"), indent=1)
print(f"[{tag}] done in {res['seconds']:.1f} s; 4 pi d phi at T:")
for r in rows:
    print(f"   d={r['d']:3d}  ahead {r['ahead']:.4f}  behind {r['behind']:.4f}  side {r['side']:.4f}")
