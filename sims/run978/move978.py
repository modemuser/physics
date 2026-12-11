"""Run 978: moving SPREAD source (Gaussian of width sigma cells); otherwise run 977.
Run 977: moving point source in the walk-carried wave field (run 949's rule squared).

  phi'' = -E(k)^2 phi + a(t) delta(x - x_s(t)),   E^2 = sum_i sin^2 k_i,   x_s(t) = x0 + v t along x.

Stepped in k-space with the exact oscillator recurrence
  phi(t+h) = 2 cos(hE) phi(t) - phi(t-h) + [2(1 - cos hE)/E^2] f(t)      (h^2 f at E = 0),
f_k(t) = a(t) exp(-i kx x_s(t)).  Nothing is removed from the source; the run stops before any front can wrap.
a(t): smooth switch-on, sin^2 ramp over t_ramp.
Readout at t = T: the field low-passed by prod_i cos^2(k_i/2) (the centred 1/4,1/2,1/4 average per axis; it is
zero on the seven other copies k_i = pi), sampled at integer offsets d from the source's final (integer) position:
ahead (+x), behind (-x), side (+y).  Reported: 4 pi d phi  (1 = the unit static field).

usage: move978.py N T t_ramp h v tag sigma
"""
import sys, time, json, os
import numpy as np

N, T, t_ramp, h, v = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
tag = sys.argv[6]
sigma = float(sys.argv[7])
here = os.path.dirname(os.path.abspath(__file__))
kx = 2 * np.pi * np.fft.fftfreq(N); kz = 2 * np.pi * np.fft.rfftfreq(N)
E2 = (np.sin(kx) ** 2)[:, None, None] + (np.sin(kx) ** 2)[None, :, None] + (np.sin(kz) ** 2)[None, None, :]
E = np.sqrt(E2)
C = 2 * np.cos(h * E)
zero = E2 < 1e-12
K = np.where(zero, h * h, (2 - C) / np.where(zero, 1.0, E2))
del E, E2
# source shape: lattice Gaussian exp(-sigma^2 sum(2 - 2 cos k)/2), about exp(-sigma^2 k^2/2); total weight 1
G = np.exp(-0.5 * sigma ** 2 * ((2 - 2 * np.cos(kx))[:, None, None] + (2 - 2 * np.cos(kx))[None, :, None] + (2 - 2 * np.cos(kz))[None, None, :]))
K = K * G
del G
filt = (np.cos(kx / 2) ** 2)[:, None, None] * (np.cos(kx / 2) ** 2)[None, :, None] * (np.cos(kz / 2) ** 2)[None, None, :]

nsteps = int(round(T / h))
xf = int(round(v * T / 2))                 # final position, integer
x0 = xf - v * T
ramp = lambda t: 1.0 if t >= t_ramp else np.sin(0.5 * np.pi * t / t_ramp) ** 2
cur = np.zeros((N, N, N // 2 + 1), complex)
old = np.zeros_like(cur)
ds = [d for d in (6, 8, 12, 16, 24, 32, 40) if d + abs(xf) + 2 < N // 2]

def readout():
    phi = np.fft.irfftn(cur * filt, s=(N, N, N), axes=(0, 1, 2))
    rows = []
    for d in ds:
        rows.append(dict(d=d, ahead=float(4 * np.pi * d * phi[(xf + d) % N, 0, 0]),
                         behind=float(4 * np.pi * d * phi[(xf - d) % N, 0, 0]),
                         side=float(4 * np.pi * d * phi[xf % N, d, 0])))
    return rows

def dashboard(step, t, sec_per_step, rows):
    eta = sec_per_step * (nsteps - step)
    body = "".join(f"<tr><td>{r['d']}</td><td>{r['ahead']:.4f}</td><td>{r['behind']:.4f}</td><td>{r['side']:.4f}</td></tr>" for r in rows)
    html = (f"<meta http-equiv='refresh' content='5'><body style='font-family:sans-serif;max-width:640px;margin:2em auto'>"
            f"<h3>Run 978 &middot; sigma = {sigma} &middot; {tag}</h3><p>N = {N}, v = {v}, T = {T}, ramp = {t_ramp}, h = {h}</p>"
            f"<p>step {step} / {nsteps} (t = {t:.1f}) &middot; {sec_per_step:.3f} s per step &middot; about {eta:.0f} s left</p>"
            f"<p>4&pi;d&middot;&phi; at the latest readout (1 = unit static field)</p>"
            f"<table border='1' cellpadding='5' style='border-collapse:collapse'><tr><th>d</th><th>ahead</th><th>behind</th><th>side</th></tr>{body}</table></body>")
    with open(os.path.join(here, f"dashboard_{tag}.html"), "w") as fh:
        fh.write(html)

t0 = time.time(); rows = []; log = []
for n in range(nsteps):
    t = n * h
    src = ramp(t) * np.exp(-1j * kx * (x0 + v * t))            # depends on kx only
    new = C * cur - old
    new += K * src[:, None, None]
    old, cur = cur, new
    if n == 9:
        print(f"[{tag}] {(time.time() - t0) / 10:.3f} s per step measured over the first 10; {nsteps} steps", flush=True)
    if (n + 1) % max(1, nsteps // 8) == 0 or n + 1 == nsteps:
        rows = readout()
        log.append(dict(t=(n + 1) * h, rows=rows))
        dashboard(n + 1, (n + 1) * h, (time.time() - t0) / (n + 1), rows)
res = dict(sigma=sigma, N=N, T=T, t_ramp=t_ramp, h=h, v=v, xf=xf, seconds=time.time() - t0, final=rows, log=log)
json.dump(res, open(os.path.join(here, f"res_{tag}.json"), "w"), indent=1)
print(f"[{tag}] done in {res['seconds']:.1f} s; 4 pi d phi at T:")
for r in rows:
    print(f"   d={r['d']:3d}  ahead {r['ahead']:.4f}  behind {r['behind']:.4f}  side {r['side']:.4f}")
