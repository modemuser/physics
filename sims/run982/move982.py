"""Run 982: moving matter in the lazy-kernel wave. Matter = Gaussian blob of conversion chance, total K, width sigma,
centre x_s(t) = x0 + v t on the x axis; engine and rule as run 981 (../run981/wave981.py).
Readout at T, at integer offsets d from the final (integer) centre: U ahead, behind, sideways; total source strength Q(t).
usage: move982.py N T t_ramp v sigma K tag"""
import sys, os, json, time
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run981"))
from wave981 import avgL, ramp, blob
N, T, t_ramp, v, sigma, K, tag = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6]), sys.argv[7]
here = os.path.dirname(os.path.abspath(__file__))
xf = int(round(v * T / 2)); x0 = xf - v * T
tau = np.ones((N, N, N)); old = tau.copy()
ds = [d for d in (8, 12, 16, 24, 32, 40) if d + abs(xf) + 8 < N // 2]
Qt = []; t0 = time.time()
def rows(U):
    return [dict(d=d, ahead=float(d * U[(xf + d) % N, 0, 0]), behind=float(d * U[(xf - d) % N, 0, 0]),
                 side=float(d * U[xf % N, d, 0])) for d in ds]
for n in range(T):
    A = avgL(tau)
    new = 2 * tau - old + 4 * (A - tau)
    idx, kv = blob((x0 + v * n, 0.0, 0.0), sigma, K, N)
    a = ramp(n, t_ramp)
    new[idx] -= 4 * a * kv * A[idx]
    Qt.append(float((2 * a * kv * A[idx]).sum()))
    old, tau = tau, new
    if n == 4:
        print(f"[{tag}] {(time.time() - t0) / 5:.3f} s per tick over the first 5; {T} ticks", flush=True)
    if (n + 1) % max(1, T // 8) == 0 or n + 1 == T:
        sps = (time.time() - t0) / (n + 1)
        with open(os.path.join(here, f"dashboard_{tag}.html"), "w") as fh:
            fh.write(f"<meta http-equiv='refresh' content='5'><body style='font-family:sans-serif;max-width:700px;margin:2em auto'>"
                     f"<h3>Run 982 &middot; {tag}</h3><p>v = {v}, sigma = {sigma}, K = {K}</p><p>tick {n + 1} / {T} &middot; {sps:.3f} s per tick &middot; about {sps * (T - n - 1):.0f} s left</p>"
                     f"<p>Q now {Qt[-1]:.6f}</p></body>")
U = 2 - 2 * tau
res = dict(N=N, T=T, t_ramp=t_ramp, v=v, sigma=sigma, K=K, xf=xf, seconds=time.time() - t0, Q_final=Qt[-1],
           Q_last20_min=min(Qt[-20:]), Q_last20_max=max(Qt[-20:]), Qt=Qt, rows=rows(U), tau_min=float(tau.min()), tau_max=float(tau.max()))
json.dump(res, open(os.path.join(here, f"res_{tag}.json"), "w"), indent=1)
print(f"[{tag}] {res['seconds']:.1f} s. Q final {Qt[-1]:.6f} (last 20 ticks {res['Q_last20_min']:.6f} .. {res['Q_last20_max']:.6f}); tau in [{res['tau_min']:.4f}, {res['tau_max']:.4f}]")
for r in res["rows"]:
    print(f"   d={r['d']:3d}  d*U ahead {r['ahead']:.5f}  behind {r['behind']:.5f}  side {r['side']:.5f}")
