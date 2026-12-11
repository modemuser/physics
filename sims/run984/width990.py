"""Run 990: how wide must matter be? Lazy-kernel wave (c2 = 4), matter moving along x at v, total conversion K = 0.5.
Shapes: 'box2' = uniform over 2 cells on each axis (a 2x2x2 block, slid by linear interpolation along x);
        'boxx2' = 2 cells along the motion only, 1 cell across; 'g<sigma>' = Gaussian of that width.
Readout as run 982, raw single sites: d*U/(Q/pi) ahead, behind, side."""
import sys, os, json, math
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run981"))
from wave981 import avgL, blob
N, T, TR = 192, 90, 24
here = os.path.dirname(os.path.abspath(__file__)); OUT = {}
def rampf(n): return 1.0 if n >= TR else float(np.sin(0.5 * np.pi * n / TR) ** 2)
def box(x, wy):
    """top-hat of width 2 along x centred at x (cells i with overlap weights), wy cells across in y and z."""
    lo = x - 1.0; i0 = math.floor(lo); f = lo - i0
    wx = {i0: 1 - f, i0 + 1: 1.0, i0 + 2: f}
    idx = [[], [], []]; kv = []
    for i, w in wx.items():
        if w <= 1e-12: continue
        for j in range(wy):
            for l in range(wy):
                idx[0].append(i % N); idx[1].append(j); idx[2].append(l); kv.append(w)
    kv = np.array(kv); kv *= 0.5 / kv.sum()
    return (np.array(idx[0]), np.array(idx[1]), np.array(idx[2])), kv
for shape in ("box2", "boxx2", "g0.6", "g0.8", "g1.0", "g1.5"):
    for v in (0.3, 0.6):
        xf = int(round(v * T / 2)); x0 = xf - v * T
        tau = np.ones((N, N, N)); old = tau.copy(); Qt = []
        for n in range(T):
            A = avgL(tau); new = 2 * tau - old + 4 * (A - tau); a = rampf(n); x = x0 + v * n
            idx, kv = box(x, 2) if shape == "box2" else box(x, 1) if shape == "boxx2" else blob((x, 0.0, 0.0), float(shape[1:]), 0.5, N)
            new[idx] -= 4 * a * kv * A[idx]; Qt.append(float((2 * a * kv * A[idx]).sum())); old, tau = tau, new
        U = 2 - 2 * tau; M = float(np.mean(Qt[-20:])) / math.pi; d = 16
        off = 0.5 if shape == "box2" else 0.0     # the 2x2x2 block is centred half a cell off the axis in y, z: read on its row
        r = dict(ahead=float(d * U[(xf + d) % N, 0, 0] / M), behind=float(d * U[(xf - d) % N, 0, 0] / M), side=float(d * U[xf % N, d, 0] / M),
                 Qmin=min(Qt[-20:]), Qmax=max(Qt[-20:]), tau_min=float(tau.min()), tau_max=float(tau.max()))
        OUT[f"{shape}_v{v}"] = r
        print(f"990 {shape:6s} v={v}: d=16  ahead {r['ahead']:8.4f}  behind {r['behind']:8.4f}  side {r['side']:8.4f}  (wave 1, 1, {1/math.sqrt(1-v*v):.4f});"
              f"  Q swing {100 * (r['Qmax'] - r['Qmin']) / r['Qmax']:.3f}%;  tau in [{r['tau_min']:.3f}, {r['tau_max']:.3f}]", flush=True)
json.dump(OUT, open(os.path.join(here, "res_width990.json"), "w"), indent=1)
