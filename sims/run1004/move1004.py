"""Run 1004: moving matter in the scattering walk, against the three-term rule (run 982).

usage: move1004.py variant N T t_ramp v sigma K tag     variant in V0 V1 V2 V3 (see lab_notes.md)
Normalisation as run 981: tau = 2 alpha, far value 1, U = 2 - 2 tau.
"""
import sys, os, json, time
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run981"))
from wave981 import avgL, ramp, blob


def down(f):
    """cells -> corner sites: mean of f(y + e), e in {0,1}^3."""
    for ax in range(3):
        f = 0.5 * (f + np.roll(f, -1, axis=ax))
    return f


def up(g):
    """corner sites -> cells: mean of g(x - e), e in {0,1}^3."""
    for ax in range(3):
        g = 0.5 * (g + np.roll(g, 1, axis=ax))
    return g


def simulate(variant, N, T, t_ramp, v, sigma, K, tag="", log=None):
    xf = int(round(v * T / 2)); x0 = xf - v * T
    def matter(n):
        idx, kv = blob((x0 + v * n, 0.0, 0.0), sigma, K, N)
        return idx, ramp(n, t_ramp) * kv
    Qt = []; t0 = time.time()
    if variant == "V0":
        tau = np.ones((N, N, N)); old = tau.copy()
        for n in range(T):
            A = avgL(tau)
            new = 2 * tau - old + 4 * (A - tau)
            idx, k = matter(n)
            new[idx] -= 4 * k * A[idx]
            Qt.append(float((2 * k * A[idx]).sum()))
            old, tau = tau, new
    elif variant == "V3":
        tau = np.ones((N, N, N)); beta = np.ones((N, N, N))      # beta_{-1}
        for n in range(T):
            beta = 2 * down(tau) - beta
            ub = up(beta)
            idx, k = matter(n + 1)
            new = 2 * ub - tau
            new[idx] -= 2 * k * ub[idx]
            Qt.append(float((2 * k * ub[idx]).sum()))
            tau = new
    else:
        m = np.ones((N, N, N)); beta = np.ones((N, N, N)); stub = np.zeros((N, N, N))
        h = int(np.ceil(4.0 * sigma)) + 2
        tube = np.arange(-h, h + 1) % N
        sub = np.ix_(np.arange(N), tube, tube)
        phase = np.exp(-2j * np.pi * np.fft.fftfreq(N) * v)[:, None, None]
        def reading(n):
            idx, k = matter(n)
            a = m.copy()
            a[idx] = (1 - k) * m[idx] + np.sqrt(k * (1 - k)) * stub[idx]
            return a, idx, k
        for n in range(T):
            a, idx, k = reading(n)
            Qt.append(float((2 * k * avgL(a)[idx]).sum()))
            beta = 2 * down(a) - beta
            m += 2 * up(beta) - 2 * a
            stub[idx] -= 2 * a[idx] * np.sqrt(k / (1 - k))
            if variant == "V2" and v != 0:
                stub[sub] = np.fft.ifft(np.fft.fft(stub[sub], axis=0) * phase, axis=0).real
            if log and (n + 1) % 10 == 0:
                print(f"[{tag}] tick {n + 1}  {(time.time() - t0) / (n + 1):.2f} s per tick", flush=True)
        tau, _, _ = reading(T)
        extra = dict(m_max=float(m.max()), stub_min=float(stub.min()), stub_max=float(stub.max()))
    U = 2 - 2 * tau
    ds = [d for d in (8, 12, 16, 24, 32, 40) if d + abs(xf) + 8 < N // 2]
    rows = [dict(d=d, ahead=float(d * U[(xf + d) % N, 0, 0]), behind=float(d * U[(xf - d) % N, 0, 0]),
                 side=float(d * U[xf % N, d, 0])) for d in ds]
    line = [float(tau[(xf + j) % N, 0, 0]) for j in range(-48, 49)]
    res = dict(variant=variant, N=N, T=T, t_ramp=t_ramp, v=v, sigma=sigma, K=K, xf=xf, seconds=time.time() - t0,
               Q_final=Qt[-1], Qt=Qt, rows=rows, tau_min=float(tau.min()), tau_max=float(tau.max()), axis_line=line)
    if variant in ("V1", "V2"):
        res.update(extra)
    return res


if __name__ == "__main__":
    variant, N, T, t_ramp, v, sigma, K, tag = (sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]),
                                               float(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7]), sys.argv[8])
    res = simulate(variant, N, T, t_ramp, v, sigma, K, tag, log=True)
    here = os.path.dirname(os.path.abspath(__file__))
    json.dump(res, open(os.path.join(here, f"res_{tag}.json"), "w"), indent=1)
    print(f"[{tag}] {res['seconds']:.0f} s. Q final {res['Q_final']:.6f}; tau in [{res['tau_min']:.4f}, {res['tau_max']:.4f}]")
    for r in res["rows"]:
        print(f"   d={r['d']:3d}  d*U ahead {r['ahead']:.5f}  behind {r['behind']:.5f}  side {r['side']:.5f}")
