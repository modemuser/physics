"""Run 983: long-time behaviour of the lazy-kernel wave with one matter cell (k = 0.5) in a closed periodic box.
The box has no reservoir, so the field sloshes for ever; the question is only whether anything GROWS.
Tracked: max |tau - 1|, min tau, Q, and the amplitude of the alternating modes (k_i = pi on some axis, where avgL = 0
and the recurrence has the double root -1, the marginal case).
Variant: the coefficient 4 replaced by c2 (the wave speed is sqrt(c2)/2; c2 = 4 is the stability edge).
usage: stab983b.py N T t_ramp tag c2"""
import sys, os, json, time
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run981"))
from wave981 import avgL, ramp
N, T, t_ramp, tag, c2 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], float(sys.argv[5])
here = os.path.dirname(os.path.abspath(__file__))
k = 0.5
tau = np.ones((N, N, N)); old = tau.copy()
sx = (-1.0) ** np.arange(N)
alt = [sx[:, None, None] * np.ones((N, N, N)), sx[:, None, None] * sx[None, :, None] * np.ones((N, N, N)),
       sx[:, None, None] * sx[None, :, None] * sx[None, None, :]]
log = []; t0 = time.time()
for n in range(T):
    A = avgL(tau)
    new = 2 * tau - old + c2 * (A - tau)
    a = ramp(n, t_ramp)
    new[0, 0, 0] -= c2 * a * k * A[0, 0, 0]
    Q = 2 * a * k * A[0, 0, 0]
    old, tau = tau, new
    if n == 4:
        print(f"[{tag}] {(time.time() - t0) / 5 * 1000:.1f} ms per tick over the first 5; {T} ticks", flush=True)
    if (n + 1) in (10, 30, 100, 300, 1000, 3000, 10000, 30000) or n + 1 == T:
        # null part of tau: what avgL removes entirely is not simply tau - ...; measure the three alternating modes
        row = dict(t=n + 1, max_dev=float(np.abs(tau - 1).max()), tau_min=float(tau.min()), Q=float(Q),
                   alt=[float(abs((tau * m).sum())) for m in alt],
                   rough=float(np.abs(tau - 2 * avgL(tau) + avgL(avgL(tau))).max()))
        log.append(row)
        print(f"   t={row['t']:6d}  max|tau-1| {row['max_dev']:.4f}  min tau {row['tau_min']:.4f}  Q {row['Q']:.5f}  "
              f"alt modes {row['alt'][0]:.3e} {row['alt'][1]:.3e} {row['alt'][2]:.3e}  roughness {row['rough']:.3e}", flush=True)
json.dump(dict(c2=c2, N=N, T=T, t_ramp=t_ramp, k=k, seconds=time.time() - t0, log=log), open(os.path.join(here, f"res_{tag}.json"), "w"), indent=1)
