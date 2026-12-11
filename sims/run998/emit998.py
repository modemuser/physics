"""Run 998: two conversion rules, two bodies at rest, lazy-kernel wave (c2 = 4).
  absorber (the paper's rule):  a tick converts with chance k.            Source Q = 2 k avgL(tau).
  clocked  (candidate):         a tick converts with chance k * lambda/eta, i.e. conversion is paced by the local
                                clock N = tau/eta.                          Source Q = 2 k avgL(tau) / eta.
Question: by what fraction of the other body's potential U_other is a body's source reduced?
General relativity for free bodies momentarily at rest: by U_other (cross term -2). The absorber: by U_other/2.
Weak blobs (K = 0.1, width 1.5; self-shielding about 1%) so that self-effects do not blur the reading."""
import sys, os, json, math
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run981"))
from wave981 import avgL, blob
N, T, TR = 192, 90, 30
here = os.path.dirname(os.path.abspath(__file__)); OUT = {}
def rampf(n): return 1.0 if n >= TR else float(np.sin(0.5 * np.pi * n / TR) ** 2)
def run(rule, bodies, K):
    tau = np.ones((N, N, N)); old = tau.copy(); Q = None
    for n in range(T):
        A = avgL(tau); new = 2 * tau - old + 4 * (A - tau); ra = rampf(n); Q = []
        for c in bodies:
            idx, kv = blob(c, 1.5, K, N)
            keff = kv / (2 - tau[idx]) if rule == "clocked" else kv       # eta = 2 - tau (lambda = 1)
            new[idx] -= 4 * ra * keff * A[idx]; Q.append(float((2 * ra * keff * A[idx]).sum()))
        old, tau = tau, new
    return Q, tau
for K in (0.1, 0.02):
    for rule in ("absorber", "clocked"):
        (q1,), tau1 = run(rule, [(0.0, 0.0, 0.0)], K)
        for sep in (8, 12):
            (qa, qb), _ = run(rule, [(0.0, 0.0, 0.0), (float(sep), 0.0, 0.0)], K)
            U_other = 2 - 2 * tau1[sep, 0, 0]                        # the single body's potential at the partner's place
            frac = (q1 - qa) / q1 / U_other
            OUT[f"{rule}_K{K}_sep{sep}"] = dict(Q_single=q1, Q_pair=qa, U_other=float(U_other), reduction_over_U=float(frac))
            print(f"998 {rule:8s} K={K} separation {sep}: Q single {q1:.6f}, in pair {qa:.6f}; U of the other there {U_other:.6f}; "
                  f"(relative reduction)/U_other = {frac:.4f}", flush=True)
json.dump(OUT, open(os.path.join(here, "res998.json"), "w"), indent=1)
