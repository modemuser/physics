"""Decay rate of the screened lattice equation avg w = (1+c) w (lazy product stencil) per unit Euclidean distance
in direction n: m(n) = sup { mu.n : sum_i log((1+cosh mu_i)/2) <= log(1+c) } (convex set). Minimum over n."""
import numpy as np
from scipy.optimize import minimize

def m_dir(n, c):
    n = np.asarray(n, float); n /= np.linalg.norm(n)
    L = np.log(1 + c)
    cons = {"type": "ineq", "fun": lambda mu: L - np.sum(np.log((1 + np.cosh(mu)) / 2))}
    best = None
    for s in (0.5, 1.0, 2.0):
        r = minimize(lambda mu: -mu @ n, s * n, constraints=[cons], method="SLSQP", options={"ftol": 1e-13, "maxiter": 500})
        if best is None or r.fun < best.fun:
            best = r
    return -best.fun

if __name__ == "__main__":
    rng = np.random.default_rng(1)
    for k in (0.5, 0.9, 0.99):
        c = k / (1 - k)
        ax = m_dir([1, 0, 0], c); fd = m_dir([1, 1, 0], c); bd = m_dir([1, 1, 1], c)
        rnd = min(m_dir(np.abs(v), c) for v in rng.normal(size=(300, 3)))
        diag_closed = np.sqrt(3) * np.arccosh(2 * (1 + c) ** (1 / 3) - 1)
        print(f"k={k}: axis {ax:.4f}  face-diag {fd:.4f}  body-diag {bd:.4f} (closed {diag_closed:.4f})  min over 300 random dirs {rnd:.4f}")
