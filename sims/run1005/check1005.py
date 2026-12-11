"""Engine checks for run 1005 on a small box."""
import numpy as np
from bcc1005 import down, up, simulate, G0
N = 20
rng = np.random.default_rng(3)
# 1. static random matter on both kinds of site: each sheet obeys the half-step rule and hence the three-term
#    rule at every second tick; a fixed point u = (1 - k) mean u stays fixed.
kE = np.where(rng.random((N, N, N)) < 0.3, 0.8 * rng.random((N, N, N)), 0.0)
kO = np.where(rng.random((N, N, N)) < 0.3, 0.8 * rng.random((N, N, N)), 0.0)
E = rng.normal(size=(N, N, N)); Eo = rng.normal(size=(N, N, N)); O = rng.normal(size=(N, N, N)); Oo = rng.normal(size=(N, N, N))
hist = [E]
for t in range(40):
    En = 2 * (1 - kE) * up(O) - Eo; On = 2 * (1 - kO) * down(E) - Oo
    Eo, E, Oo, O = E, En, O, On
    hist.append(E)
# E at ticks t, t+2, t+4 with matter on both sublattices: E(t+2) + 2 E(t) + E(t-2) = 4 (1-kE) up((1-kO) down E(t))
r = max(np.abs(hist[t + 2] + 2 * hist[t] + hist[t - 2] - 4 * (1 - kE) * up((1 - kO) * down(hist[t]))).max() for t in range(2, 38))
print("two ticks = one step of the kernel with matter on both kinds of site, residual", r)
# 2. uniform stays uniform, both sheets
res = simulate("zigzag_0", 16, 40, 10)
print("zigzag at rest, 16^3, 40 ticks: sheet B deviation", res["B_dev"], " Q on A", res["QA"][-2:], " proven", 1 / G0)
