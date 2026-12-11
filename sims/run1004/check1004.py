"""Engine check for run 1004: with matter fixed in time and no ramp, the walk's reading (V1 formulas) and the
field of V3 must obey the three-term rule to rounding."""
import numpy as np, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run981"))
from wave981 import avgL
from move1004 import down, up
N = 24; rng = np.random.default_rng(1)
k = np.where(rng.random((N, N, N)) < 0.3, 0.9 * rng.random((N, N, N)), 0.0)
print("up(down f) = avgL f:", np.abs(up(down(k)) - avgL(k)).max())
m = rng.normal(size=(N, N, N)); beta = rng.normal(size=(N, N, N)); stub = rng.normal(size=(N, N, N))
hist = []
for n in range(60):
    a = (1 - k) * m + np.sqrt(k * (1 - k)) * stub
    hist.append(a)
    beta = 2 * down(a) - beta
    m = m + 2 * up(beta) - 2 * a
    stub = stub - 2 * a * np.sqrt(k / (1 - k))
print("V1 residual:", max(np.abs(hist[t + 2] - (2 * hist[t + 1] - hist[t] + 4 * ((1 - k) * avgL(hist[t + 1]) - hist[t + 1]))).max() for t in range(58)))
a = rng.normal(size=(N, N, N)); beta = rng.normal(size=(N, N, N)); hist = [a]
for n in range(60):
    beta = 2 * down(a) - beta
    a = 2 * (1 - k) * up(beta) - a
    hist.append(a)
print("V3 residual:", max(np.abs(hist[t + 2] - (2 * hist[t + 1] - hist[t] + 4 * ((1 - k) * avgL(hist[t + 1]) - hist[t + 1]))).max() for t in range(58)))
