"""run2185: where the positive-energy spin-1/2 bands of run 1803's 16-component step are at rest (w = m)."""
import sys, os, math
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, run as R
M = R.model_A(); L = 16; m = math.pi / 4
B, W = R.bands(M, L, m)
q1 = 2 * np.pi * np.fft.fftfreq(L); Q = np.stack(np.meshgrid(q1, q1, q1, indexing="ij"), -1).reshape(-1, 3)
n_rest = (np.abs(W - m) < 1e-9).sum(1)
print("model A (run 1803's step), m = pi/4, grid 16^3: momenta q (site momentum, units of pi) with bands at rest (w = m), and how many of the four")
seen = {}
for i in np.where(n_rest > 0)[0]:
    key = tuple(sorted(np.round(np.abs(Q[i]) / np.pi, 3)))
    seen.setdefault(key, [0, int(n_rest[i])]); seen[key][0] += 1
for k, (cnt, nr) in sorted(seen.items()): print(f"  |q|/pi = {k}: {cnt} grid points, {nr} states at rest each")
print("  on the BCC sites q and q + (pi, pi, 0) are the same wave: Gamma = {(0,0,0), (pi,pi,0), ...} is ONE valley with 4 states (w type + theta type);")
print("  (pi/2, pi/2, 0)-type points: theta type only (cos 2 theta = prod cos 2q = 1): further valleys, 2 states each")
