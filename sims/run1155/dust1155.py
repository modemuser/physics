"""Run 1155: a closed world of matter alone: the sum sets h (see lab_notes.md)."""
import math, json, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); m = 10                      # the 1000 cells with all coordinates even, spacing 2 in a 20^3 box
q = 2 * np.pi * np.arange(m) / m       # phase per sub-cell step (two lattice cells)
cq = np.cos(q / 2 * 1.0)                                                         # one lattice cell is half a sub-cell step
# avg over (+-1,+-1,+-1) has the factor cos(q0/2) cos(q1/2) cos(q2/2) per lattice step in sub-cell phases; two steps: its square
C = (cq.reshape(m, 1, 1) * cq.reshape(1, m, 1) * cq.reshape(1, 1, m)) ** 2; LAM = C - 1.0
def lap(f): return np.real(np.fft.ifftn(LAM * np.fft.fftn(f)))
def solve(rhs):
    F = np.fft.fftn(rhs); out = np.zeros_like(F); ok = np.abs(LAM) > 1e-12; out[ok] = F[ok] / LAM[ok]; return np.real(np.fft.ifftn(out))
masses = {(2, 3, 5): 0.02, (7, 1, 8): 0.03, (5, 6, 2): 0.01, (8, 8, 4): 0.025, (1, 7, 9): 0.015}; S0 = sum(masses.values()); ncell = m ** 3
def state(B, tol=1e-13):
    eta = np.full((m,) * 3, B / 2); src = np.zeros((m,) * 3)
    for c, s in masses.items(): src[c] = s / B
    for it in range(200):
        h2 = src.sum() / (48 * (eta ** 5).sum()); rhs = 48 * eta ** 5 * h2 - src; new = B / 2 + solve(rhs - rhs.mean()); new += B / 2 - new.mean()
        if np.abs(new - eta).max() < tol: eta = new; break
        eta = new
    h2 = src.sum() / (48 * (eta ** 5).sum()); res = float(np.abs(lap(eta) - (48 * eta ** 5 * h2 - src)).max())
    return eta, h2, res, it
print("check of the second difference on a plane wave:", float(np.abs(lap(np.cos(q.reshape(m, 1, 1) * np.arange(m).reshape(m, 1, 1) * 0 + 2 * np.pi * np.arange(m).reshape(m, 1, 1) / m) + 0 * C) - LAM[1, 0, 0] * (np.cos(2 * np.pi * np.arange(m).reshape(m, 1, 1) / m) + 0 * C)).max()))
OUT = {}
for B in (1.0, 2.0, 4.0):
    eta, h2, res, it = state(B); even = (2.0 / 3.0) * S0 / (ncell * B ** 6)
    print("D1/D2. budget %.1f: settled in %d rounds, residual %.1e; eta from %.5f to %.5f (B/2 = %.2f); h^2 = %.6e, even world's %.6e, ratio %.4f; h = %.5e" % (B, it, res, float(eta.min()), float(eta.max()), B / 2, h2, even, h2 / even, math.sqrt(h2)))
    OUT["B%g" % B] = dict(h2=h2, even=even)
B = 1.0; hist = []
for t in range(3001):
    hist.append(B); eta, h2, res, it = state(B, 1e-11); B = B * (1 + math.sqrt(h2))
hist = np.array(hist); ts = np.arange(len(hist)); B3 = hist ** 3; s1 = (B3[500] - B3[0]) / 500; s2 = (B3[3000] - B3[2500]) / 500
c = math.sqrt((2.0 / 3.0) * S0 / ncell)
print("D3. B^3: slope over the first 500 steps %.6e, over the last 500 %.6e (change %.2f%%); the even world's 3c = %.6e; budget at the end %.4f" % (s1, s2, 100 * (s2 / s1 - 1), 3 * c, hist[-1]))
off = B3[0] / s1; p = np.polyfit(np.log(ts[200:] + off), np.log(hist[200:] ** 2), 1)[0]; print("    power of a = B^2 against (step + %.1f): %.4f" % (off, p))
OUT["slope"] = [float(s1), float(s2)]; OUT["power"] = float(p)
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
