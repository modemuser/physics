"""Run 1234. A body falls through a horizon, in a field that stays as it is.  See lab_notes.md.
Field: u = RH / r (the horizon at r = RH, where u = 1); clock N = (1 - u)/(1 + u), below nothing inside.
Body: the turn follows the clock, theta = m * N, on the eight links.  Nothing else."""
import sys, numpy as np
sys.path.insert(0, 'sims/run1224'); from netlib import *
n = 40; RH, R0, w, m, T = 12.0, 24.0, 4.0, 1.0, 220
net = Net(*lattice(n), 1.0); L = net.L; mid = np.array([L / 2] * 3); d = net.rel(mid); r = np.sqrt((d ** 2).sum(1))
u = RH / np.maximum(r, 1.0); N = clock(u); th = m * N
Nof = lambda x: (1 - RH / max(x, 1.0)) / (1 + RH / max(x, 1.0))
f = net.packet(mid + np.array([R0, 0, 0]), w); f /= np.sqrt((np.abs(f) ** 2).sum()); N0 = Nof(R0)
print(f"eight links, box {L:.0f}, {net.P} places; horizon at {RH}, start at rest at {R0}, width {w}, turn {m}")
print(f"clock at the start {N0:.4f}; mirror point by the clock at radius {RH * RH / R0:.2f}")
# frames for the movie: the plane through the middle (three layers so that both kinds of place show)
zi = np.abs(d[:, 2]) <= 1.01; gx = (d[zi, 0] + L / 2).astype(int) % int(L); gy = (d[zi, 1] + L / 2).astype(int) % int(L)
frames, rows = [], []
def measure(f, t):
    e = np.bincount(net.dst, weights=np.abs(f) ** 2, minlength=net.P); tot = e.sum(); x = (e[:, None] * d).sum(0) / tot
    sx = np.sqrt((e * (d[:, 0] - x[0]) ** 2).sum() / tot); inside = e[r < RH].sum() / tot
    img = np.zeros((int(L), int(L))); np.add.at(img, (gy, gx), e[zi]); frames.append(img)
    rows.append((t, x[0], np.hypot(x[1], x[2]), sx, inside, tot))
for t in range(T + 1):
    if t % 2 == 0: measure(f, t)
    f = net.step_body(f, th)
rows = np.array(rows)
print(" tick   middle   off the line  width along x  share inside   squares     speed    law's speed   speed/law")
for i in range(0, len(rows), 5):
    t, x, off, sx, ins, tot = rows[i]
    if i + 1 < len(rows) and i > 0:
        v = -(rows[i + 1, 1] - rows[i - 1, 1]) / (rows[i + 1, 0] - rows[i - 1, 0]); law2 = 1 - np.sin(m * Nof(abs(x))) ** 2 / np.sin(m * N0) ** 2
        law = np.sqrt(max(law2, 0)); extra = f"  {v:+.4f}    {law:.4f}       {abs(v) / law if law > 0.05 else float('nan'):.3f}"
    else: extra = ''
    print(f" {int(t):4d}  {x:+8.3f}   {off:.1e}     {sx:6.3f}       {ins:6.4f}     {tot:.12f}" + extra)
k = np.argmin(rows[:, 1]); print(f"\nfurthest in: middle at {rows[k, 1]:+.3f} at tick {int(rows[k, 0])} (mirror point {RH * RH / R0:.2f})")
cross = [int(rows[i, 0]) for i in range(1, len(rows)) if (rows[i - 1, 1] - RH) * (rows[i, 1] - RH) < 0]; print("the middle crosses the horizon at ticks about", cross)
print(f"largest share inside: {rows[:, 4].max():.4f};  squares kept to {np.abs(rows[:, 5] - 1).max():.1e}")
np.savez_compressed('sims/run1234/frames.npz', frames=np.array(frames, dtype=np.float32), rows=rows, RH=RH, R0=R0, L=L)
