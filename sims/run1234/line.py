"""Run 1234, second part: the same on one line, with a horizon far larger than the body's wavelength.
Along an axis a body is two amounts, A going forward and B going back; a tick is the coin (cos th, -i sin th) and one step.
Field u = RH/|x|, clock N = (1-u)/(1+u), th = m*N.  See lab_notes.md."""
import numpy as np
RH, R0, w, m, T = 300.0, 600.0, 30.0, 1.2, 4200
X = 900; x = np.arange(-X, X + 1).astype(float); r = np.maximum(np.abs(x), 1.0); N = (1 - RH / r) / (1 + RH / r); th = m * N
c, s = np.cos(th), np.sin(th); Nof = lambda q: (1 - RH / max(abs(q), 1.0)) / (1 + RH / max(abs(q), 1.0)); N0 = Nof(R0)
A = np.exp(-(x - R0) ** 2 / (4 * w * w)).astype(complex); B = A.copy(); nrm = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); A /= nrm; B /= nrm
rows, prof = [], []
for t in range(T + 1):
    if t % 20 == 0:
        e = abs(A) ** 2 + abs(B) ** 2; tot = e.sum(); mx = (e * x).sum() / tot; sx = np.sqrt((e * (x - mx) ** 2).sum() / tot)
        rows.append((t, mx, sx, e[np.abs(x) < RH].sum() / tot, tot, 4 * (np.conj(A) * B).real.sum() / (2 * tot), (e[x < 0]).sum() / tot)); prof.append(e[::4].astype(np.float32))
    A2 = c * A - 1j * s * B; B2 = -1j * s * A + c * B; A = np.roll(A2, 1); B = np.roll(B2, -1)
rows = np.array(rows)
print(f"one line; horizon at {RH:.0f}, start at rest at {R0:.0f}, width {w:.0f}, turn {m}; clock at the start {N0:.4f}; mirror point {RH * RH / R0:.0f}")
print(f"phase a tick at the start {m * N0:.3f}: wavelength at the horizon about {2 * np.pi / (m * N0):.0f} places, against a horizon of {RH:.0f}")
print(" tick   middle    width   share inside   speed    law's speed  speed/law   written/squares   share past the middle")
for i in range(0, len(rows), 10):
    t, mx, sx, ins, tot, wr, neg = rows[i]
    if 0 < i < len(rows) - 1:
        v = (rows[i + 1, 1] - rows[i - 1, 1]) / (rows[i + 1, 0] - rows[i - 1, 0]); law2 = 1 - np.sin(m * Nof(mx)) ** 2 / np.sin(m * N0) ** 2; law = np.sqrt(max(law2, 0))
        extra = f"  {v:+.4f}    {law:.4f}     {abs(v) / law if law > 0.1 else float('nan'):.3f}"
    else: extra = "                                  "
    print(f" {int(t):4d}  {mx:+8.2f}  {sx:6.2f}    {ins:6.4f}   " + extra + f"        {wr:+.4f}            {neg:.4f}")
k = np.argmin(rows[:, 1]); print(f"\nfurthest in: {rows[k, 1]:+.2f} at tick {int(rows[k, 0])} (mirror point {RH * RH / R0:.0f}); squares kept to {np.abs(rows[:, 4] - 1).max():.1e}")
cross = [int(rows[i, 0]) for i in range(1, len(rows)) if (rows[i - 1, 1] - RH) * (rows[i, 1] - RH) < 0]; print("the middle crosses the horizon at ticks about", cross)
back = np.argmax(rows[k:, 1]) + k; print(f"back out to {rows[back, 1]:+.2f} at tick {int(rows[back, 0])}")
np.savez_compressed('sims/run1234/line.npz', prof=np.array(prof), rows=rows, x=x[::4], RH=RH, R0=R0)
