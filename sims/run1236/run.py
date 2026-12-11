"""Run 1236. The fall towards a horizon with clock AND ruler in the body's step.  See lab_notes.md.
One line.  Field u = RH/|x| (kept as it is), clock N = (1-u)/(1+u), ruler L = (1+u)^2.
Step (TWOANGLES, runs 1012 and 1211): the turn is mu + th at one tick and mu - th at the next, mu = m*N, cos th = N/L.
A tick: the coin (cos a, -i sin a) on the two amounts A (going in) and B (going out), then one step."""
import sys, numpy as np
RH, R0, wd = 300.0, 600.0, 30.0
T = int(sys.argv[1]) if len(sys.argv) > 1 else 40000; m = float(sys.argv[2]) if len(sys.argv) > 2 else 0.2
X = 2400; x = np.arange(0, X + 1).astype(float); r = np.maximum(x, 1.0); u = RH / r; N = (1 - u) / (1 + u); Lr = (1 + u) ** 2
mu = m * N; th = np.arccos(np.clip(N / Lr, -1, 1)); cs = [(np.cos(mu + th), np.sin(mu + th)), (np.cos(mu - th), np.sin(mu - th))]
A = np.exp(-(x - R0) ** 2 / (4 * wd * wd)).astype(complex); B = A.copy(); nrm = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); A /= nrm; B /= nrm
rows, prof = [], []
for t in range(T + 1):
    if t % 200 == 0:
        e = abs(A) ** 2 + abs(B) ** 2; tot = e.sum(); mx = (e * x).sum() / tot; sx = np.sqrt((e * (x - mx) ** 2).sum() / tot)
        ph = np.angle(A[1:] * np.conj(A[:-1])); kk = (np.abs(ph) * (abs(A[1:]) ** 2)).sum() / (abs(A[1:]) ** 2).sum()
        rows.append((t, mx, sx, e[x < RH].sum() / tot, tot, 2 * (np.conj(A) * B).real.sum() / tot, kk, x[np.argmax(e)])); prof.append(e[::2].astype(np.float32))
    c, s = cs[t % 2]; A2 = c * A - 1j * s * B; B2 = -1j * s * A + c * B
    A = np.roll(A2, -1); B = np.roll(B2, 1); A[-1] = B2[-1]; B[0] = A2[0]        # what reaches an end comes back: nothing is lost
rows = np.array(rows)
print(f"one line; horizon at {RH:.0f}; a body let go at rest at {R0:.0f}, width {wd:.0f}, turn {m}; with the ruler: light's speed there is clock over ruler")
E0 = m * N[int(R0)]; print(f"phase a tick at the start {E0:.4f}; a body is a body here only while its turn is below 1/ruler: m*L = {m * Lr[int(R0)]:.2f} at the start, {m * 4:.2f} at the horizon")
print(f"by hand: its wave number reaches a quarter turn a link (as short as a net allows) where light's speed is sin of that phase: gap {8 * RH * np.sin(E0):.0f}")
print(f"light's speed at the start {N[int(R0)] / Lr[int(R0)]:.4f}; by hand the gap to the horizon shrinks by 1 part in {8 * RH:.0f} a tick near it")
print("  tick   middle   highest at  gap to horizon   width   share inside  squares      meeting/squares   mean wave number of what goes in")
for i in range(0, len(rows), max(1, len(rows) // 22)):
    t, mx, sx, ins, tot, wr, kk, pk = rows[i]; print(f" {int(t):6d}  {mx:7.2f}   {pk:7.1f}    {mx - RH:9.3f}     {sx:6.2f}    {ins:.2e}   {tot:.10f}     {wr:+.4f}            {kk:.3f}")
g = rows[:, 1] - RH; ok = (g > 0.5) & (g < 60) & (rows[:, 0] > 0)
if ok.sum() > 4:
    p = np.polyfit(rows[ok, 0], np.log(g[ok]), 1); print(f"\nwhile the gap is between 60 and 0.5: it shrinks by 1 part in {-1 / p[0]:.0f} a tick (by hand: {8 * RH:.0f})")
print(f"largest share ever inside: {rows[:, 3].max():.2e};  squares kept to {np.abs(rows[:, 4] - 1).max():.1e};  nearest: {g.min():+.3f} at tick {int(rows[np.argmin(g), 0])};  at the end: gap {g[-1]:+.3f}, width {rows[-1, 2]:.2f}")
np.savez_compressed(f'sims/run1236/fall_m{m}.npz', prof=np.array(prof), rows=rows, RH=RH, R0=R0)
