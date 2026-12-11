"""Run 1235. A round shell falls through a horizon, and the field moves too.  See lab_notes.md.
Everything depends on the radius r alone.
Field: w = r*u obeys the plain rule in time on the radius, w(t+1) + w(t-1) = w(r+1) + w(r-1) + (what is written at r)/r; w(0) = RH is the centre.
Shell: two amounts on the radius, A going in and B going out; a tick is the coin (cos th, -i sin th), th = m*N(u), then one step.  (A stand-in for a round shell.)
Written at r: (minus the slope of the turn in the field) x (the meeting of A and B) = G * 2m/(1+u)^2 * 2 Re(conj(A) B)."""
import sys, numpy as np
RH, R0, wd, m = 300.0, 600.0, 30.0, 1.2
R = 2600; r = np.arange(R + 1).astype(float); rr = np.maximum(r, 1.0)
def clock(u): return (1 - u) / (1 + u)
def go(q0, T=2600, every=20, tag=''):
    A = np.exp(-(r - R0) ** 2 / (4 * wd * wd)).astype(complex); B = A.copy(); nrm = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); A /= nrm; B /= nrm
    meet = lambda A, B: 2 * (np.conj(A) * B).real
    # the field at rest that fits what the shell writes at the start
    w = np.full(R + 1, RH); G = 1.0
    for it in range(60):
        u = w / rr; s = (2 * m / (1 + u) ** 2) * meet(A, B); G = q0 / s.sum(); src = G * s / rr; src[0] = 0
        d = np.cumsum(src[::-1])[::-1] - src; wn = RH + np.concatenate([[0], np.cumsum(d[:-1])]);
        if np.abs(wn - w).max() < 1e-12: w = wn; break
        w = wn
    wp = w.copy(); rows, frames = [], []
    for t in range(T + 1):
        u = w / rr; e = abs(A) ** 2 + abs(B) ** 2; s = G * (2 * m / (1 + u) ** 2) * meet(A, B)
        if t % every == 0:
            tot = e.sum(); mid = (e * r).sum() / tot; hz = np.where(w >= rr)[0]; rh = float(hz.max()) if len(hz) else 0.0
            rows.append((t, mid, np.sqrt((e * (r - mid) ** 2).sum() / tot), e[r < rh].sum() / tot, tot, s.sum(), w[2000] - RH, rh, w[900] - RH))
            frames.append(np.stack([e[:1200:3], (w - RH)[:1200:3]]).astype(np.float32))
        th = m * clock(u); c, sn = np.cos(th), np.sin(th)
        A2 = c * A - 1j * sn * B; B2 = -1j * sn * A + c * B
        An = np.roll(A2, -1); Bn = np.roll(B2, 1); An[-1] = 0; Bn[0] = -A2[0]          # A goes in, B goes out; at the centre what goes in comes out
        A, B = An, Bn
        src = s / rr; src[0] = 0
        wn = np.roll(w, -1) + np.roll(w, 1) - wp + src; wn[0] = RH; wn[-1] = w[-2]       # the centre is fixed; at the far end the field leaves
        wp, w = w, wn
    rows = np.array(rows)
    print(f"\nshell that writes {q0} at the start (the centre alone: {RH:.0f}); horizon at the start at {rows[0, 7]:.0f}")
    print(" tick   middle   width  share inside  written now   far field at 900  at 2000   horizon at")
    for i in range(0, len(rows), 10):
        t, mid, sx, ins, tot, wr, far, rh, f9 = rows[i]; print(f" {int(t):4d}  {mid:7.1f}  {sx:6.1f}    {ins:6.3f}     {wr:+8.3f}       {f9:+8.3f}     {far:+8.3f}     {rh:6.1f}")
    k = np.argmin(rows[:, 1]); print(f"furthest in: {rows[k, 1]:.1f} at tick {int(rows[k, 0])};  squares kept to {np.abs(rows[:, 4] - 1).max():.1e};  written: from {rows[0, 5]:+.3f} down to {rows[:, 5].min():+.3f}")
    print(f"far field at 900 less the centre's: start {rows[0, 8]:+.3f}, lowest {rows[:, 8].min():+.3f} at tick {int(rows[np.argmin(rows[:, 8]), 0])}, highest {rows[:, 8].max():+.3f};  horizon: from {rows[0, 7]:.0f}, between {rows[:, 7].min():.0f} and {rows[:, 7].max():.0f}")
    np.savez_compressed(f'sims/run1235/shell{tag}.npz', frames=np.array(frames), rows=rows, RH=RH, R0=R0)
    return rows
print(f"the radius as a line of {R} places; centre's horizon at {RH:.0f}; a shell of width {wd:.0f} let go at rest at {R0:.0f}, turn {m}")
go(3.0, tag='_light'); go(60.0, tag='_heavy')
# a longer look at the heavy shell: where does it end up?  (predicted: at the horizon, writing nothing)
if len(sys.argv) > 1 and sys.argv[1] == 'long':
    rows = go(60.0, T=14000, every=100, tag='_long')
    print("\nthe heavy shell, long: averages over stretches of 2000 ticks")
    for a in range(0, 14000, 2000):
        sel = (rows[:, 0] >= a) & (rows[:, 0] < a + 2000)
        print(f"   ticks {a:5d} to {a + 2000:5d}: middle {rows[sel, 1].mean():6.1f} (between {rows[sel, 1].min():5.1f} and {rows[sel, 1].max():5.1f}), width {rows[sel, 2].mean():5.1f}, share inside {rows[sel, 3].mean():.3f}, written {rows[sel, 5].mean():+7.3f}, far field at 900 {rows[sel, 8].mean():+7.3f}, horizon {rows[sel, 7].mean():6.1f}")
