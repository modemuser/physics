"""Run 1240. As run 1237, and the centre responds: it writes RH/(1 + slope of the field at the centre)^2 (STA-071).  See lab_notes.md.
As run 1235 (everything on the radius; w = r*u obeys the plain rule in time; the centre is w(0) = RH), with the step of run 1236:
the turn is mu + th at one tick and mu - th at the next, mu = m*N(u), cos th = N/L, L = (1+u)^2.
Written: minus the slope of the tick's turn in the field, times the meeting of in and out; the mean of the last two ticks (the smooth form of 19 Nov)."""
import sys, numpy as np
RH, R0, wd = 300.0, 600.0, 30.0
m = float(sys.argv[2]) if len(sys.argv) > 2 else 0.02
R = 3000; r = np.arange(R + 1).astype(float); rr = np.maximum(r, 1.0)
def angles(u):
    N = (1 - u) / (1 + u); L = (1 + u) ** 2; c = np.clip(N / L, -1, 1); th = np.arccos(c); sn = np.maximum(np.sqrt(1 - c * c), 1e-3)
    dmu = -2 * m / (1 + u) ** 2; dth = (4 - 2 * u) / ((1 + u) ** 4 * sn)
    return m * N, th, dmu, dth
def centre(w1):
    s = 0.0
    for _ in range(40):
        f = RH / (1 + s) ** 2 + s - w1; s -= f / (1 - 2 * RH / (1 + s) ** 3)
    return w1 - s
def go(q0, T, every, tag):
    A = np.exp(-(r - R0) ** 2 / (4 * wd * wd)).astype(complex); B = A.copy(); nrm = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); A /= nrm; B /= nrm
    meet = lambda A, B: 2 * (np.conj(A) * B).real
    w = np.full(R + 1, RH); G = 1.0
    for it in range(80):
        u = w / rr; s = (2 * m / (1 + u) ** 2) * meet(A, B); G = q0 / s.sum(); src = G * s / rr; src[0] = 0
        d = np.cumsum(src[::-1])[::-1] - src; wn = (RH / (1 + d[0]) ** 2 if RESP else RH) + np.concatenate([[0], np.cumsum(d[:-1])])
        if np.abs(wn - w).max() < 1e-12: w = wn; break
        w = wn
    wp = w.copy(); rows, frames = [], []; s_last = G * (2 * m / (1 + w / rr) ** 2) * meet(A, B)
    for t in range(T + 1):
        u = w / rr; mu, th, dmu, dth = angles(u); sg = 1 if t % 2 == 0 else -1
        s_now = -G * (dmu + sg * dth) * meet(A, B); s = 0.5 * (s_now + s_last); s_last = s_now
        if t % every == 0:
            e = abs(A) ** 2 + abs(B) ** 2; tot = e.sum(); mid = (e * r).sum() / tot; hz = np.where(w >= rr)[0]; rh = float(hz.max()) if len(hz) else 0.0
            rows.append((t, mid, np.sqrt((e * (r - mid) ** 2).sum() / tot), e[r < rh].sum() / tot, tot, s.sum(), w[0], rh, w[900], mid - rh))
            frames.append(np.stack([e[:1200:3], (w - RH)[:1200:3]]).astype(np.float32))
        a = mu + sg * th; c, sn = np.cos(a), np.sin(a)
        A2 = c * A - 1j * sn * B; B2 = -1j * sn * A + c * B
        An = np.roll(A2, -1); Bn = np.roll(B2, 1); An[-1] = B2[-1]; Bn[0] = A2[0]
        A, B = An, Bn
        src = s / rr; src[0] = 0
        wn = np.roll(w, -1) + np.roll(w, 1) - wp + src; wn[0] = centre(wn[1]) if RESP else RH; wn[-1] = w[-2]
        wp, w = w, wn
        if not np.isfinite(w).all(): print("   the field ran away at tick", t); break
    rows = np.array(rows)
    print(f"\nshell of turn {m} that writes {q0} at the start (the centre alone: {RH:.0f}); horizon at the start at {rows[0, 7]:.0f}")
    print("   tick   middle   gap to horizon  width   share inside   shell writes   centre writes   weight seen at 900   horizon at")
    for i in range(0, len(rows), max(1, len(rows) // 24)):
        t, mid, sx, ins, tot, wr, far, rh, f9, gap = rows[i]; print(f" {int(t):6d}  {mid:7.1f}    {gap:8.1f}     {sx:6.1f}    {ins:.1e}      {wr:+9.3f}      {far:8.2f}        {f9:8.2f}          {rh:6.1f}")
    tops = [rows[i, 1] for i in range(1, len(rows) - 1) if rows[i, 1] > rows[i - 1, 1] and rows[i, 1] >= rows[i + 1, 1] and rows[i, 1] > rows[:, 1].mean()]
    print(f"squares kept to {np.abs(rows[:, 4] - 1).max():.1e};  largest share inside {rows[:, 3].max():.1e};  nearest gap {rows[:, 9].min():.1f};  horizon between {rows[:, 7].min():.0f} and {rows[:, 7].max():.0f};  weight seen at 900 between {rows[1:, 8].min():.1f} and {rows[1:, 8].max():.1f}")
    print("   tops of the swings: " + " ".join(f"{x:.0f}" for x in tops[:14]))
    np.savez_compressed(f'sims/run1240/shell{tag}.npz', frames=np.array(frames), rows=rows, RH=RH, R0=R0)
T = int(sys.argv[1]) if len(sys.argv) > 1 else 80000
print(f"the radius as a line of {R} places; centre's horizon at {RH:.0f}; a shell of width {wd:.0f} let go at rest at {R0:.0f}")
RESP = False; go(60.0, T, 400, '_fixed'); RESP = True; go(60.0, T, 400, '_responds')
