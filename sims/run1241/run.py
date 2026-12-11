"""Run 1241. Two bodies on the radius, both writing by the law, the field in time; no artificial centre.  See lab_notes.md.
Two round shells (each two amounts on the radius, a stand-in as before), the two-angle step of run 1236, turn m.
w = r*u obeys the plain rule in time with w(0) = 0 (the middle is an ordinary place).  Each writes, at each tick, minus the slope of that
tick's turn in the field times the meeting of in and out, times its amount; the mean of the last two ticks goes into the field.
Checked: half of what both write, less half the second change in time of sum(amount * m * <r^2>), is constant."""
import sys, numpy as np
m, G, R, T, h = 0.2, float(sys.argv[1]) if len(sys.argv) > 1 else 4.5, 3000, 9000, 100
amt = [5.0, 1.0]; R0 = [300.0, 600.0]; wd = 30.0
r = np.arange(R + 1).astype(float); rr = np.maximum(r, 1.0)
def ang(u):
    N = (1 - u) / (1 + u); L = (1 + u) ** 2; c = np.clip(N / L, -1, 1); th = np.arccos(c); sn = np.maximum(np.sqrt(1 - c * c), 1e-3)
    return m * N, th, -2 * m / (1 + u) ** 2, (4 - 2 * u) / ((1 + u) ** 4 * sn)
def pack(x0):
    A = np.exp(-(r - x0) ** 2 / (4 * wd * wd)).astype(complex); B = A.copy(); n = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); return A / n, B / n
bod = [list(pack(x)) for x in R0]; meet = lambda b: 2 * (b[0].conj() * b[1]).real
def field_of(s):
    src = G * s / rr; src[0] = 0; d = np.cumsum(src[::-1])[::-1] - src; return np.concatenate([[0], np.cumsum(d[:-1])])
alone = [amt[i] * (2 * m / (1 + field_of(amt[i] * 2 * m * meet(bod[i])) / rr) ** 2 * meet(bod[i])).sum() for i in range(2)]
w = np.zeros(R + 1)
for it in range(200):
    u = w / rr; s = sum(amt[i] * (2 * m / (1 + u) ** 2) * meet(bod[i]) for i in range(2)); wn = field_of(s)
    if np.abs(wn - w).max() < 1e-13: break
    w = 0.5 * (w + wn)
st = [amt[i] * ((2 * m / (1 + w / rr) ** 2) * meet(bod[i])).sum() for i in range(2)]
print(f"two shells, turn {m}, amounts {amt}, let go at rest at {R0}; strength {G}")
print(f"at the start: each alone would write {alone[0]:.4f} and {alone[1]:.4f} (sum {sum(alone):.4f}); together {st[0]:.4f} and {st[1]:.4f} (sum {sum(st):.4f}); seen at 900: {w[900] / G:.4f}")
print(f"   field at the inner shell {w[300] / 300:.4f}, at the outer {w[600] / 600:.4f}")
wp = w.copy(); last = [amt[i] * (2 * m / (1 + w / rr) ** 2) * meet(bod[i]) for i in range(2)]
Wt, I2, F9, MID, UM = [], [], [], [], []
for t in range(T + 1):
    u = w / rr; u[0] = u[1]; mu, th, dmu, dth = ang(u); sg = 1 if t % 2 == 0 else -1
    now = [-amt[i] * (dmu + sg * dth) * meet(bod[i]) for i in range(2)]
    for x in now: x[0] = 0; s = sum(0.5 * (now[i] + last[i]) for i in range(2))
    if t % 2 == 0:
        e = [abs(b[0]) ** 2 + abs(b[1]) ** 2 for b in bod]
        Wt.append([0.5 * (now[i] + last[i]).sum() for i in range(2)]); I2.append(sum(amt[i] * m * (e[i] * r * r).sum() for i in range(2)))
        F9.append(w[900] / G); MID.append([(e[i] * r).sum() for i in range(2)]); UM.append(u[2:].max())
    last = now; a = mu + sg * th; c, sn = np.cos(a), np.sin(a)
    for b in bod:
        A2 = c * b[0] - 1j * sn * b[1]; B2 = -1j * sn * b[0] + c * b[1]
        b[0] = np.roll(A2, -1); b[1] = np.roll(B2, 1); b[0][-1] = B2[-1]; b[1][0] = A2[0]
    src = G * s / rr; src[0] = 0; wn = np.roll(w, -1) + np.roll(w, 1) - wp + src; wn[0] = 0; wn[-1] = w[-2]; wp, w = w, wn
    if not np.isfinite(w).all(): print("   the field ran away at tick", t); break
Wt = np.array(Wt); I2 = np.array(I2); F9 = np.array(F9); MID = np.array(MID); UM = np.array(UM); k = h // 2; sm = lambda x, i: x[i - 5:i + 6].mean()
print("   tick   inner at  outer at  largest field   inner writes  outer writes  half of both   spread's term   what is left   seen at 900 (now)   written 600 ticks before")
out = []
for i in range(2 * k + 6, len(I2) - 2 * k, 200):
    Ipp = (sm(I2, i + k) - 2 * sm(I2, i) + sm(I2, i - k)) / h ** 2; w1, w2 = sm(Wt[:, 0], i), sm(Wt[:, 1], i); hb = (w1 + w2) / 2; left = hb - 0.5 * Ipp
    j = i - 300; ago = sm(Wt[:, 0], j) + sm(Wt[:, 1], j) if j > 6 else float('nan'); out.append((hb, left, UM[i]))
    print(f"  {2 * i:5d}   {MID[i, 0]:6.1f}    {MID[i, 1]:6.1f}     {UM[i]:.3f}        {w1:8.4f}      {w2:8.4f}     {hb:8.4f}       {0.5 * Ipp:+8.4f}       {left:8.4f}       {sm(F9, i):8.4f}            {ago:8.4f}")
out = np.array(out); cal = out[:, 2] < 0.2
print(f"half of both changes by {100 * (out[:, 0].max() / out[:, 0].min() - 1):.1f}%;  what is left changes by {100 * (out[:, 1].max() / out[:, 1].min() - 1):.1f}% (all), {100 * (out[cal, 1].max() / out[cal, 1].min() - 1):.1f}% (while the largest field is below 0.2)")
