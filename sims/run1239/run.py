"""Run 1239. Is what a falling body writes its energy plus half the second change in time of its spread?  See lab_notes.md.
A weak, still field (centre RH, u = RH/r); the two-angle step of run 1236; turn m.  Checked term by term:
   half the writing  =  phase a tick  +  (m/2) d^2<r^2>/dt^2  +  m <U>,   U = 2u the clock's potential."""
import sys, numpy as np
RH = float(sys.argv[1]) if len(sys.argv) > 1 else 10.0
m, R0, wd, R, T, h = 0.2, 400.0, 30.0, 1500, 3400, 100
r = np.arange(R + 1).astype(float); u = RH / np.maximum(r, RH)
N = (1 - u) / (1 + u); L = (1 + u) ** 2; mu = m * N; th = np.arccos(np.clip(N / L, -1, 1)); sn = np.maximum(np.sin(th), 1e-6)
dmu = -2 * m / (1 + u) ** 2; dth = (4 - 2 * u) / ((1 + u) ** 4 * sn)
A = np.exp(-(r - R0) ** 2 / (4 * wd * wd)).astype(complex); B = A.copy(); n = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); A /= n; B /= n
W, R2, U, PH, MID = [], [], [], [], []; last = None; prev = None
for t in range(T + 1):
    sg = 1 if t % 2 == 0 else -1; M = 2 * (A.conj() * B).real; now = -((dmu + sg * dth) * M).sum()
    if t % 2 == 0:
        e = abs(A) ** 2 + abs(B) ** 2
        if prev is not None: PH.append(-np.angle((prev[0].conj() * A).sum() + (prev[1].conj() * B).sum()) / 2)
        prev = (A.copy(), B.copy()); R2.append((e * r * r).sum()); U.append((e * 2 * u).sum()); MID.append((e * r).sum()); W.append(None if last is None else 0.5 * (now + last))
    last = now; a = mu + sg * th; c, s = np.cos(a), np.sin(a)
    A2 = c * A - 1j * s * B; B2 = -1j * s * A + c * B; A = np.roll(A2, -1); B = np.roll(B2, 1); A[-1] = B2[-1]; B[0] = A2[0]
R2 = np.array(R2); U = np.array(U); PH = np.array(PH); W = np.array([w if w is not None else np.nan for w in W]); k = h // 2
sm = lambda x, i: x[i - 5:i + 6].mean()
print(f"centre {RH:.0f}, turn {m}, let go at rest at {R0:.0f} (field there {RH / R0:.4f}); phase a tick: {PH.mean():.6f} (kept to {PH.std():.1e})")
print("   tick   middle   field    half the writing   spread's term   partner's term   what is left   phase a tick   left/phase")
out = []
for i in range(2 * k, len(R2) - 2 * k, 150):
    Ipp = (sm(R2, i + k) - 2 * sm(R2, i) + sm(R2, i - k)) / h ** 2; hw = sm(W, i) / 2; sp = 0.5 * m * Ipp; pt = m * sm(U, i); left = hw - sp - pt
    out.append((hw, left)); print(f"  {2 * i:5d}   {MID[i]:6.1f}   {RH / MID[i]:.4f}      {hw:.6f}        {sp:+.6f}        {pt:.6f}       {left:.6f}      {PH[i]:.6f}     {left / PH[i]:.4f}")
out = np.array(out); print(f"half the writing changes by {100 * (out[:, 0].max() / out[:, 0].min() - 1):.1f}%;  what is left changes by {100 * (out[:, 1].max() / out[:, 1].min() - 1):.2f}%")
