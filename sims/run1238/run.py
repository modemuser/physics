"""Run 1238. Is the growth of what a falling body writes (run 1237) the law's own?  See lab_notes.md.
Part A: one wave number in an even field; the two-angle step as a 2x2 table; mean of two ticks' writing against minus the slope of the phase a tick.
Part B: the fall of run 1236 (field kept still): the writing split into the clock's part and the ruler's part."""
import numpy as np
m = 0.02
def ang(u):
    N = (1 - u) / (1 + u); L = (1 + u) ** 2; th = np.arccos(np.clip(N / L, -1, 1))
    return m * N, th, -2 * m / (1 + u) ** 2, (4 - 2 * u) / ((1 + u) ** 4 * np.maximum(np.sin(th), 1e-9))
C = lambda a: np.array([[np.cos(a), -1j * np.sin(a)], [-1j * np.sin(a), np.cos(a)]])
sx = np.array([[0, 1], [1, 0]])
def wave(u, k):
    mu, th, dmu, dth = ang(u); D = np.diag([np.exp(1j * k), np.exp(-1j * k)])
    U = D @ C(mu - th) @ D @ C(mu + th); ev, V = np.linalg.eig(U); E = -np.angle(ev) / 2; j = np.argmax(E); p = V[:, j] / np.linalg.norm(V[:, j])
    M1 = (p.conj() @ sx @ p).real; p2 = D @ C(mu + th) @ p; M2 = (p2.conj() @ sx @ p2).real
    return E[j], -0.5 * dmu * (M1 + M2), -0.5 * dth * (M1 - M2)
print("A. one wave number in an even field (turn 0.02)")
print("   field   wave number   phase a tick   clock's part   ruler's part   sum        minus slope of phase   difference   speed   sum/at rest   1+3v^2/2")
worst = 0
for u in (0.01, 0.1, 0.5, 0.9, 0.97):
    rest = None
    for k in (0.0, 0.002, 0.01, 0.05, 0.3, 1.0, 1.5):
        E, a, b = wave(u, k); h = 1e-6; sl = -(wave(u + h, k)[0] - wave(u - h, k)[0]) / (2 * h); v = (wave(u, k + 1e-6)[0] - wave(u, k - 1e-6)[0]) / 2e-6
        rest = rest or a + b; worst = max(worst, abs(a + b - sl))
        print(f"   {u:5.2f}    {k:6.3f}       {E:9.6f}     {a:9.6f}     {b:9.6f}    {a + b:9.6f}     {sl:9.6f}          {a + b - sl:+.1e}   {v:6.3f}   {(a + b) / rest:8.3f}     {1 + 1.5 * v * v:6.3f}")
print(f"   largest difference between the writing and minus the slope of the phase: {worst:.1e}")
print("\nB. the fall of run 1236, field kept still (horizon 300, let go at rest at 600, width 30)")
RH, R0, wd, R = 300.0, 600.0, 30.0, 3000; r = np.arange(R + 1).astype(float); u = RH / np.maximum(r, RH)
mu, th, dmu, dth = ang(u); sn = np.maximum(np.sin(th), 1e-3); dth = (4 - 2 * u) / ((1 + u) ** 4 * sn)
A = np.exp(-(r - R0) ** 2 / (4 * wd * wd)).astype(complex); A[r <= RH] = 0; B = A.copy(); n = np.sqrt((abs(A) ** 2 + abs(B) ** 2).sum()); A /= n; B /= n
print("   tick   middle   gap    clock's part   ruler's part   sum     sum/start   field at middle   ruler's bound (4-2u)/(1+u)^4")
last = None; s0 = None
for t in range(24001):
    sg = 1 if t % 2 == 0 else -1; M = 2 * (A.conj() * B).real; now = (-(dmu * M).sum(), -(sg * dth * M).sum())
    if last is not None and t % 1500 == 0:
        a = 0.5 * (now[0] + last[0]); b = 0.5 * (now[1] + last[1]); e = abs(A) ** 2 + abs(B) ** 2; mid = (e * r).sum(); um = RH / mid; s0 = s0 or a + b
        print(f"  {t:6d}  {mid:7.1f}  {mid - RH:6.1f}    {a:9.5f}     {b:9.5f}   {a + b:8.5f}   {(a + b) / s0:6.2f}       {um:5.3f}          {(4 - 2 * um) / (1 + um) ** 4:6.4f}")
    last = now; a_ = mu + sg * th; c, s = np.cos(a_), np.sin(a_)
    A2 = c * A - 1j * s * B; B2 = -1j * s * A + c * B; A = np.roll(A2, -1); B = np.roll(B2, 1); A[-1] = B2[-1]; B[0] = A2[0]
