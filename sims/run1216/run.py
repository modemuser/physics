"""Run 1216 (second go: a line of 640 places so that nothing reaches the edge in 240 ticks;
the first go, 200 places, let the fastest parts wrap round after 75 ticks). Two walkers on a line, joint amplitudes Psi[x, y, cA, cB].
A tick, in each possibility (x, y), d = soft distance:
  A turns (coin) by thA = m*(1 - k/d)   (mass times the clock where it is, in full)
  B turns (coin) by thB = m*(1 - k/d)
  the field gives one share back: phase exp(-i * m*k/d)
  then each amount goes one link on.
Slow bodies: the pair's part uses the present distance.
Case 1: B held at one place (it still ticks: phase exp(-i*thB)).  Compare with the present rule:
        one walker with coin angle m*(1 - k/|x - y0|).
Case 2: both walk."""
import numpy as np
N = 640; m = 0.6; k = 3.0; soft = 4.0; T = 240
x = np.arange(N)
def dist(a, b): return np.sqrt((a - b) ** 2 + soft ** 2)
def packet(c, w=7.0):
    g = np.exp(-(x - c) ** 2 / (4 * w * w)).astype(complex)
    psi = np.zeros((N, 2), complex); psi[:, 0] = g; psi[:, 1] = g      # at rest: both directions alike
    return psi / np.linalg.norm(psi)
def coin(psi, th, axis):
    c, s = np.cos(th), np.sin(th)
    a = np.take(psi, 0, axis=axis); b = np.take(psi, 1, axis=axis)
    return np.stack([c * a - 1j * s * b, -1j * s * a + c * b], axis=axis)

# ---- Case 1: B held at y0
xa0, y0 = 290, 340
d1 = dist(x, y0)
single = packet(xa0)
joint = packet(xa0).copy()            # B's place is one: the grid is A's amplitudes times one number
worst = 0.0
for t in range(T):
    th = m * (1 - k / d1)
    # present rule
    s = coin(single, th, 1)
    single = np.stack([np.roll(s[:, 0], 1), np.roll(s[:, 1], -1)], axis=1)
    # the grid's rule: A's coin in full, B's own turn as a phase, the field's share back
    j = coin(joint, th, 1)
    j = j * np.exp(-1j * m * (1 - k / d1))[:, None] * np.exp(-1j * m * k / d1)[:, None]
    joint = np.stack([np.roll(j[:, 0], 1), np.roll(j[:, 1], -1)], axis=1)
    common = np.exp(-1j * m * (t + 1))        # B's own mass: the same for every place of A
    worst = max(worst, np.abs(joint - common * single).max())
mean1 = (np.abs(single) ** 2).sum(1) @ x
print(f"Case 1 (B held): largest difference of any single amplitude, grid rule against present rule: {worst:.2e}")
print(f"         A's mean place went from {xa0} to {mean1:.3f} (B at {y0})")

# ---- Case 2: both walk
xa0, xb0 = 295, 345
Psi = packet(xa0)[:, None, :, None] * packet(xb0)[None, :, None, :]
D = dist(x[:, None], x[None, :])
th = (m * (1 - k / D))[:, :, None]
share = np.exp(-1j * m * k / D)[:, :, None, None]
def shiftA(P): return np.stack([np.roll(P[:, :, 0, :], 1, 0), np.roll(P[:, :, 1, :], -1, 0)], axis=2)
def shiftB(P): return np.stack([np.roll(P[:, :, :, 0], 1, 1), np.roll(P[:, :, :, 1], -1, 1)], axis=3)
def report(t, P):
    pr = np.abs(P) ** 2
    ma = pr.sum((1, 2, 3)) @ x; mb = pr.sum((0, 2, 3)) @ x
    M = P.reshape(N * 1, N, 2, 2).transpose(0, 2, 1, 3).reshape(2 * N, 2 * N)   # rows: A's states, columns: B's
    rhoA = M @ M.conj().T
    purity = np.real(np.trace(rhoA @ rhoA))
    both = np.vdot(P, np.roll(np.roll(P, 1, 0), 1, 1))       # <shift A and B together>
    onlyA = np.vdot(P, np.roll(P, 1, 0))                     # <shift A alone>
    print(f"t={t:4d}  A at {ma:8.3f}  B at {mb:8.3f}  purity of A alone {purity:.6f}  "
          f"|<both shifted>| {abs(both):.12f}  arg {np.angle(both):+.2e}  |<A shifted>| arg {np.angle(onlyA):+.4f}")
report(0, Psi)
for t in range(1, T + 1):
    P = coin(Psi, th, 2); P = coin(P, th, 3); P = P * share
    Psi = shiftB(shiftA(P))
    if t in (60, 120, 180, 240): report(t, Psi)
# the same A with B held at its starting place, by the present rule, for comparison
single = packet(xa0); d1 = dist(x, xb0)
for t in range(T):
    s = coin(single, m * (1 - k / d1), 1)
    single = np.stack([np.roll(s[:, 0], 1), np.roll(s[:, 1], -1)], axis=1)
print(f"present rule, B held at {xb0}: A at {(np.abs(single)**2).sum(1) @ x:.3f} after {T} ticks")
