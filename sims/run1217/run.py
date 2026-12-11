"""Run 1217. A line. Field's rule in time: U(t+1) + U(t-1) = U(t) at the two neighbours + 2g s(t)
(avg = half the sum of the two neighbours).  Two bodies held, switched on at tick 1:
A at -20 -/+ 5 (i = 0, 1), B at +20 -/+ 5 (j = 0, 1); nearest pair 30 links apart.
The pair's part of the count, two ways:
  at the bodies: half of what A reads of B's field plus half of what B reads of A's, tick by tick;
  in the field:  what both read in full plus the field's own part, tick by tick.
Delta = (00) + (11) - (01) - (10) of the running sums."""
import numpy as np
g = 0.5; m = 1.0; T = 80; N = 2 * T + 200; c = N // 2
xa = {0: c - 25, 1: c - 15}; xb = {0: c + 15, 1: c + 25}
def avg(U): return 0.5 * (np.roll(U, 1) + np.roll(U, -1))
def field(x0):
    U = np.zeros((T + 3, N))
    for t in range(1, T + 2):
        s = np.zeros(N); s[x0] = m
        U[t + 1] = 2 * avg(U[t]) - U[t - 1] + 2 * g * s
    return U
Ua = {i: field(xa[i]) for i in xa}; Ub = {j: field(xb[j]) for j in xb}
def pieces(i, j, t):
    a, b = Ua[i], Ub[j]
    reads = m * b[t, xa[i]] + m * a[t, xb[j]]
    own = (1 / (2 * g)) * (2 * a[t] @ avg(b[t]) - a[t] @ b[t + 1] - b[t] @ a[t + 1])
    end = -(1 / (4 * g)) * (a[t] @ b[t + 1] + b[t] @ a[t + 1])
    return 0.5 * reads, reads + own, end
sg = {(0, 0): 1, (1, 1): 1, (0, 1): -1, (1, 0): -1}
Db = Df = 0.0; worst = 0.0; firstb = firstf = None
for t in range(1, T + 1):
    e = 0.0
    for (i, j), s in sg.items():
        pb, pf, pe = pieces(i, j, t)
        Db += s * pb; Df += s * pf; e += s * pe
    worst = max(worst, abs(Df - Db - e))
    if firstb is None and abs(Db) > 1e-12: firstb = t
    if firstf is None and abs(Df) > 1e-12: firstf = t
    if t in (5, 10, 14, 15, 16, 20, 25, 30, 31, 32, 35, 40, 50, 60, 80):
        print(f"t={t:3d}  Delta at the bodies {Db:+10.4f}   Delta in the field {Df:+10.4f}   end piece {e:+10.4f}")
print(f"first tick with Delta at the bodies not nothing: {firstb};  in the field: {firstf}")
print(f"largest |in the field - at the bodies - end piece| over all ticks: {worst:.2e}")
