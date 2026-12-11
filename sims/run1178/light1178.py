import itertools, numpy as np
S = np.array(list(itertools.product((-1, 1), repeat=3)))      # the eight links; the reverse of link i is link 7 - i
rng = np.random.default_rng(1178); N, T = 200000, 400

# ---- Part 1, BOTTOM: things that hop on the eight links
print("PART 1 (BOTTOM)")
def walk(no_turn):
    x = np.zeros((N, 3), dtype=np.int64); last = rng.integers(0, 8, N); x += S[last]; r2 = [ (x * x).sum(1).mean() ]
    for t in range(2, T + 1):
        nxt = (7 - last + 1 + rng.integers(0, 7, N)) % 8 if no_turn else rng.integers(0, 8, N)   # any of the seven but the reverse
        x += S[nxt]; last = nxt; r2.append((x * x).sum(1).mean())
    return x, np.array(r2)
ts = np.arange(1, T + 1)
xp, r2p = walk(False); xn, r2n = walk(True)
exact = 4 * ts - 7 / 6 * (1 - 7.0 ** -ts)
print("L1 plain hop: <R^2>/t at t=400 = %.4f (3.000)" % (r2p[-1] / T))
print("L2 never turning back: <R^2>/t at t=400 = %.4f (exact 3.9971, -> 4); max |measured/exact - 1| for t>=10: %.4f; t=1,2: %.4f %.4f (3, 6.857)"
      % (r2n[-1] / T, np.abs(r2n[9:] / exact[9:] - 1).max(), r2n[0], r2n[1]))
R = np.sqrt((xn * xn).sum(1)); front = T * np.sqrt(3)
print("L3 mean distance %.3f (36.84), max distance %.2f, front %.2f, within one cell of front: %d of %d; per-axis mean squares %.1f %.1f %.1f (533.0)"
      % (R.mean(), R.max(), front, (R >= front - 1).sum(), N, *(xn.astype(float) ** 2).mean(0)))
x1 = rng.choice((-1, 1), N); v = x1.copy(); r2l = [float((x1 ** 2).mean())]
for t in range(2, T + 1): x1 = x1 + v; r2l.append(float((x1 ** 2).mean()))   # one allowed link: the one just used
print("L4 line: max |<R^2> - t^2| over t = %.1e; every |x| = t at t=400: %s" % (np.abs(np.array(r2l) - ts ** 2.0).max(), bool((np.abs(x1) == T).all())))

n = 24; f = np.zeros((8, n, n, n)); p0 = np.zeros((n, n, n)); p0[0, 0, 0] = 1.0
for i, d in enumerate(S): f[i] = np.roll(p0, tuple(d), axis=(0, 1, 2)) / 8           # the start emits evenly on all eight links
def avg(q, ax=(-3, -2, -1)): return sum(np.roll(q, tuple(d), axis=ax) for d in S) / 8
ps = [p0, f.sum(0)]
for t in range(1, 30):
    p = f.sum(0); f = np.stack([np.roll(p - f[7 - i], tuple(d), axis=(0, 1, 2)) for i, d in enumerate(S)]) / 7
    ps.append(f.sum(0))
res0 = ps[1] - 8 / 7 * avg(ps[0])
res = [np.abs(ps[t + 1] - 8 / 7 * avg(ps[t]) + ps[t - 1] / 7).max() for t in range(1, 30)]
print("L5 count rule: max residual t=1..29 %.1e; t=0 (p(-1)=0): min %.6f max %.6f, nonzero cells %d (-1/56 = %.6f); total share drift %.1e"
      % (max(res), res0.min(), res0.max(), (np.abs(res0) > 1e-15).sum(), -1 / 56, max(abs(q.sum() - 1) for q in ps)))

# ---- Part 2, RULE: a shaking charge under the rule in time
print("\nPART 2 (RULE)")
n = 48; c = n // 2; G = np.indices((n,) * 3)
inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); shell = np.abs(G - c).max(axis=0) >= c - 2
s0, eps, W = 0.01, 0.5, 2 * np.pi / 16
src = lambda t: np.array([s0 * (1 + eps * np.sin(W * t)), s0 * (1 - eps * np.sin(W * t)), s0])   # U+, U-, steady
U0 = np.zeros((3, n, n, n)); U1 = np.zeros((3, n, n, n)); hist = [U0[:, :, c, c].copy(), U1[:, :, c, c].copy()]
diag = lambda U: np.stack([U[:, c + m, c + m, c + m] for m in range(12)], axis=1)
dh = [diag(U0), diag(U1)]; L6 = 0.0
for t in range(1, 60):
    U2 = 2 * avg(U1) - U0; U2[:, c, c, c] += 2 * src(t); U2[:, shell] = 0.0
    U0, U1 = U1, U2; hist.append(U1[:, :, c, c].copy()); dh.append(diag(U1))
    L6 = max(L6, np.abs(U1[0] + U1[1] - 2 * U1[2]).max())
print("L6 max |U+ + U- - 2 Us| over all cells, ticks 0..60: %.1e;  off-lattice cells stay 0: %s" % (L6, bool(np.abs(U1[:, ~inset]).max() == 0)))
H = np.array(hist); D = H[:, 0] - H[:, 1]; Dd = np.array(dh); Dd = Dd[:, 0] - Dd[:, 1]   # D[t, x], Dd[t, m]
def first_max(series, r):
    lo, hi = int(np.floor(r)) + 1, int(np.floor(r)) + 10; k = lo + int(np.argmax(series[lo:hi + 1]))
    a, b, cc = series[k - 1], series[k], series[k + 1]; dt = 0.5 * (a - cc) / (a - 2 * b + cc)
    return k + dt, b - 0.25 * (a - cc) * dt, k
amp0 = 4 * s0 * eps / np.pi; ax = {}
for r in (6, 10, 14):
    tm, A, k = first_max(D[:, c + r], r); ax[r] = (tm, A * r)
    print("   axis r %2d: first max at t = %.3f (tick %d; r+4 = %d), D = %.4e, D*r = %.5f (%.3f of 4 s0 eps/pi)" % (r, tm, k, r + 4, A, A * r, A * r / amp0))
print("L7 arrival differences: r6->r10 %.3f, r10->r14 %.3f (4 +- 1)" % (ax[10][0] - ax[6][0], ax[14][0] - ax[10][0]))
ar = [ax[r][1] for r in (6, 10, 14)]; print("L8 axis: amplitude*r max/min - 1 = %.4f (< 0.15)" % (max(ar) / min(ar) - 1))
dg = {}
for m in (4, 6, 8):
    r = m * np.sqrt(3); tm, A, k = first_max(Dd[:, m], r); dg[m] = (tm, A * r)
    print("   diagonal m %d r %.2f: first max at t = %.3f (tick %d), D*r = %.5f (%.3f of axis mean)" % (m, r, tm, k, A * r, A * r / np.mean(ar)))
v = 4 * np.sqrt(3) / (dg[8][0] - dg[4][0])
print("L8 diagonal speed (m 4 -> 8) = %.4f (phase 0.9912, group 0.9735; ratio to phase %.4f)" % (v, v / 0.99121))
print("   D along the axis, ticks 0..36, r = 6, 10, 14:")
for r in (6, 10, 14): print("   r %2d:" % r, " ".join("%+.5f" % q for q in D[:37, c + r] * r))
print("   Us*r at t=60 on the axis r=6,10,14: %s (static estimate 2 s0/pi = %.5f)" % (" ".join("%.5f" % (H[-1, 2, c + r] * r) for r in (6, 10, 14)), 2 * s0 / np.pi))
