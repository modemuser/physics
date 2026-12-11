import itertools, numpy as np
S = np.array(list(itertools.product((-1, 1), repeat=3)))      # the eight links; the reverse of link i is link 7 - i
assert all((S[7 - i] == -S[i]).all() for i in range(8))
n = 24; AX = (0, 1, 2)
def tick(f):                                                   # scatter, then travel
    P = f.sum(0); return np.stack([np.roll(P / 4 - f[7 - e], tuple(S[e]), axis=AX) for e in range(8)])
def turn(f):                                                   # f'[-d][x-d] = f[d][x]
    return np.stack([np.roll(f[7 - j], tuple(-S[7 - j]), axis=AX) for j in range(8)])
def avg(q): return sum(np.roll(q, tuple(d), axis=AX) for d in S) / 8
def Pback(f): return sum(np.roll(f[i], tuple(-S[i]), axis=AX) for i in range(8))   # P(-1)(x) = sum_d f[d][x+d]
rng = np.random.default_rng(1179)

print("INDEX CHECK")
x0 = np.array([5, 7, 9]); d0 = 0; f = np.zeros((8, n, n, n)); f[d0][tuple(x0)] = 1.0
want = np.zeros_like(f)
for e in range(8): want[e][tuple((x0 + S[e]) % n)] = 0.25 - (1.0 if e == 7 - d0 else 0.0)
f1 = tick(f); print("one link, one tick: max |f - picture| = %.1e; link back value %.3f; nonzero links %d" % (np.abs(f1 - want).max(), f1[7 - d0][tuple(x0 - S[d0])], (f1 != 0).sum()))

def run_S1(f0, T=200, name=""):
    fs = [f0]; f = f0
    for t in range(T): f = tick(f); fs.append(f)
    P = [q.sum(0) for q in fs]
    res = [np.abs(P[t + 1] + P[t - 1] - 2 * avg(P[t])).max() for t in range(1, T)]
    r0 = P[1] - 2 * avg(P[0]); r0b = np.abs(P[1] + Pback(f0) - 2 * avg(P[0])).max()
    print("S1 %s: max residual t=1..%d %.1e; t=0 with P(-1)=0: max|.| %.4f, nonzero cells %d, min %.4f; t=0 with P(-1) backwards %.1e"
          % (name, T - 1, max(res), np.abs(r0).max(), (np.abs(r0) > 1e-14).sum(), r0.min(), r0b))
    return fs, P

print("\nS1, S2")
fr0 = rng.standard_normal((8, n, n, n)); fs, P = run_S1(fr0, name="random")
sP = np.array([p.sum() for p in P]); sq = np.array([(q * q).sum() for q in fs])
print("S2 random, 200 ticks: max |sum P - sum P(0)| = %.1e (sum P(0) = %.3f); max |sum f^2/sum f^2(0) - 1| = %.1e"
      % (np.abs(sP - sP[0]).max(), sP[0], np.abs(sq / sq[0] - 1).max()))
fl = np.zeros((8, n, n, n)); fl[d0][tuple(x0)] = 1.0; fsl, Pl = run_S1(fl, name="single link")
r0 = Pl[1] - 2 * avg(Pl[0]); print("   single link t=0 residual cell: %s (x0 - d0 = %s)" % (np.argwhere(np.abs(r0) > 1e-14).tolist(), ((x0 - S[d0]) % n).tolist()))
del fs, fsl

print("\nS3")
f = fr0.copy()
for t in range(100): f = tick(f)
f = turn(f)
for t in range(100): f = tick(f)
f = turn(f); print("S3 forward 100, turn, forward 100, turn: max |f - f(0)| = %.1e" % np.abs(f - fr0).max())
g = fr0.copy()
for t in range(100): g = tick(g)
g = np.stack([g[7 - i] for i in range(8)])
for t in range(100): g = tick(g)
g = np.stack([g[7 - i] for i in range(8)]); print("   (turning round in place instead: max |f - f(0)| = %.3f, not expected to return)" % np.abs(g - fr0).max())

print("\nS4")
m = 64; xs = np.arange(m); bump = np.exp(-(xs - 32.0) ** 2 / 18); R = bump.copy(); L = np.zeros(m); worst = 0.0
for t in range(1, 129):
    Pr = R + L; gR, gL = Pr - L, Pr - R                         # (2/2) P minus what came back along the link
    R, L = np.roll(gR, 1), np.roll(gL, -1)
    worst = max(worst, np.abs(R - np.roll(bump, t)).max(), np.abs(L).max())
print("S4 ring 64, 128 ticks: max |right-going - moved bump|, |left-going| = %.1e" % worst)

print("\nS5")
f = rng.uniform(0.5, 1.5, (8, n, n, n)); dev0 = ((f - 1) ** 2).sum(); first = None; mn = []; nneg = []; rmsdrift = 0.0
for t in range(1, 201):
    f = tick(f); mn.append(f.min()); nneg.append(int((f < 0).sum()))
    if first is None and nneg[-1] > 0: first = t
    rmsdrift = max(rmsdrift, abs(((f - 1) ** 2).sum() / dev0 - 1))
print("S5 start min %.4f; negatives at tick 1: %d; first negative tick: %s; smallest link amount over 200 ticks %.4f (tick %d)"
      % (1.0, nneg[0], first, min(mn), int(np.argmin(mn)) + 1))
print("   negative links at ticks 1..10: %s; mean over ticks 101..200: %.1f; rms(f-1) start %.4f, max rel drift of sum (f-1)^2 %.1e"
      % (nneg[:10], np.mean(nneg[100:]), np.sqrt(dev0 / f.size), rmsdrift))
print("   min link at ticks 1..10: %s" % " ".join("%.3f" % q for q in mn[:10]))
fz = f - 1; print("   tick 200: (f-1) rms %.4f, kurtosis %.3f (Gaussian 3, uniform 1.8)" % (fz.std(), ((fz - fz.mean()) ** 4).mean() / fz.var() ** 2))

print("\nS6")
f = 1 + 0.01 * rng.standard_normal((8, n, n, n)); mn6 = [f.min()]; Ps = [f.sum(0) - 8]
for t in range(1, 201): f = tick(f); mn6.append(f.min()); Ps.append(f.sum(0) - 8)
res6 = max(np.abs(Ps[t + 1] + Ps[t - 1] - 2 * avg(Ps[t])).max() for t in range(1, 200))
print("S6 all positive over 200 ticks: %s; smallest link amount %.4f (start %.4f); rule in time on P - 8, t=1..199: %.1e"
      % (bool(min(mn6) > 0), min(mn6), mn6[0], res6))

print("\nS7")
c = np.array([12, 12, 12]); f = np.zeros((8, n, n, n)); f[:, 12, 12, 12] = 1 / 8; P = [f.sum(0)]
for t in range(1, 21): f = tick(f); P.append(f.sum(0))
P = np.array(P); print("   P(1) at the eight neighbours: %s" % sorted(set(np.round([P[1][tuple(c + d)] for d in S], 12))))
for kind in ("axis", "diag"):
    for mm in (2, 4, 6):
        pt = tuple((c + (np.array([2 * mm, 0, 0]) if kind == "axis" else np.array([mm, mm, mm]))) % n)
        ser = P[:, pt[0], pt[1], pt[2]]; ft = int(np.argmax(np.abs(ser) > 1e-12)); pred = 2 * mm if kind == "axis" else mm
        print("S7 %s m=%d: first tick %d (predicted %d); |P| before: %.1e; value at first tick %.6e" % (kind, mm, ft, pred, np.abs(ser[:ft]).max() if ft else 0.0, ser[ft]))
