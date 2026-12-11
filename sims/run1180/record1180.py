import itertools, math, numpy as np
S = np.array(list(itertools.product((-1, 1), repeat=3)))      # the eight links; the reverse of link i is link 7 - i (run 1179)
assert all((S[7 - i] == -S[i]).all() for i in range(8))
AX = (0, 1, 2); w = 0.01; T = 41
def tick(f):                                                   # run 1179: scatter, then travel
    P = f.sum(0); return np.stack([np.roll(P / 4 - f[7 - e], tuple(S[e]), axis=AX) for e in range(8)])
def avg(q): return sum(np.roll(q, tuple(d), axis=AX) for d in S) / 8
def run(n, keep=lambda f, c: f):
    c = np.array([n // 2] * 3); f = np.zeros((8, n, n, n)); fs = [keep(f, c)]
    for t in range(T):                                         # f(t+1) = tick(f(t)) + pour(S(t))
        f = tick(f); St = w * t
        for e in range(8): f[e][tuple(c + S[e])] += St / 8
        fs.append(keep(f, c))
    return c, fs
def Fof(f, t, c):
    F = f.sum(0).copy(); F[tuple(c)] += w * t / 2; return F

n = 48; c, fs = run(n); C = tuple(c)
P = [q.sum(0) for q in fs]; F = [Fof(fs[t], t, c) for t in range(T + 1)]
dc = np.zeros((n, n, n)); dc[C] = 1.0
at = lambda t, v: F[t][tuple(c + np.array(v))]

print("HAND CHECK OF ONE TICK")
want2 = np.zeros_like(fs[0]); want3 = np.zeros_like(fs[0])
for e in range(8):
    want2[e][tuple(c + S[e])] = w / 8
    want3[7 - e][C] += -3 * w / 32
    want3[e][tuple(c + S[e])] += w / 4
    for e2 in range(8):
        if e2 != 7 - e: want3[e2][tuple(c + S[e] + S[e2])] += w / 32
print("f(1) all zero: %s; max |f(2) - picture| %.1e; max |f(3) - picture| %.1e; P(3,c) = %.6f (-3w/4 = %.6f); F(3,c) = %.6f (0.75w)"
      % (not fs[1].any(), np.abs(fs[2] - want2).max(), np.abs(fs[3] - want3).max(), P[3][C], -0.75 * w, F[3][C]))

print("\nR1")
r1 = max(np.abs(F[t + 1] + F[t - 1] - 2 * avg(F[t]) - w * dc).max() for t in range(1, T))
print("R1 F: max residual over all cells, t=1..%d: %.1e" % (T - 1, r1))
worst = 0.0; nbr = np.zeros((n, n, n))
for d in S: nbr[tuple(c + d)] = 1.0
for t in range(1, T):
    rp = P[t + 1] + P[t - 1] - 2 * avg(P[t]); want = -w * (t - 1) * dc + w * t / 8 * nbr
    worst = max(worst, np.abs(rp - want).max())
rp = P[40] + P[38] - 2 * avg(P[39])
print("R1 P (no half record): max |residual - (-w(t-1) at c, w t/8 at neighbours)| = %.1e; t=39: at c %.6f, at a neighbour %.6f, elsewhere max %.1e"
      % (worst, rp[C], rp[tuple(c + S[0])], np.abs(rp * (1 - dc - nbr)).max()))

print("\nStatic reference G (exact sum of 1-D binomials to t = 20000, plus tail)")
TT = 20000
def q1(t, x):
    x = abs(x)
    if (t - x) % 2 or x > t: return 0.0
    k = (t + x) // 2
    return math.exp(math.lgamma(t + 1) - math.lgamma(k + 1) - math.lgamma(t - k + 1) - t * math.log(2))
def Gex(v):
    s = sum(q1(t, v[0]) * q1(t, v[1]) * q1(t, v[2]) for t in range(TT + 1))
    return (w / 2) * (s + 8 / ((2 * math.pi) ** 1.5 * math.sqrt(TT)))
G0 = Gex((0, 0, 0)); print("G(c) = %.7f (Watson 1.3932039 x w/2 = %.7f)" % (G0, 1.3932039297 * w / 2))
Gax = {m: Gex((2 * m, 0, 0)) for m in range(1, 6)}
for m in range(1, 6): print("  G(2m,0,0) m=%d: %.4e   far form w/(pi r) %.4e" % (m, Gax[m], w / (math.pi * 2 * m)))

print("\nR2 (half A, even cells at even ticks)")
for m in range(1, 6):
    v = (2 * m, 0, 0); a30, a32, a34 = at(30, v), at(32, v), at(34, v)
    print("R2 m=%d: F30 %.4e F32 %.4e F34 %.4e; |F34-F30|/|F30| = %.2f%%; |F32-F30|/G = %.1f%%"
          % (m, a30, a32, a34, 100 * abs(a34 - a30) / abs(a30), 100 * abs(a32 - a30) / Gax[m]))

print("\nR3")
for m in range(1, 6):
    v = (2 * m, 0, 0); A = (at(32, v) + at(34, v)) / 2; B = (at(31, v) + at(33, v)) / 2
    print("R3 m=%d: G %.4e; A (32+34)/2 %.4e (%+.1f%%); B (31+33)/2 %.4e (%+.1f%%); tick 32 alone %+.1f%%"
          % (m, Gax[m], A, 100 * (A / Gax[m] - 1), B, 100 * (B / Gax[m] - 1), 100 * (at(32, v) / Gax[m] - 1)))
print("   at c: F(t,c) t=0..12: %s; mean of ticks 37..40 %.5f (G(c) %.5f)"
      % (" ".join("%.4f" % F[t][C] for t in range(13)), np.mean([F[t][C] for t in range(37, 41)]), G0))

print("\nR4")
for name, xin in (("L1", (3, 3, 3)), ("L2", (4, 0, 0))):
    xi = c + np.array(xin); xo = xi + S[7]
    phi = np.array([fs[t][7][tuple(xo)] for t in range(T + 1)]); beta = np.array([fs[t][0][tuple(xi)] for t in range(T + 1)])
    pred = (Gex(tuple(xin)) - Gex(tuple(np.array(xin) + 1))) / 4
    ident = max(abs(phi[t] + beta[t + 1] - P[t][tuple(xo)] / 4) for t in range(T))
    for t0 in (20, 21):
        t1 = t0 + 20 if t0 == 20 else 39; k = (t1 - t0) / 2
        sp = (phi[t1] - phi[t0]) / k; sb = (beta[t1] - beta[t0]) / k
        print("R4 %s ticks %d..%d: phi step %.4e, beta step %.4e, predicted +-%.4e (phi %+.1f%%, beta %+.1f%%)"
              % (name, t0, t1, sp, sb, pred, 100 * (sp / pred - 1), 100 * (-sb / pred - 1)))
    s = np.array([phi[t] + beta[t + 1] for t in range(20, 41)])
    print("   %s identity phi(t)+beta(t+1)-P(out,t)/4: %.1e; sum over t=20..40: min %.4e max %.4e (change %.1f%% of |phi(40)| = %.4e); phi(20) %.4e"
          % (name, ident, s.min(), s.max(), 100 * (s.max() - s.min()) / abs(phi[40]), abs(phi[40]), phi[20]))
    print("   %s phi t=20..40: %s" % (name, " ".join("%.2e" % q for q in phi[20:41])))

print("\nR5")
e5 = max(max(abs(P[t].sum() / (w * t * (t - 1) / 2) - 1), abs(F[t].sum() / (w * t * t / 2) - 1)) for t in range(2, T + 1))
print("R5 max relative error t=2..%d: %.1e; sum P(40) %.6f (w 40 39/2 = %.6f); sum F(40) %.6f (w 40^2/2 = %.6f)"
      % (T, e5, P[40].sum(), w * 780, F[40].sum(), w * 800))

print("\nR6")
mx = [np.abs(F[t]).max() for t in range(41)]; tm = int(np.argmax(mx)); loc = np.unravel_index(np.abs(F[tm]).argmax(), F[tm].shape)
print("R6 largest |F| ticks 0..40: %.6f at tick %d, cell %s (c = %s); largest over ticks 3..40 %.6f, over 5..40 %.6f (%.3f w); at c over 5..40: min %.5f max %.5f"
      % (max(mx), tm, [int(q) for q in loc], C, max(mx[3:]), max(mx[5:]), max(mx[5:]) / w,
         min(F[t][C] for t in range(5, 41)), max(F[t][C] for t in range(5, 41))))

print("\nCONTROL: box 80 against box 48 on the cells read in R2-R4")
cells = [(2 * m, 0, 0) for m in range(1, 6)] + [(3, 3, 3), (4, 4, 4), (4, 0, 0), (5, 1, 1)]
pick = lambda f, c: np.array([f[(slice(None),) + tuple(c + np.array(v))] for v in cells])
c8, fs8 = run(80, pick); diff = max(np.abs(fs8[t] - pick(fs[t], c)).max() for t in range(20, T + 1))
print("max |difference| on those cells' links, ticks 20..%d: %.1e" % (T, diff))
first = {v: next((t for t in range(T + 1) if np.abs(fs8[t][i] - pick(fs[t], c)[i]).max() > 0), None) for i, v in enumerate(cells)}
print("first tick with any difference per cell (None = never up to %d): %s" % (T, first))
print("max |difference| on the ticks actually read (R2, R3: ticks 30..34; R4: ticks 20..41 on L1, L2): %.1e"
      % max(max(np.abs(fs8[t][:5] - pick(fs[t], c)[:5]).max() for t in range(30, 35)),
            max(np.abs(fs8[t][5:] - pick(fs[t], c)[5:]).max() for t in range(20, T + 1))))
