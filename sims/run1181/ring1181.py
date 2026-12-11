# Run 1181: the ringing round matter that pours its record. Step, pour, indices: run 1180 exactly.
import itertools, math, sys, numpy as np
S = np.array(list(itertools.product((-1, 1), repeat=3)))      # reverse of link i is link 7 - i
assert all((S[7 - i] == -S[i]).all() for i in range(8))
AX = (0, 1, 2); w = 0.01
def tick(f):
    P = f.sum(0); return np.stack([np.roll(P / 4 - f[7 - e], tuple(S[e]), axis=AX) for e in range(8)])
def run(n, T, keep):
    c = np.array([n // 2] * 3); f = np.zeros((8, n, n, n)); out = [keep(f, c, 0)]
    for t in range(T):
        f = tick(f); St = w * t
        for e in range(8): f[e][tuple(c + S[e])] += St / 8
        out.append(keep(f, c, t + 1))
    return c, out

# exact static field G (run 1180), cached by sorted |coords|
TT = 20000; LF = np.concatenate([[0.0], np.cumsum(np.log(np.arange(1, TT + 1)))]); tt = np.arange(TT + 1)
qcache = {}
def qcol(x):
    x = abs(x)
    if x not in qcache:
        k2 = tt + x; ok = (k2 % 2 == 0) & (x <= tt); k = np.where(ok, k2 // 2, 0); m = np.where(ok, tt - k, 0)
        qcache[x] = np.where(ok, np.exp(LF[tt] - LF[k] - LF[m] - tt * math.log(2)), 0.0)
    return qcache[x]
Gc = {}
def G(v):
    key = tuple(sorted(abs(int(a)) for a in v))
    if key not in Gc:
        Gc[key] = (w / 2) * (float(np.sum(qcol(key[0]) * qcol(key[1]) * qcol(key[2]))) + 8 / ((2 * math.pi) ** 1.5 * math.sqrt(TT)))
    return Gc[key]

n = 96; T = 95
links = {"L1": ((3, 3, 3), (4, 4, 4)), "L2": ((4, 0, 0), (5, 1, 1))}
E = []; LK = {k: ([], []) for k in links}                       # phi(t), beta(t)
def keep(f, c, t):
    E.append(float((f * f).sum()))
    for k, (xi, xo) in links.items():
        LK[k][0].append(f[7][tuple(c + np.array(xo))]); LK[k][1].append(f[0][tuple(c + np.array(xi))])
    F = f.sum(0).astype(np.float64); F[tuple(c)] += w * t / 2
    return F
c, F = run(n, T, keep); C = tuple(c)
P = lambda t, v: F[t][tuple(c + np.array(v))] - (w * t / 2 if tuple(v) == (0, 0, 0) else 0.0)
def clean(v): return n - max(abs(a) for a in v)                  # last clean tick
Rv = lambda t, v: F[t][tuple(c + np.array(v))] - G(v)
amp = lambda t, v: abs(Rv(t, v) - Rv(t + 2, v)) / 2
print("n = %d, ticks 0..%d, w = %g; G(c) = %.7f (Watson 1.3932039 w/2 = %.7f)" % (n, T, w, G((0, 0, 0)), 1.3932039297 * w / 2))

print("\nCODE CHECK: free rule for R on cells |x_i| <= 12 (G exact there), t = 1..%d" % (T - 1))
K = 12; idx = np.arange(-K, K + 1); Gbox = np.zeros((2 * K + 3,) * 3)
for a in range(-K - 1, K + 2):
    for b in range(-K - 1, K + 2):
        for d in range(-K - 1, K + 2):
            if a % 2 == b % 2 == d % 2: Gbox[a + K + 1, b + K + 1, d + K + 1] = G((a, b, d))
sl = tuple(slice(cc - K - 1, cc + K + 2) for cc in c)
def avgK(q): return sum(q[1 + d[0]:2 * K + 2 + d[0], 1 + d[1]:2 * K + 2 + d[1], 1 + d[2]:2 * K + 2 + d[2]] for d in S) / 8
res = max(np.abs((F[t + 1][sl] - Gbox)[1:-1, 1:-1, 1:-1] + (F[t - 1][sl] - Gbox)[1:-1, 1:-1, 1:-1]
                 - 2 * avgK(F[t][sl] - Gbox)).max() for t in range(1, T))
print("max |R(t+1) + R(t-1) - 2 avg R(t)|: %.1e" % res)

print("\nQ1 pair ratio |R(t+2)+R(t)|/|R(t)| at (2m,0,0), even t")
for m in range(1, 6):
    v = (2 * m, 0, 0); ts = [t for t in range(20, clean(v) - 1, 2)]
    r = {t: abs(Rv(t + 2, v) + Rv(t, v)) / abs(Rv(t, v)) for t in ts}
    e40 = np.mean([r[t] for t in (40, 42, 44)]); e80 = np.mean([r[t] for t in (80, 82, 84)])
    print("m=%d: t=40 %.2f%%; mean 40..44 %.2f%%, 80..84 %.2f%% (ratio %.2f); max over 40..%d %.2f%%; t=20,30,..: %s"
          % (m, 100 * r[40], 100 * e40, 100 * e80, e40 / e80, ts[-1], 100 * max(r[t] for t in ts if t >= 40),
             " ".join("%.2f" % (100 * r[t]) for t in ts if t % 10 == 0)))

print("\nQ2 Fbar = (F(t+2)+F(t))/2 against G at (2m,0,0); half A (even t) and half B (odd t)")
for m in range(1, 6):
    v = (2 * m, 0, 0); g = G(v)
    eA = {t: ((F[t + 2][tuple(c + np.array(v))] + F[t][tuple(c + np.array(v))]) / 2 / g - 1) for t in range(30, clean(v) - 1, 2)}
    eB = {t: ((F[t + 2][tuple(c + np.array(v))] + F[t][tuple(c + np.array(v))]) / 2 / g - 1) for t in range(31, clean(v) - 1, 2)}
    big = [t for t in eA if abs(eA[t]) > 0.01]
    print("m=%d G %.4e: A max |err| from 30: %.2f%% (ticks over 1%%: %s); at 30,40,60,80,%d: %s; B max |err| from 31: %.3f%%; B at 31,41,61,81: %s"
          % (m, g, 100 * max(abs(x) for x in eA.values()), big, max(eA), " ".join("%+.3f%%" % (100 * eA[t]) for t in (30, 40, 60, 80, max(eA))),
             100 * max(abs(x) for x in eB.values()), " ".join("%+.3f%%" % (100 * eB[t]) for t in (31, 41, 61, 81))))

print("\nQ3 silence at odd cells y, even ticks: |avg R(t)(y)| / rms of R(t) on the 8 even neighbours")
for k in (3, 5, 7, 9):
    for y in ((k, 1, 1), (k, k, 1), (k, k, k)):
        row = []
        for t in (40, 42, 44, 60, 80):
            if t > clean(y) - 1: row.append("  -  "); continue
            nb = np.array([Rv(t, tuple(np.array(y) + d)) for d in S])
            row.append("%.3f" % (abs(nb.mean()) / math.sqrt((nb ** 2).mean())))
        print("y=%s: t=40,42,44,60,80: %s" % (y, " ".join(row)))

print("\nQ4 fade: fit log amp = const - p log t, even t from 20 to last with t+2 clean")
for v in ((2, 0, 0), (4, 0, 0)):
    ts = np.arange(20, clean(v) - 1, 2); a = np.array([amp(t, v) for t in ts])
    p = -np.polyfit(np.log(ts), np.log(a), 1)[0]
    p1 = -np.polyfit(np.log(ts[ts <= 50]), np.log(a[ts <= 50]), 1)[0]; p2 = -np.polyfit(np.log(ts[ts >= 50]), np.log(a[ts >= 50]), 1)[0]
    lt = np.log(ts) / ts; q = -np.polyfit(np.log(ts), np.log(a / np.log(ts)), 1)[0]
    print("%s ticks %d..%d: p = %.3f (20..50: %.3f, 50..end: %.3f); fit of amp/log t: power %.3f; amp at 20,40,60,80: %s"
          % (v, ts[0], ts[-1], p, p1, p2, q, " ".join("%.3e" % amp(t, v) for t in (20, 40, 60, 80))))

print("\nQ5 where it sits, amp(40, x) and amp/G")
A40 = lambda v: amp(40, v)
for v in ((6, 0, 0), (4, 4, 0), (4, 4, 4), (6, 6, 0), (3, 3, 3), (5, 5, 5), (5, 1, 1), (2, 2, 0), (2, 2, 2)):
    print("  %s r=%.2f: amp %.3e, amp/G %.3f, sign R(40) %+d" % (v, math.dist(v, (0, 0, 0)), A40(v), A40(v) / G(v), np.sign(Rv(40, v))))
print("  axis (2m,0,0) m=1..8 amp: %s" % " ".join("%.3e" % A40((2 * m, 0, 0)) for m in range(1, 9)))
print("  axis amp(2)/amp(16) = %.2f (1/r would give 8); sign of R(40) on axis m=1..8: %s"
      % (A40((2, 0, 0)) / A40((16, 0, 0)), " ".join("%+d" % np.sign(Rv(40, (2 * m, 0, 0))) for m in range(1, 9))))
print("  ratios at ~6: face(4,4,0)/axis(6,0,0) %.2f, body(4,4,4)/axis %.2f; odd (5,5,5)/(6,0,0) %.3f, (3,3,3)/(4,0,0) %.3f, (5,1,1)/(6,0,0) %.3f"
      % (A40((4, 4, 0)) / A40((6, 0, 0)), A40((4, 4, 4)) / A40((6, 0, 0)), A40((5, 5, 5)) / A40((6, 0, 0)),
         A40((3, 3, 3)) / A40((4, 0, 0)), A40((5, 1, 1)) / A40((6, 0, 0))))
print("  same at tick 80: face/axis %.2f, body/axis %.2f; axis amp(2)/amp(16) %.2f"
      % (amp(80, (4, 4, 0)) / amp(80, (6, 0, 0)), amp(80, (4, 4, 4)) / amp(80, (6, 0, 0)), amp(80, (2, 0, 0)) / amp(80, (16, 0, 0))))

print("\nQ6 links (e = (1,1,1), index 7, turned round 0)")
for k, (xi, xo) in links.items():
    phi = np.array(LK[k][0]); beta = np.array(LK[k][1]); last = clean(xo) - 3
    ident = max(abs(phi[t] + beta[t + 1] - P(t, xo) / 4) for t in range(T))
    Q = np.array([(phi[t] + beta[t + 1] + phi[t + 2] + beta[t + 3]) / 2 for t in range(30, last + 1)])
    print("%s: identity max %.1e; Q over ticks 30..%d: min %.5e max %.5e, (max-min)/mean %.2f%%; G(out)/4 %.5e, mean Q/(G(out)/4) - 1 = %+.2f%%"
          % (k, ident, last, Q.min(), Q.max(), 100 * (Q.max() - Q.min()) / Q.mean(), G(xo) / 4, 100 * (Q.mean() / (G(xo) / 4) - 1)))
    print("   phi(30) %.4e phi(%d) %.4e (x%.2f); step per two ticks %.4e vs (G(in)-G(out))/4 %.4e"
          % (phi[30], last, phi[last], phi[last] / phi[30], (phi[last - (last - 30) % 2] - phi[30]) / ((last - (last - 30) % 2 - 30) / 2), (G(xi) - G(xo)) / 4))

print("\nQ7 total content E(t) = sum of squares over all links")
Ea = np.array(E); ts = np.arange(20, 49)
p7 = np.polyfit(np.log(ts), np.log(Ea[ts]), 1)[0]
loc = [np.polyfit(np.log(ts[i:i + 9]), np.log(Ea[ts[i:i + 9]]), 1)[0] for i in (0, 10, 20)]
print("p over ticks 20..48 = %.3f; local over 20..28, 30..38, 40..48: %s; E(20) %.4e E(48) %.4e; E/t^2 at 20, 34, 48: %s"
      % (p7, " ".join("%.3f" % x for x in loc), Ea[20], Ea[48], " ".join("%.4e" % (Ea[t] / t ** 2) for t in (20, 34, 48))))
sys.stdout.flush()

print("\nCONTROL: box 112 against box 96 on the cells read (axis m=1..5, Q6 links), ticks they are read")
cells = [(2 * m, 0, 0) for m in range(1, 6)] + [(3, 3, 3), (4, 4, 4), (4, 0, 0), (5, 1, 1)]
pick = lambda f, c, t: np.array([f[(slice(None),) + tuple(c + np.array(v))] for v in cells])
E.clear()
fsA = []
c96, fs96 = run(96, T, pick)
c112, fs112 = run(112, T, pick)
worst = max(np.abs(fs112[t][i] - fs96[t][i]).max() for i, v in enumerate(cells) for t in range(T + 1) if t <= clean(v))
print("max |difference| on those cells' links up to their last clean tick 96 - m: %.1e" % worst)
