# Run 1182: is the ringing only the jolt of switching on? Step, pour, indices, G: run 1181 exactly.
import itertools, math, sys, time, numpy as np
S = np.array(list(itertools.product((-1, 1), repeat=3)))      # reverse of link i is link 7 - i
assert all((S[7 - i] == -S[i]).all() for i in range(8))
AX = (0, 1, 2); w = 0.01; n = 96; T = 95; K = 18
def tick(f):
    P = f.sum(0); return np.stack([np.roll(P / 4 - f[7 - e], tuple(S[e]), axis=AX) for e in range(8)])
def rate(case, t):
    if case == "0": return w
    if case == "P": return 2 * w if t % 2 == 0 else 0.0
    if case == "PT":
        if t % 2: return 0.0
        j = t // 2; return 2 * w * (j + 1) / 4 if j < 4 else 2 * w
    TT_ = int(case); return w * (t + 1) / TT_ if t < TT_ else w
def run(case):
    c = np.array([n // 2] * 3); f = np.zeros((8, n, n, n)); sl = tuple(slice(cc - K, cc + K + 1) for cc in c)
    Srec = [0.0]; out = []
    def keep(f, t):
        F = f.sum(0)[sl].copy(); F[K, K, K] += Srec[t] / 2; out.append(F)
    keep(f, 0)
    for t in range(T):
        f = tick(f); St = Srec[t]
        for e in range(8): f[e][tuple(c + S[e])] += St / 8
        Srec.append(St + rate(case, t)); keep(f, t + 1)
    return np.array(out), np.array(Srec)

TTg = 20000; LF = np.concatenate([[0.0], np.cumsum(np.log(np.arange(1, TTg + 1)))]); tt = np.arange(TTg + 1)
qcache = {}
def qcol(x):
    x = abs(x)
    if x not in qcache:
        k2 = tt + x; ok = (k2 % 2 == 0) & (x <= tt); k = np.where(ok, k2 // 2, 0); m = np.where(ok, tt - k, 0)
        with np.errstate(over="ignore"):
            qcache[x] = np.where(ok, np.exp(LF[tt] - LF[k] - LF[m] - tt * math.log(2)), 0.0)
    return qcache[x]
Gc = {}
def G(v):
    key = tuple(sorted(abs(int(a)) for a in v))
    if key not in Gc:
        Gc[key] = (w / 2) * (float(np.sum(qcol(key[0]) * qcol(key[1]) * qcol(key[2]))) + 8 / ((2 * math.pi) ** 1.5 * math.sqrt(TTg)))
    return Gc[key]

cases = ["0", "4", "6", "8", "16", "P", "PT"]
cells = [(2, 0, 0), (4, 0, 0), (6, 0, 0), (16, 0, 0), (4, 4, 0), (4, 4, 4)]
clean = lambda v: n - max(abs(a) for a in v)
FF = {}; SR = {}
for cs in cases:
    t0 = time.time(); FF[cs], SR[cs] = run(cs); print("case %s run in %.0f s" % (cs, time.time() - t0)); sys.stdout.flush()

print("\nCODE CHECK: F(t+1) + F(t-1) - 2 avg F(t) = s(t) delta_c, s = (r(t)+r(t-1))/2, inner cube, t = 0..94 (F(-1) = 0)")
def avg(q): return sum(q[1 + d[0]:2 * K + d[0], 1 + d[1]:2 * K + d[1], 1 + d[2]:2 * K + d[2]] for d in S) / 8
for cs in cases:
    Fc = FF[cs]; r = np.diff(SR[cs]); worst = 0.0
    for t in range(T):
        Fm = Fc[t - 1] if t >= 1 else np.zeros_like(Fc[0])
        lhs = (Fc[t + 1] + Fm)[1:-1, 1:-1, 1:-1] - 2 * avg(Fc[t])
        s = (r[t] + (r[t - 1] if t >= 1 else 0.0)) / 2
        lhs[K - 1, K - 1, K - 1] -= s; worst = max(worst, np.abs(lhs).max())
    print("case %s: max residual %.1e; S(1..8) / w = %s" % (cs, worst, " ".join("%g" % (x / w) for x in SR[cs][1:9])))

Fv = lambda cs, t, v: FF[cs][t][tuple(K + np.array(v))]
R = lambda cs, t, v: Fv(cs, t, v) - G(v)
amp = lambda cs, t, v: abs(R(cs, t, v) - R(cs, t + 2, v)) / 2
def win(v, lo, hi, par):
    return [t for t in range(lo, hi + 1) if t % 2 == par and t + 2 <= clean(v)]
W = {"A40": (40, 48, 0), "A76": (76, 84, 0), "B40": (40, 48, 1), "B76": (76, 84, 1)}
def mamp(cs, v, key):
    lo, hi, par = W[key]; ts = win(v, lo, hi, par); return np.mean([amp(cs, t, v) for t in ts]), ts

print("\nP1: case 0 amp(40) against run 1181 (2.161e-4, 1.834e-4, 1.639e-4)")
for v, ref in zip(cells[:3], (2.161e-4, 1.834e-4, 1.639e-4)):
    print("  %s amp(40) %.4e, /run1181 - 1 = %+.3f%%" % (v, amp("0", 40, v), 100 * (amp("0", 40, v) / ref - 1)))

print("\nAmplitudes (mean of |R(t+2)-R(t)|/2 over the window; ticks used in brackets)")
AM = {}
for cs in cases:
    for v in cells:
        for key in W:
            AM[cs, v, key] = mamp(cs, v, key)
for v in cells:
    print("  %s G %.4e: case 0 A40 %.3e A76 %.3e B40 %.3e B76 %.3e; ticks A40 %s A76 %s B40 %s B76 %s"
          % (v, G(v), AM["0", v, "A40"][0], AM["0", v, "A76"][0], AM["0", v, "B40"][0], AM["0", v, "B76"][0],
             AM["0", v, "A40"][1], AM["0", v, "A76"][1], AM["0", v, "B40"][1], AM["0", v, "B76"][1]))

print("\nRATIO TABLE: amplitude of case / case 0's HALF-A amplitude in the same window (A: half A, B: half B)")
for key, ref in (("A40", "A40"), ("A76", "A76"), ("B40", "A40"), ("B76", "A76")):
    print(" window %s (divided by case 0 %s):" % (key, ref))
    print("   case  " + "  ".join("%10s" % str(v).replace(" ", "") for v in cells))
    for cs in cases:
        print("   %-5s " % cs + "  ".join("%10.4f" % (AM[cs, v, key][0] / AM["0", v, ref][0]) for v in cells))
    sys.stdout.flush()

print("\nP4 detail: case P minus case 0, max |F_P - F_0| over half A (even cells, even ticks) of the cube, all ticks:")
mask_even = np.zeros((2 * K + 1,) * 3, bool)
mask_even[np.ix_(*(np.arange(2 * K + 1) % 2 == 0,) * 3)] = True     # K = 18 even, so cube index parity = coordinate parity
mask_odd = np.zeros_like(mask_even); mask_odd[np.ix_(*(np.arange(2 * K + 1) % 2 == 1,) * 3)] = True
dA = max(np.abs((FF["P"][t] - FF["0"][t])[mask_even if t % 2 == 0 else mask_odd]).max() for t in range(T + 1))
dB = max(np.abs((FF["P"][t] - FF["0"][t])[mask_odd if t % 2 == 0 else mask_even]).max() for t in range(T + 1))
print("  half A: %.1e; half B: %.1e (relative to G(c) %.4e)" % (dA, dB, G((0, 0, 0))))

print("\nP6: two-tick average against G, relative error in %; half A (80, 82) and half B (81, 83); (16,0,0): (78,80) and (77,79)")
print("   case  " + "  ".join("%15s" % str(v).replace(" ", "") for v in cells))
for cs in cases:
    row = []
    for v in cells:
        a, b = (78, 77) if clean(v) < 83 else (80, 81)
        eA = (Fv(cs, a, v) + Fv(cs, a + 2, v)) / 2 / G(v) - 1; eB = (Fv(cs, b, v) + Fv(cs, b + 2, v)) / 2 / G(v) - 1
        row.append("%+.3f/%+.3f" % (100 * eA, 100 * eB))
    print("   %-5s " % cs + "  ".join("%15s" % x for x in row))
