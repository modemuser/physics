import os, sys, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from math import gcd
import mpmath as mp
from collections import defaultdict
mp.mp.dps = 30
LEH = mp.findroot(lambda x: x**10 + x**9 - x**7 - x**6 - x**5 - x**4 - x**3 + x + 1, 1.17)
lnL = float(mp.log(LEH))
R = reps()
types = {}
for r in e8.ROOTS:
    E, Q = tick.counts(r); f = tick.day_sum(r)
    types.setdefault((E, Q, abs(f)), []).append(r)
print("B5. Is any constant singled out?")
# structural: r -> -r
print("(a) day average of the running share omega(t) = (1+tanh(kappa n(t)))/2, t=0..29, against Q/30.")
r0 = e8.ROOTS[100]; mr = tuple(-x for x in r0)
n1 = np.array(level_path(r0, 30)[:30]); n2 = np.array(level_path(mr, 30)[:30])
print("   a root and its opposite: n -> -n exactly:", bool((n1 == -n2).all()), "; same counts (E,Q):", tick.counts(r0) == tick.counts(mr),
      "; so mean omega(r) + mean omega(-r) = 1 for every kappa, while Q/30 is the same for both: only classes with Q/30 = 1/2 can match, for every kappa and every origin n(0)=0.")
kap = np.linspace(-4, 4, 8001)
def omegabar(rs, k):
    return np.mean([np.mean((1 + np.tanh(k * np.array(level_path(r, 30)[:30]))) / 2) for r in rs])
# rms misfit over all 240 roots, per kappa
allr = e8.ROOTS
LV = np.array([level_path(r, 30)[:30] for r in allr], dtype=float)
QS = np.array([tick.counts(r)[1] / 30 for r in allr])
best = None
errs = []
for k in kap:
    ob = np.mean((1 + np.tanh(k * LV)) / 2, axis=1)
    e = math.sqrt(np.mean((ob - QS) ** 2)); errs.append(e)
errs = np.array(errs); i = errs.argmin()
print("   best single kappa over all 240 roots: kappa=%.3f, rms misfit %.4f (kappa=0 gives %.4f: omega = 1/2 for all; rms of Q/30 - 1/2 is %.4f)" % (kap[i], errs[i], errs[4000], math.sqrt(np.mean((QS - 0.5) ** 2))))
print("   per type: best kappa, misfit there (|omega_bar - Q/30|); misfit at kappa = ln Lehmer:")
for key, rs in sorted(types.items()):
    Q = key[1] / 30
    rs_full = rs
    rs = [r for r in rs if tick.day_sum(r) > 0] if key[2] > 0 else rs
    e = np.array([abs(omegabar(rs, k) - Q) for k in kap[::20]])
    j = e.argmin()
    print("     type (E,Q,|f|)=%s  Q/30=%.4f  [f>0 half: %d roots; whole type (both signs) gives exactly 0.5000 at every kappa]  best kappa=%+.2f misfit %.4f ; at +ln L: omega_bar=%.4f ; at -ln L: %.4f" % (key, Q, len(rs), kap[::20][j], e[j], omegabar(rs, lnL), omegabar(rs, -lnL)))
print("(b) class u = (Q-E)/30 against tanh(kappa |f|) and tanh(kappa |f|/30) (u is even in f, tanh odd: |f| is used):")
tab = sorted((k for k in types if k[2] > 0), key=lambda k: k[2])
us = {k: (k[1] - k[0]) / 30 for k in types}
print("   |f| :  u_class   ", "  ".join("%d:%+.4f" % (k[2], us[k]) for k in tab))
ws = np.array([len(types[k]) for k in tab], dtype=float)
for lab, fn in (("tanh(kappa|f|)", lambda k, f: math.tanh(k * f)), ("tanh(kappa|f|/30)", lambda k, f: math.tanh(k * f / 30))):
    ks = np.linspace(0, 20, 20001)
    e = [math.sqrt(sum(w * (fn(k, kk[2]) - us[kk]) ** 2 for w, kk in zip(ws, tab)) / ws.sum()) for k in ks]
    j = int(np.argmin(e))
    print("   %-18s best kappa=%.3f, root-weighted rms misfit %.4f (rms of u itself %.4f)" % (lab, ks[j], e[j], math.sqrt(sum(w * us[kk] ** 2 for w, kk in zip(ws, tab)) / ws.sum())))
print("   u over the three f=0 classes:", {k: us[k] for k in types if k[2] == 0}, " vs tanh(0) = 0")
print("(c) kappa = ln(Lehmer) = %.6f and half:" % lnL)
for kk in (lnL, lnL / 2):
    print("   kappa=%.6f:" % kk, "  ".join("|f|=%d: tanh(k f)=%.4f vs %+.4f" % (k[2], math.tanh(kk * k[2]), us[k]) for k in tab))
    print("      tanh(kappa f/30):", "  ".join("%d: %.5f" % (k[2], math.tanh(kk * k[2] / 30)) for k in tab))
    print("      N over one day = exp(2 kappa f):", "  ".join("%d: %.3f" % (k[2], math.exp(2 * kk * k[2])) for k in tab), " class N=alpha/omega:", "  ".join("%d: %.3f" % (k[2], k[0] / k[1]) for k in tab))
print("(d) kappa' = 2 pi/30: the day advances the phase by 2 pi f/30 (= f/30 of a turn); full turns after D = 30/gcd(f,30) days:")
for k in tab: print("     |f|=%d: advance %d/30 turn per day -> returns after D=%d days" % (k[2], k[2], 30 // gcd(k[2], 30)))
print("   kappa' = 2 pi (one full turn per unit of day sum): psi = exp(2 pi i n) = 1 exactly, because n is an integer: no content. (a slip in the brief's wording; kept as a remark)")
print("   the class numbers e.g. alpha*omega = E Q/900 and 30 alpha omega (CRY-1301) are not whole turns; the phase 2 pi f/30 is a 30th root of unity, a different quantity.")

print("\nB6. Mercator between the readings: sin(theta) = tanh(phi) with theta = kappa' n, phi = kappa n.")
t2 = (math.sqrt(5) - 1) / 2
print("   n=1 and n=2 together: sin k' = tanh k and sin 2k' = tanh 2k  =>  tanh^2 k = (sqrt5-1)/2 = %.6f; then k=%.5f, k'=%.5f" % (t2, math.atanh(math.sqrt(t2)), math.asin(math.sqrt(t2))))
kk = math.atanh(math.sqrt(t2)); kp = math.asin(math.sqrt(t2))
print("   at that point n=3: sin(3k')=%.4f vs tanh(3k)=%.4f: fails. So for any level path reaching |n| = 3, no (kappa, kappa') holds for all t." % (math.sin(3 * kp), math.tanh(3 * kk)))
print("   min over kappa' of max_{n<=N} |sin(kappa' n) - tanh(kappa n)|, for N levels reached (N=1: always 0; N=2: 0 only at the golden kappa; N=3 never):")
for k in (0.0812, 0.16236, 0.5, 1.06128, 2.0):
    row = []
    for N in (1, 2, 3, 5):
        kps = np.linspace(1e-4, math.pi, 200001)
        e = np.max([np.abs(np.sin(kps * n) - math.tanh(k * n)) for n in range(1, N + 1)], axis=0)
        row.append("N=%d: %.2e" % (N, e.min()))
    print("      kappa=%.5f  " % k + "  ".join(row))
print("   f = 0 roots visit only n in {-1,0,1} (see A2): there sin(theta)=tanh(phi) holds at every tick exactly with k' = arcsin tanh k = gd(k), a one-parameter family; for f != 0 the level drifts out of {-1,0,1} within a few days:")
for key, r in R:
    f = tick.day_sum(r)
    n = level_path(r, 30)[:31]
    print("      type %s f=%d: levels in day 0: %s; first tick with |n|>=2: %s" % (key, f, sorted(set(n)), next((t for t in range(300) if abs(level_path(r, 300)[t]) >= 2), None)))
print("   first order: small levels theta ~ phi, k' = k. max |sin(k n) - tanh(k n)| over t=0..29 at k=k'=ln L =%.4f: " % lnL, {key[:3]: round(max(abs(math.sin(lnL * n) - math.tanh(lnL * n)) for n in level_path(r, 30)[:30]), 4) for key, r in R})
