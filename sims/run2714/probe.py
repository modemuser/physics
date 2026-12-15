"""Run 2714 probe: the covering numbers of S(2^l) up to l = 8 (discovery, one round)."""
import math
import sys
import time

import numpy as np

from physics.e8 import reach

t0 = time.time()
R4 = reach.random_targets(4000)
PH = reach.phase_targets(4000)
UT = reach.unit_targets()
rows = []
for l in range(1, 9):
    n = reach.points_in_pu2(l)
    r = reach.distances(l, R4)
    p = reach.distances(l, PH)
    u = reach.distances(l, UT)
    med, pmed = float(np.median(r)), float(np.median(p))
    v, pv = reach.haar_volume(med), reach.haar_volume(pmed)
    # fraction of random targets uncovered at volume kappa/|S~|
    unc = {k: float((np.array([reach.haar_volume(x) for x in r]) > k / n).mean()) for k in (1, 2, 4)}
    worst = max(r.max(), u.max())
    X = reach.primitive(l)
    rows.append((l, n, v * n, pv * n, unc, reach.haar_volume(r.max()) * n, reach.haar_volume(u.max()) * n,
                 reach.haar_volume(worst), reach.ramanujan_w(l), np.abs(X).max(), np.abs(X).max() / 2 ** (l / 2)))
    print(f"l={l} |S~|={n} mu_med*N={v*n:.3f} phase mu_med*N={pv*n:.3f} uncovered(k=1,2,4)="
          f"{unc[1]:.3f},{unc[2]:.3f},{unc[4]:.3f} maxrand mu*N={reach.haar_volume(r.max())*n:.2f} "
          f"maxunit mu*N={reach.haar_volume(u.max())*n:.2f} worst mu={reach.haar_volume(worst):.3e} W={reach.ramanujan_w(l):.3e} "
          f"maxcoord={np.abs(X).max()} /2^(l/2)={np.abs(X).max()/2**(l/2):.2f}  t={time.time()-t0:.0f}s", flush=True)
ls = np.array([r[0] for r in rows]); N = np.array([r[1] for r in rows], float)
for name, col in (("median random", 2), ("median phase", 3)):
    v = np.array([r[col] for r in rows]) / N
    for lo in (2, 4, 6):
        m = ls >= lo
        print(name, f"slope over l>={lo}:", round(float(np.polyfit(np.log(N[m]), np.log(v[m]), 1)[0]), 4))
w = np.array([r[7] for r in rows])
for lo in (2, 4, 6):
    m = ls >= lo
    print("worst volume exponent over l>=", lo, round(float(np.polyfit(np.log(N[m]), np.log(w[m]), 1)[0]), 4))
c = reach.median_constant(range(4, 9))
print("median constant (l = 4..8):", c)
eps = reach.turn() * 1e-18
l = reach.letters_needed(eps, c)
t = reach.golden_letters_needed(eps, c)
print("1e-18 turn: letters (event of two)", l, " 3 log_4(1/eps) =", 3 * math.log(1 / eps, 4), " T60 count", t,
      " 3 log_59(1/eps) =", 3 * math.log(1 / eps, 59), " size 2^(l/2) =", reach.size_of_counts(l))
clock_turns = 9.4e-19 * (2.99792458e8 / 267e-9)   # illustration only (the test reads data.clocks and si)
for L in range(1, 15):
    if reach.reached(L, c) / reach.turn() <= clock_turns:
        print("letters for the clock's phase in one second:", L, "reached", reach.reached(L, c) / reach.turn(), "turn, need", clock_turns)
        break
