"""run2231 analysis: tables and fits from results_*.json (written by run.py). Usage:
.venv/bin/python sims/run2231/analysis.py > sims/run2231/analysis.out
"""
import json
import math
from math import gcd
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
EX = json.loads((HERE / "results_exact.json").read_text())
SINGLE = EX["single"]["fired_any"]                       # exact eps(l), l = 1..60
DAYMEAN = 16 / 2623
LAG_EDGES = [1, 2, 3, 4, 5, 6, 8, 11, 16, 23, 31, 46, 61, 91, 121, 181, 301, 601, 1201, 10 ** 9]
M_EDGES = [0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 10 ** 9]
PHI_EDGES = [0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 128, 256, 10 ** 9]


def load(part):
    p = HERE / f"results_{part}.json"
    return json.loads(p.read_text()) if p.exists() else []


def pc(d):
    n, e, s = d
    return "      n/a" if e is None else f"{100 * e:+6.2f}({100 * s:4.2f})"


def fit_power(x, y, s):
    """weighted fit of log|y| = a + b log x (all y of one sign); returns b and its error."""
    x, y, s = map(np.asarray, (x, y, s))
    sg = np.sign(y.mean())
    ly = np.log(sg * y)
    w = (y / s) ** 2
    A = np.vstack([np.ones_like(x), np.log(x)]).T
    Wm = np.diag(w)
    cov = np.linalg.inv(A.T @ Wm @ A)
    beta = cov @ A.T @ Wm @ ly
    return beta[1], math.sqrt(cov[1, 1])


def fit_floor(x, y, s):
    """weighted fit y = c + d / x; returns (c, sigma_c, d, sigma_d, chi2/dof)."""
    x, y, s = map(np.asarray, (x, y, s))
    A = np.vstack([np.ones_like(x), 1 / x]).T
    Wm = np.diag(1 / s ** 2)
    cov = np.linalg.inv(A.T @ Wm @ A)
    beta = cov @ A.T @ Wm @ y
    chi2 = (((A @ beta - y) / s) ** 2).sum() / max(len(x) - 2, 1)
    return beta[0], math.sqrt(cov[0, 0]), beta[1], math.sqrt(cov[1, 1]), chi2


print("=== exact single-chronon day law (fired source; departure of a fresh reading l ticks later) by gcd(l, 30)")
byg = {}
for l in range(1, 31):
    byg.setdefault(gcd(l, 30), set()).add(round(100 * SINGLE[l - 1], 4))
for g in sorted(byg):
    print(f"  gcd(l,30) = {g:>2}: eps = {sorted(byg[g])} %")
print(f"  day mean (exact) 16/2623 = {100 * DAYMEAN:+.4f} %")

for part, title in (("fixedL", "K at L = 8 (density grows with K)"), ("fixedrho", "K at fixed density rho ~ 0.94"),
                    ("rho", "density at fixed K"), ("B", "runs with meeting logs")):
    R = load(part)
    if not R:
        continue
    print(f"\n=== {title}")
    print("   L    K  rho     meet/chr  pooled          first           repeat          rep-share  lag<6 share  "
          "rep(lag 1-5)    rep(lag>=16)")
    for r in R:
        S = r["summary"]
        nrep, nfirst = S["repeat"][0], S["first"][0]
        lag = r["lag"]
        short = [lag[j] for j in range(5)]
        n_s = sum(d[0] for d in short)
        # pooled over lag bins 1..5 and >= 16
        def pool(rows):
            # rebuild sums from (n, eps, sigma): e = 1/(s^2) * v ... use event-weighted eps (P_eq per event similar)
            n = sum(d[0] for d in rows if d[1] is not None)
            if n == 0:
                return (0, None, None)
            e = sum(d[0] * d[1] for d in rows if d[1] is not None) / n
            s = math.sqrt(sum((d[0] * d[2]) ** 2 for d in rows if d[1] is not None)) / n
            return (n, e, s)
        longl = [lag[j] for j in range(len(lag)) if LAG_EDGES[j] >= 16]
        print(f"  {r['L']:>2} {r['K']:>4} {r['rho']:5.2f}  {r['meetings_per_chronon']:7.0f}  {pc(S['pooled'])}  "
              f"{pc(S['first'])}  {pc(S['repeat'])}  {nrep / (nrep + nfirst):8.4f}  "
              f"{n_s / max(nrep, 1):8.3f}   {pc(pool(short))}  {pc(pool(longl))}")

# ------------------------------------------------------------------ fits
print("\n=== fits (seeds pooled by event-weighted mean; sigma from binomial counts, inflated by the seed spread where larger)")
for part, xkey in (("fixedL", "K"), ("fixedrho", "K"), ("rho", "rho")):
    R = load(part)
    if not R:
        continue
    groups = {}
    for r in R:
        key = (r["K"], r["L"]) if part != "rho" else (r["K"], r["L"])
        groups.setdefault(key, []).append(r)
    for kind in ("first", "repeat"):
        xs, ys, ss = [], [], []
        for key, rs in sorted(groups.items()):
            if part == "rho" and rs[0]["K"] != 16:
                continue
            es = [r["summary"][kind][1] for r in rs]
            sg = [r["summary"][kind][2] for r in rs]
            n = [r["summary"][kind][0] for r in rs]
            e = float(np.average(es, weights=n))
            s = math.sqrt(sum((ni * si) ** 2 for ni, si in zip(n, sg))) / sum(n)
            if len(es) > 1:
                s = max(s, float(np.std(es, ddof=1)) / math.sqrt(len(es)))
            xs.append(rs[0][xkey])
            ys.append(e)
            ss.append(s)
        line = "  ".join(f"{x:.3g}:{100 * y:+.2f}({100 * s:.2f})" for x, y, s in zip(xs, ys, ss))
        print(f"  {part:<8} {kind:<6} by {xkey}: {line}")
        if len(xs) >= 3 and all(np.sign(y) == np.sign(ys[0]) for y in ys):
            b, sb = fit_power(xs, ys, ss)
            print(f"           power law |eps| ~ {xkey}^b: b = {b:+.3f} +- {sb:.3f}")
        if len(xs) >= 3:
            c, sc, d, sd, chi = fit_floor(xs, ys, ss)
            print(f"           eps = c + d/{xkey}: c = {100 * c:+.3f} +- {100 * sc:.3f} %, d = {100 * d:+.2f} +- {100 * sd:.2f} %,"
                  f" chi2/dof {chi:.2f}")

# ------------------------------------------------------------------ profiles in one run (L = 8, K = 16, seed 0)
R = load("fixedL")
r0 = next((r for r in R if r["L"] == 8 and r["K"] == 16 and r["seed"] == 0), None)
if r0:
    print("\n=== L = 8, K = 16, seed 0: repeat departure by lag, by intervening meetings m, by intervening firings phi")
    for name, edges in (("lag", LAG_EDGES), ("m", M_EDGES), ("phi", PHI_EDGES)):
        print(f"  {name}: " + "  ".join(f"{edges[j]}:{pc(d)}" for j, d in enumerate(r0[name]) if d[0] > 200))
    print("  repeats with phi = 0, by lag: " + "  ".join(f"{LAG_EDGES[j]}:{pc(d)}" for j, d in enumerate(r0["phi0_lag"]) if d[0] > 200))
    ex = EX["repeat"]["departure"]
    print("  exact free-flight repeat law, lags 1..12: " + " ".join(f"{100 * x:+.1f}" for x in ex[:12]))
    print("\n  first meetings by ticks l since own last link-0 firing (both sides) vs the exact day law:")
    for l in list(range(1, 33)) + [61]:
        d = r0["first_l"][l]
        exl = SINGLE[l - 1] if l <= 60 else DAYMEAN
        print(f"    l {l if l < 61 else '>60':>4}  gcd {gcd(l, 30) if l < 61 else '-':>2}  sim {pc(d)}  exact {100 * exl:+7.2f}")
    print("\n  first meetings by k = meetings since own last link-0 firing:")
    print("   " + "  ".join(f"{j}:{pc(d)}" for j, d in enumerate(r0["first_k"]) if d[0] > 500))

# ------------------------------------------------------------------ the modem's B made a variable
RB = load("B")
for r in RB:
    print(f"\n=== B reading: L = {r['L']}, K = {r['K']}, rho = {r['rho']:.2f}")
    for name, row in r["B_reading"].items():
        print(f"  {name:<17} " + "  ".join(f"B={B}:{100 * e:+.3f}({100 * s:.3f})" for B, (n, e, s) in row.items()))
    row = r["B_reading"]["after_firing"]
    Bs = np.array([int(b) for b in row])
    es = np.array([row[b][1] for b in row])
    ss = np.array([row[b][2] for b in row])
    sel = Bs >= 8
    if sel.sum() >= 3 and np.all(np.sign(es[sel]) == np.sign(es[sel][0])):
        b, sb = fit_power(Bs[sel], es[sel], ss[sel])
        print(f"  after_firing, B >= 8: |eps_B| ~ B^b, b = {b:+.3f} +- {sb:.3f}   (1/B: -1; 1/sqrt B: -0.5)")
    else:
        print("  after_firing, B >= 8: changes sign; no power law fitted")
