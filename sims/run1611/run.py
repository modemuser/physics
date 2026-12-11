"""Run 1611: mass shells of the coin-free E10 walk (run 1577's walk, nothing new put in).

For each of run 1577's three bindings of the reading bit, find every avoided
crossing of the 32 Bloch bands and test the two-band mass shell
    omega = omega* + u q +- sqrt(m^2 + c^2 q^2),  q = k - k*.
Discovery, one round. numpy floats; nothing exact here.
"""
import json, math, os, sys, time
import numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
from sims.run1577.run import build_and_verify_32d  # noqa: E402

TWO_PI = 2 * math.pi

def phases(U, P, k):
    ph = np.where(P == 1, np.exp(1j * k), np.exp(-1j * k))
    w = np.linalg.eigvals(U * ph[None, :])
    return np.sort(np.angle(w))

def gaps(om):
    g = np.diff(om)
    return np.append(g, om[0] + TWO_PI - om[-1])  # cyclic gap of slot 31

def refine_min(U, P, b, lo, hi, it=80):
    gr = (math.sqrt(5) - 1) / 2
    f = lambda k: gaps(phases(U, P, k))[b]
    a, d = lo, hi
    x1, x2 = d - gr * (d - a), a + gr * (d - a)
    f1, f2 = f(x1), f(x2)
    for _ in range(it):
        if f1 < f2:
            d, x2, f2 = x2, x1, f1
            x1 = d - gr * (d - a); f1 = f(x1)
        else:
            a, x1, f1 = x1, x2, f2
            x2 = a + gr * (d - a); f2 = f(x2)
    k = (a + d) / 2
    return k, f(k)

def pair(U, P, b, k):
    om = phases(U, P, k)
    lo = om[b]
    hi = om[(b + 1) % 32] + (TWO_PI if b == 31 else 0.0)
    return lo, hi

def analyse(name, U, P, n_k=6001, thresh=0.10):
    ks = np.linspace(0.0, math.pi, n_k)   # omega(-k) = -omega(k), U(k+pi) = -U(k)
    G = np.array([gaps(phases(U, P, k)) for k in ks])
    out = []
    for b in range(32):
        g = G[:, b]
        for i in range(1, n_k - 1):
            if g[i] <= g[i - 1] and g[i] < g[i + 1] and g[i] < thresh:
                kstar, gmin = refine_min(U, P, b, ks[i - 1], ks[i + 1])
                if gmin < 1e-7:
                    out.append({"slot": b, "k": kstar, "gap": gmin, "kind": "true crossing"})
                    continue
                m = gmin / 2
                # local fit: mean slope u and D^2 = m^2 + c^2 q^2 from small q
                h = max(m * 0.2, 1e-5)
                lo0, hi0 = pair(U, P, b, kstar)
                lop, hip = pair(U, P, b, kstar + h)
                lom, him = pair(U, P, b, kstar - h)
                u = ((lop + hip) - (lom + him)) / (4 * h)
                Dp, Dm = (hip - lop) / 2, (him - lom) / 2
                c2 = ((Dp ** 2 + Dm ** 2) / 2 - m ** 2) / h ** 2
                c = math.sqrt(max(c2, 0.0))
                wstar = (lo0 + hi0) / 2
                rec = {"slot": b, "k": kstar, "gap": gmin, "m": m, "omega_star": wstar,
                       "u": u, "c": c, "v_plus": u + c, "v_minus": u - c, "kind": "avoided"}
                # shell quality in windows of 1, 3, 5, 10 widths (width = m/c)
                if c > 1e-9:
                    for nw in (1, 3, 5, 10):
                        worst = 0.0
                        for s in np.linspace(-nw, nw, 41):
                            q = s * m / c
                            l, hgh = pair(U, P, b, kstar + q)
                            D = (hgh - l) / 2
                            Dm_ = math.sqrt(m * m + c * c * q * q)
                            worst = max(worst, abs(D - Dm_) / Dm_)
                        rec[f"shell_err_{nw}w"] = worst
                out.append(rec)
    # max group velocity on grid (finite difference of sorted bands away from crossings is fine for a bound)
    om = np.array([phases(U, P, k) for k in ks[::10]])
    return out

def main():
    t0 = time.time()
    d32 = build_and_verify_32d()
    U = np.array(d32["UD_flt"], dtype=float)
    res = {}
    for nm, key in (("5a_Z32", "Z32"), ("5b_PF32", "PF32"), ("5c_Z32_PF32", "Z32_PF32")):
        P = np.array(d32["gradings"][key])
        recs = analyse(nm, U, P)
        res[nm] = recs
        av = [r for r in recs if r["kind"] == "avoided"]
        tc = [r for r in recs if r["kind"] == "true crossing"]
        print(f"\n=== {nm}: {len(av)} avoided crossings (gap < 0.10), {len(tc)} true crossings, k in [0, pi]")
        print(" slot      k*      gap=2m     m/(2pi/31)     u        c      v+      v-    err1w   err3w   err5w   err10w")
        for r in sorted(av, key=lambda r: r["gap"]):
            print(f" {r['slot']:3d}  {r['k']:8.5f}  {r['gap']:.6f}  {r['m']/(TWO_PI/31):9.5f}  {r['u']:+.4f}  {r['c']:.4f}  {r['v_plus']:+.4f} {r['v_minus']:+.4f}  "
                  + "  ".join(f"{r.get(f'shell_err_{n}w', float('nan')):.4f}" for n in (1, 3, 5, 10)))
        if av:
            cs = np.array([r["c"] for r in av]); us = np.array([r["u"] for r in av])
            print(f" c: min {cs.min():.4f} max {cs.max():.4f} mean {cs.mean():.4f}; u: min {us.min():+.4f} max {us.max():+.4f}; small gaps (<0.05): {sum(r['gap']<0.05 for r in av)}")
    res["runtime_s"] = time.time() - t0
    json.dump(res, open(os.path.join(os.path.dirname(__file__), "results.json"), "w"), indent=1)
    print("\nruntime", round(res["runtime_s"], 1), "s")

if __name__ == "__main__":
    main()
