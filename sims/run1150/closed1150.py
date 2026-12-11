"""Run 1150: paper one's rule on a lattice closed on itself: the free share runs down (see lab_notes.md)."""
import itertools, math, json, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); n = 20; G0 = 1.3932
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
OUT = {}
G = np.indices((n,) * 3)
for name, cells in (("A", [((10, 10, 10), 0.5)]), ("B", [((2, 4, 6), 0.2), ((12, 6, 16), 0.8), ((7, 15, 9), 0.5), ((16, 12, 2), 0.35), ((9, 9, 17), 0.65)])):
    k = np.zeros((n,) * 3)
    for c, v in cells: k[c] = v
    inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0)        # the set the matter is in: all coordinates of one parity
    tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5); far = (0, 0, 0) if name == "A" else (0, 18, 10); near = tuple((np.array(cells[0][0]) + 2) % n)
    budget_dev = 0.0; hist = []; clock_far = 0.0; rec = {}; made_rate = []
    for t in range(6001):
        hist.append((tau.copy(), eta.copy())); hist = hist[-3:]
        a = avg(tau); made_rate.append((k * a).sum() / tau[inset].sum()); clock_far += tau[far] / eta[far]
        if t in (2000, 4000, 6000):
            t0, e0 = hist[0]; h2 = (eta - e0)[inset] / t0[inset] / 2            # omega-dot / alpha per step, over two steps
            rec[t] = (float(h2.min()), float(h2.max()), float(((eta - e0) / t0 / 2)[far]), float(((eta - e0) / t0 / 2)[near]), float(((eta - e0) / t0 / 2)[cells[0][0]]))
        tau, eta = (1 - k) * a, avg(eta) + k * a; budget_dev = max(budget_dev, float(np.abs(tau + eta - 1).max()))
    Gam = rec[6000][2]; ncell = int(inset.sum()); pred = sum(2 * v / (1 + v * (G0 - 1)) for _, v in cells) / (2 * ncell)
    tail = clock_far + (tau[far] / eta[far]) / Gam
    print("%s. O1 budget: largest departure from one %.1e" % (name, budget_dev))
    print("   O2 heat made in a step over ticks present (%d cells): at steps 2000, 4000, 6000: %.9e %.9e %.9e; from the open world's strengths %.6e (ratio %.4f)" % (ncell, made_rate[2000], made_rate[4000], made_rate[6000], pred, made_rate[6000] / pred))
    for t, (lo, hi, hf, hn, hm) in rec.items(): print("   O3 step %d: omega-dot/alpha over the set's cells: least %.9e, most %.9e (spread %.1e of itself); far cell %.9e, two cells from matter %.9e, on matter %.9e" % (t, lo, hi, (hi - lo) / hi, hf, hn, hm))
    print("   O4 ruler's rate by the cell's own clock, 2 omega-dot/alpha: %.6e; twice the rate of O2: %.6e" % (2 * Gam, 2 * made_rate[6000]))
    print("   O5 time on the far cell's own clock, all steps: %.1f; ln 2 / Gamma = %.1f (ratio %.4f); free share left there at step 6000: %.3e" % (tail, math.log(2) / Gam, tail * Gam / math.log(2), float(tau[far])))
    OUT[name] = dict(Gamma=float(Gam), made=float(made_rate[6000]), pred=float(pred), spread=[(v[1] - v[0]) / v[1] for v in rec.values()], clock=float(tail))
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
