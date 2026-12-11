"""Run 1153: the swelling rule with paper one's matter on a closed lattice (see lab_notes.md)."""
import itertools, math, json, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); n = 40; c = n // 2
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); rr = np.sqrt(sum((G[i] - c) ** 2 for i in range(3))); OUT = {}
for h in (0.01, 0.0025):
    k = np.zeros((n,) * 3); k[c, c, c] = 0.5; tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5); dev = 0.0; grow = []
    for t in range(int(40 / h)):
        a, e = avg(tau), avg(eta); tn = a * (1 - k) + h * e; en = e + h * a + k * a
        B0 = (tau + eta)[inset]; B1 = (tn + en)[inset]; dev = max(dev, float((B1.max() - B1.min()) / B1.mean())); grow.append(float(B1.mean() / B0.mean()))
        if t == int(40 / h) - 3: U_prev = (2 * (eta - tau) / (eta + tau)).copy()
        tau, eta = tn / B1.mean(), en / B1.mean()                      # rescale both by the same number: shares
    U = 2 * (eta - tau) / (eta + tau); settled = float(np.abs(U - U_prev)[inset].max() / np.abs(U)[inset].max())
    sel = inset & (rr >= 4) & (rr <= 14) & (U > 0); xs = rr[sel]; ys = np.log(xs * U[sel]); slope, icpt = np.polyfit(xs, ys, 1)
    sel2 = inset & (rr >= 4) & (rr <= 7); sel3 = inset & (rr >= 11) & (rr <= 14)
    print("h = %g: budget alike in every cell to %.1e; grows by %.8f a step (1 + h = %.8f); field settled to %.1e of itself over two steps" % (h, dev, grow[-1], 1 + h, settled))
    print("   r U at 4-7 cells %.4e, at 11-14 cells %.4e (a full 1/r field would keep it the same); slope of ln(r U): %.4f; -1/l = -2 sqrt(h) = %.4f; ratio %.3f" % (float((rr * U)[sel2].mean()), float((rr * U)[sel3].mean()), slope, -2 * math.sqrt(h), slope / (-2 * math.sqrt(h))))
    OUT[str(h)] = dict(slope=float(slope), want=-2 * math.sqrt(h))
json.dump(OUT, open(os.path.join(HERE, "res_lattice.json"), "w"), indent=1)
