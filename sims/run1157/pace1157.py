"""Run 1157: three paces of hopping on run 1155's states of a closed world of matter alone."""
import os, math, json, numpy as np
D5 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1155", "dust1155.py")
exec(open(D5).read().split("print(\"check of the second difference")[0].replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % D5)); HERE = os.path.dirname(os.path.abspath(__file__))
c = math.sqrt((2.0 / 3.0) * S0 / ncell); ism = np.zeros((m,) * 3, bool)
for cc in masses: ism[cc] = True
# run 1155's lap is two steps of the mean less one, and its empty-cell law was written lap(eta) = 48 eta^5 h^2 in those terms;
# in the same terms a thing that hops with chance p brings d = p * lap(eta) / 2 ... the factor is fixed by run 1156: d = lap/2 at p = 1.
OUT = {}; print("c = %.4e; ceiling passes one at budget 2/(3c) = %.1f" % (c, 2 / (3 * c)))
for B in (1.0, 4.0, 16.0, 64.0, 128.0):
    eta, h2, res, it = state(B); h = math.sqrt(h2); tau = B - eta; le = lap(eta); far = (np.abs(eta - B / 2) < 0.002 * (eta.max() - B / 2)) & ~ism
    row = []
    for name, p in (("p = 1", 1.0), ("p = 1/B", 1 / B), ("p = 1/B^2", 1 / B ** 2)):
        d = p * le / 2; g = h * tau - d; row.append((name, float((d / (h * tau))[far].mean()), float((g / (h * tau))[~ism].min())))
    print("budget %5g: " % B + "; ".join("%s: share %.4f%%, least made on the spot %.4f" % (nm, 100 * sh, mn) for nm, sh, mn in row) + " | 1.5cB = %.4f%%, 1.5c = %.4f%%, 1.5c/B = %.5f%%; ceiling 2/(3cB) = %.3f" % (150 * c * B, 150 * c, 150 * c / B, 2 / (3 * c * B)))
    OUT["B%g" % B] = row
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
