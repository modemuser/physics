"""Run 1156: the split of a cell's bits on run 1155's state; the clock's equation with the budget alike."""
import os, math, json, numpy as np
D5 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1155", "dust1155.py")
exec(open(D5).read().split("print(\"check of the second difference")[0].replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % D5)); HERE = os.path.dirname(os.path.abspath(__file__))
c = math.sqrt((2.0 / 3.0) * S0 / ncell); ism = np.zeros((m,) * 3, bool)
for cc in masses: ism[cc] = True
OUT = {}
for B in (1.0, 2.0, 4.0):
    eta, h2, res, it = state(B); h = math.sqrt(h2); tau = B - eta; le = lap(eta); d = le / 2
    far = (np.abs(eta - B / 2) < 0.002 * (eta.max() - B / 2)) & ~ism; share = (d / (h * tau))[far].mean()
    print("budget %g: h = %.5e" % (B, h))
    print("   G1 share of a far cell's bits that arrive by hopping: %.4f%%; 1.5 c B = %.4f%% (ratio %.4f); least bits made on the spot over all empty cells, over h tau: %.4f" % (100 * share, 100 * 1.5 * c * B, share / (1.5 * c * B), float(((h * tau - d) / (h * tau))[~ism].min())))
    heat = sum(masses.values()) / B / 2; bal = 24 * h2 * float((eta ** 5)[~ism].sum())
    print("   G2 heat made by matter in a step %.6e; 24 h^2 sum eta^5 over the other cells %.6e (ratio %.5f)" % (heat, bal, bal / heat))
    lhs = (eta * lap(tau) - tau * le) / (16 * eta ** 6); rhs = 12 * h2 * tau / eta + 6 * (-3 * h2); diff = (lhs - rhs) / (6 * h2); want = 5 * (1 - B / (2 * eta))
    nb = np.zeros((m,) * 3, bool)
    for cc in masses:
        for ax in range(3):
            for s in (-1, 1):
                q_ = list(cc); q_[ax] = (q_[ax] + s) % m; nb[tuple(q_)] = True
    nb &= ~ism
    print("   G3 clock's equation, (left - right)/(6 h^2): far cells %.2e (largest); next to a mass: from %.4f to %.4f, against 5(1 - B/2 eta): from %.4f to %.4f (largest difference %.1e)" % (float(np.abs(diff)[far].max()), float(diff[nb].min()), float(diff[nb].max()), float(want[nb].min()), float(want[nb].max()), float(np.abs(diff - want)[nb].max())))
    OUT["B%g" % B] = dict(share=float(share), bal=bal / heat)
print("budget at which hopping would have to bring all of it: 1/(1.5 c) = %.1f (a = %.0f)" % (1 / (1.5 * c), (1 / (1.5 * c)) ** 2))
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
