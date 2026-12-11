"""Run 1151: the closed world's state against the energy equation, cell by cell (see lab_notes.md)."""
import itertools, math, json, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); n = 20
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); OUT = {}
for name, cells in (("A", [((10, 10, 10), 0.5)]), ("B", [((2, 4, 6), 0.2), ((12, 6, 16), 0.8), ((7, 15, 9), 0.5), ((16, 12, 2), 0.35), ((9, 9, 17), 0.65)])):
    k = np.zeros((n,) * 3)
    for c, v in cells: k[c] = v
    tau = np.full((n,) * 3, 0.5); eta = np.full((n,) * 3, 0.5)
    for t in range(3000): a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a
    t0, e0 = tau.copy(), eta.copy()
    for t in range(2): a = avg(tau); tau, eta = (1 - k) * a, avg(eta) + k * a
    lap = avg(avg(e0)) - e0; d2 = eta - e0                       # second difference of omega (budget one); change over two steps
    touched = (avg(avg((k > 0).astype(float))) > 0) | (avg((k > 0).astype(float)) > 0) | (k > 0); empty = inset & ~touched; matter_part = inset & touched
    h = d2 / (2 * t0); Gam = float(h[empty].mean())               # omega-dot/alpha per step
    print("%s. C1 empty cells (%d): largest |change over two steps - lap(omega)| = %.1e" % (name, int(empty.sum()), float(np.abs(d2 - lap)[empty].max())))
    print("   C2 Gauss: lap(omega) summed over the set: %.2e (matter's part %.6e, empty cells' part %.6e)" % (float(lap[inset].sum()), float(lap[matter_part].sum()), float(lap[empty].sum())))
    lhs = 12 * h ** 2 - lap / (4 * e0 ** 5); want = 12 * Gam ** 2 - (2 * Gam * t0) / (4 * e0 ** 5)     # lap = 2 omega-dot per step x ... over two steps: change = 2 h alpha x 2 / 2
    print("   C3 energy equation's left side in empty cells: from %.6e to %.6e; 12 Gamma^2 - Gamma alpha/(2 omega^5): from %.6e to %.6e; ratio (mean) %.4f; first-order term over second-order: %.0f" % (float(lhs[empty].min()), float(lhs[empty].max()), float(want[empty].min()), float(want[empty].max()), float(lhs[empty].mean() / want[empty].mean()), float((Gam * t0 / (2 * e0 ** 5))[empty].mean() / (12 * Gam ** 2))))
    S = float(lap[empty].sum()); hE = math.sqrt(S / (48 * float((e0 ** 5)[empty].sum())))
    print("   C4 rate the energy equation would need: %.4e; Gamma %.4e; ratio %.1f  (alpha, omega far away: %.4f, %.4f)" % (hE, Gam, hE / Gam, float(t0[empty].mean()), float(e0[empty].mean())))
    OUT[name] = dict(Gamma=Gam, hE=hE, ratio=hE / Gam)
print("C4 ratio A over ratio B: %.2f; sqrt(Gamma_B/Gamma_A) = %.2f" % (OUT["A"]["ratio"] / OUT["B"]["ratio"], math.sqrt(OUT["B"]["Gamma"] / OUT["A"]["Gamma"])))
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
