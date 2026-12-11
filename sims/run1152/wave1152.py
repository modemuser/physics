"""Run 1152: the rule in time on the closed world (see lab_notes.md)."""
import itertools, math, json, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); n = 20
def avg(f): return sum(np.roll(f, s, axis=(0, 1, 2)) for s in itertools.product((-1, 1), repeat=3)) / 8
G = np.indices((n,) * 3); inset = ((G[0] + G[1]) % 2 == 0) & ((G[1] + G[2]) % 2 == 0); OUT = {}
def run(k, tau0, tau1, steps, empty, marks):
    eta0, eta1 = 1 - tau0, 1 - tau1; hist = [(tau0, eta0), (tau1, eta1)]; rec = {}
    for t in range(1, steps):
        tp, ep = hist[-2]; tc, ec = hist[-1]; a = avg(tc); tn = 2 * (1 - k) * a - tp; en = 2 * avg(ec) - ep + 2 * k * a
        if t in marks:
            h = (en - ep) / (2 * tc); lap = 2 * (avg(ec) - ec)
            rec[t] = dict(ratio=(tc / tau0)[inset], h=h[empty], lhs=(12 * h ** 2 - lap / (4 * ec ** 5))[empty], alpha=float(tc[empty].mean()), omega=float(ec[empty].mean()), budget=float(np.abs(tc + ec - 1).max()))
        hist.append((tn, en)); hist = hist[-2:]
        if tn[empty].mean() < -0.02: rec['end'] = t + 1; break
    return rec
for name, cells in (("A", [((10, 10, 10), 0.5)]), ("B", [((2, 4, 6), 0.2), ((12, 6, 16), 0.8), ((7, 15, 9), 0.5), ((16, 12, 2), 0.35), ((9, 9, 17), 0.65)])):
    k = np.zeros((n,) * 3)
    for c, v in cells: k[c] = v
    tau = np.where(inset, 0.5, 0.0)
    for t in range(3000): tau = (1 - k) * avg(tau)
    nxt = (1 - k) * avg(tau); Gam = 1 - float(nxt[inset].sum() / tau[inset].sum()); theta = math.acos(1 - Gam)
    touched = (avg((k > 0).astype(float)) > 0) | (k > 0); empty = inset & ~touched
    pure = tau + nxt / (1 - Gam)                                         # the top pattern alone: its twin flips sign from step to step
    chk = (1 - k) * avg(pure); print("%s. pattern: |M phi - (1 - Gamma) phi| / |phi| = %.1e" % (name, float(np.abs(chk - (1 - Gam) * pure)[inset].max() / pure[inset].max())))
    phi = np.where(inset, pure / pure[empty].mean() * 0.5, 0.5)            # pattern with alpha = 1/2 on average in the empty cells; other sets held at 1/2 (they see no matter)
    marks = {int(round(x / theta)): x for x in (0.1, 0.2, 0.3, 0.42, 0.5, 0.8, 1.2)}
    rec = run(k, phi, np.where(inset, (1 - Gam) * phi, 0.5), int(1.7 / theta) + 5, empty, marks)
    print("%s. Gamma %.6e, theta %.6e (theta^2/(2 Gamma) = %.5f); pi/(2 theta) = %.1f" % (name, Gam, theta, theta ** 2 / (2 * Gam), math.pi / (2 * theta)))
    for t, x in marks.items():
        r = rec[t]; rt = r['ratio']; h = r['h']
        print("   theta t = %.2f (step %d): tau/tau(0): spread %.1e, mean %.8f, cos(theta t) %.8f | omega-dot/alpha: spread %.1e of itself, over theta tan(theta t): %.5f | energy eq. left side in empty cells: %+.3e to %+.3e | rate over the needed: %.3f | budget off by %.0e" % (theta * t, t, float((rt.max() - rt.min())), float(rt.mean()), math.cos(theta * t), float((h.max() - h.min()) / abs(h.mean())), float(h.mean() / (theta * math.tan(theta * t))), float(r['lhs'].min()), float(r['lhs'].max()), math.sqrt(48 * r['omega'] ** 5 * math.tan(theta * t) ** 2 / r['alpha']), r['budget']))
    print("   W4 free share in the empty cells below -0.02 at step %s; pi/(2 theta) = %.1f" % (rec.get('end'), math.pi / (2 * theta)))
    t5 = int(round(0.5 / theta)); OUT[name] = dict(Gamma=Gam, theta=theta, h2=float(rec[t5]['h'].mean() ** 2))
    half = np.full((n,) * 3, 0.5); rec2 = run(k, half, half.copy(), t5 + 2, empty, {t5: 0.5}); h = rec2[t5]['h']
    print("   W5 uniform start at rest, theta t = 0.5: omega-dot/alpha in empty cells from %.4e to %.4e (spread %.1f%% of the mean %.4e; the pattern's rate there %.4e)" % (float(h.min()), float(h.max()), 100 * float((h.max() - h.min()) / abs(h.mean())), float(h.mean()), float(rec[t5]['h'].mean())))
print("W2 square of the rate at theta t = 0.5, B over A: %.4f; Gamma_B/Gamma_A = %.4f" % (OUT["B"]["h2"] / OUT["A"]["h2"], OUT["B"]["Gamma"] / OUT["A"]["Gamma"]))
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
