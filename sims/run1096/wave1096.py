"""Run 1096 C: a wave over cells that each hold one drawn direction (see lab_notes.md)."""
import os, json, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "..", "run1080", "long1080.py")).read().split("OUT = {}")[0])
rng = np.random.default_rng(21); z = np.zeros(3); M0, g0 = metric([z] * 4); OUT = {}
dirs = [0.2 * np.array([0.8, 0.5, -0.3]), 0.22 * np.array([-0.3, 0.7, 0.6]), 0.18 * np.array([0.4, -0.5, 0.75])]; dirs = [d / np.linalg.norm(d) * s for d, s in zip(dirs, (0.2, 0.22, 0.18))]
single = [metric([d] * 4)[1] - g0 for d in dirs]; Ms = [metric([d] * 4)[0] - M0 for d in dirs]
def report(name, bs, picks_w):
    Lp = len(bs); want = sum(w * s for w, s in zip(picks_w, single)); M, g = metric(bs, h=min(0.002, 0.02 / Lp)); d = g - g0; sp = split(bs, M, 0.2 / Lp, n=30)
    print("%-44s rest energy %+.2e (mean of singles %+.2e); table's change off the mean of the single ones by %.2e of %.2e (%.0f%%); spin states differ by %.0e" % (name, M - M0, sum(w * m for w, m in zip(picks_w, Ms)), np.abs(d - want).max(), np.abs(want).max(), 100 * np.abs(d - want).max() / np.abs(want).max(), sp), flush=True)
    OUT[name] = [float(M - M0), d.tolist(), want.tolist(), float(sp)]
L = 64
for blk in (1, 4, 8, 16):
    for trial in range(2):
        pk = np.repeat(rng.integers(0, 3, L // blk), blk); bs = [dirs[i] for i in pk]; w = [float((pk == i).mean()) for i in range(3)]
        report("drawn per block of %2d cells, draw %d" % (blk, trial), bs, w)
pk = np.repeat(rng.integers(0, 3, L), 1); sg = rng.choice([-1.0, 1.0], L); report("drawn per cell, signs drawn too", [sg[j] * dirs[pk[j]] for j in range(L)], [float((pk == i).mean()) for i in range(3)])
j = np.arange(L); bs = [sum(math.sqrt(2) * math.cos(2 * math.pi * (jj + 0.5) * (k + 1) / L) * dirs[k] for k in range(3)) for jj in j]
# for the cosines the mean of b b^T is the sum of the three d d^T: weights one each (to fourth order)
report("three smooth cosines (reference)", bs, [1.0, 1.0, 1.0])
json.dump(OUT, open(os.path.join(HERE, "res_wave.json"), "w"), indent=1)
