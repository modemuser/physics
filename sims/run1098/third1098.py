"""Run 1098: parts a third of a turn apart (see lab_notes.md)."""
import math, json, os
import numpy as np
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1097", "time1097.py")).read().split("g0 = table(")[0])
OUT = {}; nd = np.ones(3) / math.sqrt(3); E3 = np.eye(3); c2 = math.cos(TH) ** 2
def wind(T, L, parts, phases): return [sum(math.sqrt(2) * math.cos(2 * math.pi * (t + 0.5) / T + ph) * d for d, ph in zip(parts, phases)) for t in range(L)]
third = [0, 2 * math.pi / 3, 4 * math.pi / 3]
print("R1/R2. three equal parts on the axes, a third apart")
for a in (0.2, 0.1):
    wantT = c2 * (np.eye(3) - math.sin(a * math.sqrt(3)) ** 2 * (np.eye(3) - np.outer(nd, nd)) / 2); part_ = c2 * math.sin(a * math.sqrt(3)) ** 2 / 2
    for T in (3, 6, 12, 24, 48, 96):
        L = T if T % 2 == 0 else 2 * T; bs = wind(T, L, [a * E3[k] for k in range(3)], third); sizes = [np.linalg.norm(b) for b in bs]; g = table(bs)
        print("   a %.1f period %2d: size of the direction %.4f to %.4f; table off the prediction by %.1e (the part is %.1e: %.1f%%); spin states apart by %.0e (relative)" % (a, T, min(sizes), max(sizes), np.abs(g - wantT).max(), part_, 100 * np.abs(g - wantT).max() / part_, split(bs)), flush=True)
        OUT["R1_%s_%d" % (a, T)] = [float(np.abs(g - wantT).max()), part_]
d = [0.2 * np.array([0.8, 0.5, -0.3]) / np.linalg.norm([0.8, 0.5, -0.3]), 0.22 * np.array([-0.3, 0.7, 0.6]) / np.linalg.norm([-0.3, 0.7, 0.6]), 0.18 * np.array([0.4, -0.5, 0.75]) / np.linalg.norm([0.4, -0.5, 0.75])]
print("R3. two parts a third apart (period 48)")
bs = wind(48, 48, d[:2], third[:2]); g = table(bs); sep = c2 * (np.eye(3) - np.outer(d[0], d[0]) - np.outer(d[1], d[1])); cross = c2 * 0.5 * (np.outer(d[0], d[1]) + np.outer(d[1], d[0]))
print("   off the two parts added %.1e; with cross term -1/2: %.1e; off the time-mean of the single tables %.1e; parts 4e-02" % (np.abs(g - sep).max(), np.abs(g - sep - cross).max(), np.abs(g - want(bs)).max()))
print("R4. three unequal parts at any angles, a third apart (period 48)")
bs = wind(48, 48, d, third); sizes = [np.linalg.norm(b) for b in bs]; g = table(bs); print("   size of the direction %.3f to %.3f; off the time-mean of the single tables %.1e; parts 4e-02; spin states apart %.0e" % (min(sizes), max(sizes), np.abs(g - want(bs)).max(), split(bs)))
print("extra: the same winding of constant size about other axes (period 48, size 0.3)")
for n in (np.array([0, 0, 1.0]), np.array([1.0, 0, 0]), np.array([0.3, -0.5, 0.8])):
    n = n / np.linalg.norm(n); e1 = np.cross(n, [0.1, 0.9, 0.3]); e1 /= np.linalg.norm(e1); e2 = np.cross(n, e1); bs = [0.3 * (math.cos(2 * math.pi * (t + 0.5) / 48) * e1 + math.sin(2 * math.pi * (t + 0.5) / 48) * e2) for t in range(48)]
    g = table(bs); wantT = c2 * (np.eye(3) - math.sin(0.3) ** 2 * (np.eye(3) - np.outer(n, n)) / 2); print("   about %s: off by %.1e (part %.1e); spin states apart %.0e" % (np.round(n, 2), np.abs(g - wantT).max(), c2 * math.sin(0.3) ** 2 / 2, split(bs)))
json.dump(OUT, open("res.json", "w"), indent=1)
