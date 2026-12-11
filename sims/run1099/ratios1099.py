"""Run 1099: windings of every whole period (see lab_notes.md)."""
import math, json, os
import numpy as np
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1097", "time1097.py")).read().split("g0 = table(")[0])
c2 = math.cos(TH) ** 2; nz = np.array([0, 0, 1.0]); OUT = {}
def turn_phases(bs):
    ph = np.sort(-np.angle(np.linalg.eigvals(run(np.zeros(3), bs)))); return ph            # over the whole period, wave at rest
for size in (0.3, 0.15):
    part_ = c2 * math.sin(size) ** 2 / 2; wantT = c2 * (np.eye(3) - math.sin(size) ** 2 * (np.eye(3) - np.outer(nz, nz)) / 2)
    print("winding of constant size %.2f about z; the part to be read is %.2e" % (size, part_))
    for N in list(range(2, 17)) + [24, 32, 48, 96]:
        L = N if N % 2 == 0 else 2 * N; bs = [size * np.array([math.cos(2 * math.pi * (t + 0.5) / N), math.sin(2 * math.pi * (t + 0.5) / N), 0]) for t in range(L)]
        ph = turn_phases(bs) * N / L; g = table(bs); err = np.abs(g - wantT).max() / part_
        print("   N %2d: phases gathered per turn by a wave at rest %s; table off by %5.1f%% of the part; xx yy zz %s" % (N, np.round(ph, 4), 100 * err, np.round(np.diag(g) - c2, 4)), flush=True)
        OUT["%s_%d" % (size, N)] = [ph.tolist(), float(err)]
size = 0.3; print("for comparison: the plain swing along x, size 0.3 x sqrt2 cos")
for N in (2, 3, 4, 5, 6, 8, 12, 24, 48):
    L = N if N % 2 == 0 else 2 * N; bs = [size * math.sqrt(2) * math.cos(2 * math.pi * (t + 0.5) / N) * np.array([1.0, 0, 0]) for t in range(L)]; ph = turn_phases(bs) * N / L; g = table(bs)
    print("   N %2d: phases per turn %s; table off the time-mean by %.1e (part %.1e)" % (N, np.round(ph, 4), np.abs(g - want(bs)).max(), c2 * math.sin(size) ** 2))
json.dump(OUT, open("res.json", "w"), indent=1)
