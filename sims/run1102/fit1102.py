"""Run 1102: the scan against w = -(w_t/2) (1 - cos beta) tan(k/2) / cos^2(k/2)."""
import json, math
R = json.load(open("res.json")); L = 64; rows = []
for key, (w1, w2, fac) in R.items():
    dw, size, N, q = key.split("_"); dw, size, N, q = float(dw), float(size), int(N), int(q)
    if q == 32: continue
    k = 2 * math.pi * q / L; wt = 2 * math.pi / N; f = -(wt / 2) * (1 - math.cos(size)) * math.tan(k / 2) / math.cos(k / 2) ** 2; lin = abs(w2 / w1 - 1)
    rows.append((dw, size, N, q, w1 / f, lin))
    print("dwell %.2f size %.2f N %2d q %2d: measured over formula %.3f%s" % (dw, size, N, q, w1 / f, "" if lin < 0.05 else "   (not linear in p: %.0f%% apart at the two momenta)" % (100 * lin)))
good = [r[4] for r in rows if r[5] < 0.05]; print("clean cases: %d of %d; measured over formula from %.3f to %.3f, median %.3f" % (len(good), len(rows), min(good), max(good), sorted(good)[len(good) // 2]))
