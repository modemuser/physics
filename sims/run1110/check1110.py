"""Run 1110: is the excess just the slope's dependence on momentum? Compare with slope(k) x slope(k + q), from the formula alone."""
import os, json, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "turn1110.py")).read().split("E0 = float(law(p")[0].replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % os.path.join(HERE, "turn1110.py")))
HERE = '<local-path>'; R2 = json.load(open(os.path.join(HERE, "res2.json"))); R3 = json.load(open(os.path.join(HERE, "res3.json"))); h = 1e-4
recf = lambda e_: recipe([[T0[a][b] + e_ * A[a][b] for b in range(3)] for a in range(3)]); sl = lambda pp: float((law(pp, recf(h)) - law(pp, recf(-h))) / (2 * h)); d0 = sl(p)
print("the recipe's table: measured turning strength over slope(k)^2, against slope(k + q)/slope(k) and slope(k + q/2)^2/slope(k)^2")
for axis, lab in ((1, "y"), (2, "z")):
    for nq in (1, 2, 4, 8, 16):
        n1 = list(n0); n1[axis] += nq; p1 = 2 * math.pi * np.array(n1) / N; pm = (p + p1) / 2; meas = np.mean(R2["%s_%d" % (lab, nq)])
        print("   along %s, %2d waves: measured %8.3f;  slope(k')/slope(k) = %8.3f;  slope(mid)^2/slope(k)^2 = %8.3f" % (lab, nq, meas, sl(p1) / d0, (sl(pm) / d0) ** 2))
base = recipe([[T0[a][b] for b in range(3)] for a in range(3)]); a0 = np.array([float(x) for x in base[0]]); b0 = np.array([float(x) for x in base[1]]); be0 = float(base[2])
def lawc(pp, da, dbe):
    a = a0 + np.array([da, 0, 0]); Nf = np.array([[math.cos(a[0]), math.sin(a[0]), 0], [0, math.cos(a[1]), math.sin(a[1])], [math.sin(a[2]), 0, math.cos(a[2])]]); return float(law(pp, (a, b0, be0 + dbe, Nf)))
for name, f in (("(a) one tilt", lambda pp: (lawc(pp, h, 0) - lawc(pp, -h, 0)) / (2 * h)), ("(b) the direction's size", lambda pp: (lawc(pp, 0, h) - lawc(pp, 0, -h)) / (2 * h))):
    dl, rows = R3[name]; out = []
    for i, nq in enumerate((1, 2, 4)):
        p1 = 2 * math.pi * np.array([n0[0], n0[1] + nq, n0[2]]) / N; out.append((np.mean(rows[i]) / (1e-4 / 2 * dl) ** 2, f(p1) / f(p), (f((p + p1) / 2) / f(p)) ** 2))
    print("%-26s measured over slope(k)^2: %s;  slope(k')/slope(k): %s;  slope(mid)^2/slope(k)^2: %s" % (name, np.round([o[0] for o in out], 3), np.round([o[1] for o in out], 3), np.round([o[2] for o in out], 3)))
