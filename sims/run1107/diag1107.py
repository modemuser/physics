"""Run 1107: which part of the new step disagrees with the law on a uniform table?"""
import os, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "body1107.py")).read().split("# ---------- A: uniform table")[0].replace("os.path.abspath(__file__)", "os.path.abspath(%r)" % os.path.join(HERE, "body1107.py")))
L_0 = float(np.mean([bare_law(p) for p in ps])); E_0 = phase_per_step(([Z, Z, Z], [Z + 1.0, Z, Z], Z))
def case(name, a, bh, beta):
    Nf = np.array([[math.cos(a[0]), math.sin(a[0]), 0], [0, math.cos(a[1]), math.sin(a[1])], [math.sin(a[2]), 0, math.cos(a[2])]])
    L = float(np.mean([law(p, (a, bh, beta, Nf)) for p in ps])); E = phase_per_step(([Z + a[i] for i in range(3)], [Z + bh[i] for i in range(3)], Z + beta))
    print("%-34s lattice adds %+.6f, law adds %+.6f (ratio %.3f)" % (name, E - E_0, L - L_0, (E - E_0) / (L - L_0)), flush=True)
case("tilts only (0.05, -0.04, 0.03)", (0.05, -0.04, 0.03), (1.0, 0.0, 0.0), 0.0)
case("direction along x, size 0.3", (0, 0, 0), (1.0, 0.0, 0.0), 0.3)
case("direction along y, size 0.3", (0, 0, 0), (0.0, 1.0, 0.0), 0.3)
case("direction along z, size 0.3", (0, 0, 0), (0.0, 0.0, 1.0), 0.3)
case("direction along z, size 0.15", (0, 0, 0), (0.0, 0.0, 1.0), 0.15)
