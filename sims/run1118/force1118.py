"""Run 1118: the weight of the flow that leaves no frame singled out, from the lattice's N/L."""
import os, sys, types, math, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); srcJ = open(os.path.join(HERE, "..", "run1014", "joined1014.py")).read().replace("N = 128", "N = 8")
J = types.ModuleType("joined1014"); J.__dict__["__file__"] = os.path.join(HERE, "..", "run1014", "joined1014.py"); J.__dict__["__name__"] = "joined1014"; exec(compile(srcJ, "joined1014.py", "exec"), J.__dict__); sys.modules["joined1014"] = J
sys.path.insert(0, os.path.join(HERE, "..", "run1023")); sys.argv = [sys.argv[0]]; import adopted1023 as A
for U in (0.2, 0.02, 0.002, 0.0002, 0.00002):
    c = float(A.cl(U)); F = 1e-3; p = 1e-3
    E = c * p
    for _ in range(200): E = math.asin(c * math.sin(p - E * F))          # light along one axis: sin E = c sin(p - E F)
    drag = (E / p - c) / F
    print("U = %-8g c^2 = %.8f; an offset carries light along by %.6f x F (-c^2 = %.6f); weight wanted -(1 - c^2)/(c^2 U) = %.5f; and 4 + that = %+.2e (over U: %.3f)" % (U, c * c, drag, -c * c, -(1 - c * c) / (c * c * U), 4 - (1 - c * c) / (c * c * U), (4 - (1 - c * c) / (c * c * U)) / U))
