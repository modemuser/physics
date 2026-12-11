"""Engine check for run 1007: the several-body engine against run 1005's engine on a small box."""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "run1005"))
from bcc1005 import simulate
src = open(os.path.join(here, "rule1007.py")).read().split("what = sys.argv[1]")[0]
ns = {"__file__": os.path.join(here, "rule1007.py")}
exec(src, ns)
N, T, TR = 24, 40, 10
E, O, Q = ns["sim"](N, T, lambda t: [ns["cell"]((0, 0, 0), 0.5, N), ns["cell"]((1, 1, 1), 0.5, N)], TR)
r = simulate("rest_pair", N, T, TR)
print("two adjacent cells, Q at the last step, this engine:", Q[-1].tolist(), " run 1005's:", r["QA"][-1], r["QB"][-1])
E2, O2, Q2 = ns["sim"](N, T, lambda t: [ns["blob"]((3.3 + 0.3 * t, 0.0, 0.0), 3.0, 1.0, N)], TR)
print("moving blob: Q at the last step", Q2[-1, 0], " field range", float(E2.min()), float(E2.max()))
