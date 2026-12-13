"""Run 2335: let the protons go on run 2334's singlet curve."""
import json
import numpy as np
from physics.molecules import hydrogen as M

d = json.load(open("sims/run2334/results.json"))
rows = sorted([r for r in d["rows"] if r["b"][1] == 0], key=lambda r: r["R_a"])
print(M.let_go(np.array([r["R_a"] for r in rows]), np.array([r["singlet"] for r in rows])))
