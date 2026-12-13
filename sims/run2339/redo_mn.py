"""Run 2339: Mn redone after its moved configuration did not settle at mix 0.4 (800 steps); the engine now retries
with gentler mixing by itself. Updates results.json for Z = 25 only."""
import json
from physics.atoms.field import self_consistent as F
import importlib.util, sys
spec = importlib.util.spec_from_file_location("r", "sims/run2339/run.py"); r = importlib.util.module_from_spec(spec); spec.loader.exec_module(r)
a, b = (F.solve(25, F.hund(c), max_iter=400) for c in r.configs(25))
d = (b["E"] - a["E"]) * F.HARTREE_EV
print(f"Mn redone: Delta {d:+.3f} eV, steps {a['iterations']}, {b['iterations']} at mix {a['mix']}, {b['mix']}")
rows = json.load(open("sims/run2339/results.json"))
for row in rows:
    if row["z"] == 25:
        row.update(delta_eV=d, engine_moves=d < 0, iterations=[a["iterations"], b["iterations"]], redone=True)
json.dump(rows, open("sims/run2339/results.json", "w"), indent=1)
print("right:", sum(x["engine_moves"] == x["measured_moves"] for x in rows), "of", len(rows))
