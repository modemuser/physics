"""Run 2334: H2+ and H2 on the net against the distance between the protons (L = 96, nominal a_B = 8 sites)."""
import json
from physics.molecules import hydrogen as M

L, AB = 96, 8.0
ref = M.atom_reference(L, AB)
e1, a = ref["e_1s"], ref["a"]
print(f"atom: e_1s = {e1:.6f}, own a = {a:.3f} sites")
rows = []
for b in [(k, 0, 0) for k in range(4, 34, 2)] + [(k, k, k) for k in (3, 5, 7)] + [(40, 0, 0)]:
    r = M.h2(b, L, AB)
    row = {"b": b, "R_a": r["R"] / a, "h2plus": (r["h2plus_g"] - e1) / abs(e1), "h2plus_u": (r["h2plus_u"] - e1) / abs(e1),
           "singlet": (r["singlet"] - 2 * e1) / abs(e1), "triplet": (r["triplet"] - 2 * e1) / abs(e1),
           "one_config": (r["one_config"] - 2 * e1) / abs(e1)}
    rows.append(row)
    print(" ".join(f"{k} {v:.4f}" if isinstance(v, float) else f"{k} {v}" for k, v in row.items()), flush=True)
json.dump({"e_1s": e1, "a": a, "rows": rows}, open("sims/run2334/results.json", "w"), indent=1)
