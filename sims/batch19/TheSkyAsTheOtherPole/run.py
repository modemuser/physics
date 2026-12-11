import sys
sys.dont_write_bytecode = True
import json
import math

t8 = json.load(open("sims/batch19/TheSameMapOnTheStack/results.json"))
lines = ["=== U7: TheSkyAsTheOtherPole ==="]
lines.append("n  | rho_n        | ln(rho_n)  | T_n = ln(rho_n)/(2 pi) per Coxeter step | T_n / 30 (if 1 step = 30 ticks)")
rows = []
for r in t8["summary"]:
    n = r["n"]
    rho = r["rho"]
    lr = r["ln_rho"]
    Tn = lr / (2 * math.pi)
    Tn30 = Tn / 30.0
    lines.append(f"{n:2d} | {rho:.10f} | {lr:.8f} | {Tn:.8f}                              | {Tn30:.8f}")
    rows.append({"n": n, "rho": rho, "ln_rho": lr, "T_per_step": Tn, "T_per_30th": Tn30})

out = "\n".join(lines) + "\n"
with open("sims/batch19/TheSkyAsTheOtherPole/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/TheSkyAsTheOtherPole/results.json", "w") as f:
    json.dump(rows, f, indent=2)
print(out)
