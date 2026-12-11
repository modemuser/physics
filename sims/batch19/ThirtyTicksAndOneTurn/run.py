import sys
sys.dont_write_bytecode = True
import json
import math
from fractions import Fraction as F

data = json.load(open("sims/run1892/results.json"))
rings = data["rings"]
m_exp = [1, 7, 11, 13, 17, 19, 23, 29]

lines = ["=== U12: ThirtyTicksAndOneTurn ==="]
lines.append("E8 Coxeter eigenphases (turns): " + ", ".join(f"{m}/30" for m in m_exp))
lines.append("Radian angles 2 pi m_j / 30:    " + ", ".join(f"{2*math.pi*m/30:.5f}" for m in m_exp))
lines.append("\nDistinct ring classes (L, omega_pl, omega_ms, alpha*omega, L*ao [rad], 30*ao [rad], (30*ao)/(2*pi)):")

seen = set()
rows = []
for r in rings:
    L = r["L"]
    pat = r["pat"]
    om_pl = F(sum(1 for x in pat if x != 0), L)
    om_ms = F(sum(x*x for x in pat), L)
    for tag, om in [("pl", om_pl), ("ms", om_ms)]:
        if tag == "ms" and om_ms == om_pl:
            continue
        key = (L, om)
        if key in seen:
            continue
        seen.add(key)
        ao = om * (1 - om)
        L_ao = L * ao
        d30_ao = 30 * ao
        turns_30 = float(d30_ao) / (2 * math.pi)
        turns_L = float(L_ao) / (2 * math.pi)
        lines.append(f"  L={L:2d} ({tag}): om={str(om):5s}, ao={str(ao):7s}, L*ao={str(L_ao):7s} ({float(L_ao):.5f} rad = {turns_L:.4f} turns), 30*ao={str(d30_ao):7s} ({float(d30_ao):.5f} rad = {turns_30:.4f} turns)")
        rows.append({"L": L, "tag": tag, "omega": str(om), "ao": str(ao), "L_ao": str(L_ao), "30_ao": str(d30_ao), "turns_30": turns_30})

lines.append("\nNull test (after the fact, CRY-784):")
lines.append(f"  Because pi is transcendental, NO nonzero rational L*ao or 30*ao equals a rational fraction of 2 pi radians.")
lines.append(f"  Nearest 30*ao to 2 pi = 6.28319 rad: 30*(2/9) = 20/3 = 6.66667 rad (+6.10% off 2 pi); 30*(1/5) = 6.0 (-4.51% off); 30*(1/4) = 15/2 = 7.5 (+19.37% off).")
lines.append(f"  Only in 'turns' (where step is a fraction of 2 pi, BOT-273), not radians, can 30*ao be rational.")

out = "\n".join(lines) + "\n"
with open("sims/batch19/ThirtyTicksAndOneTurn/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/ThirtyTicksAndOneTurn/results.json", "w") as f:
    json.dump(rows, f, indent=2)
print(out)
