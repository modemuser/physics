"""Run 2241, third check: the analogue of CRY-838 for the family turn's commutant. Gauge reflections = the 72 roots
P fixes (E6) and the 6 roots of P's own A2 (nodes 7, 8). Is a set of the other 162 roots holding one of each pair
+-e and closed under those reflections exactly (27,3) or its opposite?"""
import json, sys
from pathlib import Path
import numpy as np
ROOT = Path(__file__).resolve().parents[2]; sys.path.insert(0, str(ROOT))
from physics.e8 import ROOTS, act, reflection, neg, labels_p
from physics import tick
P = tick.turn_of_three()
gauge = [r for r in ROOTS if act(P, r) == r] + [r for r in ROOTS if all(r[i] == 0 for i in range(6))]
assert len(gauge) == 78
G = set(gauge)
others = [r for r in ROOTS if r not in G]
refl = [reflection(np.array(g)) for g in gauge]
# orbits of the reflections on the 162
rem, orbs = set(others), []
while rem:
    r = rem.pop(); orb = {r}; front = [r]
    while front:
        x = front.pop()
        for M in refl:
            y = act(M, x)
            if y not in orb:
                orb.add(y); front.append(y)
    rem -= orb; orbs.append(orb)
sizes = sorted(len(o) for o in orbs)
opp = all(set(neg(x) for x in orbs[0]) == orbs[1] for _ in [0]) if len(orbs) == 2 else None
out = dict(n_orbits=len(orbs), sizes=sizes, the_two_are_opposites=opp,
           copies_1_2_3_in_one_orbit=any(all(r in o for r in ROOTS if (r[5], r[6], r[7]) in {(1,0,0),(1,1,0),(1,1,1)}) for o in orbs))
print(out)
json.dump(out, open(Path(__file__).parent / "results3.json", "w"), indent=1)
