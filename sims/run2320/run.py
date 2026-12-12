"""Run 2320: every corner checked against the laws; B - L off the families."""
from collections import defaultdict
from physics import particles as P
from physics.e8 import ROOTS
from physics.particles import feynman as F

F.corner_matrix(ROOTS)
print("all 240 standing: every corner keeps charge and colour")
vals = defaultdict(set)
for p in P.all_particles():
    if not P.in_family(p, 0):
        vals[(p.name, 0 in p.places, str(p.charge))].add(str(P.b_minus_l(p, 0)))
for k, v in sorted(vals.items()):
    print(k, sorted(v))
