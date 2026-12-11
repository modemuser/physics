"""run2150 extra (written after the first output; no rule changed): can a holding pair or triangle of chronons be placed so
that every member is a norm-2 vector of E12 (its pixel null for M's form)?  Exact integers."""
from common import *
import itertools, sympy
res = {}
d2 = [1, 0, -1, 1]; d3 = [1, -1, 0, 1]
def q(x): return sum(c * c for c in x) - sum(x) ** 2
for name, offs in (('triangle', [d2, d3]), ('pair side (1,0,-1,1)', [d2]), ('pair side (1,-1,0,1)', [d3]), ('pair side (0,-1,1,0)', [[0, -1, 1, 0]])):
    out = {}
    for n in (2, 3, 4, 8, 9, 5, 7):
        cnt = 0
        for x in itertools.product(range(n), repeat=4):
            if q(x) % n == 0 and all(q([x[j] + o[j] for j in range(4)]) % n == 0 for o in offs): cnt += 1
        out[f'solutions_mod_{n}'] = cnt
    box = 12
    sols = [x for x in itertools.product(range(-box, box + 1), repeat=4) if q(x) == 0 and all(q([x[j] + o[j] for j in range(4)]) == 0 for o in offs)]
    out[f'solutions_in_box_{box}'] = len(sols); out['examples'] = [list(s) for s in sols[:6]]
    res[name] = out
    print(name, out, flush=True)
# by hand for the triangle: q(x) = 0, <x,d2>_M = <x,d3>_M = -1.  x = -(d2 + d3)/3 + y, y M-orthogonal to d2, d3:  q(y) = -2/3.
# the M-orthogonal complement of the link plane, and q on the affine family
Gm = sympy.Matrix(GM.tolist()); D = sympy.Matrix([d2, d3])
ns = (D * Gm).nullspace()
print('complement basis', [list(v) for v in ns], 'Gram', [[(a.T * Gm * b)[0, 0] for b in ns] for a in ns])
# K's link parts are M-orthogonal to n_1 (x_1 = T): the hop on K is W's own reflection
print('x_1 - T for K link parts:', [x[0] - sum(x) for x in ([0, -1, 1, 0], [1, -1, 0, 1])])
# R-sets: how many of the norm-2 vectors in sets have an E8 part that is a root; pairs made of two chronons both of norm 2
json.dump(res, open(os.path.join(HERE, 'results_extra.json'), 'w'), indent=1)
