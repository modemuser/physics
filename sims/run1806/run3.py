"""Run 1806 part 3: all W(E8)-orbits (dominant weights) of E8-lattice vectors up to norm 14; real x per orbit, support pattern. Run from repo root."""
import sys, itertools, json
src = open('sims/run1806/run.py').read().split('# ---- item 1: index')[0]
exec(src)
from collections import Counter
# E8 lattice vectors in E12 simple-root coords with only E8idx nonzero. pairing with E8 simple roots: p_i = pair_e(v, E8idx[i])
# dominant reps: enumerate by p in N^8 with norm = p . Ginv . p, Ginv = E8GramInv (use sympy)
import sympy as sp
G8 = sp.Matrix(8, 8, lambda i, j: 2 if i == j else (-1 if E8idx[j] in NB[E8idx[i]] else 0))
G8i = G8.inv()
def coords_from_p(p):   # v in simple-root coords (E8 part) with <v, alpha_i> = p_i
    c = G8i * sp.Matrix(p); v = [0]*N
    for i, k in enumerate(E8idx): v[k] = int(c[i])
    return tuple(v)
maxnorm = 14
reps = []
# enumerate p with small entries: norm = p^T G8i p ; p_i <= bound
for p in itertools.product(range(0, 4), repeat=8):
    if sum(p) == 0: continue
    c = G8i * sp.Matrix(p)
    if any(x.q != 1 for x in c): continue
    nm = (sp.Matrix([p]) * c)[0]
    if nm <= maxnorm: reps.append((int(nm), p, coords_from_p(p)))
reps.sort()
print("dominant E8-lattice vectors with norm <= %d (p entries < 4):" % maxnorm, [(r[0], r[1]) for r in reps])
B = 5
X = list(itertools.product(range(-B, B+1), repeat=4))
out = {}
for nl, p, l in reps:
    if nl > 12: continue
    cand = [c for c in X if lnorm(c) == 2 - nl]
    real = [c for c in cand if classify(add(l, link(c))) == 'real']
    pat = Counter(tuple(sorted(c, key=lambda t: -abs(t))) for c in real)
    sup = Counter(sum(1 for t in c if t) for c in real)
    print("\nlambda norm", nl, "p =", p, ": candidates", len(cand), "real", len(real), "support sizes", dict(sup))
    pa = Counter(tuple(sorted((abs(t) for t in c), reverse=True)) for c in real)
    print("   |c| patterns of real:", dict(pa))
    nsup3 = [c for c in cand if sum(1 for t in c if t) >= 3]
    print("   candidates with support>=3:", len(nsup3), " real among them:", sum(1 for c in real if sum(1 for t in c if t) >= 3))
    out[str((nl, p))] = dict(cand=len(cand), real=len(real), support=dict(sup), pat={str(k): v for k, v in pa.items()})
json.dump(out, open('sims/run1806/results3.json', 'w'), indent=1)
