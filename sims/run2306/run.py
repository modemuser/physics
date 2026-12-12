"""Run 2306: bodies as sums of constituents' counts; and whether a root's E_n boost counts are its drift."""
import itertools, math
import numpy as np
from physics import observer as OB
from physics.e8 import ROOTS
from physics.labels import old_label as O
lab = {r: O(r) for r in ROOTS}
def kind(k, g): return [r for r in ROOTS if lab[r].kind == k and lab[r].generation == g]
def show(tag, B):
    print(f'  {tag:44s} n={B.size:3d} E={B.E:5d} Q={B.Q:5d} alpha={str(B.alpha):>9s} u={str(B.u):>9s} ({float(B.u):+.4f})  F={B.F:+d}  {"now" if B.in_the_now else ""}')
print('Bodies (old labels):')
show('all of E8', OB.body_of(ROOTS))
show('the now (28 roots, f = 0)', OB.body_of([r for r in ROOTS if OB.read_root(r).in_the_now]))
for g in (1, 2, 3, 4):
    fam = [r for r in ROOTS if lab[r].generation in (g, -g)]
    show(f'family {g} (all roots with generation +-{g})', OB.body_of(fam))
for g in (1, 2, 3):
    up, dn = kind('u', g), kind('d', g)
    Bs = [OB.body_of([a, b, c]) for a, b in itertools.combinations(up, 2) for c in dn
          if len({lab[a].colour, lab[b].colour, lab[c].colour}) == 3]
    us = sorted({str(B.u) for B in Bs}); Fs = sorted({B.F for B in Bs})
    print(f'  proton-like u u d, generation {g}, three colours: {len(Bs)} choices, u in {us}, F in {Fs}')
e1 = kind('-e', -1)
print('  the e root of generation 1 (as listed, -e at -1):', OB.read_root(e1[0]))
print('Boost counts of a root against its drift (E12, tick order): fit Q - E = k f')
order = OB.tick_order_in_En(12)
QE = np.array([OB.counts_of(list(r) + [0] * 4, 12, order) for r in ROOTS]); f = np.array([OB.read_root(r).f for r in ROOTS])
d = QE[:, 0] - QE[:, 1]; k = d @ f / (f @ f)
print(f'  k = {k:+.6f}, max residual {np.abs(d - k * f).max():.3f}, correlation {np.corrcoef(d, f)[0, 1]:+.4f}')
