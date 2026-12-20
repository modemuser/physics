"""Run 2307: a body's depth day by day, (A) E9's march carried up, (B) E_n's own day; tick order."""
import itertools, math
import numpy as np
from physics import observer as OB
from physics.e8 import ROOTS
from physics.labels import old_label as O
from physics.spacetime import delta
n = 12; order = OB.tick_order_in_En(n); lam = OB.stretch(n)
lab = {r: O(r) for r in ROOTS}
e = [r for r in ROOTS if lab[r].kind == '-e' and lab[r].generation == -1][0]
up = [r for r in ROOTS if lab[r].kind == 'u' and lab[r].generation == 1]; dn = [r for r in ROOTS if lab[r].kind == 'd' and lab[r].generation == 1]
proton = next([a, b, c] for a, b in itertools.combinations(up, 2) for c in dn if len({lab[a].colour, lab[b].colour, lab[c].colour}) == 3)
now = [r for r in ROOTS if OB.read_root(r, None).in_the_now]
bodies = {'bare frames (w)': [], 'electron e': [e], 'positron -e': [tuple(-x for x in e)], 'proton uud': proton,
          'hydrogen uud + e': proton + [e], 'the now (28)': now}
d = np.array(delta(n), float); Qd, Ed = OB.counts_of(d, n, order); Qn1, En1 = OB.counts_of(OB.frames(n)[0], n, order)
print(f'E{n}, tick order: lambda {lam:.6f}; delta counts Q={Qd:+.5f} E={Ed:+.5f}; frame n_1 depth {0.5*math.log(Qn1/En1):+.5f}; w depth {OB.depth_of(OB.body_vector([], n), n, order):+.5f}')
def dep(x):
    Q, E = OB.counts_of(x, n, order)
    return f'{0.5*math.log(Q/E):+8.4f}' if Q > 0 and E > 0 else f'  (Q={Q:+.2f},E={E:+.2f})'
for name, rs in bodies.items():
    B = OB.body_of(rs) if rs else None; F = B.F if B else 0
    x0 = OB.body_vector(rs, n)
    A = ' '.join(dep(OB.march(x0, F, D, n)) for D in (0, 1, 3, 10, 100, 10**4))
    Bv = ' '.join(dep(OB.day_turns(x0, D, n, order)) for D in (0, 1, 2, 3))
    print(f'{name:18s} F={F:+d} <x0,x0>={x0 @ OB.boost_plane(n, order)[3] @ x0:+.0f}\n   (A) D=0,1,3,10,100,1e4: {A}\n   (B) D=0,1,2,3:          {Bv}')
print(f'(B) per day 30 ln lambda = {30*math.log(lam):.4f}')
