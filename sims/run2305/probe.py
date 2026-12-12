import math
from collections import Counter
from physics import observer as OB, tick as TK
from physics.e8 import ROOTS
o = tuple(TK.STANDARD_ORDER); ro = tuple(reversed(o))
R = [OB.read_root(r) for r in ROOTS]
print('the now:', sum(x.in_the_now for x in R), 'roots; their (E, Q, u):', Counter((x.E, x.Q, str(x.u)) for x in R if x.in_the_now))
print('drifting:', Counter((x.f, x.drift_per_day) for x in R if not x.in_the_now))
print('reversed order flips every drift:', all(OB.read_root(r, ro).drift_per_day == -x.drift_per_day for r, x in zip(ROOTS, R)))
for n in (10, 12, 13):
    for first in (False, True):
        for rev in (False, True):
            order = OB.tick_order_in_En(n, first); order = tuple(reversed(order)) if rev else order
            ob = OB.structural_observer(n, 0, order)
            print(f'E{n} tick order {"extra first" if first else "extra last "} {"reversed" if rev else "forward "}: y0 = {ob.y:+.6f}  u0 = {ob.u:+.6f}  Q/E = {ob.count_ratio:.6f}')
