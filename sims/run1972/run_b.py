"""Run 1972, part B: own time and the colour cycle as a clock and a shift. Exact. Older labels."""
import sys; sys.dont_write_bytecode = True
import physics.frame as F, physics.labels as Lb
from collections import Counter, defaultdict
from fractions import Fraction as Fr
R = list(F.ROOTS); IDX = {r: i for i, r in enumerate(R)}
fr = [tuple(F.frame(r)) for r in R]; old = [Lb.old_label(r) for r in R]; inner = F.inner
e = lambda k: tuple(int(i == k - 1) for i in range(8)); a1, a3 = e(1), e(3)
refl = lambda g, r: tuple(x - inner(r, g) * y for x, y in zip(r, g))
cyc = lambda r: refl(a1, refl(a3, r))                      # the colour cycle: a product of two colour reflections, of order three
T = lambda r: sum(fr[IDX[r]])
steps = Counter(); orders = Counter(); spatial_same = 0; n = 0
for r in R:
    l = old[IDX[r]]
    if l.kind.lstrip('-') not in ('u', 'd', 'u^c', 'd^c'): continue
    n += 1
    o = [r, cyc(r), cyc(cyc(r))]; assert cyc(o[2]) == r and len(set(o)) == 3
    d = T(o[1]) - T(o[0]); steps[d] += 1
    # the clock: exp(2 pi i T/24); under the cycle it is multiplied by exp(2 pi i d/24): d = 8 or -16 give the same cube root of one
    orders[Fr(d, 24) % 1] += 1
    sp = lambda q: tuple(4 * x - sum(fr[IDX[q]]) for x in fr[IDX[q]])
    spatial_same += sp(o[0]) == sp(o[1])
print('quark roots', n, '; change of own time under the colour cycle:', sorted(steps.items()))
print('so exp(2 pi i T/24) is multiplied by exp(2 pi i x) with x =', sorted(orders.items()), ': a cube root of one on 48 roots and its conjugate on the other 48 (quarks and antiquarks)')
print('spatial part unchanged by the cycle on', spatial_same, 'of', n)
# colourless roots: the cycle fixes them
fixed = sum(1 for r in R if cyc(r) == r); print('roots fixed by the colour cycle:', fixed, '(the colourless ones); their own time is then unchanged')
# spread of own time for the state that the cycle keeps (equal weights on the three colours): variance of T0, T0+8, T0+16
print('variance of own time over the three colours:', Fr(sum((x - 8) ** 2 for x in (0, 8, 16)), 3), ' (standard deviation 8 sqrt(2/3))')
