"""Run 2326: why a body's source is the average of its four links."""
import random
from fractions import Fraction as Fr
from physics.light import exchange as X

print("at rest:", X.at_rest_shares())
for p in ((1, 0, 0, 0), (Fr(1, 2), Fr(1, 2), 0, 0), (Fr(1, 3), Fr(1, 3), Fr(1, 3), 0), (Fr(1, 4),) * 4):
    s = X.source(tuple(Fr(x) for x in p))
    print(p, "v^2 =", X.speed_squared(s), " <s,s> =", X.pair_form(s, s))
rnd, worst = random.Random(1), Fr(0)
for _ in range(2000):
    pa, pb = ([Fr(x) for x in [rnd.randint(1, 9) for _ in range(4)]] for _ in range(2))
    pa, pb = tuple(x / sum(pa) for x in pa), tuple(x / sum(pb) for x in pb)
    va, vb = X.velocity(pa), X.velocity(pb)
    vv = sum(a * b for a, b in zip(va, vb)) / Fr(3, 4)
    worst = max(worst, abs(X.pair_form(pa, pb) + Fr(3, 4) * (1 - vv)))
print("max |<s_a,s_b> + 3/4 (1 - v_a.v_b)| over 2000 pairs:", worst)
