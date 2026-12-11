"""the exchange E of the two fives (atlas 2.4), rebuilt as an isometry from the images of the ten wires."""
from base import *
import sympy
Fn = [e8.node(0), e8.node(2), e8.node(3), e8.node(1)]
FW = sm._traceless_wires(Fn)
ROOM = M['room']
simple = sm._chain_simple_roots(ROOM)
RW0 = sm._traceless_wires(simple)
sign = M['sign']
RWu = [tuple(sign * x for x in w) for w in RW0]
fs = M['first_storey']
order_places = sorted(range(5), key=lambda i: (fs[i], tuple(-P(RWu[i], e8.node(j)) for j in range(8))))
RWS = [RWu[o] for o in order_places]            # place wires by arrival
def setlab(v, W, kfun):
    pr = [P(v, w) for w in W]
    return pr
# check the rebuilt wires reproduce the model's room labels
for i, v in enumerate(R):
    k, lab = M['RL'][v]
    pr = [P(v, w) for w in RWS]
    ints = [x + F(k, 5) for x in pr]
    assert all(x.denominator == 1 for x in ints)
    if lab[0] == 'set': assert tuple(j for j, x in enumerate(ints) if x == 1) == lab[1] and all(x in (0, 1) for x in ints)
    elif lab[0] == 'pair': assert ints[lab[1][0]] == 1 and ints[lab[1][1]] == -1
for i, v in enumerate(R):
    k, lab = M['FL'][v]
    ints = [P(v, w) + F(k, 5) for w in FW]
    if lab[0] == 'set': assert tuple(j for j, x in enumerate(ints) if x == 1) == lab[1]
def build_E(pi, eps1, tau, eps2):
    """E(place wire j) = eps1 * slot wire pi[j]; E(slot wire i) = eps2 * place wire tau[i]. Needs images of 4+4 independent vectors."""
    src = [tuple(F(x) for x in FW[i]) for i in range(4)] + [tuple(F(x) for x in RWS[j]) for j in range(4)]
    dst = [tuple(eps2 * F(x) for x in RWS[tau[i]]) for i in range(4)] + [tuple(eps1 * F(x) for x in FW[pi[j]]) for j in range(4)]
    S = sympy.Matrix([[sympy.Rational(x.numerator, x.denominator) for x in v] for v in src]).T
    D = sympy.Matrix([[sympy.Rational(x.numerator, x.denominator) for x in v] for v in dst]).T
    E = D * S.inv()
    return [[F(int(E[i, j].p), int(E[i, j].q)) for j in range(8)] for i in range(8)]
def apply(Mx, v): return tuple(sum(Mx[i][k] * v[k] for k in range(8)) for i in range(8))
def is_root_map(Mx):
    for v in R:
        w = apply(Mx, v)
        if any(x.denominator != 1 for x in w) or tuple(int(x) for x in w) not in e8.ROOTSET: return False
    return True
