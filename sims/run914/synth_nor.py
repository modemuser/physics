"""Run 914: synthesize 2-input NOR circuits for the Critters block rule and its inverse.

Block cells: a = top-left, b = top-right, c = bottom-left, d = bottom-right; s = number of live cells.
Critters: s = 2 -> unchanged; otherwise complement all four; if s = 3 also rotate by 180 degrees
(a <-> d, b <-> c). Its inverse is the same rule with the rotation on s = 1 instead of s = 3.

Construction (all gates are NOR):
  x1 = a xor b, y1 = a and b, x2 = c xor d, y2 = c and d
  E2 = [s = 2] = (x1 and x2) or (not x1 and not x2 and (y1 xor y2))
  E3 = [s = 3] = (x1 and y2) or (x2 and y1)
  E1 = [s = 1] = (x1 and nor(c, d)) or (x2 and nor(a, b))
  out_a = xnor(a, E2 xor (Er and (a xor d))), out_d likewise with d; out_b, out_c with (b xor c)
  where Er = E3 for the rule and E1 for the inverse.
Wires 0..3 are the inputs a, b, c, d; gate k is wire 4 + k. The circuit is checked exhaustively here
and again in Lean by `decide`.
"""
import itertools


class Circ:
    def __init__(self):
        self.gates, self.cache = [], {}

    def nor(self, i, j):
        key = (min(i, j), max(i, j))
        if key not in self.cache:
            self.gates.append(key)
            self.cache[key] = 3 + len(self.gates)
        return self.cache[key]

    def NOT(self, x): return self.nor(x, x)
    def OR(self, x, y): return self.NOT(self.nor(x, y))
    def AND(self, x, y): return self.nor(self.NOT(x), self.NOT(y))

    def XNOR(self, x, y):
        g1 = self.nor(x, y)
        return self.nor(self.nor(x, g1), self.nor(y, g1))

    def XOR(self, x, y): return self.NOT(self.XNOR(x, y))

    def eval(self, inp):
        w = list(inp)
        for i, j in self.gates:
            w.append(not (w[i] or w[j]))
        return w


def build(inverse):
    C = Circ()
    a, b, c, d = 0, 1, 2, 3
    x1, y1, x2, y2 = C.XOR(a, b), C.AND(a, b), C.XOR(c, d), C.AND(c, d)
    E2 = C.OR(C.AND(x1, x2), C.AND(C.nor(x1, x2), C.XOR(y1, y2)))
    if inverse:
        Er = C.OR(C.AND(x1, C.nor(c, d)), C.AND(x2, C.nor(a, b)))
    else:
        Er = C.OR(C.AND(x1, y2), C.AND(x2, y1))
    Zad = C.XOR(E2, C.AND(Er, C.XOR(a, d)))
    Zbc = C.XOR(E2, C.AND(Er, C.XOR(b, c)))
    outs = [C.XNOR(a, Zad), C.XNOR(b, Zbc), C.XNOR(c, Zbc), C.XNOR(d, Zad)]
    return C, outs


def rule(x, inverse=False):
    a, b, c, d = x
    s = sum(x)
    if s == 2:
        return (a, b, c, d)
    comp = tuple(not v for v in x)
    if s == (1 if inverse else 3):
        return comp[::-1]           # rotate by 180 degrees: (a,b,c,d) -> (d,c,b,a)
    return comp


for inv in (False, True):
    C, outs = build(inv)
    for x in itertools.product((False, True), repeat=4):
        w = C.eval(x)
        assert tuple(w[o] for o in outs) == tuple(bool(v) for v in rule(x, inv)), (inv, x)
    name = "critInvCirc" if inv else "critCirc"
    print(f"-- {name}: {len(C.gates)} NOR gates, outputs {outs}")
    print(f"def {name} : Circ := {[list(g) for g in C.gates]}".replace("[", "[").replace("]", "]"))
    print(f"def {name}Outs : List ℕ := {outs}")

# the rule is a bijection and the inverse inverts it
xs = list(itertools.product((False, True), repeat=4))
assert sorted(rule(x) for x in xs) == sorted(xs)
assert all(rule(rule(x), True) == x for x in xs)
print("-- bijection and inverse checked")
