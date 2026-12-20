"""The Higgs-labelled roots and their hands in the tick's frame (run 2343)."""
from __future__ import annotations

from fractions import Fraction

from physics.math.e8 import ROOTS
from physics.math.kind import particle
from physics.observer import dictionary


def test_the_hand_of_a_colourless_root_is_its_hypercharge_mod_five() -> None:
    """Frame A: the hand is minus the sign of the grade g = 2 sum(w) mod 5; for a colourless root g = 4Y mod 5, so the
    40 roots with the doublet's charges (T3, Y = +-1/2) have hands (20 L left, 20 Lbar right) and no pair of opposite
    hands sums to one of them; each is minus the sum of two same-hand roots, in the three mass shapes (CRY-1150)."""
    R = [tuple(int(c) for c in r) for r in ROOTS]
    P = {r: particle(r) for r in R}
    for r in R:
        p = P[r]
        if len(set(p.colour)) == 1:
            assert (p.grade - 2 * int(2 * p.Y)) % 5 == 0          # g = 4Y = 2 (2Y) mod 5
    higgs = {r for r in R if P[r].colour == (0, 0, 0) and abs(P[r].T3) == Fraction(1, 2) and abs(P[r].Y) == Fraction(1, 2)}
    assert len(higgs) == 40 and {(dictionary.name(P[r]), P[r].hand) for r in higgs} == {("L", 1), ("Lbar", -1)}
    add = lambda a, b: tuple(x + y for x, y in zip(a, b))
    assert not any(add(a, b) in higgs for a in R if P[a].hand == 1 for b in R if P[b].hand == -1)
    shapes = set()
    RS = set(R)
    for h in higgs:
        for a in R:
            b = tuple(-x - y for x, y in zip(h, a))
            if b in RS and P[a].hand == P[b].hand != 0:
                shapes.add(tuple(sorted((dictionary.name(P[a]), dictionary.name(P[b])))) + (dictionary.name(P[h]),))
    assert shapes == {("Q", "u^c", "Lbar"), ("Q", "d^c", "L"), ("L", "e^c", "L"),
                      ("Qbar", "u", "L"), ("Qbar", "d", "Lbar"), ("Lbar", "e", "Lbar")}


def test_icosian_products_of_the_doublet_roots() -> None:
    """Run 2343 (H2): the 800 icosian products of an L and an Lbar (both orders) are never hand-less with the
    doublet's charges; 600 are roots (140 Q, 68 Qbar, 64 d, 62 u^c, 52 d^c, 48 ring, 44 L, 32 Lbar, 26 X, 20 u, 14 e^c,
    14 gluon, 8 W, 8 e) and 200 are not roots (all of norm (5, -3): 72 of grade -1, 32 each of grades -2, 0, 1, 2);
    the sums L + Lbar (400) are 240 non-roots, 120 ring, 20 W, 20 zero."""
    import collections
    from physics.math.e8 import icosian as I
    from physics.machine import tick
    from physics.math.kind import CS5, _weight, _y, _Y
    R = [tuple(int(c) for c in r) for r in ROOTS]
    RS = set(R)
    P = {r: particle(r) for r in R}
    higgs = [r for r in R if P[r].colour == (0, 0, 0) and abs(P[r].T3) == Fraction(1, 2) and abs(P[r].Y) == Fraction(1, 2)]
    L = [r for r in higgs if P[r].hand == 1]
    Lb = [r for r in higgs if P[r].hand == -1]
    ic = I.Icosians(I.orbits(tick.applied())[0][0], tick.applied())
    kinds: collections.Counter = collections.Counter()
    handless = 0
    for a in L:
        for b in Lb:
            for x, y in ((a, b), (b, a)):
                p = ic.mul(x, y)
                w = _weight(_y(p, CS5))
                g = (2 * sum(w)) % 5
                g = g - 5 if g > 2 else g
                if p in RS:
                    kinds[("root", dictionary.name(P[p]), P[p].hand)] += 1
                else:
                    kinds[("not a root", ic.norm(p), g)] += 1
                if g == 0 and len(set(w[:3])) == 1 and abs(sum((a_ * b_ for a_, b_ in zip(w, _Y)), Fraction(0))) == Fraction(1, 2):
                    handless += 1
    assert handless == 0
    assert sum(kinds.values()) == 800
    assert dict(kinds) == {
        ("root", "Q", 1): 140, ("root", "Qbar", -1): 68, ("root", "d", -1): 64, ("root", "u^c", 1): 62,
        ("root", "d^c", 1): 52, ("root", "ring", 0): 48, ("root", "L", 1): 44, ("root", "Lbar", -1): 32,
        ("root", "X", 0): 26, ("root", "u", -1): 20, ("root", "e^c", 1): 14, ("root", "gluon", 0): 14,
        ("root", "W", 0): 8, ("root", "e", -1): 8,
        ("not a root", (5, -3), -2): 32, ("not a root", (5, -3), -1): 72,
        ("not a root", (5, -3), 0): 32, ("not a root", (5, -3), 1): 32, ("not a root", (5, -3), 2): 32,
    }
    sums = collections.Counter(dictionary.name(P[tuple(x + y for x, y in zip(a, b))]) if tuple(x + y for x, y in zip(a, b)) in RS
                               else ("zero" if not any(x + y for x, y in zip(a, b)) else "not a root") for a in L for b in Lb)
    assert dict(sums) == {"not a root": 240, "ring": 120, "W": 20, "zero": 20}


def main() -> int:
    test_icosian_products_of_the_doublet_roots()
    print("test_icosian_products_of_the_doublet_roots ok")
    test_the_hand_of_a_colourless_root_is_its_hypercharge_mod_five()
    print("test_the_hand_of_a_colourless_root_is_its_hypercharge_mod_five ok")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
