"""The Higgs-labelled roots and their hands in the tick's frame (run 2343)."""
from __future__ import annotations

from fractions import Fraction

from physics.e8 import ROOTS
from physics.particles import particle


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
    assert len(higgs) == 40 and {(P[r].name, P[r].hand) for r in higgs} == {("L", 1), ("Lbar", -1)}
    add = lambda a, b: tuple(x + y for x, y in zip(a, b))
    assert not any(add(a, b) in higgs for a in R if P[a].hand == 1 for b in R if P[b].hand == -1)
    shapes = set()
    RS = set(R)
    for h in higgs:
        for a in R:
            b = tuple(-x - y for x, y in zip(h, a))
            if b in RS and P[a].hand == P[b].hand != 0:
                shapes.add(tuple(sorted((P[a].name, P[b].name))) + (P[h].name,))
    assert shapes == {("Q", "u^c", "Lbar"), ("Q", "d^c", "L"), ("L", "e^c", "L"),
                      ("Qbar", "u", "L"), ("Qbar", "d", "Lbar"), ("Lbar", "e", "Lbar")}


def main() -> int:
    test_the_hand_of_a_colourless_root_is_its_hypercharge_mod_five()
    print("test_the_hand_of_a_colourless_root_is_its_hypercharge_mod_five ok")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
