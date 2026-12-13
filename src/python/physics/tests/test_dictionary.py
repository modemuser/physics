"""The dictionary between the modem's links and spacetime's links (run 1804, CRY-948; run 2405, CRY-NEW-193): the
twelve carriers between the copies of the sixteen are carried exactly onto the twelve steps of space by one element of
E12's Weyl group. Each test is an experiment that fails if the claim fails."""
from __future__ import annotations

import sys
from fractions import Fraction

from physics import e8
from physics.spacetime import dictionary as D


def test_the_twelve_carriers_are_the_twelve_steps_of_space() -> None:
    """g(tau_j - tau_k) = n_(5-j) - n_(5-k) for all twelve ordered pairs: the link between neighbouring E8s in the
    modem, a carrier between copies, read by the observer is a step between spacetime's links."""
    assert len(D.carriers()) == len(D.steps()) == 12
    assert all(D.carriers_are_steps().values())


def test_carriers_are_roots_of_e8_and_steps_are_roots_of_e12() -> None:
    """Every carrier is a root of E8 (norm 2, in the 240), every link is null, every step has norm 2."""
    roots = {tuple(Fraction(x) for x in r) for r in e8.ROOTS}
    for c in D.carriers().values():
        assert D.ip(c, c) == 2 and c[8:] == (0,) * 4 and tuple(c[:8]) in roots
    assert all(D.ip(n, n) == 0 for n in D.links())
    assert all(D.ip(s, s) == 2 for s in D.steps().values())


def test_the_dictionary_is_an_isometry_of_e12() -> None:
    """g keeps E12's form on the simple roots (it is a Weyl element up to -1 on E8, an isometry)."""
    basis = [tuple(Fraction(1 if i == k else 0) for i in range(12)) for k in range(12)]
    images = [D.g(b) for b in basis]
    for i in range(12):
        for j in range(i, 12):
            assert D.ip(images[i], images[j]) == D.ip(basis[i], basis[j])


def main() -> int:
    for t in (test_the_twelve_carriers_are_the_twelve_steps_of_space,
              test_carriers_are_roots_of_e8_and_steps_are_roots_of_e12, test_the_dictionary_is_an_isometry_of_e12):
        t()
        print(f"ok {t.__name__}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
