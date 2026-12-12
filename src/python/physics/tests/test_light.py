"""Tests for physics.light: light as a chronon and its own opposite (run 2275).  Run: .venv/bin/python -m physics.tests.test_light

Exact on all 240 roots, tick's-frame labels:
  - the five chronon pairs give 6 Y, the W pair gives 2 T3, together the electric charge
  - the hypercharge half and the weak half are orthogonal; sin^2 theta_W = 3/8
  - light meets the left electron with -1 and never the neutrino, the gluons or the neutral singlets
  - light gives every root back as itself (a pair of a root with its opposite is diagonal)
"""
from __future__ import annotations

from fractions import Fraction

from physics import light
from physics.e8 import ROOTS, inner
from physics.particles import particle
from physics.modem.screen import U2, five_chi

SLOW: list[str] = []


def test_chronon_pairs_are_hypercharge() -> None:
    assert all(light.hypercharge_from_chronons(a) == particle(a).Y for a in ROOTS)


def test_w_pair_is_t3() -> None:
    assert all(light.t3_from_w(a) == particle(a).T3 for a in ROOTS)


def test_light_meets_by_charge() -> None:
    assert all(light.light_charge(a) == particle(a).charge for a in ROOTS)


def test_halves_orthogonal_and_mixing_angle() -> None:
    s = tuple(sum(c[k] for c in five_chi()) for k in range(8))
    assert inner(s, U2) == 0
    assert inner(s, s) == 30 and inner(U2, U2) == 2
    assert light.mixing_angle() == Fraction(3, 8)


def test_who_is_dark() -> None:
    dark = {particle(a).name for a in light.dark_roots()}
    assert {"gluon", "ring"} <= dark
    nus = [a for a in ROOTS if particle(a).name == "L" and particle(a).charge == 0]
    assert len(nus) == 10 and all(light.light_charge(a) == 0 for a in nus)
    assert all(light.hypercharge_from_chronons(a) == Fraction(-1, 2) and light.t3_from_w(a) == Fraction(1, 2) for a in nus)
    eL = [a for a in ROOTS if particle(a).name == "L" and particle(a).charge == -1]
    assert len(eL) == 10 and all(light.light_charge(a) == -1 for a in eL)


def test_pair_gives_root_back() -> None:
    # [h_alpha, E_a] = <alpha, a> E_a: the root is unchanged; the strength is an integer between -2 and 2
    assert all(light.pair_strength(c, a) in (-2, -1, 0, 1, 2) for c in five_chi() for a in ROOTS)


def test_like_charges_repel_from_the_links() -> None:
    """Run 2324 (CRY-1204 and CRY-1202 as code): on E12's four null links with their own form I - J, a body's source
    (1,1,1,1)/4 is time-like (<s,s> = -3/4); a rank-k exchange carries -2 <s,s>^k = -2, 3/2, -9/8, 27/32: like sources
    repel at odd rank, attract at even. Light's coupling is linear in the root (rank 1), its square rank 2. So
    electron-electron repel (+1), electron-proton attract (-1), and a rank-2 exchange attracts every pair."""
    from physics.light import exchange as X
    from physics.spacetime import link_gram
    assert X.link_form() == link_gram(12)
    s = X.body_source()
    assert X.pair_form(s, s) == Fraction(-3, 4)
    assert [X.exchange_factor(k) for k in range(4)] == [-2, Fraction(3, 2), Fraction(-9, 8), Fraction(27, 32)]
    assert X.coupling_rank(light.light_charge) == 1
    assert X.coupling_rank(lambda a: light.light_charge(a) ** 2) == 2
    assert X.interaction(-1, -1) == 1.0 and X.interaction(-1, 1) == -1.0
    assert X.interaction(1, 1, 2) < 0 and X.interaction(4, 1, 2) < 0


def test_the_walkers_meet_by_the_links_sign() -> None:
    """The helium and lithium walkers' potential takes its sign from light.exchange and its charges from the roots: the
    electron at -1, the nucleus at Z; the nucleus pulls (V < 0 alone with one electron), two electrons push."""
    import numpy as np
    from physics.matter import manybody as MB
    assert MB._charges(3) == (-1.0, 3.0)
    one = MB._potential_atom(np.array([[[3, 1, 1]]]), 32, 2, 0.1)
    two = MB._potential_atom(np.array([[[3, 1, 1], [-3, 1, 1]]]), 32, 0, 0.1)
    assert one[0] < 0 < two[0]


def run() -> None:
    for name, f in list(globals().items()):
        if name.startswith("test_") and callable(f):
            f()
            print("ok", name)


if __name__ == "__main__":
    run()
