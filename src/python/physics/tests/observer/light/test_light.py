"""Tests for physics.observer.light: light as a chronon and its own opposite (run 2275).  Run: .venv/bin/python -m physics.tests.observer.light.test_light

Exact on all 240 roots, tick's-frame labels:
  - the five chronon pairs give 6 Y, the W pair gives 2 T3, together the electric charge
  - the hypercharge half and the weak half are orthogonal; sin^2 theta_W = 3/8
  - light meets the left electron with -1 and never the neutrino, the gluons or the neutral singlets
  - light gives every root back as itself (a pair of a root with its opposite is diagonal)
"""
from __future__ import annotations

from fractions import Fraction

from physics.observer import light
from physics.math.e8 import ROOTS, inner
from physics.math.kind import particle
from physics.modem.screen import U2, five_chi
from physics.observer import dictionary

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
    dark = {dictionary.name(particle(a)) for a in light.dark_roots()}
    assert {"gluon", "ring"} <= dark
    nus = [a for a in ROOTS if dictionary.name(particle(a)) == "L" and particle(a).charge == 0]
    assert len(nus) == 10 and all(light.light_charge(a) == 0 for a in nus)
    assert all(light.hypercharge_from_chronons(a) == Fraction(-1, 2) and light.t3_from_w(a) == Fraction(1, 2) for a in nus)
    eL = [a for a in ROOTS if dictionary.name(particle(a)) == "L" and particle(a).charge == -1]
    assert len(eL) == 10 and all(light.light_charge(a) == -1 for a in eL)


def test_pair_gives_root_back() -> None:
    # [h_alpha, E_a] = <alpha, a> E_a: the root is unchanged; the strength is an integer between -2 and 2
    assert all(light.pair_strength(c, a) in (-2, -1, 0, 1, 2) for c in five_chi() for a in ROOTS)


def test_like_charges_repel_from_the_links() -> None:
    """Run 2324 (CRY-1204 and CRY-1202 as code): on E12's four null links with their own form I - J, a body's source
    (1,1,1,1)/4 is time-like (<s,s> = -3/4); a rank-k exchange carries -2 <s,s>^k = -2, 3/2, -9/8, 27/32: like sources
    repel at odd rank, attract at even. Light's coupling is linear in the root (rank 1), its square rank 2. So
    electron-electron repel (+1), electron-proton attract (-1), and a rank-2 exchange attracts every pair."""
    from physics.observer.light import exchange as X
    from physics.observer.spacetime import link_gram
    assert X.link_form() == link_gram(12)
    s = X.body_source()
    assert X.pair_form(s, s) == Fraction(-3, 4)
    assert [X.exchange_factor(k) for k in range(4)] == [-2, Fraction(3, 2), Fraction(-9, 8), Fraction(27, 32)]
    assert X.coupling_rank(light.light_charge) == 1
    assert X.coupling_rank(lambda a: light.light_charge(a) ** 2) == 2
    assert X.interaction(-1, -1) == 1.0 and X.interaction(-1, 1) == -1.0
    assert X.interaction(1, 1, 2) < 0 and X.interaction(4, 1, 2) < 0


def test_the_sign_of_an_exchange_by_rank() -> None:
    """sign(k) is the sign of exchange_factor(k): +1 (repel) at odd rank, -1 (attract) at even rank; interaction(k) is the
    sign times |exchange_factor(k)| / |exchange_factor(1)|: +1 at rank 1, -3/4 at rank 2, +9/16 at rank 3."""
    from physics.observer.light import exchange as X
    assert [X.sign(k) for k in (1, 2, 3, 4)] == [1, -1, 1, -1]
    assert all((X.exchange_factor(k) > 0) == (X.sign(k) == 1) for k in (1, 2, 3, 4))
    assert X.interaction(1, 1, 1) == 1.0
    assert X.interaction(1, 1, 2) == -0.75
    assert X.interaction(1, 1, 3) == 0.5625
    assert X.interaction(2, 3, 2) == -0.75 * 6


def test_the_walkers_meet_by_the_links_sign() -> None:
    """The helium and lithium walkers' potential takes its sign from observer.light.exchange and its charges from the roots: the
    electron at -1, the nucleus at Z; the nucleus pulls (V < 0 alone with one electron), two electrons push."""
    import numpy as np
    from physics.observer.atoms.walkers import signed as MB
    assert MB._charges(3) == (-1.0, 3.0)
    one = MB._potential_atom(np.array([[[3, 1, 1]]]), 32, 2, 0.1)
    two = MB._potential_atom(np.array([[[3, 1, 1], [-3, 1, 1]]]), 32, 0, 0.1)
    assert one[0] < 0 < two[0]


def test_a_body_at_rest_is_the_average_of_its_links() -> None:
    """Run 2326, asking the framework why a body's source is the average of its four links. A source is the shares of
    a body's steps over the links (not below nothing, adding to one); the links point along a regular tetrahedron
    (s_i . s_j = 3/4 or -1/4), so the only shares with no motion are equal ones, which are also the only shares every
    permutation of the links keeps. And for any two sources <s_a, s_b> = -(3/4)(1 - v_a . v_b), v in units of one
    link: one link is null (light, v = 1), the average the most time-like (at rest)."""
    import itertools
    import random
    from physics.observer.light import exchange as X
    S = X.LINK_DIRECTIONS

    def dot(a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> Fraction:
        return sum((x * y for x, y in zip(a, b)), Fraction(0))

    assert all(dot(S[i], S[j]) == (Fraction(3, 4) if i == j else Fraction(-1, 4)) for i in range(4) for j in range(4))
    assert X.at_rest_shares() == (Fraction(1, 4),) * 4
    fixed = [p for p in itertools.product(range(5), repeat=4) if sum(p) == 4
             and all(tuple(p[k] for k in perm) == p for perm in itertools.permutations(range(4)))]
    assert fixed == [(1, 1, 1, 1)]
    rnd = random.Random(1)
    for _ in range(500):
        raw = [[rnd.randint(0, 9) for _ in range(4)] for _ in range(2)]
        pa, pb = (tuple(Fraction(x, max(sum(r), 1)) if sum(r) else Fraction(int(k == 0)) for k, x in enumerate(r))
                  for r in raw)
        va, vb = X.velocity(pa), X.velocity(pb)
        assert X.pair_form(X.source(pa), X.source(pb)) == -Fraction(3, 4) * (1 - dot(va, vb) / Fraction(3, 4))
    assert X.speed_squared((Fraction(1), Fraction(0), Fraction(0), Fraction(0))) == 1
    assert X.speed_squared((Fraction(1, 4),) * 4) == 0


def run() -> None:
    for name, f in list(globals().items()):
        if name.startswith("test_") and callable(f):
            f()
            print("ok", name)


if __name__ == "__main__":
    run()
