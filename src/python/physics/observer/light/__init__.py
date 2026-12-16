"""Light as pairs of a root with its own opposite (run 2275).

In E8's Lie algebra a root alpha and its opposite meet in the Cartan element [E_alpha, E_-alpha] = h_alpha, which
meets every root a with strength <alpha, a> and gives it back as itself. Light, read as a chronon at one end and its
opposite at the other, meets a body in this way. Exactly on all 240 roots (tick's-frame labels):

    sum_i <chi_i, a> = 6 Y(a),    <u2, a> = 2 T3(a),    Q(a) = (1/6) sum_i <chi_i, a> + (1/2) <u2, a>,

with chi_1..chi_5 the day's five chronons and u2 the root on the ring of two (the W). So the photon's charge is five
chronon pairs (the hypercharge half, the steady part) and the W pair (the weak half, the ring of two): a body is met
in proportion to its charge, the neutrino not at all (its halves cancel), and sin^2 theta_W = (1/2) / (1/2 + 5/6) = 3/8.
This rests on CRY-1676 (the five chronons sum to the day vector) and on how the tick's-frame labels define Y and T3: it
is the labelling written as pairs of roots. Which ticks a pair's ends land on is not computed here.
"""
from __future__ import annotations

from fractions import Fraction

from physics.math.e8 import ROOTS, Root, inner
from physics.modem.screen import U2, five_chi
from physics.math.counts import RANK

CHRONON_WEIGHT = Fraction(1, 6)
W_WEIGHT = Fraction(1, 2)


def pair_strength(alpha: Root, a: Root) -> int:
    """How the pair (alpha, -alpha) meets the root a: [h_alpha, E_a] = <alpha, a> E_a."""
    return inner(alpha, a)


def hypercharge_from_chronons(a: Root) -> Fraction:
    """Y(a) = (1/6) sum over the five chronon pairs."""
    return CHRONON_WEIGHT * sum(pair_strength(c, a) for c in five_chi())


def t3_from_w(a: Root) -> Fraction:
    """T3(a) = (1/2) <u2, a>, the W pair."""
    return W_WEIGHT * pair_strength(U2, a)


def light_charge(a: Root) -> Fraction:
    """The charge with which light meets the root a: five chronon pairs and the W pair."""
    return hypercharge_from_chronons(a) + t3_from_w(a)


def photon_vector() -> tuple[Fraction, ...]:
    """The photon's direction in root coordinates: (1/6) sum_i chi_i + (1/2) u2."""
    s = [sum(c[k] for c in five_chi()) for k in range(RANK)]
    return tuple(CHRONON_WEIGHT * s[k] + W_WEIGHT * U2[k] for k in range(RANK))


def mixing_angle() -> Fraction:
    """sin^2 theta_W = |weak half|^2 / |photon|^2, lengths in E8's form."""
    s = [sum(c[k] for c in five_chi()) for k in range(RANK)]
    y2 = CHRONON_WEIGHT ** 2 * inner(tuple(s), tuple(s))
    t2 = W_WEIGHT ** 2 * inner(U2, U2)
    return t2 / (t2 + y2)


def dark_roots() -> list[Root]:
    """Roots light does not meet."""
    return [a for a in ROOTS if light_charge(a) == 0]
