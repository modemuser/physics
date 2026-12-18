"""Hadrons as sums of quark roots, built under the asserts of physics.math.kind.invariants (run 2319).

    quark(kind, colour, place)   the left-handed quark root: kind 'u' (T3 = +1/2) or 'd' (T3 = -1/2) of Q, with colour
                                 0, 1 or 2, at ring place `place` (the family; 'strange' is the d of another place)
    baryon(*flavours)            three quarks, one per colour: colourless by construction, checked (check_confined),
                                 each checked by Pauli; returns its quarks
    meson(q, qbar)               a quark and the conjugate of a quark of the same colour
    symmetric_threes(flavours)   the flavour triples with repetition (the decuplet's content for u, d, s)
    pi0_count()                  N_c sum over u_L, d_L of 2 T3 Q^2: the count behind pi0 -> 2 gamma (Adler, Bell-Jackiw)
    r_ratio(*flavours)           N_c sum Q^2 over the given flavours, every colour counted: the leading count of
                                 e+e- -> hadrons over e+e- -> mu+mu- (run 2715; a sum over the labels, no physics added)

A flavour is a pair (kind, place). Charges come from the one label set (physics.math.kind), never put in.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations_with_replacement
from typing import Sequence

from physics.modem import kind as P
from physics.math.kind.invariants import charge, check_confined, check_pauli
from physics.observer import dictionary

Flavour = tuple[str, int]
UP, DOWN, STRANGE = ("u", 0), ("d", 0), ("d", 1)


def quark(kind: str, colour: int, place: int = 0) -> P.Particle:
    t3 = Fraction(1, 2) if kind == "u" else Fraction(-1, 2)
    hits = [p for p in P.all_particles()
            if dictionary.name(p) == "Q" and p.T3 == t3 and p.colour[colour] == 1 and p.places == (place,)]
    if len(hits) != 1:
        raise ValueError(f"no single quark {kind} of colour {colour} at place {place}")
    check_pauli(hits[0])
    return hits[0]


def baryon(*flavours: Flavour) -> list[P.Particle]:
    """Three quarks of the given flavours, one per colour (the colour singlet is antisymmetric in colour)."""
    if len(flavours) != 3:
        raise ValueError("a baryon is three quarks")
    qs = [quark(k, c, pl) for c, (k, pl) in enumerate(flavours)]
    check_confined(qs)
    return qs


def meson(q: Flavour, qbar: Flavour, colour: int = 0) -> list[P.Particle]:
    ps = [quark(q[0], colour, q[1]), quark(qbar[0], colour, qbar[1]).conjugate()]
    for p in ps:
        check_pauli(p)
    check_confined(ps)
    return ps


def symmetric_threes(flavours: Sequence[Flavour]) -> list[tuple[Flavour, ...]]:
    return list(combinations_with_replacement(flavours, 3))


def baryon_charge(*flavours: Flavour) -> Fraction:
    return charge(baryon(*flavours))


def pi0_count(place: int = 0) -> Fraction:
    """N_c sum over the left-handed u and d of one family, all colours, of 2 T3 Q^2."""
    return sum((2 * p.T3 * p.charge ** 2 for p in P.all_particles() if dictionary.name(p) == "Q" and p.places == (place,)),
               Fraction(0))


def r_ratio(*flavours: Flavour) -> Fraction:
    """N_c sum Q^2: the squared charges of the left-handed quarks of the given flavours, summed over the colours (the
    colours are counted, not typed): 2 for u, d, s; 10/3 with a second up-type; 11/3 with a third down-type."""
    return sum((quark(k, c, pl).charge ** 2 for k, pl in flavours for c in P.COLOUR), Fraction(0))


def own_light_pairs(*flavours: Flavour) -> Fraction:
    """sum over pairs of the baryon's quarks of Q_i Q_j: the weight of its own light (0 for the proton uud, -1/3 for the
    neutron udd: the light makes the neutron lighter by a third of one pair's light; run 2380)"""
    from itertools import combinations
    return sum((a.charge * b.charge for a, b in combinations(baryon(*flavours), 2)), Fraction(0))


def own_light_by_roots(*flavours: Flavour) -> float:
    """sum over pairs of the baryon's quarks of Q_i Q_j / |a_i - a_j|, the quark roots as places on the raster (whose
    neighbours sit at |r|^2 = 2, a root's length): in units of alpha hbar c / u. Like quarks have <a, b> = 1 (one step,
    |a - b|^2 = 2), unlike quarks <a, b> = 0 (|a - b|^2 = 4); the unlike terms cancel between proton and neutron, so
    proton - neutron = 1/(3 sqrt2) (run 2381)."""
    import math
    from itertools import combinations
    from physics.math.e8 import inner
    qs = baryon(*flavours)
    return float(sum(a.charge * b.charge / math.sqrt(4 - 2 * inner(a.root, b.root)) for a, b in combinations(qs, 2)))


def neutron_proton_step(quark_step: float, light_unit: float) -> float:
    """m_n - m_p = (m_d - m_u) - light: one quark changes, u -> d, so the quark part is one down-up step (not one per
    colour: run 2382's factor 3 counted the three colour copies of one quark as three quarks and is withdrawn, CRY-NEW-171);
    the light part is the difference of own_light_by_roots between proton and neutron, 1/(3 sqrt2), in units
    light_unit = alpha hbar c / u. Under the standing doublets at ring mode k = 0, m_u = 0 and m_d = m_e (run 2382), which
    gives m_e - light: 0.242 MeV against 1.293 measured, a failed reading."""
    return quark_step - light_unit * (own_light_by_roots(*UP_UP_DOWN) - own_light_by_roots(*UP_DOWN_DOWN))


UP_UP_DOWN = (UP, UP, DOWN)
UP_DOWN_DOWN = (UP, DOWN, DOWN)
