"""Hadrons as sums of quark roots, built under the asserts of physics.particles.invariants (run 2319).

    quark(kind, colour, place)   the left-handed quark root: kind 'u' (T3 = +1/2) or 'd' (T3 = -1/2) of Q, with colour
                                 0, 1 or 2, at ring place `place` (the family; 'strange' is the d of another place)
    baryon(*flavours)            three quarks, one per colour: colourless by construction, checked (check_confined),
                                 each checked by Pauli; returns its quarks
    meson(q, qbar)               a quark and the conjugate of a quark of the same colour
    symmetric_threes(flavours)   the flavour triples with repetition (the decuplet's content for u, d, s)
    pi0_count()                  N_c sum over u_L, d_L of 2 T3 Q^2: the count behind pi0 -> 2 gamma (Adler, Bell-Jackiw)

A flavour is a pair (kind, place). Charges come from the one label set (physics.particles), never put in.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations_with_replacement
from typing import Sequence

from physics import particles as P
from physics.particles.invariants import charge, check_confined, check_pauli

Flavour = tuple[str, int]
UP, DOWN, STRANGE = ("u", 0), ("d", 0), ("d", 1)


def quark(kind: str, colour: int, place: int = 0) -> P.Particle:
    t3 = Fraction(1, 2) if kind == "u" else Fraction(-1, 2)
    hits = [p for p in P.all_particles()
            if p.name == "Q" and p.T3 == t3 and p.colour[colour] == 1 and p.places == (place,)]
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
    return sum((2 * p.T3 * p.charge ** 2 for p in P.all_particles() if p.name == "Q" and p.places == (place,)),
               Fraction(0))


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
    from physics.e8 import inner
    qs = baryon(*flavours)
    return float(sum(a.charge * b.charge / math.sqrt(4 - 2 * inner(a.root, b.root)) for a, b in combinations(qs, 2)))


def neutron_proton_step(electron: float, light_unit: float, colours: int = 3) -> float:
    """m_n - m_p read on the structure (run 2382): the quark part is the down-up step of the machine's ring mode k = 0
    (masses.mass_tables under the standing doublets: m_u = 0, m_d = m_e there), one electron per colour; minus the light
    part, the difference of own_light_by_roots between proton and neutron, 1/(3 sqrt2), in units light_unit =
    alpha hbar c / u.  m_n - m_p = colours * electron - light_unit / (3 sqrt2). The factor `colours` is a reading (formed
    after the split of run 2381 gave 3.06 electrons), not derived."""
    return colours * electron - light_unit * (own_light_by_roots(*UP_UP_DOWN) - own_light_by_roots(*UP_DOWN_DOWN))


UP_UP_DOWN = (UP, UP, DOWN)
UP_DOWN_DOWN = (UP, DOWN, DOWN)
