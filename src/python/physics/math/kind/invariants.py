"""Laws as asserts: what cannot happen (run 2319).

A reading that says how much is a function (a charge, a mass, the hand). A law that says what cannot happen is an
invariant: an assert that guards every function that builds states, and fires if one ever breaks it.

    Pauli          no mode is occupied twice. One family is five fermion modes: an SU(5) weight is defined modulo
                   (1,1,1,1,1), and its representative in {0,1}^5 is the modes it occupies (occupation). The left hand
                   is the even subsets (2 modes: Q, u^c, e^c; 4 modes: d^c, L), the right the odd (1, 3): hand =
                   (-1)^N. The empty set, the sixteenth kind, is a ring root (hand 0).
                   This holds by structure (tests/test_particles.py); the assert keeps it so.
    confinement    nothing coloured reaches the screen: a set of roots seen as one body must be colourless, its colour
                   weight a multiple of (1,1,1) (check_confined). Whether the machine forces it is open (MAT-111); the
                   assert is a tripwire for any construction that lets colour through.
    charge         a meeting keeps the charge: Q(a) + Q(h) = Q(b) for a corner a -> b at a standing root h.
    colour         a meeting keeps the colour weight (modulo (1,1,1)).
    Both are checked at every corner built by physics.modem.screen.feynman.corner_matrix.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Iterable

from physics.math import kind as P

__all__ = ["occupation", "check_pauli", "colour", "is_colourless", "check_confined", "charge", "check_charge_kept", "check_colour_kept"]


def occupation(p: P.Particle) -> tuple[int, ...]:
    """The five modes a root of a family occupies: its force weight's representative in {0,1}^5 (the weight shifted
    by (1,1,1,1,1) where it has a -1). For the self-conjugate roots (hand 0) this is not an occupation."""
    f = p.force
    return tuple(x + 1 for x in f) if min(f) < 0 else f


def check_pauli(p: P.Particle) -> None:
    """Assert: a root with a hand occupies each of the five modes at most once, and its hand is (-1)^N."""
    if p.hand == 0:
        return
    n = occupation(p)
    if any(x not in (0, 1) for x in n):
        raise AssertionError(f"Pauli: {p.root} occupies a mode twice: {n}")
    if (-1) ** sum(n) != p.hand:
        raise AssertionError(f"Pauli: {p.root} has hand {p.hand} but {sum(n)} occupied modes")


def colour(ps: Iterable[P.Particle]) -> tuple[int, int, int]:
    """The colour weight of a set of roots: the sum of their colour slots."""
    c = [0, 0, 0]
    for p in ps:
        for i in range(3):
            c[i] += p.colour[i]
    return (c[0], c[1], c[2])


def is_colourless(ps: Iterable[P.Particle]) -> bool:
    """Colourless: the colour weight is a multiple of (1,1,1) (SU(3) weights are defined modulo it)."""
    c = colour(ps)
    return c[0] == c[1] == c[2]


def check_confined(ps: Iterable[P.Particle]) -> None:
    """Assert: a set of roots seen on the screen as one body is colourless."""
    ps = list(ps)
    if not is_colourless(ps):
        raise AssertionError(f"confinement: {[p.root for p in ps]} carries colour {colour(ps)}")


def baryon(ps: Iterable[P.Particle]) -> Fraction:
    """Baryon number by structure (run 2736; by name until then, run 2419): a third of the triality on every root with
    a hand (the colour triplets +1/3, the anti-triplets -1/3), nothing for the rest, X included. Not a linear function
    of the roots: the total root does not carry it."""
    return sum((Fraction(p.triality, 3) for p in ps if p.hand), Fraction(0))


def lepton(ps: Iterable[P.Particle], k0: int | None = None) -> Fraction:
    """Lepton number: B - (B - L), with B - L the Cartan charge of particles.b_minus_l on the four families leaving out
    the ring place k0 (run 2320). One for a lepton, minus one for an antilepton, nothing for the Higgs-like doublets
    (L roots off k0); off the families it is whatever this leaves. Not linear in the roots (B is not)."""
    ps = list(ps)
    if k0 is None:
        from physics import config
        k0 = int(config.get("ring_place_set_aside"))
    return baryon(ps) - sum((P.b_minus_l(p, k0) for p in ps), Fraction(0))


def charge(ps: Iterable[P.Particle]) -> Fraction:
    return sum((p.charge for p in ps), Fraction(0))


def check_charge_kept(a: P.Particle, h: P.Particle, b: P.Particle) -> None:
    """Assert: a corner a -> b at a standing root h keeps the charge."""
    if a.charge + h.charge != b.charge:
        raise AssertionError(f"charge: {a.root} + {h.root} -> {b.root} does not keep Q")


def check_colour_kept(a: P.Particle, h: P.Particle, b: P.Particle) -> None:
    """Assert: a corner a -> b at a standing root h keeps the colour weight, modulo (1,1,1)."""
    d = [x + y - z for x, y, z in zip(a.colour, h.colour, b.colour)]
    if not d[0] == d[1] == d[2]:
        raise AssertionError(f"colour: {a.root} + {h.root} -> {b.root} does not keep colour")
