"""What two connected E8s exchange between nucleons: the signs of the nuclear force (run 2329).

Light reads a root's charge and carries it at rank 1 (light.exchange): like charges repel. The nucleon roots carry two
more readings, off the same E8 (light.nucleus.nucleus_objects: the five places h, ten proton and ten neutron roots,
the changer c):

  nucleon number   b(r) = (1/3) sum_places <r, h>     1 on every proton and neutron root
  kind             tau(r) = <r, c>                     +1 proton, -1 neutron (c as screen.U2 holds it)
  charge           q(r) = light.light_charge(r)        = (b + tau)/2 on every nucleon root

An exchange of rank k along a reading carries the sign (-1)^(k+1) (run 2324, Lean CRY-1238): rank 1 along b repels every
nucleon pair alike (a vector), rank 2 along b attracts every pair alike (a scalar, 3/4 of the rank-1 size at equal
coupling), rank 1 along tau repels pp and nn and attracts pn. The nuclear force is therefore charge independent in its
scalar and vector, and its kind part prefers N = Z. Summed over the pairs of Z protons and N neutrons:

  scalar, vector   A (A - 1)/2 pairs, one sign each
  kind             sum tau_a tau_b = ((N - Z)^2 - A)/2
  light            Z (Z - 1)/2

the forms of the binding formula's units, kind and push terms (matter.nucleus), with each sign forced. The strengths
and ranges are put in; spin is not included. Tests in tests/test_nucleon_force.py.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache

from physics import e8, light
from physics.light import exchange
from physics.light import nucleus as light_nucleus

Root = tuple[int, ...]


@lru_cache(maxsize=1)
def _objects() -> tuple[tuple[Root, ...], tuple[Root, ...], tuple[Root, ...], Root]:
    o = light_nucleus.nucleus_objects()
    return tuple(o["places"]), tuple(o["protons"]), tuple(o["neutrons"]), tuple(o["changer"])


def protons() -> tuple[Root, ...]:
    return _objects()[1]


def neutrons() -> tuple[Root, ...]:
    return _objects()[2]


def nucleon_number(r: Root) -> Fraction:
    """b(r) = (1/3) sum over the five places of <r, h>."""
    return Fraction(sum(e8.inner(r, h) for h in _objects()[0]), 3)


def kind(r: Root) -> Fraction:
    """tau(r) = <r, c>: +1 on a proton root, -1 on a neutron root (c as screen.U2 holds it; matter.nucleus's comment
    states the opposite sign for its changer)."""
    return Fraction(e8.inner(r, _objects()[3]))


def charge(r: Root) -> Fraction:
    """Light's charge of the root."""
    return Fraction(light.light_charge(r))


READINGS = {"b": nucleon_number, "tau": kind, "q": charge}


def pair(a: Root, b: Root, reading: str, k: int) -> float:
    """The pair's coefficient for a rank-k exchange along a reading: rank 1 takes the readings, rank 2 their squares."""
    f = READINGS[reading]
    ca, cb = float(f(a)), float(f(b))
    if k == 2:
        ca, cb = ca * ca, cb * cb
    return exchange.interaction(ca, cb, k)


def nucleus_sum(z: int, n: int, reading: str, k: int) -> float:
    """Sum of the rank-k exchange over all pairs of z protons and n neutrons (each nucleon one root of its kind)."""
    roots = [protons()[0]] * z + [neutrons()[0]] * n
    return sum(pair(roots[i], roots[j], reading, k) for i in range(len(roots)) for j in range(i + 1, len(roots)))
