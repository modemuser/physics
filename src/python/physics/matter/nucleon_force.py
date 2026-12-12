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


# -- One coupling read twice (run 2330) ----------------------------------------------------------------------------

def scalar_over_vector() -> float:
    """The scalar's size against the vector's for one coupling along b: |rank-2 factor| / rank-1 factor = 3/4."""
    return -exchange.interaction(1.0, 1.0, 2) / exchange.interaction(1.0, 1.0, 1)


def potential(r: float, m_s: float, m_v: float, g2: float = 1.0) -> float:
    """The pair's potential from one coupling along b: g^2 (e^{-m_v r} - (3/4) e^{-m_s r}) / r."""
    import math
    return g2 * (math.exp(-m_v * r) - scalar_over_vector() * math.exp(-m_s * r)) / r


def core_radius(m_s: float, m_v: float) -> float:
    """Where the potential changes sign: ln(4/3) / (m_v - m_s) (only for m_s < m_v; else it never does)."""
    import math
    assert m_v > m_s
    return math.log(1 / scalar_over_vector()) / (m_v - m_s)


def binds_in_bulk(m_s: float, m_v: float) -> bool:
    """Volume integrals 4 pi g^2 / m^2: the scalar outweighs the vector iff (3/4)/m_s^2 > 1/m_v^2."""
    return scalar_over_vector() / m_s ** 2 > 1 / m_v ** 2


def vector_over_scalar_depth(m_s: float, m_v: float) -> float:
    """r_v = g_v / g_s of the walk's well (CRY-1993) as the ratio of the two volume integrals: (4/3) (m_s / m_v)^2."""
    return (m_s / m_v) ** 2 / scalar_over_vector()


# -- What arrives on the other side of the modem (run 2331) ---------------------------------------------------------

def passing_roots() -> dict[str, tuple[Root, ...]]:
    """The roots that pass between two nucleon roots (a - b a root, a and b nucleon roots): the 20 movers, which keep
    the kind, and the two W roots +-c, which change it."""
    nuc = protons() + neutrons()
    roots = set(e8.ROOTS)
    keep: set[Root] = set()
    change: set[Root] = set()
    for a in nuc:
        for b in nuc:
            d = tuple(x - y for x, y in zip(a, b))
            if a != b and d in roots:
                (keep if kind(a) == kind(b) else change).add(d)
    return {"keep_kind": tuple(sorted(keep)), "change_kind": tuple(sorted(change))}


def carriers(v: Root) -> dict[int, Fraction]:
    """How a vector splits over the modem's steady part (1) and carriers 2, 3, 5: |P_d v|^2 (modem.modulation)."""
    from physics.modem import modulation
    fv = tuple(Fraction(x) for x in v)
    return {d: modulation.norm(modulation.piece(fv, d)) for d in (1, 2, 3, 5)}


def nucleon_number_direction() -> Root:
    """H, the sum of the five places: the direction nucleon number is read along."""
    places = _objects()[0]
    return tuple(sum(h[i] for h in places) for i in range(8))


def on_the_links(z: int, n: int) -> tuple[int, ...]:
    """Z protons and N neutrons as the screen projects them onto E12's four links (modem.screen.pi5, linear): every
    proton root lands on (0, 0, 0, -1), every neutron root on (-1, -1, -1, 1)."""
    from physics.modem import screen
    p, q = screen.pi5(protons()[0]), screen.pi5(neutrons()[0])
    return tuple(z * a + n * b for a, b in zip(p, q))


def link_norm(z: int, n: int) -> int:
    """The links' form on the projected nucleus: -6 Z N (null for pure protons or pure neutrons, time-like with both)."""
    from physics.modem import screen
    return int(screen.minkowski_norm(on_the_links(z, n)))
