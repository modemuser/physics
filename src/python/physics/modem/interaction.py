"""How bodies were created, and how they interact now (run 2789): one meeting at E12, closeness its dial.

The owner, 18 Dec: "at creation, chronons were also interacting, but on some other level where they ... could get so
close ... that they actually create a body. And now the same thing happens, but the chronons don't get so close, so
they don't form bodies without forming an antibody."

CLOSENESS. A chronon a of frame i sits at E12 = E8 + four null links (modem.stack.e12_tick.G12, links of form I - J) as

    r = (a, f(a) n_i),        f(a) = <a, b> its day sum (run 2786's projection, modem.body),  <r, r> = 2: a root,

so the observer, who reads the links, sees run 2786's four-vector, and the E8 part (the charges) is kept beside it
(ansatz chronon_placement). Two chronons of different frames have the product and the closeness

    <r, r'> = <a, a'> - f(a) f(a'),        kappa = -<r, r'>.

In one frame (E8 alone, definite) kappa <= 2; the links' indefinite part lets it grow. Lights carry E8 part nought
(the ansatz light_heading): for two of them kappa = -B(k, k') = s / 2, s = -Q(k + k') the meeting's energy squared.

THE LEVEL. k chronons that all meet (every product -1: every two fuse into a root) have Gram 3I - J, eigenvalues 3 and
3 - k, and a sum of norm k(3 - k): 2, 2, 0, -4 for k = 1..4. Four need a negative direction of the form: none in E8,
none at E9 (semidefinite), the first at E10 (signature (9, 1)); with perpendicular E8 parts every product comes from the
links, a link each, so four need E12 (CRY-1619). E_(8+k) is built as E8 beside k null links of form I - J (det 9 - n).

A BODY FROM AN ALL-MEETING FOUR. With V = sum r_i = (s, d), s the E8 sum, d the four-vector,

    <V, V> = |s|^2 + Q(d) = 2k + 2 sum_(i<j) <r_i, r_j>,    so for all products -1:   m^2 = -Q(d) = |s|^2 + 4.

Every all-meeting four reads time-like (a body). s = 0 is impossible (then T = f(s) = 0 and m^2 = T^2 - |d|^2 <= 0), so
every body made this way carries E8 content and the day's charge T = f(s) != 0.

THE ANTIBODY. The bracket's C takes every root to its opposite (math.e8.bracket.charge_conjugation); the day sum is
linear, so the antibody's four-vector is -d: it runs back in its own time T. Lights carry no E8 part, so bodies made
from lights alone have E8 sums adding to nought and total T = f(0) = 0: under the strict rule (E12's sum kept) lights
never make bodies; a body comes only with an antibody running back. The observer reads the antibody forward (ansatz
antibody_reading = 'forward': charges -s, momentum +d; Stueckelberg and Feynman's reading); with it two lights make
the pair exactly when s >= (m_1 + m_2)^2, at rest at the equality (Breit and Wheeler's threshold, forced by the form).

INTERACTION WITHOUT CREATION. A rewrite of a body's chronons that keeps their E8 sum keeps T = f(s). A light k = f e_i
meeting a body p leaves as k' = g e_j when Q(p + k - k') = Q(p):

    g = f (T - p_i) / (T - p_j + f),       Delta lambda / lambda_C = m^2 (1/beta' - 1/beta) = 1 - cos theta,

beta = -B(p, k), the identity of the form behind Compton's law (CRY-1631). One exchange between two bodies, the
exchanged light's propagator the net's Green function (pi/2) / (1 - cx cy cz) at the transfer q (ansatz
one_exchange_amplitude), squared: d sigma / d Omega ~ 1 / q^4 ~ 1 / sin^4(theta/2) at small momentum.
"""
from __future__ import annotations

import itertools
import math
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from typing import Any, Iterator, Mapping, Sequence

import numpy as np
from numpy.typing import NDArray

from physics import config
from physics.cache import freeze
from physics.math import alphabet, e8
from physics.math.counts import LINKS, RANK
from physics.math.e8 import Root
from physics.math.kind import invariants
from physics.math import kind as particles
from physics.modem import body as B
from physics.modem.stack import e12_tick

ALL_MEET = -1                                     # the product of two chronons whose sum is a root: they fuse
LINK_COEFFICIENTS = (-1, 0, 1)
EXCHANGE_LIGHTS = 120                             # number: the largest light energy f tried on a link (the link-to-link
                                                  # exchanges end below it: f + D divides D A)                    # number: the search box of link coefficients for E_(8+k)'s roots
Four = tuple[Root, ...]


# ================================================================================================ the level


def all_meet_gram(k: int) -> list[list[int]]:
    """The Gram matrix of k roots with every mutual product -1: 3I - J."""
    return [[2 if i == j else ALL_MEET for j in range(k)] for i in range(k)]


def all_meet_sum_norm(k: int) -> int:
    """The norm of their sum, the sum of the Gram's entries: k(3 - k)."""
    return sum(map(sum, all_meet_gram(k)))


def level_gram(n: int) -> NDArray[np.int64]:
    """E_n (n >= 8) as E8 beside n - 8 null links of form I - J (E12: modem.stack.e12_tick.G12)."""
    k = n - len(e8.THETA)
    links = np.eye(k, dtype=np.int64) - np.ones((k, k), dtype=np.int64)
    G = np.zeros((n, n), dtype=np.int64)
    G[:len(e8.THETA), :len(e8.THETA)] = np.array(e8.CARTAN, dtype=np.int64)
    G[len(e8.THETA):, len(e8.THETA):] = links
    return G


def level_det(n: int) -> int:
    """det of level_gram(n), exactly (Fraction elimination)."""
    M = [[Fraction(int(x)) for x in row] for row in level_gram(n)]
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        det *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return int(det)


def inertia(n: int) -> tuple[int, int, int]:
    """(positive, zero, negative) directions of E_n's form. The zero count is the nullity (exact: det, rank); the signs
    from the eigenvalues, which lie far from nought except the radical's."""
    ev = np.linalg.eigvalsh(level_gram(n).astype(float))
    zero = int(np.sum(np.abs(ev) < 1e-9))
    return int(np.sum(ev > 1e-9)), zero, int(np.sum(ev < -1e-9))


def level_product(n: int, u: Sequence[int], v: Sequence[int]) -> int:
    return int(np.array(u, dtype=np.int64) @ level_gram(n) @ np.array(v, dtype=np.int64))


def level_norm(n: int, u: Sequence[int]) -> int:
    return level_product(n, u, u)


@lru_cache(maxsize=None)
def _level_roots(n: int) -> NDArray[np.int64]:
    """Roots of E_n of the form (a, c e_i): a a root of E8, c in LINK_COEFFICIENTS on one link (norm 2, the link null)."""
    k = n - len(e8.THETA)
    rows = set()
    for a in e8.ROOTS:
        for i in range(max(k, 1)):
            for c in LINK_COEFFICIENTS:
                link = [0] * k
                if k:
                    link[i] = c
                rows.add(tuple(a) + tuple(link))
    return freeze(np.array(sorted(rows), dtype=np.int64))


def _first_clique(A: NDArray[np.bool_], k: int) -> tuple[int, ...] | None:
    """The first k-clique of the graph A (lexicographic), or None."""
    def grow(clique: tuple[int, ...], cand: NDArray[np.intp]) -> tuple[int, ...] | None:
        if len(clique) == k:
            return clique
        for idx, v in enumerate(cand):
            rest = cand[idx + 1:]
            found = grow(clique + (int(v),), rest[A[v, rest]])
            if found is not None:
                return found
        return None
    return grow((), np.arange(len(A)))


def all_meeting_set_at(n: int, k: int) -> list[tuple[int, ...]] | None:
    """k roots of E_n (of the form (a, c e_i)) with every product -1, or None if there are none of that form."""
    R = _level_roots(n)
    A = (R @ level_gram(n) @ R.T) == ALL_MEET
    c = _first_clique(A, k)
    return None if c is None else [tuple(int(x) for x in R[i]) for i in c]


def all_meeting_four_at(n: int) -> list[tuple[int, ...]] | None:
    return all_meeting_set_at(n, 4)


def first_level_for_all_meeting(k: int) -> int | None:
    """The first E_n (8 <= n <= 12) that holds k roots that all meet."""
    return next((n for n in range(RANK, RANK + LINKS + 1) if all_meeting_set_at(n, k) is not None), None)


@lru_cache(maxsize=1)
def _e8_gram() -> NDArray[np.int64]:
    R = np.array(e8.ROOTS, dtype=np.int64)
    return freeze(R @ np.array(e8.CARTAN, dtype=np.int64) @ R.T)


def all_meeting_sets_in_e8(k: int) -> int:
    """How many k-sets of E8's roots all meet (k = 3: triangles; k = 4: four-cliques of the product -1 graph)."""
    A = _e8_gram() == ALL_MEET
    return _count_cliques(A, k)


def _count_cliques(A: NDArray[np.bool_], k: int) -> int:
    n = len(A)
    count = 0
    for i in range(n):
        for j in np.nonzero(A[i, i + 1:])[0] + i + 1:
            cn = np.nonzero(A[i] & A[j])[0]
            cn = cn[cn > j]
            if k == 3:
                count += len(cn)
            elif k == 4:
                count += int(np.triu(A[np.ix_(cn, cn)], 1).sum())
    return count


# ================================================================================================ closeness at E12


def day_sum(a: Sequence[int]) -> int:
    """f(a) = <a, b>, run 2786's projection of one chronon over its own frame."""
    return B.projection(a)


def chronon_at(a: Sequence[int], frame: int) -> tuple[int, ...]:
    """ansatz: chronon_placement. The chronon a of frame i at E12: (a, f(a) e_i), a root of E12 whose link part is the
    observer's (run 2786) and whose E8 part keeps the charges."""
    link = [0, 0, 0, 0]
    link[frame] = day_sum(a) if config.get("chronon_placement") == "day sum" else 1
    return tuple(int(x) for x in a) + tuple(link)


def product(u: Sequence[int], v: Sequence[int]) -> int:
    """E12's form G12 on two 12-vectors (E8 part in root coordinates, then the four links)."""
    return int(np.array(u, dtype=np.int64) @ e12_tick.G12 @ np.array(v, dtype=np.int64))


def closeness(u: Sequence[int], v: Sequence[int]) -> int:
    """kappa = -<r, r'>: how close two chronons come at E12 (1 when they fuse, 2 when they cancel in E8)."""
    return -product(u, v)


def four_vector(four: Sequence[Any]) -> tuple[int, ...]:
    return B.four_vector(four)


def e8_sum(four: Sequence[Sequence[int]]) -> Root:
    return Root(tuple(int(sum(c)) for c in zip(*four)))


def antibody(four: Sequence[Sequence[int]]) -> Four:
    """C on every chronon: the four of opposite roots."""
    return tuple(e8.neg(a) for a in four)


def charges(four: Sequence[Sequence[int]]) -> tuple[Fraction, Fraction, Fraction]:
    """(Q, B, L) of the four, by math.kind.invariants on the dictionary's roots."""
    ps = [particles.particle(Root(tuple(int(x) for x in a))) for a in four]
    return invariants.charge(ps), invariants.baryon(ps), invariants.lepton(ps, int(config.get("ring_place_set_aside")))


def perpendicular_four() -> Four:
    """Four mutually perpendicular roots of E8 with day sum 1 (the first in root order): on E12's four links they all
    meet, through the links alone, and sum to the four-vector (1, 1, 1, 1), a body at rest."""
    R = np.array(e8.ROOTS, dtype=np.int64)
    ones = np.nonzero(_day_sums() == 1)[0]
    A = _e8_gram()[np.ix_(ones, ones)] == 0
    c = _first_clique(A, 4)
    assert c is not None
    return tuple(Root(tuple(int(x) for x in R[ones[i]])) for i in c)


@lru_cache(maxsize=1)
def _day_sums() -> NDArray[np.int64]:
    return freeze(np.array([day_sum(a) for a in e8.ROOTS], dtype=np.int64))


@lru_cache(maxsize=1)
def _placed_products() -> NDArray[np.int64]:
    """<r_i, r_j> at E12 for two chronons on two different links: <a, a'> - f f' (placement by day sums)."""
    f = _day_sums()
    if config.get("chronon_placement") == "day sum":
        return freeze(_e8_gram() - np.outer(f, f))
    return freeze(_e8_gram() - 1)


@lru_cache(maxsize=1)
def _all_meeting_quadruples() -> NDArray[np.int64]:
    """Every unordered set of four roots, one per frame on its own link, whose E12 products are all -1 (rows of root
    indices; the frames' order does not change a product)."""
    A = _placed_products() == ALL_MEET
    rows = []
    n = len(A)
    for i in range(n):
        for j in np.nonzero(A[i, i + 1:])[0] + i + 1:
            cn = np.nonzero(A[i] & A[j])[0]
            cn = cn[cn > j]
            sub = A[np.ix_(cn, cn)]
            a, b = np.nonzero(np.triu(sub, 1))
            for x, y in zip(a, b):
                rows.append((i, j, int(cn[x]), int(cn[y])))
    return freeze(np.array(rows, dtype=np.int64).reshape(-1, 4))


def all_meeting_fours(limit: int | None = None) -> Iterator[Four]:
    """The all-meeting fours as tuples of roots (the first `limit` in index order)."""
    Q = _all_meeting_quadruples()
    for row in Q[:limit]:
        yield tuple(e8.ROOTS[int(i)] for i in row)


@lru_cache(maxsize=1)
def _census_arrays() -> tuple[NDArray[np.int64], NDArray[np.int64], NDArray[np.int64]]:
    """(d, s, |s|^2) of every all-meeting four: four-vectors, E8 sums (root coordinates), their norms."""
    Q = _all_meeting_quadruples()
    R = np.array(e8.ROOTS, dtype=np.int64)
    d = _day_sums()[Q]
    s = R[Q].sum(axis=1)
    s2 = np.einsum("ij,jk,ik->i", s, np.array(e8.CARTAN, dtype=np.int64), s)
    return freeze(d), freeze(s), freeze(s2)


def all_meeting_census() -> Mapping[str, Any]:
    """Every all-meeting four: how many, how many read time-like on the links, how many obey m^2 = |s|^2 + 4, how many
    have s = 0 or T = 0, and the least m^2."""
    d, s, s2 = _census_arrays()
    m2 = d.sum(axis=1) ** 2 - (d * d).sum(axis=1)
    return freeze({
        "count": int(len(d)),
        "time-like": int((m2 > 0).sum()),
        "identity m^2 = |s|^2 + 4": int((m2 == s2 + 4).sum()),
        "s = 0": int((s == 0).all(axis=1).sum()),
        "T = 0": int((d.sum(axis=1) == 0).sum()),
        "least m^2": int(m2.min()) if len(m2) else None,
        "largest m^2": int(m2.max()) if len(m2) else None,
        "distinct E8 sums": int(len({tuple(r) for r in s})),
        "distinct four-vectors": int(len({tuple(r) for r in d})),
    })


# ================================================================================================ pairs and the threshold


def _form(d: Sequence[int]) -> int:
    v = [int(x) for x in d]
    return sum(x * x for x in v) - sum(v) ** 2


def _bilinear(u: Sequence[int], v: Sequence[int]) -> int:
    return sum(int(x) * int(y) for x, y in zip(u, v)) - sum(int(x) for x in u) * sum(int(y) for y in v)


def creation_open(s: int | Fraction, m2_1: int | Fraction, m2_2: int | Fraction) -> bool:
    """Whether a meeting of energy squared s can make two bodies of masses squared m2_1, m2_2: s >= (m_1 + m_2)^2,
    exactly (X = s - m_1^2 - m_2^2 >= 0 and X^2 >= 4 m_1^2 m_2^2)."""
    x = s - m2_1 - m2_2
    return x >= 0 and x * x >= 4 * m2_1 * m2_2


@lru_cache(maxsize=None)
def _null_vectors(T: int) -> NDArray[np.int64]:
    """Every null four-vector of the links with time sum T (entries bounded by T: |d_i| <= |d| = |T|)."""
    r = range(-T, T + 1)
    out = [v + (T - sum(v),) for v in itertools.product(r, repeat=3) if abs(T - sum(v)) <= T]
    a = np.array(out, dtype=np.int64)
    return freeze(a[(a * a).sum(axis=1) == T * T])


def two_lights_make(P: Sequence[int]) -> bool:
    """Whether two null headings, each with T > 0, add to P."""
    T = sum(P)
    for t in range(1, T):
        k = _null_vectors(t)
        rest = np.array(P, dtype=np.int64) - k
        if ((rest * rest).sum(axis=1) == (T - t) ** 2).any():
            return True
    return False


def _bodies_by_charge(per_group: int) -> dict[tuple[int, ...], list[tuple[int, ...]]]:
    """Future bodies (T > 0) among the all-meeting fours, grouped by E8 sum: distinct four-vectors, at most per_group."""
    d, s, _ = _census_arrays()
    groups: dict[tuple[int, ...], list[tuple[int, ...]]] = defaultdict(list)
    for di, si in zip(d, s):
        if di.sum() > 0:
            key, v = tuple(int(x) for x in si), tuple(int(x) for x in di)
            if v not in groups[key] and len(groups[key]) < per_group:
                groups[key].append(v)
    return groups


def threshold_census(rule: str | None = None, per_group: int = 12) -> Mapping[str, Any]:
    """ansatz: antibody_reading. Two lights to a body and its antibody. 'strict' (E12's sum kept): lights carry E8 part nought and T > 0, bodies
    from them carry total T = f(0) = 0, so no pair is ever made. 'forward' (ansatz antibody_reading): the antibody of
    a body of E8 sum s is read forward with charges -s and the four-vector of a body of sum s; for every such pair of
    the census (at most per_group four-vectors per E8 sum), s_meeting = -Q(d_1 + d_2) against (m_1 + m_2)^2."""
    rule = rule or str(config.get("antibody_reading"))
    if rule == "strict":
        return freeze({"rule": rule, "pairs": 0, "below threshold": 0, "at threshold": 0,
                       "equality iff together": True, "lights make the pair at threshold": False})
    pairs = below = at = 0
    iff = True
    made: dict[tuple[int, ...], bool] = {}
    for vs in _bodies_by_charge(per_group).values():
        for d1, d2 in itertools.product(vs, repeat=2):
            P = tuple(x + y for x, y in zip(d1, d2))
            s, m1, m2 = -_form(P), -_form(d1), -_form(d2)
            pairs += 1
            x = s - m1 - m2
            if not creation_open(s, m1, m2):
                below += 1
            equal = x * x == 4 * m1 * m2
            together = all(d1[i] * d2[j] == d1[j] * d2[i] for i in range(4) for j in range(4))
            iff &= equal == together
            if equal:
                at += 1
                if P not in made:
                    made[P] = two_lights_make(P)
    return freeze({"rule": rule, "pairs": pairs, "below threshold": below, "at threshold": at,
                   "equality iff together": iff, "lights make the pair at threshold": bool(made) and all(made.values())})


# ================================================================================================ exchange


def rewrites(limit: int = 300) -> Iterator[tuple[Four, Four]]:  # number: how many pairs to yield, a sample
    """Pairs of different all-meeting fours with the same E8 sum: a meeting may rewrite the one into the other."""
    Q = _all_meeting_quadruples()
    _, s, _ = _census_arrays()
    seen: dict[tuple[int, ...], int] = {}
    n = 0
    for idx, si in enumerate(s):
        key = tuple(int(x) for x in si)
        if key in seen:
            yield (tuple(e8.ROOTS[int(i)] for i in Q[seen[key]]), tuple(e8.ROOTS[int(i)] for i in Q[idx]))
            n += 1
            if n >= limit:
                return
        else:
            seen[key] = idx


def outgoing_light(p: Sequence[int], f: int, i: int, j: int) -> Fraction:
    """The light f e_i meeting the body p leaves on link j with g e_j, g = f (T - p_i) / (T - p_j + f), so that the body
    keeps its mass: Q(p + k - k') = Q(p)."""
    T = sum(int(x) for x in p)
    return Fraction(f * (T - int(p[i])), T - int(p[j]) + f)


def exchanges(limit: int | None = 3000, f_max: int = 4,  # number: a sample's size and the lights tried
              ) -> Iterator[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]]:
    """(p, k, k'): a light k = f e_i meets a body p (a four-vector of the census) and leaves as k' = g e_j, j != i,
    g a positive whole number, the body's mass kept."""
    d, _, _ = _census_arrays()
    bodies = sorted({tuple(int(x) for x in r) for r in d if r.sum() > 0})
    n = 0
    for p in bodies:
        for f in range(1, f_max + 1):
            for i, j in itertools.permutations(range(4), 2):
                g = outgoing_light(p, f, i, j)
                if g > 0 and g.denominator == 1:
                    k = tuple(f if x == i else 0 for x in range(4))
                    k2 = tuple(int(g) if x == j else 0 for x in range(4))
                    q = tuple(a + b - c for a, b, c in zip(p, k, k2))
                    assert _form(q) == _form(p)
                    yield p, k, k2
                    n += 1
                    if limit is not None and n >= limit:
                        return


def compton_shift(p: Sequence[int], k: Sequence[int], k2: Sequence[int]) -> tuple[Fraction, Fraction]:
    """(Delta lambda / lambda_C, 1 - cos theta) in the body's rest frame, exactly: lambda = m / beta, beta = -B(p, k),
    lambda_C = 1 / m, and (1 - cos theta) = -B(k, k') m^2 / (beta beta')."""
    m2 = -_form(p)
    beta, beta2 = -_bilinear(p, k), -_bilinear(p, k2)
    shift = m2 * (Fraction(1, beta2) - Fraction(1, beta))
    return shift, Fraction(-_bilinear(k, k2) * m2, beta * beta2)


def one_exchange_propagator(q: Sequence[float]) -> float:
    """The exchanged light's propagator at the transfer q: the net's Green function (pi/2) / (1 - cx cy cz), the inverse
    of the operator observer.spacetime.net.green_table tabulates in space."""
    c = math.cos(q[0]) * math.cos(q[1]) * math.cos(q[2])
    return (alphabet.turn() / 4) / (1 - c)


def one_exchange_cross_section(p: float, theta: float, direction: Sequence[float], plane: int = 0) -> float:
    """ansatz: one_exchange_amplitude. One exchange between two bodies, |amplitude|^2 = propagator(q)^2 (up to the
    strength put in), q = p (n' - n), n the incoming direction, n' turned by theta in one of two planes through n."""
    assert config.get("one_exchange_amplitude") == "net propagator"
    n = np.array(direction, dtype=float)
    n /= np.linalg.norm(n)
    helper = np.array((0.0, 0.0, 1.0)) if abs(n[2]) < 0.9 else np.array((1.0, 0.0, 0.0))  # number: any axis not along n
    u = np.cross(n, helper)
    u /= np.linalg.norm(u)
    if plane:
        u = np.cross(n, u)
    n2 = math.cos(theta) * n + math.sin(theta) * u
    return one_exchange_propagator(p * (n2 - n)) ** 2


# ================================================================================================ the one rule


def one_rule(rule: str | None = None) -> Mapping[str, Any]:
    """One meeting (the sum kept, the form read), closeness its dial. Exchange: lights meeting bodies of the census
    exchange on the links both below and above the closeness at which two lights of that energy could make a pair of
    the body's mass (s = 4 m^2); creation: two lights make a body and its antibody exactly when s >= (m_1 + m_2)^2."""
    rule = rule or str(config.get("antibody_reading"))
    t = threshold_census(rule)
    below = above = 0
    for p, k, _ in exchanges(limit=None, f_max=EXCHANGE_LIGHTS):
        m2 = -_form(p)
        s = -_form(tuple(a + b for a, b in zip(p, k)))
        if s >= 4 * m2:
            above += 1
        else:
            below += 1
    return freeze({"rule": rule, "exchanges below": below, "exchanges above": above,
                   "exchange at every closeness": below > 0 and above > 0,
                   "creation iff s >= 4 m^2": t["pairs"] > 0 and t["below threshold"] == 0 and t["at threshold"] > 0})
