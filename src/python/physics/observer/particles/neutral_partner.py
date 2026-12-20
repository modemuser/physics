"""The neutral partner of the pi+: the step of a root on a pair of root vectors (run 2797).

A meson of one colour is a pair of root vectors E_a (x) E_b in g (x) g, g = E8's algebra (math.e8.bracket): the pi+ is
E_u (x) E_(-d), u and d the two left-handed quark roots of one colour at one ring place. A root w acts on a pair as a
derivation,
    T_w (E_a (x) E_b) = [E_w, E_a] (x) E_b + E_a (x) [E_w, E_b],        [E_w, E_a] = eps(w, a) E_(a+w),
and w = d - u is a root (a W root, the weak step, for the left-handed u and d; for the right-handed u and d of one
colour it is a root of the kind e). So
    T_w (E_u (x) E_(-d)) = eps(w, u) E_d (x) E_(-d) + eps(w, -d) E_u (x) E_(-u),
and since the cocycle is bimultiplicative with eps(w, w) = (-1)^(|w|^2/2) = -1,
    eps(w, u) eps(w, -d) = eps(w, u) eps(w, u + w) = eps(w, w) = -1:
the neutral partner is u ubar - d dbar, in every representative of the cocycle; u ubar + d dbar is killed by T_w and
T_(-w). The pair E_a (x) E_(-a) itself is the same vector in every representative (the coboundary is even), so the
relative sign is no convention.

What tells the two combinations apart. A rule that reads the summed vector sees a + (-a) = 0 for both pairs; a rule
that adds a number of each root is a number on each pair, and has one mean on x + y and x - y. The bracket's two-body
meeting Omega (the split Casimir) is neither: it takes E_a (x) E_(-a) to the pairs of the 56 roots b with <a, b> = 1.
The tick, lifted to the algebra, takes the pair of a to the pair of w a with sign +1.

Observer side: the names u, d, pi+ come from the dictionary; the algebra from physics.math.e8.bracket; nothing is put
in and no label is changed.
"""
from __future__ import annotations

from collections.abc import Callable, Mapping
from fractions import Fraction

import numpy as np
from numpy.typing import NDArray

from physics.machine import tick
from physics.math import e8
from physics.math.e8 import bracket as B
from physics.observer import dictionary
from physics.observer.particles import composites as C
from physics.observer.particles import hadrons as H

Root = e8.Root
Pair = tuple[Root, Root]
State = dict[Pair, int]                                   # a vector of g (x) g on pairs of root vectors
Doublet = tuple[Root, Root]                               # (upper, lower): lower - upper is a root
COLOURS = range(len(C.P.COLOUR))


# ------------------------------------------------------------------------------------------------ the step on a pair

def step(w: Root, state: Mapping[Pair, int], bm: NDArray[np.int64] | None = None) -> State:
    """T_w = ad E_w (x) 1 + 1 (x) ad E_w on a vector of pairs of root vectors, with the cocycle's representative bm
    (bracket's own when None). A term that would land in the Cartan (w + a = 0) is refused: no pair here meets one."""
    out: State = {}
    for (a, b), c in state.items():
        for slot, x in enumerate((a, b)):
            p = e8.inner(w, x)
            if p == -2:
                raise ValueError("the step meets its opposite: a Cartan term, outside the pairs of root vectors")
            if p != -1:
                continue
            y = Root(x) + w
            key = (y, b) if slot == 0 else (a, y)
            out[key] = out.get(key, 0) + c * B.cocycle(w, x, bm)
    return {k: v for k, v in out.items() if v}


def charged(upper: Root, lower: Root) -> State:
    """E_upper (x) E_(-lower): the pi+ when (upper, lower) = (u, d) of one colour"""
    return {(Root(upper), -Root(lower)): 1}


def neutral_partner(upper: Root, lower: Root, bm: NDArray[np.int64] | None = None) -> State:
    """T_w of the charged pair, w = lower - upper"""
    return step(Root(lower) - Root(upper), charged(upper, lower), bm)


def singlet(upper: Root, lower: Root, bm: NDArray[np.int64] | None = None) -> State:
    """E_upper (x) E_(-upper) + E_lower (x) E_(-lower): the same vector in every representative"""
    upper, lower = Root(upper), Root(lower)
    return {(upper, -upper): 1, (lower, -lower): 1}


def relative_sign(upper: Root, lower: Root, bm: NDArray[np.int64] | None = None) -> int:
    """the sign of the lower pair against the upper pair in the neutral partner"""
    upper, lower = Root(upper), Root(lower)
    s = neutral_partner(upper, lower, bm)
    return s[(upper, -upper)] * s[(lower, -lower)]


def multiplet(top: Mapping[Pair, int], w: Root) -> list[State]:
    """top, T_w top, T_w^2 top, ... until nought"""
    out, s = [], dict(top)
    while s:
        out.append(s)
        s = step(w, s)
    return out


def step_signs() -> dict[int, int]:
    """over every root w and every root a with <a, w> = -1: the relative sign of the two pairs in
    T_w (E_a (x) E_(-(a + w))), counted"""
    out: dict[int, int] = {}
    roots = [Root(r) for r in e8.ROOTS]
    for w in roots:
        for a in roots:
            if e8.inner(a, w) == -1:
                s = relative_sign(a, a + w)
                out[s] = out.get(s, 0) + 1
    return out


# ------------------------------------------------------------------------------------------------ the dictionary's doublets

def quark_doublet(colour: int, place: int) -> Doublet:
    """(u, d): the two left-handed quark roots of one colour at one ring place (hadrons.quark, the dictionary's Q)"""
    return Root(H.quark("u", colour, place).root), Root(H.quark("d", colour, place).root)


def lepton_doublets() -> list[Doublet]:
    """(nu, e) for every lepton doublet of the dictionary: two L roots on the same places whose difference is a W root"""
    ls = dictionary.of("L")
    out = []
    for a in ls:
        for b in ls:
            w = Root(b.root) - Root(a.root)
            if a.T3 > b.T3 and a.places == b.places and w in e8.INDEX and dictionary.name(w) == "W":
                out.append((Root(a.root), Root(b.root)))
    return out


def read(state: Mapping[Pair, int]) -> dict[tuple[str, str], int]:
    """a state of first-generation quark pairs in the dictionary's flavour names: ('u', 'ubar') -> coefficient"""
    return {(dictionary.flavour(a), dictionary.flavour(b)): c for (a, b), c in state.items()}


def charge(state: Mapping[Pair, int]) -> Fraction:
    """the electric charge of a state (the dictionary's readings of its two roots, one value on all its pairs)"""
    qs = {dictionary.reading(a).charge + dictionary.reading(b).charge for a, b in state}
    if len(qs) != 1:
        raise ValueError(f"the state's pairs carry {sorted(qs)}: no one charge")
    return qs.pop()


def two_photon_count(combination: Callable[[Root, Root], State], place: int = 0) -> Fraction:
    """sum over the colours and over the combination's pairs E_a (x) E_(-a) of (coefficient / the u pair's) x Q(a)^2:
    N_c (Q_u^2 - Q_d^2) on the neutral partner, N_c (Q_u^2 + Q_d^2) on the singlet"""
    total = Fraction(0)
    for c in COLOURS:
        u, d = quark_doublet(c, place)
        s = combination(u, d)
        total += sum((Fraction(k, s[(u, -u)]) * dictionary.reading(a).charge ** 2 for (a, _), k in s.items()), Fraction(0))
    return total


# ------------------------------------------------------------------------------------------------ colourless vectors

def colourless_vector(member: int, place: int) -> NDArray[np.int64]:
    """sum over the colours of E_q (x) E_(-q), q the upper (member 0, u) or lower (1, d) quark root at the place: a
    vector on bracket's weight-nought pairs (index = the root's)"""
    v = np.zeros(len(e8.ROOTS), dtype=np.int64)
    for c in COLOURS:
        v[e8.INDEX[quark_doublet(c, place)[member]]] = 1
    return v


def _from_states(make: Callable[[Root, Root], State], place: int) -> NDArray[np.int64]:
    v = np.zeros(len(e8.ROOTS), dtype=np.int64)
    for c in COLOURS:
        u, d = quark_doublet(c, place)
        s = make(u, d)
        for (a, b), k in s.items():
            assert b == -a
            v[e8.INDEX[a]] += k * s[(u, -u)]              # the u pair's coefficient set to +1
    return v


def neutral_vector(place: int) -> NDArray[np.int64]:
    """the colourless neutral partner at a ring place, sum_c (u ubar - d dbar)_c, from the step itself"""
    return _from_states(neutral_partner, place)


def singlet_vector(place: int) -> NDArray[np.int64]:
    """the colourless sum_c (u ubar + d dbar)_c at a ring place"""
    return _from_states(singlet, place)


# ------------------------------------------------------------------------------------------------ the rules on roots

def _pair_flavours() -> tuple[tuple[H.Flavour, H.Flavour], tuple[H.Flavour, H.Flavour]]:
    return (H.UP, H.UP), (H.DOWN, H.DOWN)


def rule_table() -> dict[tuple[str, str], tuple[C.Sides, C.Sides]]:
    """each composition of composites on the two pairs: (sides of u ubar, sides of d dbar)"""
    uu, dd = _pair_flavours()
    return {(rule, content): (C.sides_of(C.MESON, uu, rule, content), C.sides_of(C.MESON, dd, rule, content))
            for rule, content in C.COMPOSITIONS}


def mean_on_combination(rule: str, content: str, sign: int) -> tuple[Fraction, Fraction]:
    """the mean sides of a composition on u ubar + sign d dbar: a rule that is a number on each pair is diagonal, its
    mean on a combination is sum c_i^2 r_i / sum c_i^2"""
    uu, dd = rule_table()[(rule, content)]
    cs = (1, sign)
    n = sum(c * c for c in cs)
    return tuple(Fraction(cs[0] ** 2 * a + cs[1] ** 2 * b, n) for a, b in zip(uu, dd))   # type: ignore[return-value]


def mass_ratio_on_combinations(rule: str, content: str) -> float | None:
    """mass on u ubar + d dbar over mass on u ubar - d dbar under one composition (None where the lower is nought)"""
    top, bottom = (C.mass(mean_on_combination(rule, content, s)) for s in (+1, -1))
    return top / bottom if bottom else None


# ------------------------------------------------------------------------------------------------ the bracket's meeting

def _padded(v: NDArray[np.int64]) -> NDArray[np.int64]:
    om = B.meeting_matrix_times_two_hv()
    out = np.zeros(om.shape[0], dtype=np.int64)
    out[:len(v)] = v
    return out


def meeting_mean(v: NDArray[np.int64]) -> Fraction:
    """<v| Omega |v> / <v|v> on a vector of opposite pairs, Killing normalisation (Omega = the integer matrix / 2 h^v);
    the Hermitian form is 1 on each pair E_a (x) E_(-a)"""
    om = B.meeting_matrix_times_two_hv()
    x = _padded(v)
    return Fraction(int(x @ (om @ x)), int(x @ x) * 2 * B.dual_coxeter_number())


def meeting_shares(v: NDArray[np.int64]) -> dict[Fraction, Fraction]:
    """the share of a vector of opposite pairs in each eigenspace of Omega (bracket.meeting_spectrum), exact: the
    projector prod_(mu != lam) (Omega - mu)/(lam - mu) applied to v, read back on v (Omega is self-adjoint in the form)"""
    om = B.meeting_matrix_times_two_hv()
    two_hv = 2 * B.dual_coxeter_number()
    levels = sorted(B.meeting_spectrum())
    x = _padded(v)
    out = {}
    for lam in levels:
        y, den = x.copy(), 1
        for mu in levels:
            if mu != lam:
                y = om @ y - int(mu * two_hv) * y
                den *= int((lam - mu) * two_hv)
        out[lam] = Fraction(int(x @ y), den * int(x @ x))
    return out


# ------------------------------------------------------------------------------------------------ the tick on pairs

def tick_on_pairs() -> tuple[NDArray[np.int64], NDArray[np.int64]]:
    """the tick lifted to the algebra (bracket.tick_lift on the order in use) on the opposite pairs:
    E_a (x) E_(-a) -> sign[a] E_(perm[a]) (x) E_(-perm[a]), sign[a] = eta(a) eta(-a)"""
    lift = B.tick_lift(tick.applied(tick.order_in_use()))
    n = len(e8.ROOTS)
    perm, sign = np.zeros(n, dtype=np.int64), np.zeros(n, dtype=np.int64)
    for i, r in enumerate(e8.ROOTS):
        j = e8.INDEX[-Root(r)]
        hits, hits_neg = np.nonzero(lift[:n, i])[0], np.nonzero(lift[:n, j])[0]
        assert len(hits) == len(hits_neg) == 1 and not lift[n:, i].any()
        to, to_neg = int(hits[0]), int(hits_neg[0])
        assert to_neg == e8.INDEX[-Root(e8.ROOTS[to])]
        perm[i], sign[i] = to, lift[to, i] * lift[to_neg, j]
    return perm, sign


def tick_image(v: NDArray[np.int64], table: tuple[NDArray[np.int64], NDArray[np.int64]], ticks: int = 1) -> NDArray[np.int64]:
    """a vector of opposite pairs after `ticks` ticks (table = tick_on_pairs())"""
    perm, sign = table
    out = np.asarray(v, dtype=np.int64)
    for _ in range(ticks):
        nxt = np.zeros_like(out)
        nxt[perm] = out * sign
        out = nxt
    return out


def tick_period(v: NDArray[np.int64], table: tuple[NDArray[np.int64], NDArray[np.int64]]) -> int:
    """the least number of ticks after which the vector is itself again"""
    x, n = tick_image(v, table), 1
    while not (x == v).all():
        x, n = tick_image(x, table), n + 1
    return n
