"""The meeting is demodulation, and demodulation rewrites the machine (run 2781; the owner, 17 Dec: "meetings have a rule,
but the rule is just demodulation, and thus a rewriting of the machine").

No meeting table. Where two chronons v1, v2 meet, the modem reads their joined day back into roots:

    modulation     g_t(v) = <w^t v, theta>, t = 0..29          (modem.readout.bits; linear in v: g = R v, R 30 x 8)
    joined day     G = g(v1) + g(v2) = g(v1 + v2)
    demodulation   D_k(G) = { {r_1 .. r_k} roots : sum_i g(r_i) = G }
    rewrite        the machine's state after the meeting: every set of D_k(G), each with the weight of its ordered
                   assignments to the chronons (the obvious or all: no outcome is chosen)

R has rank 8 for all 256 orders and an 8 x 8 minor of determinant 1, so g is injective on the lattice and a whole day in
its image has a whole preimage: sum_i r_i = v1 + v2 is forced by the demodulation, not put in, and with it every charge
linear in the root (Q, T3, Y, colour). The day reads only the sum, so it does not fix k. The forced energy <v, v>
(modem.screen.photon.energy, 2 on every root, ONE-456) kept gives 2k = 4, k = 2: config meeting_by_demodulation
'energy kept'; 'any count' gives k = 0..3, 'off' the machine closed (nothing rewritten). The counts of two-root sets
with sum a + b: 120, 28, 7, 1, 1 for <a, b> = -2, -1, 0, 1, 2 (the pair itself among them).

g(-v) = -g(v): demodulation commutes with C. A state that is odd under exchanging the two chronons' roots has one
joined day for both orders, so every outcome's amplitude cancels (positronium).

The weights of the outcomes (run 2782, config meeting_weights): count, the day overlap, every carrier kept, or the
bracket's two-body meeting exp(i theta Omega) averaged over its day on E8's weight-nought block of g (x) g, whose root
part is exactly the zero day's outcomes. The information a meeting loses: log2 of the outcomes sharing its day.

The machine imports nothing from here; the rewrite is the modem setting the machine's state (tests/test_sides.py).
"""
from __future__ import annotations

import itertools
import math
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from typing import Any, Mapping, Sequence

import numpy as np
from numpy.typing import NDArray

from physics import config
from physics.cache import freeze, tick_cache
from physics.machine.tick import DAY, order_in_use
from physics.math import e8
from physics.math.alphabet import half_turn
from physics.math.e8 import bracket
from physics.math.counts import RANK
from physics.modem import readout
from physics.modem.screen import photon
from physics.modem.screen import raster as E

Vec = tuple[int, ...]
Outcome = tuple[int, ...]                     # a multiset of root indices, sorted (or an ordered tuple where said)

SIZES = {"off": (2,), "energy kept": (2,), "any count": (0, 1, 2, 3)}


# ================================================================================================ the readout as a matrix


@lru_cache(maxsize=None)
def _matrix(order: tuple[int, ...]) -> NDArray[np.int64]:
    cols = [readout.bits(tuple(int(i == j) for j in range(RANK)), order) for i in range(RANK)]
    return freeze(np.array(cols, dtype=np.int64).T)


def readout_matrix(order: Sequence[int] | None = None) -> NDArray[np.int64]:
    """R, 30 x 8: g(v) = R v in the simple-root coordinates of the lattice."""
    return _matrix(tuple(order_in_use() if order is None else order))


def readout_rank(order: Sequence[int] | None = None) -> int:
    return int(np.linalg.matrix_rank(readout_matrix(order).astype(np.float64)))


def unimodular_minor(order: tuple[int, ...] | None = None) -> tuple[int, ...] | None:
    """The first eight ticks (in lexicographic order) whose rows of R have determinant +-1, or None (the order in use
    when none is given)."""
    return _unimodular_minor(tuple(order_in_use() if order is None else order))


@lru_cache(maxsize=None)
def _unimodular_minor(order: tuple[int, ...]) -> tuple[int, ...] | None:
    R = readout_matrix(order)
    for rows in itertools.combinations(range(DAY), RANK):
        if abs(round(np.linalg.det(R[list(rows)].astype(np.float64)))) == 1:
            return rows
    return None


def day(v: Sequence[int]) -> tuple[int, ...]:
    """The day of a lattice vector: g_t(v), t = 0..29 (modem.readout.bits, linear in v)."""
    return readout.bits(tuple(int(x) for x in v))


@tick_cache()
def _inverse() -> tuple[tuple[int, ...], NDArray[np.int64]]:
    rows = unimodular_minor()
    assert rows is not None
    inv = np.rint(np.linalg.inv(readout_matrix()[list(rows)].astype(np.float64))).astype(np.int64)
    assert (inv @ readout_matrix()[list(rows)] == np.eye(RANK, dtype=np.int64)).all()
    return rows, freeze(inv)


def invert(g: Sequence[int]) -> Vec | None:
    """The lattice vector whose day is g, exact (the unimodular minor's whole inverse, checked on all 30 ticks); None
    for a day not in the image."""
    rows, inv = _inverse()
    gg = np.array(g, dtype=np.int64)
    v = inv @ gg[list(rows)]
    if not (readout_matrix() @ v == gg).all():
        return None
    return tuple(int(x) for x in v)


# ================================================================================================ demodulation


@lru_cache(maxsize=1)
def _pair_sums() -> Mapping[Vec, tuple[tuple[int, int], ...]]:
    """Every unordered pair of roots (i <= j) by its sum."""
    R = np.array(e8.ROOTS, dtype=np.int64)
    out: dict[Vec, list[tuple[int, int]]] = defaultdict(list)
    for i in range(len(R)):
        for j, s in enumerate((R[i] + R[i:]).tolist()):
            out[tuple(s)].append((i, i + j))
    return freeze({k: tuple(v) for k, v in out.items()})


def _sets(s: Vec, k: int) -> list[Outcome]:
    """The multisets of k roots adding to s, sorted, each once."""
    if k == 0:
        return [()] if not any(s) else []
    if k == 1:
        i = e8.INDEX.get(s)
        return [] if i is None else [(int(i),)]
    if k == 2:
        return list(_pair_sums().get(s, ()))
    if k == 3:
        out = set()
        for i, r in enumerate(e8.ROOTS):
            rest = tuple(a - b for a, b in zip(s, r))
            for j, l in _pair_sums().get(rest, ()):
                out.add(tuple(sorted((i, j, l))))
        return sorted(out)
    raise ValueError("sizes 0 to 3")


def demodulate(g: Sequence[int], size: int = 2) -> list[Outcome]:
    """D_k(G): the sets of `size` roots (indices, sorted) whose days add to the day g; empty if g is no lattice
    vector's day. The day reads only the sum, so `size` is the caller's (two: the forced energy kept)."""
    s = invert(g)
    return [] if s is None else _sets(s, size)


def _sizes() -> tuple[int, ...]:
    return SIZES[config.get("meeting_by_demodulation")]


def meet_from_sum(s: Sequence[int], sizes: Sequence[int] | None = None) -> dict[int, list[Outcome]]:
    """Demodulated outcomes of a lattice sum s = v1 + v2 (by readout linearity and injectivity: invert(g(v1)+g(v2))=v1+v2)."""
    ss = tuple(int(x) for x in s)
    return {k: _sets(ss, k) for k in (sizes if sizes is not None else _sizes())}


def meet(v1: Sequence[int], v2: Sequence[int], sizes: Sequence[int] | None = None) -> dict[int, list[Outcome]]:
    """The meeting of two chronons read as demodulation: the outcomes of the joined day g(v1) + g(v2) by size
    (default: config meeting_by_demodulation's sizes). Uses readout linearity and lattice injectivity (invert(g(v1)+g(v2))=v1+v2)."""
    s = tuple(int(a) + int(b) for a, b in zip(v1, v2))
    return meet_from_sum(s, sizes)


def _orderings(m: Outcome) -> list[tuple[int, ...]]:
    return sorted(set(itertools.permutations(m)))


def rewrite(state: Sequence[Any], i: int, j: int) -> tuple[tuple[Fraction, tuple], ...]:
    """The modem rewriting the machine at the meeting of chronons i and j of `state` (roots): 'off', the state itself
    with weight one (the machine closed); else every demodulated outcome, each ordered assignment to the chronons one
    branch of equal weight. Two roots out take the places of i and j; another count replaces them by the outcome
    put first, the others after in their order."""
    st = tuple(e8.Root(tuple(int(x) for x in r)) for r in state)
    if config.get("meeting_by_demodulation") == "off":
        return ((Fraction(1), st),)
    rest = tuple(r for n, r in enumerate(st) if n not in (i, j))
    branches = []
    for k, sets in meet(st[i], st[j]).items():
        for m in sets:
            for o in _orderings(m):
                roots = tuple(e8.Root(e8.ROOTS[x]) for x in o)
                if k == 2:
                    new = list(st)
                    new[i], new[j] = roots
                    branches.append(tuple(new))
                else:
                    branches.append(roots + rest)
    w = Fraction(1, len(branches)) if branches else Fraction(0)
    return tuple((w, b) for b in branches)


# ================================================================================================ lights and positronium


def _idx(x: Any) -> int:
    if isinstance(x, (int, np.integer)):
        return int(x)
    return int(e8.INDEX[tuple(int(v) for v in x)])


def is_light(a: int, t: int = 0) -> bool:
    """A root that travels without ticking from tick t (modem.screen.photon.moves_null): +-u2 only."""
    return photon.moves_null(int(a), t)


def all_lights(xs: Sequence[Any], t: int = 0) -> bool:
    """Every member a light (roots or indices); False for nothing."""
    return bool(len(xs)) and all(is_light(_idx(x), t) for x in xs)


def positronium(e: int, c: int) -> dict[tuple[int, ...], int]:
    """The pair e(1) e+(2) + c e+(1) e(2) (c = +1 the C-even pair, para; c = -1 the C-odd pair, ortho) at its meeting:
    the amplitudes (unnormalised, whole) on the ordered outcomes. Closed ('off'): the pair itself. Rewritten: each order
    demodulates its joined day, which is one day for both, so every ordered outcome gets 1 + c."""
    a, b = e8.ROOTS[e], e8.ROOTS[int(E.NEG[e])]
    if config.get("meeting_by_demodulation") == "off":
        return {(e, int(E.NEG[e])): 1, (int(E.NEG[e]), e): c}
    amp: dict[tuple[int, ...], int] = defaultdict(int)
    for coeff, (x, y) in ((1, (a, b)), (c, (b, a))):
        for sets in meet(x, y).values():
            for m in sets:
                for o in _orderings(m):
                    amp[o] += coeff
    return dict(amp)


# ================================================================================================ the old rules beside it


def found_rule_outcome(a: int, b: int, t: int = 0) -> Outcome:
    """What the found meeting (meeting_rules 'found', modem.screen.chronon_meetings.meet_found) makes of two bare
    chronons a, b at tick t, as a sorted set of root indices: opposites the two lights w^t(+-u2); a + b a root the
    fusion; anything else passes."""
    ra, rb = e8.ROOTS[a], e8.ROOTS[b]
    if all(x == -y for x, y in zip(ra, rb)):
        w = E.TICK_POW[t % DAY]
        return tuple(sorted((int(w[E.U2POS]), int(w[E.U2NEG]))))
    if e8.inner(ra, rb) == -1:
        return (int(e8.INDEX[tuple(x + y for x, y in zip(ra, rb))]),)
    return tuple(sorted((a, b)))


def compare_with_found_rule(t: int = 0) -> dict[str, Any]:
    """Over the 240 x 240 ordered meetings at tick t: how many found-rule outcomes are demodulated, how many are the
    fusion (which breaks the forced energy, 4 to 2), how many two-root outcomes demodulation gives a meeting, and in how
    many the found rule picks one of several."""
    n = len(e8.ROOTS)
    demod = fusion = several = 0
    per: dict[int, int] = defaultdict(int)
    for a in range(n):
        for b in range(n):
            old = found_rule_outcome(a, b, t)
            out = meet(e8.ROOTS[a], e8.ROOTS[b], sizes=(1, 2))
            demod += old in out[len(old)]
            fusion += len(old) == 1
            per[len(out[2])] += 1
            several += len(out[1]) + len(out[2]) > 1
    return {"old outcome demodulated": demod, "fusion breaks the forced energy": fusion,
            "outcomes per meeting": dict(per), "old outcome is one of several": several}


# ================================================================================================ weights (run 2782)
#
# Run 2781's count weights give e- e+ the two lights with 1/120. Here the demodulated outcomes are weighted by the
# modem's reading of the wave (config meeting_weights, a put-in: which reading weights an outcome is chosen, not forced):
#
#   'count'         every ordered outcome of the pair state e(1) e+(2) + c e+(1) e(2) gets 1 + c (run 2781)
#   'day overlap'   two roots out (x, y): <g(x), g(e)> <g(y), g(-e)> + c <g(x), g(-e)> <g(y), g(e)>; other counts nought
#                   (a day overlap pairs chronon with chronon)
#   'carrier kept'  the count weight where every carrier's brightness |P_d .|^2 (d = 1, 2, 3, 5) summed over the outcome
#                   is the pair's (energy kept carrier by carrier), else nought
#   'wave'          the zero day's two-root outcomes are the root part (E_a, E_-a) of E8's weight-nought block of
#                   g (x) g; the bracket's two-body meeting U(theta) = exp(i theta Omega) (math.e8.bracket) moves the pair
#                   on it, and an outcome's weight is its share averaged over U's period (one day):
#                       <|<o| U(theta) |psi>|^2>_theta = sum_lambda |<o| P_lambda |psi>|^2
#                   (Omega's levels -1, -1/2, -1/5, 0, 1/30 differ by whole thirtieths, so the cross terms average out).
#                   The Cartan pairs (H_i, H_j) are on the block too; the day cannot see them.

WEIGHTINGS = ("count", "day overlap", "carrier kept", "wave")
_CARRIERS = (1, 2, 3, 5)


def _gram_day(x: Sequence[int], y: Sequence[int]) -> int:
    return int(sum(a * b for a, b in zip(day(x), day(y))))


@tick_cache()
def _brightness(i: int) -> tuple[Fraction, ...]:
    from physics.modem import modulation
    b = modulation.brightness(e8.Root(e8.ROOTS[i]))
    return tuple(Fraction(b[d]) for d in _CARRIERS)


def _carrier_sum(ix: Sequence[int]) -> tuple[Fraction, ...]:
    return tuple(sum((_brightness(i)[k] for i in ix), Fraction(0)) for k in range(len(_CARRIERS)))


def wave_block_size() -> int:
    """The weight-nought block of g (x) g: the 240 ordered root pairs (E_a, E_-a) and the 64 Cartan pairs (H_i, H_j)."""
    return len(bracket._zero_block()[0])


def pair_state(e: int, c: int) -> NDArray[np.float64]:
    """e(1) e+(2) + c e+(1) e(2) on the block (Chevalley basis): (E_e, E_-e) sits at block place e, (E_-e, E_e) at -e's."""
    x = np.zeros(wave_block_size())
    x[e] += 1.0
    x[int(E.NEG[e])] += c
    return x


def wave_average(psi: NDArray[np.float64]) -> tuple[NDArray[np.float64], ...]:
    """The state's parts on Omega's levels, in the frame where the block's Hermitian form is the identity (Cholesky),
    normalised so that their squares add to one. The day's average of a share is the sum of the parts' shares."""
    ev, vec, lc = bracket._meeting_eigen()
    y = lc.T @ psi
    y = y / math.sqrt(float(y @ y))
    levels = sorted(set(np.round(ev, 9).tolist()))
    return tuple(vec[:, m] @ (vec[:, m].T @ y) for m in (np.isclose(ev, lv) for lv in levels))


def _subspace_share(avg: Sequence[NDArray[np.float64]], basis: NDArray[np.float64]) -> float:
    """The day's average share on the span of `basis` (columns, Chevalley basis of the block)."""
    lc = bracket._meeting_eigen()[2]
    q, _ = np.linalg.qr(lc.T @ basis)
    return float(sum(np.sum((q.T @ p) ** 2) for p in avg))


def root_pair_share(avg: Sequence[NDArray[np.float64]], roots: Sequence[int]) -> float:
    """The averaged share on the ordered root pairs (E_a, E_-a), a in `roots` (both orders of {a, -a}: give a and -a)."""
    basis = np.zeros((wave_block_size(), len(roots)))
    for k, a in enumerate(roots):
        basis[int(a), k] = 1.0
    return _subspace_share(avg, basis)


def cartan_share(avg: Sequence[NDArray[np.float64]], directions: Sequence[Sequence[Any]]) -> float:
    """The averaged share on the Cartan pairs H_h (x) H_k, h and k among `directions` (simple-root coordinates; the
    caller names them: the modem reads no light's name)."""
    n = len(e8.ROOTS)
    cols = []
    for h in directions:
        for k in directions:
            x = np.zeros(wave_block_size())
            x[n:] = np.kron(np.array([float(t) for t in h]), np.array([float(t) for t in k]))
            cols.append(x)
    return _subspace_share(avg, np.array(cols).T)


@lru_cache(maxsize=1)
def _swap() -> NDArray[np.float64]:
    """The exchange of the two factors on the block: (E_a, E_-a) <-> (E_-a, E_a), (H_i, H_j) <-> (H_j, H_i)."""
    n, size = len(e8.ROOTS), wave_block_size()
    s = np.zeros((size, size))
    for a in range(n):
        s[int(E.NEG[a]), a] = 1.0
    for i in range(RANK):
        for j in range(RANK):
            s[n + RANK * j + i, n + RANK * i + j] = 1.0
    return freeze(s)


def exchange_parity_share(avg: Sequence[NDArray[np.float64]], sign: int) -> float:
    """The averaged share on the exchange-even (sign +1) or exchange-odd (-1) states of the block."""
    lc = bracket._meeting_eigen()[2]
    s = lc.T @ _swap() @ np.linalg.inv(lc.T)
    p = (np.eye(len(s)) + sign * s) / 2
    return float(sum(np.sum((p @ x) ** 2) for x in avg))


def outcome_weights(e: int, c: int = +1, sizes: Sequence[int] | None = None) -> dict[Outcome, float]:
    """The weights (config meeting_weights) on the demodulated outcomes (sorted indices; sizes default: config
    meeting_by_demodulation's) of the pair state e(1) e+(2) + c e+(1) e(2) at tick 0; outcomes of weight nought are
    kept with 0."""
    how = config.get("meeting_weights")
    if how not in WEIGHTINGS:
        raise ValueError(f"config meeting_weights must be one of {WEIGHTINGS}, got {how!r}")
    a, b = e8.ROOTS[e], e8.ROOTS[int(E.NEG[e])]
    out: dict[Outcome, float] = {}
    sets = meet(a, b, sizes=sizes)
    if how == "wave":
        avg = wave_average(pair_state(e, c))
        for k, ms in sets.items():
            for m in ms:
                out[m] = root_pair_share(avg, sorted(set(m) | {int(E.NEG[m[0]])})) if k == 2 else 0.0
        return out
    pair_bright = _carrier_sum((e, int(E.NEG[e])))
    for k, ms in sets.items():
        for m in ms:
            w = 0.0
            for o in _orderings(m):
                if how == "day overlap":
                    amp = (_gram_day(e8.ROOTS[o[0]], a) * _gram_day(e8.ROOTS[o[1]], b)
                           + c * _gram_day(e8.ROOTS[o[0]], b) * _gram_day(e8.ROOTS[o[1]], a)) if k == 2 else 0
                else:
                    amp = 1 + c
                w += float(amp) ** 2
            if how == "carrier kept" and _carrier_sum(m) != pair_bright:
                w = 0.0
            out[m] = w
    return out


def two_light_branching(e: int, cartan_lights: Sequence[Sequence[Any]] = ()) -> float:
    """Of what the meeting of the pair state e(1) e+(2) + e+(1) e(2) changes (everything but the pair itself), the share
    that is two lights: the +-u2 pair, and under 'wave' also the Cartan pairs along `cartan_lights` (the caller's)."""
    w = outcome_weights(e, +1)
    stay = tuple(sorted((e, int(E.NEG[e]))))
    lights = tuple(sorted((E.U2POS, E.U2NEG)))
    if config.get("meeting_weights") == "wave":
        avg = wave_average(pair_state(e, +1))
        two = root_pair_share(avg, lights) + (cartan_share(avg, cartan_lights) if cartan_lights else 0.0)
        return two / (1.0 - root_pair_share(avg, stay))
    changed = sum(x for m, x in w.items() if m != stay)
    return w.get(lights, 0.0) / changed if changed else 0.0


# ================================================================================================ the information a meeting loses


def lost_information_by_inner_product() -> dict[int, float]:
    """log2 N, N the outcomes (one and two roots) sharing the joined day of a and b, by <a, b>: a meeting run back
    cannot tell which of the N went in (a lead toward the arrow of time)."""
    out: dict[int, float] = {}
    a = e8.ROOTS[0]
    for j, b in enumerate(e8.ROOTS):
        ip = e8.inner(a, b)
        if ip not in out:
            n = sum(len(v) for v in meet(a, b, sizes=(1, 2)).values())
            out[ip] = math.log2(n)
    return out


def mean_lost_information() -> float:
    """The lost information averaged over the 240 x 240 ordered meetings."""
    t = lost_information_by_inner_product()
    r = np.array(e8.ROOTS, dtype=np.int64)
    prod = r @ e8.CARTAN @ r.T
    vals, counts = np.unique(prod, return_counts=True)
    return float(sum(t[int(v)] * int(k) for v, k in zip(vals, counts)) / prod.size)


# ================================================================================================ lights with headings (run 2783)
#
# A light read at E12 (modem.stack.headings; config light_heading): a null heading on the links and weight nought in
# E8, C-odd. The day of any number of lights is the zero day, so demodulation leaves the count of lights open; C takes
# it: n lights have C = (-1)^n, para (C = +1) even, ortho (C = -1) odd, one light never (no null heading is a pair at
# rest). One coupling per light (config coupling_per_light, put in): n lights out weigh alpha^n times their phase space.

PARA, ORTHO = +1, -1


def lights_c_parity(n: int) -> int:
    """C of n lights, each C-odd (modem.stack.headings.light_c_parity)."""
    from physics.modem.stack import headings as H
    if config.get("light_heading") != "null at E12, weight nought":
        raise ValueError("lights with headings need config light_heading")
    return H.light_c_parity() ** int(n)


def light_outcomes(c: int, K: int, max_n: int = 3) -> dict[int, int]:
    """The light outcomes of a pair at rest with C = c, moving K (1, 1, 1, 1) on the links: for each count n of lights,
    the ordered null headings adding to the pair's move when C allows n, else nought."""
    from physics.modem.stack import headings as H
    return {n: H.lights_at_rest(n, K) if lights_c_parity(n) == c else 0 for n in range(1, max_n + 1)}


def three_light_volume(K: int) -> float:
    """R_3 / m^2 read off the net: N_3 = (8/3) R_3 (a point of the even form Q = 0 stands for 2 delta(Q), the links'
    lattice has covolume sqrt 3 in (E, p) with E = (sqrt 3 / 2) T), m^2 = (M / 2)^2 = 3 K^2."""
    from physics.modem.stack import headings as H
    return 3 * H.lights_at_rest(3, K) / 8 / (3 * K * K)


def _coupling(alpha: float, n: int) -> float:
    return alpha ** n if config.get("coupling_per_light") == "one per light" else 1.0


def rate_ratio(alpha: float, K: int) -> float:
    """lambda_p / lambda_o with one coupling per light at leading order: para to two lights (R_2 = pi / 2, the shell
    T_1 = 2 K), ortho to three (R_3 from the net): alpha^2 R_2 / (alpha^3 R_3 / m^2)."""
    return _coupling(alpha, 2) * (half_turn() / 2) / (_coupling(alpha, 3) * three_light_volume(K))


def para_two_light_share(alpha: float, K: int, with_pairs: bool = True) -> float:
    """Of what para's meeting at rest changes, the share of two lights: alpha^2 N_2 ways (null headings on the net)
    against, with_pairs, the zero day's 119 other root pairs {c, -c}, bodies that carry no light (one way each: at rest,
    at the pair's own threshold), and four lights (alpha^4 R_4 / m^4 against alpha^2 R_2, the textbook's massless
    R_4 = pi^3 M^4 / 96, M = 2 m: a correction alpha^2 pi^2 / 3)."""
    from physics.modem.stack import headings as H
    two = _coupling(alpha, 2) * H.lights_at_rest(2, K)
    four = two * _coupling(alpha, 2) * half_turn() ** 2 / 3 if config.get("coupling_per_light") == "one per light" else two
    pairs = (len(demodulate((0,) * DAY, 2)) - 1) if with_pairs else 0
    return two / (two + four + pairs)
