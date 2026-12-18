"""Bodies by chance: multiplicity the dial (run 2790; chapter tests/modem/test_coincidence.py).

The owner, 17 Dec: "To create a body, you need 4 lights, 4 chronons meeting. And in our relatively empty ... now, it's
just exceedingly unlikely to make 4 chronons meet. You need the conditions of the early universe where there's not much
space yet, so the chronons fill it, thereby creating space in the process. ... So it's not the closeness of chronons per
se between 2 chronons, but it's a chance thing."

THE SOUP. A chronon is a root a of E8 in one of the four frames i, placed at E12 as r = (a, f(a) n_i)
(modem.interaction.chronon_at, the ansatz chronon_placement): 240 x 4 states. Two in one frame have the product
<a, a'>; in two frames <a, a'> - f f'. k chronons that coincide all meet when every product is -1; their outcome is
their sum V, E12's sum kept, of norm (Gram 3I - J)

    <V, V> = k (3 - k):   2 (a root: the exchange), 0 (null: light), -4, -10, -18 (time-like: bodies),   k = 2..6.

No seven of the soup all meet (largest_all_meeting). On the observer's links the same sum reads m^2 = -Q(d) =
|s|^2 - k(3 - k), s the E8 sum: a reading of k and s, not of k alone.

CHARGE. The dictionary's charge is a linear form on E8's roots (q_i = Q of the i-th simple root), so a coincidence keeps
it: Q(s) = sum Q(a_i). The day sum is linear too, so a body's own time is T = f(s): a neutral set (s = 0) has T = 0 and
Q(d) = |d|^2 >= 0, never a body. The soup is C-symmetric (a -> -a takes it to itself), so every body (T > 0) has its
antibody (T < 0) among the sets, in equal number.

CHANCE (the borrowed law law_poisson_coincidence). With lambda chronons per place per tick, a place holds k of them with
Poisson's lambda^k e^-lambda / k!, and k drawn uniformly from the 960 states all meet with the chance
p_k = (k! x all-meeting k-sets) / 960^k. Per place per tick

    pi_k(lambda) = p_k lambda^k e^-lambda / k!.

SPACE GROWS BY MEETINGS (the ansatz meeting_adds_place). Each two-fold meeting makes one place: P' = P pi_2. With N
chronons, lambda = N / P and bodies of k >= 4 taking k chronons out of the soup,

    lambda' = -lambda pi_2 - sum_(k>=4) k pi_k  ->  -(p_2/2) lambda^3 e^-lambda   (N fixed),

and e^-lambda cancels between the two rates: the bodies per chronon from lambda_0 down to nought (N fixed) are

    b = sum_(k>=4) 2 p_k lambda_0^(k-3) / (p_2 k! (k - 3)),        p_4 lambda_0 / (12 p_2) at small lambda_0.

TWO REGIMES (the owner, 17 Dec: "that's the difference between the first creation, where 4 chronons meet, and it just
creates a body. And now, whenever you want to create a body, you kind of have to create the antibody for it as well").
(a) First creation: soup chronons carry E8 parts, so four that all meet make one body with E12's sum kept and
T = f(s) != 0, no antibody needed in the event (its charges are the inputs'). The soup being C-symmetric, as many sets
run back in T as forward; that only the forward ones are made is the ansatz first_creation_reading. (b) Today: lights
carry E8 part nought, so with the sum kept a body needs its antibody (modem.interaction, run 2789). What separates them
in the package is the inputs' E8 content, not a broken sum: the sum is kept in both.

BARYON NUMBER is not a linear form on the roots (math.kind.invariants.baryon): a fusion a + b = c of E8 changes it in
2160 of 6720 cases, so a meeting that keeps the sum need not keep B (Sakharov's first condition).
"""
from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from typing import Any, Mapping

import numpy as np
from numpy.typing import NDArray
from scipy import integrate, optimize

from physics import config
from physics.cache import freeze, tick_cache
from physics.math import e8
from physics.modem import kind as particles
from physics.math.kind import invariants
from physics.math.counts import LINKS, RANK
from physics.math.e8 import Root
from physics.modem import interaction as I
from physics.modem.stack import e12_tick

BORROWED_LAWS: tuple[str, ...] = ("law_poisson_coincidence",)
READINGS = ("forward only", "both")      # first_creation_reading: which all-meeting sets the first creation makes

BODY_FROM = LINKS                       # the least multiplicity whose all-meeting sum is time-like: k(3 - k) < 0
OUTCOMES = {2: "chronon", 0: "light"}   # E12 norm of the sum -> outcome; negative norms are bodies


# ================================================================================================ the soup


@tick_cache()
def _states() -> tuple[NDArray[np.int64], NDArray[np.int64], NDArray[np.int64]]:
    """(placed 12-vectors, root index, frame) of the 240 x 4 chronon states, frame-major."""
    placed, roots, frames = [], [], []
    for i in range(LINKS):
        for r, a in enumerate(e8.ROOTS):
            placed.append(I.chronon_at(a, i))
            roots.append(r)
            frames.append(i)
    return (freeze(np.array(placed, dtype=np.int64)), freeze(np.array(roots, dtype=np.int64)),
            freeze(np.array(frames, dtype=np.int64)))


def states() -> int:
    return len(_states()[0])


@tick_cache()
def _meets() -> NDArray[np.bool_]:
    """Two states meet when their E12 product is -1 (they fuse: the sum is a root)."""
    X = _states()[0]
    A = (X @ e12_tick.G12 @ X.T) == I.ALL_MEET
    np.fill_diagonal(A, False)
    return freeze(A)


@tick_cache()
def _cliques(k: int) -> NDArray[np.int64]:
    """Every set of k states that all meet (rows of state indices, increasing)."""
    A = _meets()
    out: list[tuple[int, ...]] = []

    def grow(clique: tuple[int, ...], cand: NDArray[np.intp]) -> None:
        if len(clique) == k:
            out.append(clique)
            return
        if len(clique) + len(cand) < k:
            return
        for idx, v in enumerate(cand):
            rest = cand[idx + 1:]
            grow(clique + (int(v),), rest[A[v, rest]])

    grow((), np.arange(len(A)))
    return freeze(np.array(out, dtype=np.int64).reshape(-1, k))


def all_meeting_count(k: int) -> int:
    """How many k-sets of the soup's states all meet."""
    return int(len(_cliques(k)))


@tick_cache()
def largest_all_meeting() -> int:
    """The largest k for which the soup holds k chronons that all meet."""
    k = 2
    while all_meeting_count(k + 1):
        k += 1
    return k


def all_meeting_chance(k: int) -> Fraction:
    """p_k: k states drawn independently and uniformly all meet, exactly: k! (all-meeting k-sets) / 960^k."""
    return Fraction(math.factorial(k) * all_meeting_count(k), states() ** k)


def outcome(norm: int) -> str:
    """What the E12 norm of a coincidence's sum makes: a root is a chronon (the exchange), null is light, time-like a
    body."""
    if norm < 0:
        return "body"
    return OUTCOMES.get(norm, "other")


def _sums(k: int) -> tuple[NDArray[np.int64], NDArray[np.int64], NDArray[np.int64]]:
    """(the 12-vector sums V, their E12 norms, their E8 sums s) of the all-meeting k-sets."""
    X = _states()[0]
    V = X[_cliques(k)].sum(axis=1)
    norms = np.einsum("ij,jk,ik->i", V, e12_tick.G12, V)
    return V, norms, V[:, :RANK]


def ladder_census(k: int) -> Mapping[str, Any]:
    """Every all-meeting k-set: its E12 norms, and the observer's reading of the sum on the links, m^2 = T^2 - |d|^2."""
    V, norms, s = _sums(k)
    d = V[:, RANK:]
    T = d.sum(axis=1)
    m2 = T * T - (d * d).sum(axis=1)
    zero = (V == 0).all(axis=1)
    return freeze({
        "count": int(len(V)),
        "E12 norms": {int(n): int(c) for n, c in Counter(norms.tolist()).items()},
        "links time-like": int((m2 > 0).sum()),
        "links null": int(((m2 == 0) & ~zero).sum()),
        "links space-like": int((m2 < 0).sum()),
        "zero vector": int(zero.sum()),
        "E8 sum nought": int((s == 0).all(axis=1).sum()),
        "link m^2": {int(n): int(c) for n, c in sorted(Counter(m2.tolist()).items())},
    })


# ================================================================================================ charge and the antibodies


@tick_cache()
def charge_form() -> tuple[Fraction, ...]:
    """q_i = the dictionary's charge of the i-th simple root (root coordinates): the charge as a linear form."""
    return tuple(particles.particle(Root(tuple(int(i == j) for j in range(RANK)))).charge for i in range(RANK))


def charge_is_linear() -> bool:
    """Whether Q(a) = q . a for every root of E8 (the dictionary's charge is a linear form)."""
    q = charge_form()
    return all(particles.particle(a).charge == sum((x * y for x, y in zip(q, a)), Fraction(0)) for a in e8.ROOTS)


def charge_kept(k: int) -> int:
    """How many all-meeting k-sets have the outcome's charge Q(s) = q . s equal to the incoming chronons' sum of Q(a)
    (each read from the dictionary, root by root)."""
    q = charge_form()
    den = math.lcm(*(x.denominator for x in q))
    q_whole = np.array([int(x * den) for x in q], dtype=np.int64)
    per_root = np.array([int(particles.particle(a).charge * den) for a in e8.ROOTS], dtype=np.int64)
    _, roots, _ = _states()
    C = _cliques(k)
    incoming = per_root[roots[C]].sum(axis=1)
    _, _, s = _sums(k)
    return int((s @ q_whole == incoming).sum())


def soup_is_neutral() -> bool:
    """The soup, every state once, has charges adding to nought and is its own C-image (a -> -a in every frame)."""
    X, roots, frames = _states()
    placed = {tuple(x) for x in X}
    mirrored = all(tuple(I.chronon_at(e8.neg(e8.ROOTS[int(r)]), int(i))) in placed for r, i in zip(roots, frames))
    total = sum((particles.particle(e8.ROOTS[int(r)]).charge for r in roots), Fraction(0))
    return mirrored and total == 0 and not X.sum(axis=0).any()


def bodies_and_antibodies(k: int) -> Mapping[str, int]:
    """Among the all-meeting k-sets: how many run forward in their own time T (bodies), back (antibodies), or neither."""
    V, _, _ = _sums(k)
    T = V[:, RANK:].sum(axis=1)
    return freeze({"T > 0": int((T > 0).sum()), "T < 0": int((T < 0).sum()), "T = 0": int((T == 0).sum())})


def one_rule_by_chance() -> Mapping[str, Any]:
    """One rule, E12's sum kept strictly, multiplicity the dial: the two-fold sums are roots, the four-fold time-like
    with T = f(s) != 0 (a lone body, its charge the inputs'), and no neutral set (E8 sum nought) of any multiplicity
    reads time-like."""
    _, n2, _ = _sums(2)
    V4, n4, s4 = _sums(BODY_FROM)
    d4 = V4[:, RANK:]
    T4 = d4.sum(axis=1)
    f_of_s = np.array([I.day_sum(tuple(int(x) for x in s)) for s in s4], dtype=np.int64)
    body = (n4 < 0) & (T4 * T4 > (d4 * d4).sum(axis=1)) & (T4 != 0)
    neutral_bodies = 0
    for k in range(2, largest_all_meeting() + 1):
        V, _, s = _sums(k)
        d = V[:, RANK:]
        T = d.sum(axis=1)
        neutral = (s == 0).all(axis=1)
        neutral_bodies += int((neutral & (T * T > (d * d).sum(axis=1))).sum())
    return freeze({
        "two-fold": int(len(n2)), "two-fold: roots": int((n2 == 2).sum()),
        "four-fold": int(len(n4)), "four-fold: time-like, T != 0": int(body.sum()),
        "neutral sets made a body": neutral_bodies,
        "lone bodies under the strict sum": bool(body.all() and (T4 == f_of_s).all()),
    })


# ================================================================================================ the two regimes


def _lepton(ps: Any) -> Fraction:
    """lepton number (math.kind.invariants.lepton) on the families leaving out config's ring_place_set_aside"""
    return invariants.lepton(ps, int(config.get("ring_place_set_aside")))


@tick_cache()
def _per_root(fn: Any) -> tuple[Fraction, ...]:
    return tuple(fn([particles.particle(a)]) for a in e8.ROOTS)


def baryon_changed_in_fusions() -> tuple[int, int]:
    """(E8 fusions a + b = c, those with B(a) + B(b) != B(c)): baryon number is not kept by the sum."""
    B = _per_root(invariants.baryon)
    index = {tuple(r): i for i, r in enumerate(e8.ROOTS)}
    total = changed = 0
    for i, a in enumerate(e8.ROOTS):
        for j in range(i + 1, len(e8.ROOTS)):
            b = e8.ROOTS[j]
            if e8.inner(a, b) == I.ALL_MEET:
                c = index[tuple(x + y for x, y in zip(a, b))]
                total += 1
                changed += B[i] + B[j] != B[c]
    return total, changed


def sums_reached_with_two_baryon_numbers(k: int) -> int:
    """How many distinct outcomes (12-vector sums) of all-meeting k-sets are reached from inputs of different B."""
    B = _per_root(invariants.baryon)
    _, roots, _ = _states()
    V, _, _ = _sums(k)
    seen: dict[tuple[int, ...], set[Fraction]] = {}
    for v, c in zip(map(tuple, V.tolist()), _cliques(k)):
        seen.setdefault(v, set()).add(sum((B[int(roots[i])] for i in c), Fraction(0)))
    return sum(1 for bs in seen.values() if len(bs) > 1)


def first_creation(k: int = BODY_FROM, reading: str | None = None) -> Mapping[str, Any]:
    """ansatz: first_creation_reading. The first creation's bodies among the all-meeting k-sets: 'forward only' makes
    the sets that run forward in their own time (T > 0) and lets the others pass; 'both' makes every set (those running
    back are antibodies). For the made ones: how many bodies and antibodies, and their net Q, B, L (the inputs'
    dictionary charges, root by root), with the means per made set."""
    reading = reading or str(config.get("first_creation_reading"))
    assert reading in READINGS
    return _first_creation(k, reading)


@tick_cache()
def _first_creation(k: int, reading: str) -> Mapping[str, Any]:
    V, _, _ = _sums(k)
    T = V[:, RANK:].sum(axis=1)
    made = T > 0 if reading == "forward only" else T != 0
    _, roots, _ = _states()
    C = _cliques(k)[made]
    out: dict[str, Any] = {"reading": reading, "sets": int(len(V)), "bodies": int((made & (T > 0)).sum()),
                           "antibodies": int((made & (T < 0)).sum())}
    for name, fn in (("Q", invariants.charge), ("B", invariants.baryon), ("L", _lepton)):
        per = _per_root(fn)
        den = math.lcm(*(x.denominator for x in per))
        whole = np.array([int(x * den) for x in per], dtype=np.int64)
        net = Fraction(int(whole[roots[C]].sum()), den)
        out["net " + name] = net
        out["mean " + name] = net / len(C) if len(C) else Fraction(0)
    return freeze(out)


def universe_charge(k: int = BODY_FROM) -> Fraction:
    """The soup's charge after the first creation: the made bodies' charge read from their outcomes (q . s, the sum
    only) plus the leftover chronons' (the soup's dictionary charges less the made sets' inputs). Nought exactly when
    every made set keeps the charge and the soup is neutral."""
    q = charge_form()
    V, _, _ = _sums(k)
    T = V[:, RANK:].sum(axis=1)
    made = T > 0 if first_creation(k)["reading"] == "forward only" else T != 0
    bodies = sum((sum((x * int(y) for x, y in zip(q, v)), Fraction(0)) for v in V[made, :RANK]), Fraction(0))
    _, roots, _ = _states()
    soup = sum((particles.particle(e8.ROOTS[int(r)]).charge for r in roots), Fraction(0))
    leftover = soup - first_creation(k)["net Q"]
    return bodies + leftover


# ================================================================================================ chance


def coincidence_rate(k: int, lam: float) -> float:
    """pi_k: all-meeting k-fold coincidences per place per tick at lambda chronons per place per tick: Poisson's
    lambda^k e^-lambda / k! (the borrowed law law_poisson_coincidence) times the chance p_k that k all meet."""
    assert "law_poisson_coincidence" in BORROWED_LAWS
    if k > largest_all_meeting():
        return 0.0
    return float(all_meeting_chance(k)) * math.exp(k * math.log(lam) - lam - math.lgamma(k + 1))


def _body_ks() -> range:
    return range(BODY_FROM, largest_all_meeting() + 1)


def body_rate_per_chronon(lam: float) -> float:
    """Bodies made per chronon per tick: sum_(k>=4) pi_k / lambda."""
    return sum(coincidence_rate(k, lam) for k in _body_ks()) / lam


def creation_window() -> tuple[float, float, float]:
    """(lo, peak, hi): the densities where the body rate per chronon is half its peak, and the peak."""
    f = lambda u: -math.log(body_rate_per_chronon(math.exp(u)))
    peak = math.exp(float(optimize.minimize_scalar(f, bracket=(0.0, 1.0, 2.0)).x))
    half = body_rate_per_chronon(peak) / 2
    g = lambda lam: body_rate_per_chronon(lam) - half
    return float(optimize.brentq(g, peak * 1e-3, peak)), peak, float(optimize.brentq(g, peak, peak * 1e3))


def density_rate(lam: float, depletion: bool = True) -> float:
    """ansatz: meeting_adds_place. d lambda / d tick: every two-fold meeting makes one place (P' = P pi_2), so
    lambda = N/P falls by lambda pi_2; with depletion the bodies also take k chronons each out of the soup."""
    grows = config.get("meeting_adds_place") == "one place"
    rate = -lam * coincidence_rate(2, lam) if grows else 0.0
    if depletion:
        rate -= sum(k * coincidence_rate(k, lam) for k in _body_ks())
    return rate


def window_ticks() -> float:
    """Ticks the soup spends inside the creation window (N fixed): the integral of d lambda / |lambda'| over it."""
    lo, _, hi = creation_window()
    return float(integrate.quad(lambda lam: -1 / density_rate(lam, depletion=False), lo, hi)[0])


def bodies_per_chronon_closed(lam0: float) -> float:
    """sum_(k>=4) 2 p_k lambda_0^(k-3) / (p_2 k! (k - 3)): the bodies per chronon from lambda_0 down to nought, N fixed."""
    p2 = float(all_meeting_chance(2))
    return sum(2 * float(all_meeting_chance(k)) * lam0 ** (k - 3) / (p2 * math.factorial(k) * (k - 3))
               for k in _body_ks())


def relic(lam0: float, depletion: bool = True) -> Mapping[str, float]:
    """From lambda_0 down to nought (places made by meetings): bodies per starting chronon, the free chronons left
    (lights), the bodies per light, and the net bodies (forward minus back in T) per light. The rates' common
    e^-lambda cancels, so the integration in lambda is of rational functions."""
    if config.get("meeting_adds_place") != "one place":
        return freeze({"sets per chronon": math.inf, "bodies per chronon": math.inf, "lights left": 0.0, "bodies per light": math.inf,
                       "net bodies per light": math.nan})
    p = {k: float(all_meeting_chance(k)) for k in range(2, largest_all_meeting() + 1)}
    ks = list(_body_ks())

    def rhs(lam: float, y: list[float]) -> list[float]:
        n = y[0] if depletion else 1.0
        s0 = sum(p[k] * lam ** k / math.factorial(k) for k in ks)          # e^-lambda taken out of every rate
        s1 = sum(k * p[k] * lam ** k / math.factorial(k) for k in ks) if depletion else 0.0
        grow = lam * p[2] * lam ** 2 / 2
        return [(n / lam) * s1 / (s1 + grow), -(n / lam) * s0 / (s1 + grow)]

    end = lam0 * 1e-9
    sol = integrate.solve_ivp(rhs, (lam0, end), [1.0, 0.0], method="LSODA", rtol=1e-11, atol=1e-16)
    n, b = float(sol.y[0, -1]), float(sol.y[1, -1])
    tail = bodies_per_chronon_closed(end)                                    # the rest, down to nought
    b += tail * n
    fc = first_creation(BODY_FROM)
    share = (fc["bodies"] + fc["antibodies"]) / fc["sets"]              # the sets the reading makes
    made, net = b * share, b * (fc["bodies"] - fc["antibodies"]) / fc["sets"]
    return freeze({"sets per chronon": b, "bodies per chronon": made, "lights left": n, "bodies per light": made / n,
                   "antibodies per light": b * fc["antibodies"] / fc["sets"] / n, "net bodies per light": net / n,
                   "net baryon number per light": float(fc["mean B"]) * made / n})


def start_density_for(eta: float) -> float:
    """The starting density lambda_0 whose relic has eta bodies per light."""
    g = lambda u: math.log(relic(math.exp(u))["bodies per light"] / eta)
    return math.exp(float(optimize.brentq(g, math.log(1e-12), math.log(1e3))))
