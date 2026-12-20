"""Meetings from the holon: which meeting of two chronons on one pixel the math gives (run 2724).

Two chronons pass through one holon (one E8, one pixel) on one tick; their roots (a, b) go to (a', b'). The owner asks
(16 Dec) that the meeting not be put in. A meeting the math gives must be
    (i)   built from W(E8) and the tick alone (no table, no listing order);
    (ii)  its own inverse, or reversed by the raster's Theta: c0 M c0 = M^-1 (c0 the inverter, c0 w c0 = w^-1,
          w c0 theta = -theta; modem.screen.raster.INVERTER); C = -1 is central in W(E8), so CPT is then whole;
    (iii) a' + b' = a + b: the charge, the day sum and the move on the four links are linear in the root, so all kept;
    (iv)  local: it reads the two roots (and at most the tick's phase).

The candidates: for h in W(E8),

    M_h (a, b) = (h a, h b)   where h (a + b) = a + b,     else (a, b),

which keeps a + b (iii), reads two roots (iv), is a bijection, and has M_h^-1 = M_(h^-1), c0 M_h c0 = M_(c0 h c0). The
families: 'mirror' h = s_v (passing, run 2719; v any of the 120 mirrors), 'two mirrors' h = s_p s_q (<p, q> = 0, 3780;
CRY-1824's two reflections), both involutions; 'tick power' h = w^k (k = 1..29) and 'reversed' h = +-c0 c' with c' = 1,
s_v or s_p s_q, reversed by Theta by construction (c0 (c0 c') c0 = c' c0 = (c0 c')^-1).

What the tests find (tests/modem/screen/test_meetings.py):
  pigeonhole   every M_h sends exactly one unordered opposite pair, (h^-1 u2, -h^-1 u2), to the light pair: the
               opposite pairs are 120, the light pair one. A bijection keeping a + b permutes the opposite pairs, so
               no candidate (and no pair map at all with (ii) and (iii)) annihilates more than one of the electron's
               five roots: target 1 is out of reach by counting; the raster's hidden root ('light') holds what the
               light pair has no room for.
  Theta        c0 u2 = u2; an involution kept by c0 and C sends (u2, -u2) to (a, -a) with c0 a = a: light, a gluon root or
               the rings 23 and 14; no root named e is fixed by c0: two lights make no electron pair under a Theta-kept
               involution. Reversed by Theta, c0 M c0 = M^-1 lets the partner be c0-negated: e0 ('e 0' at tick 0, the
               one root named e that c0 negates), u 0, d 14, d 23. 24 meetings h = +-c0 s_p s_q run the cycle
               (u2, -u2) -> (+-e0, -+e0) -> (-u2, u2) -> (-+e0, +-e0) -> (u2, -u2): Breit-Wheeler and its reverse
               for one electron root of five; which partner and which s_p s_q are choices (rule 2).
  locality     a pair map reads two roots and keeps their sum: a bound pair alone cannot be given energy; a light on its
               pixel makes three, and three on a pixel meet nothing (the raster's rule). Under every candidate with CPT
               whole, hydrogen (observer.nuclei.seesaws) parts by its third tick: nothing binds.
  merge        a merged place (modem.screen.places) moves by its members' summed bit, a fused chronon by the bit of a + b; the
               bit is linear, so both are Pi (a, b) = (a + b, nothing): one mechanism, not injective, no reversal.
               Kept with the two tracks it forgets, it has one (run 2750, config place_merge = 'splits'): the merged
               place splits when both tracks are back at it; CPT is then a reversal (tests/machine/test_cpt_findings).
"""
from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from functools import lru_cache
from typing import Any

import numpy as np
from numpy.typing import NDArray

from physics.math.counts import DAY, ROOT_COUNT
from physics.cache import freeze, tick_cache
from physics.modem.screen import raster as E
from physics.modem.screen import raster_meetings as MP

_SIDE = 256                     # number: the side of the rasters target 3 is tried on, wide enough that nothing wraps in a day
_MID = _SIDE // 2
_STRIDE = 97                    # number: the sampling stride of sample_candidates (a prime, so every family is sampled)
LIGHT_STATES: frozenset[tuple[int, int]] = frozenset({(E.U2POS, E.U2NEG), (E.U2NEG, E.U2POS)})


@dataclass(frozen=True)
class Meeting:
    """M_h: (a, b) -> (h a, h b) where h (a + b) = a + b. h is a permutation of the root indices (H[a] = h a)."""
    name: str
    family: str
    H: tuple[int, ...]

    def __repr__(self) -> str:
        return f"Meeting({self.name})"


def _perm(h: NDArray[Any]) -> tuple[int, ...]:
    return tuple(int(x) for x in h)


@lru_cache(maxsize=1)
def mirrors() -> tuple[int, ...]:
    """The 120 mirrors: one root of each pair +-v (the lower index)."""
    return tuple(v for v in range(ROOT_COUNT) if v < int(E.NEG[v]))


@lru_cache(maxsize=1)
def orthogonal_mirrors() -> tuple[tuple[int, int], ...]:
    """The 3780 unordered pairs of orthogonal mirrors {p, q}: s_p s_q is an involution."""
    ms = mirrors()
    return tuple((p, q) for i, p in enumerate(ms) for q in ms[i + 1:] if int(E.PROD[p, q]) == 0)


@tick_cache()
def candidates() -> tuple[Meeting, ...]:
    """Every M_h of the four families (11,731)."""
    out: list[Meeting] = []
    ident = np.arange(ROOT_COUNT, dtype=np.int64)
    for v in mirrors():
        out.append(Meeting(f"s_{v}", 'mirror', _perm(E.REFL[v])))
    for p, q in orthogonal_mirrors():
        out.append(Meeting(f"s_{p} s_{q}", 'two mirrors', _perm(E.REFL[p][E.REFL[q]])))
    for k in range(1, DAY):
        out.append(Meeting(f"w^{k}", 'tick power', _perm(E.TICK_POW[k])))
    for sign in (1, -1):
        c = E.REVERSE_ROOT[sign].astype(np.int64)
        tag = 'c0' if sign == 1 else '-c0'
        out.append(Meeting(tag, 'reversed', _perm(c[ident])))
        for v in mirrors():
            out.append(Meeting(f"{tag} s_{v}", 'reversed', _perm(c[E.REFL[v]])))
        for p, q in orthogonal_mirrors():
            out.append(Meeting(f"{tag} s_{p} s_{q}", 'reversed', _perm(c[E.REFL[p][E.REFL[q]]])))
    return tuple(out)


def cpt_whole(m: Meeting) -> bool:
    """(ii) with CPT whole (C = -1 central, so CPT is T): an involution kept by Theta (c0 h c0 = h; run 2719), or a
    meeting reversed by Theta (the tick powers and the family c0 c', c0 M c0 = M^-1 by construction)."""
    return kept_by_theta(m) if m.family in ('mirror', 'two mirrors') else True


@tick_cache()
def admissible() -> tuple[Meeting, ...]:
    """The candidates with (i) to (iv) and CPT whole: 8 mirrors, 52 two-mirror meetings, 29 tick powers, 7802 c0 c'."""
    return tuple(m for m in candidates() if cpt_whole(m))


def sample_candidates() -> tuple[Meeting, ...]:
    """A few of each family (every _STRIDE-th, and the first of each), for the checks on all 57,600 ordered pairs."""
    cs = candidates()
    firsts = {}
    for m in cs:
        firsts.setdefault(m.family, m)
    return tuple(dict.fromkeys(list(firsts.values()) + list(cs[::_STRIDE])))


def pair(m: Meeting, a: int, b: int) -> tuple[int, int]:
    """The meeting of two roots (indices): (h a, h b) when h keeps a + b, else (a, b)."""
    ha, hb = m.H[a], m.H[b]
    if (E.R[ha] + E.R[hb] == E.R[a] + E.R[b]).all():
        return ha, hb
    return a, b


@lru_cache(maxsize=1)
def _sums() -> NDArray[np.int64]:
    return freeze(E.R[:, None, :] + E.R[None, :, :])


def table(m: Meeting) -> tuple[NDArray[np.int64], NDArray[np.int64]]:
    """(A, B): the meeting on every ordered pair, M(a, b) = (A[a, b], B[a, b])."""
    H = np.array(m.H, dtype=np.int64)
    RH = E.R[H]
    act = ((RH[:, None, :] + RH[None, :, :]) == _sums()).all(-1)
    a = np.broadcast_to(np.arange(ROOT_COUNT)[:, None], act.shape)
    b = np.broadcast_to(np.arange(ROOT_COUNT)[None, :], act.shape)
    return np.where(act, H[a], a), np.where(act, H[b], b)


def keeps_sum(m: Meeting) -> bool:
    A, B = table(m)
    return bool(((E.R[A] + E.R[B]) == _sums()).all())


def is_bijection(m: Meeting) -> bool:
    A, B = table(m)
    return len(set((A * ROOT_COUNT + B).ravel().tolist())) == ROOT_COUNT * ROOT_COUNT


def is_involution(m: Meeting) -> bool:
    A, B = table(m)
    a = np.arange(ROOT_COUNT)
    return bool((A[A, B] == a[:, None]).all() and (B[A, B] == a[None, :]).all())


def _conjugated(m: Meeting, sign: int = 1) -> tuple[NDArray[np.int64], NDArray[np.int64]]:
    """c M c on every ordered pair, c = sign c0."""
    c = E.REVERSE_ROOT[sign].astype(np.int64)
    A, B = table(m)
    return c[A[np.ix_(c, c)]], c[B[np.ix_(c, c)]]


def reversed_by_theta(m: Meeting, sign: int = 1) -> bool:
    """c M c = M^-1 on every ordered pair (c = sign c0): the meeting, on the tick's boundary, is reversed by Theta."""
    A, B = table(m)
    CA, CB = _conjugated(m, sign)
    # M^-1 composed with c M c is the identity  <=>  M (c M c (a, b)) = (a, b)
    return bool((A[CA, CB] == np.arange(ROOT_COUNT)[:, None]).all() and (B[CA, CB] == np.arange(ROOT_COUNT)[None, :]).all())


def kept_by_theta(m: Meeting) -> bool:
    """c0 h c0 = h: the meeting M_h is its own conjugate under the reversal (both signs of c0 give the same)."""
    c = E.REVERSE_ROOT[1].astype(np.int64)
    H = np.array(m.H, dtype=np.int64)
    return bool((c[H[c]] == H).all())


def light_preimages(m: Meeting) -> list[tuple[int, int]]:
    """The unordered opposite pairs {a, -a} the meeting sends to the light pair."""
    return [(a, int(E.NEG[a])) for a in mirrors() if pair(m, a, int(E.NEG[a])) in LIGHT_STATES]


@tick_cache()
def electron_roots() -> tuple[int, ...]:
    """The five roots of the kind (-2, 0, 2) (the 10b's weak pair; the dictionary's e: one ring of five under the tick,
    all at rest, sigma 0)."""
    from physics.math import e8
    from physics.modem import kind as particles
    return tuple(int(e8.INDEX[p.root]) for p in particles.with_kind(particles.KIND_10B_WEAK))


def move(a: int, start: int = 0) -> NDArray[np.int64]:
    """The package's momentum measure: a chronon's move on the four links over sixty ticks from a tick t = start mod 4,
    the sum of its hops (modem.screen.raster.D60); linear in the root."""
    return E.D60[start][a].astype(np.int64)


# -- a few chronons on the raster with a candidate meeting (the raster's hop and its rule: exactly two on a pixel meet) --
def run(m: Meeting | None, roots: list[int], origins: list[tuple[int, int]], ticks: int,
        layout: str = 'ii', until_apart: bool = False) -> list[tuple[list[tuple[int, int]], list[int]]]:
    """Every tick's (pixels, roots) of a few chronons, unbounded raster, hop then meet (modem.screen.raster.Raster.step); with
    until_apart, stop after the first tick on which the first two are on different pixels."""
    lay = E.LAYOUTS[layout].astype(np.int64)
    c = np.zeros((len(roots), 4), dtype=np.int64)
    r = np.array(roots, dtype=np.int64)
    org = np.array(origins, dtype=np.int64)
    out = []
    for t in range(ticks):
        c[:, t % 4] += E.HOP[r]
        r = E.TICK_PERM[r].astype(np.int64)
        pix = [tuple(int(x) for x in v) for v in org + c @ lay]
        if m is not None:
            at: dict[tuple[int, int], list[int]] = {}
            for i, px in enumerate(pix):
                at.setdefault(px, []).append(i)
            for ids in at.values():
                if len(ids) == 2:
                    i, j = ids
                    r[i], r[j] = pair(m, int(r[i]), int(r[j]))
        out.append((pix, [int(x) for x in r]))
        if until_apart and pix[0] != pix[1]:
            break
    return out


def together_ticks(m: Meeting | None, p: int, e: int, ticks: int = DAY, layout: str = 'ii') -> int:
    """How many ticks two chronons started on one pixel stay on one pixel under the meeting."""
    n = 0
    for pix, _ in run(m, [p, e], [(0, 0), (0, 0)], ticks, layout, until_apart=True):
        if pix[0] != pix[1]:
            break
        n += 1
    return n


def _light_origin(pair_track: list[tuple[int, int]], arrive: int, layout: str) -> tuple[int, int]:
    """Where a light (u2 at tick 0) must start to land on pair_track's pixel at tick `arrive` (1-based)."""
    alone = run(None, [E.U2POS], [(0, 0)], arrive, layout)
    lx, ly = alone[arrive - 1][0][0]
    px, py = pair_track[arrive - 1]
    return (px - lx, py - ly)


def _is_light(r: int) -> bool:
    return abs(int(E.SIGMA[r])) == 2


def binds_and_splits(m: Meeting, hydrogens: list[tuple[int, int]], ticks: int = DAY, arrive: int = 3,
                     layout: str = 'ii') -> bool:
    """Target 3 for a pair map: some hydrogen of the list (a proton and an electron root on one pixel) stays on one pixel for
    `ticks` ticks alone; and with a light landing on its pixel at tick `arrive`, the light is absorbed (no light shown
    afterwards) and the two part within the day."""
    for p, e in hydrogens:
        alone = run(m, [p, e], [(0, 0), (0, 0)], ticks, layout, until_apart=True)
        if len(alone) < ticks or not all(pix[0] == pix[1] for pix, _ in alone):
            continue
        o = _light_origin([pix[0] for pix, _ in alone], arrive, layout)
        hit = run(m, [p, e, E.U2POS], [(0, 0), (0, 0), o], arrive + ticks, layout)
        after = hit[arrive:]
        absorbed = all(not _is_light(rs[2]) for _, rs in after[1:])
        parted = any(pix[0] != pix[1] for pix, _ in after)
        if absorbed and parted:
            return True
    return False


def _fusing_hydrogen(meet: str, hydrogens: list[tuple[int, int]]) -> tuple[int, int]:
    """The first hydrogen that fuses at its first tick under the raster's fusion (test_cpt's hydrogen)."""
    for p, e in hydrogens:
        q = (MP.BothWaysRaster if meet == 'fuse_both' else MP.Raster)(_SIDE, 'ii')
        q.meet = meet
        q.add([(_MID, _MID), (_MID, _MID)], [p, e])
        q.step()
        if q.on is not None and not bool(q.on.all()):
            return p, e
    raise ValueError('no hydrogen fuses at its first tick')


def fusion_binds_and_splits(meet: str, hydrogens: list[tuple[int, int]], ticks: int = DAY, arrive: int = 3) -> bool:
    """Target 3 on the raster's fusion ('fuse', or 'fuse_both' of run 2719): hydrogen fused at its first tick stays fused
    for `ticks` ticks alone; with a light landing on the fused chronon's pixel at tick `arrive`, the light is absorbed
    and the two part (both shown, on two pixels) within the day."""
    p, e = _fusing_hydrogen(meet, hydrogens)
    cls = MP.BothWaysRaster if meet == 'fuse_both' else MP.Raster

    def raster(with_light: tuple[int, int] | None) -> Any:
        q = cls(_SIDE, 'ii')
        q.meet = meet
        q.add([(_MID, _MID), (_MID, _MID)] + ([with_light] if with_light else []), [p, e] + ([E.U2POS] if with_light else []))
        return q

    q = raster(None)
    track = []
    for _ in range(ticks):
        q.step()
        if q.on is None or bool(q.on.all()):
            return False                                                   # split (or never fused): not bound
        track.append(tuple(int(x) for x in q.pixels()[0]))
    lx, ly = _light_origin([(x - _MID, y - _MID) for x, y in track], arrive, 'ii')
    q = raster((_MID + lx, _MID + ly))
    q.step(arrive)
    for _ in range(ticks):
        q.step()
        on = np.ones(3, dtype=bool) if q.on is None else q.on
        shown_light = bool(on[2]) and _is_light(int(q.root[2]))
        pix = q.pixels()
        if not shown_light and bool(on[0]) and bool(on[1]) and tuple(pix[0]) != tuple(pix[1]):
            return True
    return False


# -- the heart: the meeting the math gives -------------------------------------------------------------------------------
def _annihilates_every_electron(m: Meeting) -> bool:
    return all(pair(m, e, int(E.NEG[e])) in LIGHT_STATES for e in electron_roots())


def _makes_an_electron_pair_that_returns(m: Meeting) -> bool:
    es = set(electron_roots()) | {int(E.NEG[e]) for e in electron_roots()}
    a, b = pair(m, E.U2POS, E.U2NEG)
    return a in es and pair(m, a, b) in LIGHT_STATES


def what_kills(m: Meeting, hydrogens: list[tuple[int, int]]) -> list[str]:
    """The conditions and targets a candidate fails, in the brief's order: (ii) with CPT whole, target 1 (every
    electron pair annihilates: pigeonhole), target 2 (two lights make an electron pair that annihilates back), target 3
    (a bound pair holds alone and splits when a light is absorbed; tried only where the others pass)."""
    out = []
    if not cpt_whole(m):
        out.append('(ii): an involution not kept by Theta')
    if not _annihilates_every_electron(m):
        out.append('target 1: pigeonhole')
    if not _makes_an_electron_pair_that_returns(m):
        out.append('target 2')
    if not out and not binds_and_splits(m, hydrogens):
        out.append('target 3: locality')
    return out


def the_meeting(hydrogens: list[tuple[int, int]]) -> Meeting:
    """The one candidate with (i) to (iv) that does targets 1 to 3; ValueError when there is none or more than one.
    Target 3 needs a list of bound pairs, given by the caller (what_kills tries it only where 1 and 2 pass)."""
    alive = [m for m in candidates() if not what_kills(m, hydrogens)]
    if len(alive) != 1:
        raise ValueError(f'{len(alive)} candidates do all three targets')
    return alive[0]



# -- a chronon is thirty bits (run 2724, second section) -----------------------------------------------------------------
# The word of a chronon: the bits it hops on from the present tick, b_s = <w^(s+1) a, theta>, s = 0..DAY-1. The clocks of
# the tick: E8 = V_1 + V_2 + V_3 + V_5 (steady, periods 2, 3, 5: the primes of the day), P_d the projections,
#     30 P_1 = S_1,   30 P_d = d S_d - S_1,   S_n = sum_(k < DAY/n) w^(n k)   (integer matrices; exact).
_W: NDArray[np.int64] = E._w
_THETA_ROW: NDArray[np.int64] = np.array(E.R[E.THETA] @ E.C, dtype=np.int64)
CLOCKS: tuple[int, ...] = (1,) + tuple(p for p in range(2, DAY) if DAY % p == 0 and all(p % q for q in range(2, p)))
TURNS: dict[int, int] = {d: (1 if d == 1 else DAY // d) for d in CLOCKS}   # turns a day; the steady clock one


@tick_cache()
def word_matrix() -> NDArray[np.int64]:
    """W, DAY x 8: row s is <w^(s+1) ., theta> on the simple-root coordinates."""
    rows, wk = [], np.eye(len(_W), dtype=np.int64)
    for _ in range(DAY):
        wk = _W @ wk
        rows.append(_THETA_ROW @ wk)
    return freeze(np.array(rows, dtype=np.int64))


def word_rank() -> int:
    return int(np.linalg.matrix_rank(word_matrix().astype(np.float64)))


def word_of_vector(x: NDArray[Any]) -> tuple[int, ...]:
    return tuple(int(v) for v in word_matrix() @ np.asarray(x, dtype=np.int64))


def word(a: int) -> tuple[int, ...]:
    """The thirty bits a chronon with root a (index) hops on from the present tick."""
    return word_of_vector(E.R[a])


def light_roots_in_words() -> list[int]:
    """The roots whose word is light's: a bit of +-1 on every tick, alternating (the period-2 clock alone)."""
    return [a for a in range(ROOT_COUNT)
            if all(abs(b) == 1 for b in word(a)) and all(x == -y for x, y in zip(word(a), word(a)[1:]))]


@tick_cache()
def _clock_maps() -> Mapping[int, NDArray[np.int64]]:
    """DAY P_d as integer matrices."""
    def s(n: int) -> NDArray[np.int64]:
        out, wn, p = np.zeros_like(_W), np.linalg.matrix_power(_W, n), np.eye(len(_W), dtype=np.int64)
        for _ in range(DAY // n):
            out, p = out + p, wn @ p
        return out
    s1 = s(1)
    return freeze({d: (s1 if d == 1 else d * s(d) - s1) for d in CLOCKS})


def clock_dimensions() -> dict[int, int]:
    return {d: int(np.trace(m)) // DAY for d, m in _clock_maps().items()}


def clock_parts(a: int) -> dict[int, Any]:
    """|P_d a|^2 for each clock d, exact (Fractions)."""
    from fractions import Fraction
    out = {}
    for d, m in _clock_maps().items():
        y = m @ E.R[a]
        out[d] = Fraction(int(y @ E.C @ y), DAY * DAY)
    return out


def day_total(a: int) -> int:
    """sum_s b_s over the day = DAY <P_1 a, theta> = <S_1 a, theta>: the steady clock only."""
    return int(_THETA_ROW @ (_clock_maps()[1] @ E.R[a]))


def energy(a: int, weights: dict[int, Any]) -> Any:
    """sum_d k_d |P_d a|^2: the C-even energies the tick keeps (reflect.sides is weights TURNS)."""
    p = clock_parts(a)
    return sum(weights[d] * p[d] for d in CLOCKS)


# -- light in the Cartan (run 2725): is the W the photon? -----------------------------------------------------------------
# E8's algebra is 248 = 240 roots + 8 Cartan directions. A chronon's state is extended by the zero weights: a State is a
# root ('root', its vector) or a zero weight ('zero', a direction H in the Cartan, a lattice vector). Two halves meeting,
# a + (-a) = 0, is a zero weight: [E_a, E_-a] = H_a, the Cartan direction along a. The meeting
#     K (a, -a) = (Z(H_a), Z(-H_a)),   K (Z(h), Z(-h)) = (h, -h) for h a root,   else K (s, s') = (s, s'),
# keeps each chronon's vector (so the weight sum, the vector sum, the move and the energy), is its own inverse and
# commutes with every element of W(E8) (the tick and c0 among them): built from W(E8) alone, kept by Theta. W(E8)
# acts on the Cartan as on the roots (the reflection representation).
@dataclass(frozen=True)
class State:
    """A chronon's state: kind 'root' (v the root) or 'zero' (a zero weight, v its direction in the Cartan)."""
    kind: str
    v: tuple[int, ...]


def root_state(a: int) -> State:
    return State('root', tuple(int(x) for x in E.R[a]))


def zero_state(h: Any) -> State:
    return State('zero', tuple(int(x) for x in np.asarray(h)))


def weight(s: State) -> tuple[int, ...]:
    """The weight: the root, or nought for a zero weight."""
    return s.v if s.kind == 'root' else (0,) * len(s.v)


def weight_sum(*states: State) -> tuple[int, ...]:
    return tuple(int(x) for x in np.sum([weight(s) for s in states], axis=0))


def act(g: NDArray[Any], s: State) -> State:
    """An element g of W(E8) (a matrix on the simple-root coordinates) on a state: on the root, or on the Cartan
    direction, alike."""
    return State(s.kind, tuple(int(x) for x in np.asarray(g, dtype=np.int64) @ np.array(s.v, dtype=np.int64)))


def conjugate_state(s: State) -> State:
    """C = -1 (central in W(E8)): a root to its opposite, Z(H) to Z(-H)."""
    return State(s.kind, tuple(-x for x in s.v))


def form(x: Any, y: Any) -> Any:
    """<x, y> in E8's form (the Cartan matrix on simple-root coordinates), exact for ints and Fractions."""
    from fractions import Fraction
    out = Fraction(0)
    for i, xi in enumerate(x):
        for j, yj in enumerate(y):
            c = int(E.C[i, j])
            if c:
                out += c * Fraction(xi) * Fraction(yj)
    return out


@tick_cache()
def charge_vector() -> tuple[Any, ...]:
    """q with Q(a) = <a, q> for the package's labels (physics.math.kind): q = C^-1 Q(simple roots), exact; E8's Cartan
    matrix is unimodular, so C^-1 is an integer matrix."""
    from fractions import Fraction
    from physics.math import e8
    from physics.modem import kind as particles
    cinv = np.round(np.linalg.inv(E.C.astype(np.float64))).astype(np.int64)
    assert (E.C @ cinv == np.eye(len(E.C), dtype=np.int64)).all()
    unit = np.eye(len(E.C), dtype=np.int64)
    qs = [particles.particle(e8.ROOTS[e8.INDEX[tuple(int(x) for x in unit[i])]]).charge for i in range(len(E.C))]
    return tuple(sum((int(cinv[i, j]) * Fraction(qs[j]) for j in range(len(E.C))), Fraction(0)) for i in range(len(E.C)))


def state_charge(s: State) -> Any:
    """Q = <weight, q>: a root's charge, nought for a zero weight."""
    return form(weight(s), charge_vector())


def clock_part_of_vector(d: int, x: Any) -> tuple[Any, ...]:
    """P_d x, the part of a vector (ints or Fractions) in the tick's clock of period d, exact."""
    from fractions import Fraction
    m = _clock_maps()[d]
    n = len(x)
    return tuple(sum((int(m[i, j]) * Fraction(x[j]) for j in range(n)), Fraction(0)) / DAY for i in range(n))


def vector_energy(v: Any, weights: dict[int, Any]) -> Any:
    """sum_d k_d |P_d v|^2 for any vector (energy(a, weights) on a root's)."""
    v = tuple(int(x) for x in np.asarray(v))
    return sum(weights[d] * form(p, p) for d in CLOCKS for p in [clock_part_of_vector(d, v)])


def photon_part(v: Any) -> Any:
    """The part of a Cartan direction along the photon's, q: <v, q>/|q|^2."""
    q = charge_vector()
    return form(tuple(int(x) for x in np.asarray(v)), q) / form(q, q)


@tick_cache()
def _move_matrix(start: int) -> NDArray[np.int64]:
    """The move over sixty ticks (raster.D60) as a linear map: row i the move of the i-th simple root."""
    from physics.math import e8
    unit = np.eye(len(E.C), dtype=np.int64)
    return np.array([E.D60[start][e8.INDEX[tuple(int(x) for x in unit[i])]] for i in range(len(E.C))], dtype=np.int64)


def vector_move(v: Any, start: int = 0) -> NDArray[np.int64]:
    """A lattice vector's move on the four links over sixty ticks, read linearly (raster.FullHop's hop on lattice vectors
    is linear): a zero weight Z(H) moves as H."""
    return np.asarray(v, dtype=np.int64) @ _move_matrix(start)


def _is_root(v: tuple[int, ...]) -> bool:
    from physics.math import e8
    return v in e8.INDEX


def cartan_meeting(s1: State, s2: State) -> tuple[State, State]:
    """K: two halves meeting become two zero weights, one each, +-H_a (back to back in the Cartan); two zero weights
    with opposite root directions become the root pair again; anything else passes."""
    opposite = all(x == -y for x, y in zip(s1.v, s2.v))
    if s1.kind == s2.kind == 'root' and opposite:
        return State('zero', s1.v), State('zero', s2.v)
    if s1.kind == s2.kind == 'zero' and opposite and _is_root(s1.v):
        return State('root', s1.v), State('root', s2.v)
    return s1, s2


def stabiliser_fixed_dimension(a: int) -> int:
    """The dimension of the space fixed by every mirror orthogonal to the root a (they generate a's stabiliser in
    W(E8)): 8 minus the rank of the roots orthogonal to a."""
    perp = E.R[E.PROD[a] == 0].astype(np.float64)
    return len(E.C) - int(np.linalg.matrix_rank(perp))


def amplitude_rank() -> int:
    """The rank of the meeting read linearly on amplitudes: E_a (x) E_-a -> H_a (x) (-H_a), over the 240 ordered
    opposite pairs; the tensors a (x) a span Sym^2 of the Cartan."""
    rows = np.array([-np.outer(E.R[a], E.R[a]).ravel() for a in range(ROOT_COUNT)], dtype=np.float64)
    return int(np.linalg.matrix_rank(rows))
