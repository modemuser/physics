"""What two connected E8s exchange between nucleons: the signs of the nuclear force (run 2329).

Light reads a root's charge and carries it at rank 1 (observer.light.exchange): like charges repel. The nucleon roots carry two
more readings, off the same E8 (observer.nuclei.census.nucleus_objects: the five places h, ten proton and ten neutron roots,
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

the forms of the binding formula's units, kind and push terms (observer.nuclei.chart), with each sign forced. The strengths
and ranges are put in; spin is not included. Tests in tests/test_nucleon_force.py.
"""
from __future__ import annotations

from fractions import Fraction

from physics.math import e8
from physics.observer import light
from physics.cache import disk_cache, tick_cache
from physics.observer.light import exchange
from physics.observer.nuclei import census as light_nucleus
from physics.math.e8 import Root
from physics.math.counts import RANK



@tick_cache()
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
    """tau(r) = <r, c>: +1 on a proton root, -1 on a neutron root (c as screen.U2 holds it; observer.nuclei.chart's comment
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
    """Sum of the rank-k exchange over all pairs of z protons and n neutrons (each nucleon one root of its kind). Three
    kinds of pair only, so the sum is a count: C(z, 2) v_pp + C(n, 2) v_nn + z n v_pn."""
    p, q = protons()[0], neutrons()[0]
    return (z * (z - 1) // 2 * pair(p, p, reading, k) + n * (n - 1) // 2 * pair(q, q, reading, k)
            + z * n * pair(p, q, reading, k))


def nucleus_sum_by_pairs(z: int, n: int, reading: str, k: int) -> float:
    """nucleus_sum pair by pair (the check that the count is right; slow for heavy nuclei)."""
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
    return tuple(sum(h[i] for h in places) for i in range(RANK))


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


# -- The nucleon number and the kind on the tick's carriers (run 2345) ------------------------------------------------
# The brightness of a vector on the modem's parts is carriers(v) above; the places' brightness is
# {1: 6/5, 2: 0, 3: 0, 5: 4/5} for each of the five.

def mover_classes() -> dict[tuple[tuple[int, Fraction], ...], tuple[int, int]]:
    """The 20 movers (kind-keeping passing roots) by (brightness on carriers 1, 2, 3, 5): {class: (count, period)}.
    Run 2345: one class, brightness (0, 0, 0, 2), count 20, period 5."""
    from physics.modem import modulation as mod
    out: dict[tuple[tuple[int, Fraction], ...], list[int]] = {}
    for v in passing_roots()["keep_kind"]:
        key = tuple(sorted(carriers(v).items()))
        out.setdefault(key, [0, mod.period(v)])[0] += 1
    return {k: (c, p) for k, (c, p) in out.items()}


def five_carrier_plane_split(v: Root) -> dict[int, float]:
    """The squared length of a vector's part on each of the two real planes of the five-carrier (angles 2 pi/5 and
    4 pi/5 a tick of six): for a mover, 1 -/+ 1/sqrt5 = 0.5528 and 1.4472 (ten movers each way, run 2345)."""
    import numpy as np
    from physics.modem import modulation as mod
    x = np.array(v, dtype=float)
    out = {}
    for j, P in zip((1, 2), mod._plane_projectors(5)):
        y = P @ x
        out[j] = float(y @ e8.CARTAN @ y)
    return out


def nucleon_number_against_f() -> dict[str, dict[Fraction, int]]:
    """Over the 240 roots, with f(r) = <r, b> the day's reading (b = modem.day_sums.day_vector): the ratio of nucleon
    number to f on every root with f != 0 (only -1/3: b(r) = -f/3), and the nucleon number on the roots with f = 0
    (only 0). Returns {'ratio': {value: count}, 'at_f_zero': {value: count}}."""
    from physics.modem.day_sums import day_vector
    day = day_vector()
    ratio: dict[Fraction, int] = {}
    zero: dict[Fraction, int] = {}
    for r in e8.ROOTS:
        f = e8.inner(r, day)
        nn = nucleon_number(r)
        if f != 0:
            ratio[nn / Fraction(f)] = ratio.get(nn / Fraction(f), 0) + 1
        else:
            zero[nn] = zero.get(nn, 0) + 1
    return {"ratio": ratio, "at_f_zero": zero}


# -- The swap of the bracket on clusters of nucleon roots (runs 2347) -----------------------------------------------

def _add(a: Root, b: Root) -> Root:
    return Root(a) + b


def _sub(a: Root, b: Root) -> Root:
    return tuple(x - y for x, y in zip(a, b))


def nucleon_roots() -> tuple[Root, ...]:
    """The twenty nucleon roots: the ten proton roots, then the ten neutron roots (index 0..19)."""
    return protons() + neutrons()


def carrier_roots() -> tuple[Root, ...]:
    """The roots a - b between two distinct nucleon roots (22 of them: the 20 movers and the two W roots), the
    carriers that leave both members nucleon roots."""
    nuc = nucleon_roots()
    roots = set(e8.ROOTS)
    return tuple(sorted({_sub(a, b) for a in nuc for b in nuc if a != b and _sub(a, b) in roots}))


def clusters(a: int) -> list[list[Root]]:
    """Sets of `a` positions (in root coordinates, the first the origin) every pair of which differs by a carrier;
    every other edge carries nothing. Run 2347: 11, 20, 10 clusters for a = 2, 3, 4."""
    car = set(carrier_roots())
    out: set[frozenset[Root]] = set()

    def grow(pts: list[Root]) -> None:
        if len(pts) == a:
            out.add(frozenset(pts))
            return
        for q in carrier_roots():
            if q in pts or any(_sub(q, p) not in car for p in pts):
                continue
            if q < max(pts):
                continue
            grow(pts + [q])

    grow([tuple([0] * RANK)])
    return [sorted(c) for c in out]


def swap_operator(pos: list[Root], z: int):  # type: ignore[no-untyped-def]
    """The bracket's swap on a nucleon root at each of the cluster's positions, z of them protons: along the carrier
    v = pos_j - pos_i (either sign) member i goes a -> a - v and member j goes b -> b + v when both stay nucleon roots,
    with the sign eps(-v, a) eps(v, b) of the Lie bracket (physics.modem.screen.feynman.eps). Returns a sparse matrix on
    the 20^A states with z protons (symmetric, as the run's asym 0 checks). Put in: the swap is the interaction."""
    import itertools
    import scipy.sparse as sp
    from physics.modem.screen.feynman import eps
    nuc = nucleon_roots()
    idx = {r: i for i, r in enumerate(nuc)}
    is_p = [1] * len(protons()) + [0] * len(neutrons())
    a_n = len(pos)
    states = [s for s in itertools.product(range(len(nuc)), repeat=a_n) if sum(is_p[i] for i in s) == z]
    sidx = {s: k for k, s in enumerate(states)}
    rows: list[int] = []
    cols: list[int] = []
    vals: list[int] = []
    for k, s in enumerate(states):
        for i, j in itertools.combinations(range(a_n), 2):
            r = _sub(pos[j], pos[i])
            for v in (r, -Root(r)):
                a, b = nuc[s[i]], nuc[s[j]]
                a2, b2 = _sub(a, v), _add(b, v)
                if a2 in idx and b2 in idx:
                    t = list(s)
                    t[i], t[j] = idx[a2], idx[b2]
                    tt = tuple(t)
                    if tt in sidx:
                        rows.append(sidx[tt])
                        cols.append(k)
                        vals.append(eps(-Root(v), a) * eps(v, b))
    return sp.csr_matrix((vals, (rows, cols)), shape=(len(states), len(states)))


def swap_spectrum(m) -> tuple[float, float, float]:  # type: ignore[no-untyped-def]
    """(top, bottom, asymmetry) of the swap operator: the extreme eigenvalues over its connected pieces of more than
    one state (each symmetrised), and max |M - M^T|."""
    import numpy as np
    import scipy.sparse as sp
    import scipy.sparse.csgraph  # noqa: F401
    asym = float(abs(m - m.T).max()) if m.nnz else 0.0
    n_comp, lab = sp.csgraph.connected_components(m, directed=False)
    top = bot = 0.0
    for c in range(n_comp):
        ix = np.where(lab == c)[0]
        if len(ix) == 1:
            continue
        blk = m[ix][:, ix].toarray()
        blk = (blk + blk.T) / 2
        w = np.linalg.eigvalsh(blk)
        top, bot = max(top, w[-1]), min(bot, w[0])
    return top, bot, asym


def _reflect(r: Root, a: Root) -> Root:
    c = e8.inner(r, a)
    return tuple(x - c * y for x, y in zip(r, a))


def _canon_cluster(pts: list[Root] | frozenset[Root]) -> tuple[Root, ...]:
    best: tuple[Root, ...] | None = None
    for b in pts:
        t = tuple(sorted(_sub(p, b) for p in pts))
        if best is None or t < best:
            best = t
    assert best is not None
    return best


def cluster_orbits(a: int) -> list[list[list[Root]]]:
    """Orbits of clusters(a) (up to translation) under the symmetry group generated by the 20 mover reflections
    (each preserves protons and neutrons separately and lifts to a Lie-algebra automorphism) and negation (which
    leaves swap_operator unchanged). Gives 2, 1, 1 orbits of sizes [10, 1], [20], [10] for a = 2, 3, 4."""
    mov = passing_roots()["keep_kind"]
    cs = {_canon_cluster(c): c for c in clusters(a)}
    seen: set[tuple[Root, ...]] = set()
    orbs: list[list[list[Root]]] = []
    for key in sorted(cs):
        if key in seen:
            continue
        stack = [key]
        orb: list[tuple[Root, ...]] = [key]
        seen.add(key)
        while stack:
            cur = stack.pop()
            pts = cs[cur]
            for nxt_pts in ([tuple(-x for x in p) for p in pts],) + tuple([_reflect(p, m) for p in pts] for m in mov):
                nxt = _canon_cluster(nxt_pts)
                if nxt not in seen:
                    seen.add(nxt)
                    orb.append(nxt)
                    stack.append(nxt)
        orb.sort()
        orbs.append([list(k) for k in orb])
    return orbs


def cluster_gain_all(z: int, n: int) -> float:
    """Reference: the largest |eigenvalue| of the swap over every cluster of z + n positions (no orbit reduction)."""
    best = 0.0
    for pos in clusters(z + n):
        top, bot, _ = swap_spectrum(swap_operator(pos, z))
        best = max(best, top, -bot)
    return best


@disk_cache
def cluster_gain(z: int, n: int) -> float:
    """The largest |eigenvalue| of the swap over all clusters of z + n positions holding z protons and n neutrons
    (one nucleon root a position), reduced by W-reflection isospin symmetry (z <= n) and cluster_orbits.
    Run 2347: deuteron, pp, nn 1; triton, helium-3 sqrt3; helium-4 2 sqrt2. These are not binding energies
    (measured ratios to the deuteron 1.7, 1.6, 5.7 are not reached)."""
    z, n = min(z, n), max(z, n)
    best = 0.0
    for orb in cluster_orbits(z + n):
        top, bot, _ = swap_spectrum(swap_operator(orb[0], z))
        best = max(best, top, -bot)
    return best


def deuteron_pairs() -> tuple[tuple[int, int], ...]:
    """(proton index, neutron index) into nucleon_roots() with p + n a root: the 30 linked pairs, a deuteron that
    fits in one holon (run 2347 part 2)."""
    nuc = nucleon_roots()
    roots = set(e8.ROOTS)
    npr = len(protons())
    return tuple((i, j) for i in range(npr) for j in range(npr, len(nuc)) if _add(nuc[i], nuc[j]) in roots)


def holon_operator(pos: list[Root], kinds: tuple[int, ...], z: int):  # type: ignore[no-untyped-def]
    """The swap on holons at the cluster positions, holon h holding one nucleon root (kinds[h] = 1) or a deuteron, a
    linked pair (kinds[h] = 2); the carrier acts on one member of each holon and the result must again fit (a pair
    must stay linked, else the channel is dropped). z protons in all."""
    import itertools
    import scipy.sparse as sp
    from physics.modem.screen.feynman import eps
    nuc = nucleon_roots()
    idx = {r: i for i, r in enumerate(nuc)}
    npr = len(protons())
    is_p = [1] * npr + [0] * len(neutrons())
    pairs = deuteron_pairs()
    pset = set(pairs)

    def contents(kind: int):  # type: ignore[no-untyped-def]
        return [(i,) for i in range(len(nuc))] if kind == 1 else list(pairs)

    def norm(c: tuple[int, ...]):  # type: ignore[no-untyped-def]
        if len(c) == 1:
            return c
        a, b = c
        if is_p[a] and not is_p[b] and (a, b) in pset:
            return (a, b)
        if is_p[b] and not is_p[a] and (b, a) in pset:
            return (b, a)
        return None

    h_n = len(pos)
    states = [s for s in itertools.product(*[contents(k) for k in kinds]) if sum(is_p[x] for c in s for x in c) == z]
    sidx = {s: k for k, s in enumerate(states)}
    rows: list[int] = []
    cols: list[int] = []
    vals: list[int] = []
    for k, s in enumerate(states):
        for i, j in itertools.combinations(range(h_n), 2):
            r = _sub(pos[j], pos[i])
            for v in (r, -Root(r)):
                for mi in range(len(s[i])):
                    for mj in range(len(s[j])):
                        a, b = nuc[s[i][mi]], nuc[s[j][mj]]
                        a2, b2 = _sub(a, v), _add(b, v)
                        if a2 not in idx or b2 not in idx:
                            continue
                        ci = list(s[i])
                        ci[mi] = idx[a2]
                        cj = list(s[j])
                        cj[mj] = idx[b2]
                        ni, nj = norm(tuple(ci)), norm(tuple(cj))
                        if ni is None or nj is None:
                            continue
                        t = list(s)
                        t[i], t[j] = ni, nj
                        tt = tuple(t)
                        if tt in sidx:
                            rows.append(sidx[tt])
                            cols.append(k)
                            vals.append(eps(-Root(v), a) * eps(v, b))
    return sp.csr_matrix((vals, (rows, cols)), shape=(len(states), len(states)))


@disk_cache
def holon_gain(z: int, n: int, k: int) -> float:
    """The largest |eigenvalue| of the swap when k of the holons each hold a deuteron (a linked p-n pair) and the other
    z + n - 2k hold one nucleon, over all clusters of z + n - k holons. Run 2347 part 2: gain falls as k grows (helium-4:
    2 sqrt2, sqrt3, 1 for k = 0, 1, 2; the deuteron with k = 1 is one holon, 0)."""
    import itertools
    h = z + n - k
    if h < 2:
        return 0.0
    best = 0.0
    for pos in clusters(h):
        for dk in set(itertools.permutations([2] * k + [1] * (h - k))):
            if h >= 5 and dk != tuple(sorted(dk, reverse=True)):
                continue
            m = holon_operator(pos, dk, z)
            if m.shape[0] == 0:
                continue
            top, bot, asym = swap_spectrum(m)
            assert asym == 0
            best = max(best, top, -bot)
    return best
