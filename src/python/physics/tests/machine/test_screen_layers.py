"""The screen's layers: depth, the classes of A4*, Penrose (run 2729).

The owner, 16 Dec: "Penrose tiling, for example, it's a flat thing, isn't it? I have a feeling that our screen is not
totally flat due to the structure in many dimensions. It has some depth to it, and you see different things at
different depths. And we had this. The screen has like layers to it, but I think our layers were too crude."

What was there (run 2727, modem.screen.quasicrystal, CRY-NEW-524): the screen shows the holons of A4 = E8 cap V_5 whose hidden
part lies in one decagon, the hidden shadow of A4's Voronoi cell; five-fold and aperiodic, but not Penrose's vertex
set. Here the structure already in E8 is used (rule 22c): E8 holds A4 + A4' (V_5 and V_4) with index 5, so E8's
shadow on V_5 is A4*, five classes k = 0..4 (A4*/A4 = Z/5), and a holon's class, its depth, is fixed by where it
sits in space-time. The package: physics.modem.screen.layers.

The targets, each with its source; misses stay expected failures stating the target:
    1. E8 is A4 x A4 glued by Z/5 (Conway and Sloane, Sphere Packings, Lattices and Groups, 3rd ed., Springer 1999,
       doi 10.1007/978-1-4757-6568-7, ch. 4 sec. 6 and 8, the glue [1, 2] of E8 from A4 x A4).
    2. E8's shadow on V_5 is the weight lattice A4*, all five classes reached (the same book, ch. 4 sec. 6.6).
    3. The windows by depth are de Bruijn's: four pentagons, two sizes in the golden ratio, alternating, and a point
       for class 0 (de Bruijn 1981, Indag. Math. 43, 39 and 53, doi 10.1016/1385-7258(81)90016-0).
    4. The layered screen is the vertex set of a Penrose rhombus tiling (Penrose 1974, Bull. Inst. Math. Appl. 10, 266;
       de Bruijn 1981): one edge length, the eight vertex configurations, de Bruijn's pentagrid set.
    5. The hidden coordinate decides the local pattern, each pattern's frequency the area of its region (Baake and
       Grimm, Aperiodic Order vol. 1, Cambridge 2013, doi 10.1017/CBO9781139025256, ch. 7), the frequencies those
       of Mazac 2023 (Acta Cryst. A 79, 399, doi 10.1107/S2053273323004990, Table 1).
    6. The depth read from space-time: Georgi and Glashow's SU(5) (Phys. Rev. Lett. 32, 438 (1974),
       doi 10.1103/PhysRevLett.32.438), its centre Z/5 and the quintality of its representations (Slansky 1981,
       Phys. Rep. 79, 1, doi 10.1016/0370-1573(81)90092-2, the congruence classes).
    7-9. Boyle, Dickens and Flicker 2020 (Phys. Rev. X 10, 011009, doi 10.1103/PhysRevX.10.011009): layers of depth
       related by one inflation, an integer matrix of det +-1 whose largest eigenvalue is a Pisot (PV) unit; the
       quasicrystal self-same under it; coarse-graining by deflation local and lossless.

Run:  PYTHONPATH=src/python python src/python/physics/tests/machine/test_screen_layers.py
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

import numpy as np

from physics.math import alphabet, e8, kind as particles
from physics.observer import dictionary
from physics.math.counts import RANK
from physics.tests.targets import run_module

RADIUS = 13.0            # the patch on the screen, in E8 units (counts below are the patch's)
FIVE = 5


def _L():  # the package under test, imported late so a missing module turns every test red, not the file
    from physics.modem.screen import layers
    return layers


@lru_cache(maxsize=None)
def _patch(toward: tuple[int, int] | None = (0, 1)) -> tuple[tuple[int, ...], ...]:
    return tuple(_L().shown(RADIUS, toward))


# ------------------------------------------------------------------------------------- 1. E8 = A4 x A4 glued by Z/5
def test_e8_is_two_a4s_glued_by_the_classes_one_and_two() -> None:
    """Conway and Sloane ch. 4: E8 = A4 + A4' + glue, index 5: E8 is the union over k of (A4 + k g) + (A4' + m k g'),
    the glue [1, 2]. With A4 = E8 cap V_5 and A4' = E8 cap V_4 (both from the tick), on every holon x of the ball
    |x|^2 <= 6: the class of its V_5 part in A4*/A4 and the class of its V_4 part in A4'*/A4' (each the quintality
    sum_i i <x, alpha_i> mod 5 on the A4 chain) satisfy c5 = m c4 for one m, with m^2 = -1 mod 5 (the discriminant
    forms are opposite: |g|^2 + |g'|^2 = 4/5 + 6/5 = 2), every class pair (c4, m c4) is reached, and the index is 5:
    det A4 det A4' = 5 x 5 = 5^2 det E8."""
    L = _L()
    from physics.modem import screen
    mv, st = screen.a4_basis(), screen.a4_still_basis()
    gram = lambda B: np.array([[e8.inner(a, b) for b in B] for a in B])             # noqa: E731
    assert round(np.linalg.det(gram(mv))) == round(np.linalg.det(gram(st))) == FIVE
    assert round(np.linalg.det(e8.CARTAN)) == 1
    pairs = {(L.chain_class(x, st), L.chain_class(x, mv)) for x in screen.e8_ball(6)}
    ms = {m for m in range(1, FIVE) if all(c5 == m * c4 % FIVE for c4, c5 in pairs)}
    assert len(ms) == 1 and (next(iter(ms)) ** 2 + 1) % FIVE == 0
    assert {c4 for c4, _ in pairs} == set(range(FIVE))


# ------------------------------------------------------------------------------------- 2. the shadow is A4*
def test_the_shadow_of_e8_on_v5_is_the_weight_lattice_a4_star() -> None:
    """Conway and Sloane ch. 4 sec. 6.6: A4* = A4 + four glue classes, spanned by the five weights f_j of SU(5)'s
    fundamental 5, <f_i, f_j> = delta_ij - 1/5, sum f_j = 0. E8's shadow on V_5: the five chronons of the day project
    to exactly these f_j; every P_5 x of the ball has whole Dynkin labels on A4 (so lies in A4*) and is sum_j n_j f_j
    with whole n_j; its class, the depth k = sum_j n_j mod 5, is the quintality on A4's chain up to its sign, and
    all five depths occur: P_5(E8) = A4*."""
    L = _L()
    from physics.modem import screen
    f = L.shadows()
    assert [[L.ip(a, b) for b in f] for a in f] == [[F(int(i == j)) - F(1, FIVE) for j in range(FIVE)] for i in range(FIVE)]
    assert all(sum(v[i] for v in f) == 0 for i in range(RANK))
    mv = screen.a4_basis()
    signs, depths = set(), set()
    for x in screen.e8_ball(4):
        p5 = L.p5(x)
        assert all(L.ip(p5, a).denominator == 1 for a in mv)
        n = L.five_coords(x)
        assert tuple(sum((n[j] * f[j][i] for j in range(FIVE)), F(0)) for i in range(RANK)) == p5
        k = L.depth(x)
        depths.add(k)
        if k:
            signs.add(L.chain_class(x, mv) * pow(k, -1, FIVE) % FIVE)
    assert depths == set(range(FIVE)) and len(signs) == 1 and next(iter(signs)) in (1, FIVE - 1)


# ------------------------------------------------------------------------------------- 3. the windows by depth
def test_the_windows_by_depth_are_de_bruijns_four_pentagons() -> None:
    """de Bruijn 1981: Penrose's vertices are the points n of Z^5 whose shadow lies in the 5-cube's shadow; sliced by
    the height sum n = k, the window of height k is the hidden shadow of the cube's slice, the hull of the sums of k
    unit vectors: for k = 1..4 regular pentagons P, -phi P, phi P, -P (radii in the golden ratio, alternating in
    orientation), at k = 0 a point. On the screen, no radius put in: the window of depth k is the hidden shadow of the
    Delone cell of the coset A4 + k around the origin (the hull of the class's least vectors: 5, 10, 10, 5 of them,
    norms 4/5, 6/5, 6/5, 4/5), a point for k = 0 (the origin is a lattice point). Their hull is the one decagon
    already in the package (modem.screen.quasicrystal.window): the depth-blind shadow of the same cell."""
    L = _L()
    from physics.modem.screen import quasicrystal as holons
    G = L.Golden
    assert [len(L.least_vectors(k)) for k in range(1, FIVE)] == [5, 10, 10, 5]
    assert [L.norm_n(L.least_vectors(k)[0]) for k in range(1, FIVE)] == [F(4, 5), F(6, 5), F(6, 5), F(4, 5)]
    W = {k: L.window(k) for k in range(FIVE)}
    assert len(W[0]) == 1 and W[0][0] == (G(0), G(0))
    assert all(len(W[k]) == FIVE for k in range(1, FIVE))
    phi = G(0, 1)

    def same(P: list, Q: list) -> bool:
        return sorted(map(L.key, P)) == sorted(map(L.key, Q))
    scale = lambda P, s: [(s * x, s * y) for x, y in P]                              # noqa: E731
    assert same(W[4], scale(W[1], G(-1))) and same(W[3], scale(W[2], G(-1)))
    assert same(W[2], scale(W[1], -phi)) and same(W[3], scale(W[1], phi))
    hull = L.hull([v for k in range(1, FIVE) for v in W[k]])
    dec = np.array(holons.window())
    ours = np.array([L.hidden_xy(v) for v in hull])
    assert len(hull) == 2 * FIVE and len(dec) == 2 * FIVE
    assert np.allclose(sorted(np.round(np.linalg.norm(ours, axis=1), 9)), sorted(np.round(np.linalg.norm(dec, axis=1), 9)))
    assert abs(L.area_float(hull) - holons.area(holons.window())) < 1e-9


# ------------------------------------------------------------------------------------- 4. Penrose's vertex set
def _published() -> list:
    """Mazac 2023, Table 1 (totals over the five turns and the inversion), written with phi: 2 - phi = phi^-2,
    2 phi - 3 = phi^-3, 5 - 3 phi = phi^-4, 5 phi - 8 = phi^-5, 13 - 8 phi = phi^-6, 13 phi - 21 = phi^-7,
    (18 - 11 phi)/5 = phi^-5/sqrt5, (47 - 29 phi)/5 = phi^-7/sqrt5."""
    G = _L().Golden
    return sorted([G(2, -1), G(-3, 2), G(5, -3), G(-8, 5), G(13, -8), G(-21, 13), G(F(18, 5), F(-11, 5)),
                   G(F(47, 5), F(-29, 5))])


def test_target_the_layered_screen_is_the_vertex_set_of_a_penrose_tiling() -> None:
    """Penrose 1974, de Bruijn 1981: the vertices of the rhombus tiling, edge a, are joined along ten directions; no two
    are nearer than the thin rhomb's short diagonal a/phi; there are eight vertex configurations. On the screen, depths
    1..4 through their pentagons, taken as the limit from the hidden shadow of one chronon (the windows sit on the
    lattice's own centre, where lattice points lie on their edges: de Bruijn's singular gamma = 0; the ten limits from
    the ten chronon shadows +-u_j are one set up to the tick's turns, tested below): the edges are the five chronons'
    shadows (a = |P_(5,1) chi|), the least distance is a/phi, every vertex has 3 to 7 edges, the eight configurations
    (edge star with the depth, shallow or deep) occur and no other."""
    L = _L()
    pts = _patch()
    a2 = L.screen_norm((1, 0, 0, 0, 0))
    inner = [n for n in pts if L.screen_norm(n) < (RADIUS - 2) ** 2]
    xy = np.array([L.screen_xy(n) for n in pts])
    d = np.linalg.norm(xy[:, None, :] - xy[None, :, :], axis=2) + np.eye(len(pts)) * RADIUS
    i, j = np.unravel_index(np.argmin(d), d.shape)
    least = L.screen_norm(tuple(p - q for p, q in zip(pts[i], pts[j])))
    assert least == a2 / L.Golden(0, 1) ** 2
    conf = Counter(L.configuration(n, set(pts)) for n in inner)
    assert {len(s) for s, _ in conf} == set(range(3, 8))
    assert len(conf) == 8


def test_the_ten_limits_are_one_set_up_to_the_ticks_turns() -> None:
    """The limit toward the shadow of chronon j (or its opposite) is the limit toward chronon 0 turned by the tick
    w^j (and by -1): the shown set at the lattice's own centre is unique up to the screen's own ten-fold turn, so no
    direction is put in."""
    L = _L()
    base = set(_L().shown(8.0, (0, 1)))
    w = L.tick_on_n()
    for j in range(1, FIVE):
        turned = {L.normal(tuple(int(v) for v in np.linalg.matrix_power(w, j) @ n)) for n in base}
        assert turned == set(L.shown(8.0, (j, 1)))
    assert {L.normal(tuple(-v for v in n)) for n in base} == set(L.shown(8.0, (0, -1)))


def test_the_layered_screen_is_de_bruijns_pentagrid_set() -> None:
    """de Bruijn 1981, the pentagrid: with e_j the five unit vectors of the plane at fifths of a turn and gamma in
    R^5, sum gamma = 0, n in Z^5 is a vertex iff some x in the plane has n_j - 1 < <x, e_j> + gamma_j <= n_j for
    every j (the five strips meet). For gamma = t (e_0 - (1, 1, 1, 1, 1)/5), t small (regular), the vertex set equals
    the layered screen's limit toward chronon 0, point for point (n up to the diagonal)."""
    L = _L()
    t = 1e-7
    gamma = t * (np.eye(FIVE)[0] - np.ones(FIVE) / FIVE)
    ang = np.arange(FIVE) * (alphabet.turn() / FIVE)
    e = np.stack([np.cos(ang), np.sin(ang)], axis=1)
    cands = L.candidates(9.0)
    ours = {L.normal(n) for n in L.shown(9.0, (0, 1))}

    def strips_meet(n: tuple[int, ...]) -> bool:
        poly = [(-1e3, -1e3), (1e3, -1e3), (1e3, 1e3), (-1e3, 1e3)]
        for j in range(FIVE):
            for nv, lo in ((e[j], n[j] - 1 - gamma[j]), (-e[j], -(n[j] - gamma[j]))):
                poly = _clip(poly, nv, lo)
                if len(poly) < 3:
                    return False
        return True
    theirs = {L.normal(n) for n in cands if sum(n) % FIVE and strips_meet(L.lift(n))}
    assert theirs == ours


def _clip(poly: list, nv: np.ndarray, lo: float) -> list:
    """the polygon cut by the half plane <x, nv> >= lo"""
    out = []
    for i in range(len(poly)):
        p, q = np.array(poly[i - 1]), np.array(poly[i])
        fp, fq = p @ nv - lo, q @ nv - lo
        if fq >= 0:
            if fp < 0:
                out.append(tuple(p + (q - p) * fp / (fp - fq)))
            out.append(tuple(q))
        elif fp >= 0:
            out.append(tuple(p + (q - p) * fp / (fp - fq)))
    return out


# ------------------------------------------------------------------------------------- 5. depth decides the pattern
def test_the_hidden_coordinate_decides_the_local_pattern_and_its_frequency() -> None:
    """Baake and Grimm ch. 7: in a cut-and-project set the local pattern of a point is a function of its hidden
    coordinate; the window splits into finitely many regions, one per pattern, and a pattern's frequency is its
    region's share of the window's area. The owner's sentence, 'you see different things at different depths', as a
    target: the depth k picks the window, the place in it the pattern. Exact in Q(phi): the eight configurations'
    shares are Mazac 2023's Table 1 (tau^-2, ..., phi^-7/sqrt5); pointwise on the patch every vertex's configuration is
    the one its hidden coordinate's region carries; the counts on the finite patch (RADIUS = 13, inner R < 11) follow
    the areas within boundary discrepancy < 0.012."""
    L = _L()
    freq = L.frequencies()
    assert sum(freq.values(), L.Golden(0)) == L.Golden(1)
    assert sorted(freq.values()) == _published()
    pts = _patch()
    s = set(pts)
    inner = [n for n in pts if L.screen_norm(n) < (RADIUS - 2) ** 2]
    assert all(L.configuration(n, s) == L.configuration_of_region(n) for n in inner)
    conf = Counter(L.configuration(n, s) for n in inner)
    # tolerance: finite-patch (RADIUS = 13, inner R < 11) boundary discrepancy O(1/R) (~0.009)
    assert all(abs(conf[c] / len(inner) - float(v)) < 0.012 for c, v in freq.items())


# ------------------------------------------------------------------------------------- 6. the depth from space-time
def test_the_depth_read_from_space_time_is_the_hypercharge_mod_five() -> None:
    """Georgi and Glashow 1974: the still roots (A4' in V_4) are SU(5)'s: the gluons, the W and the leptoquarks X.
    Slansky 1981: an SU(5) representation's congruence class (its quintality, the centre Z/5's charge) is
    12 Y mod 5 for hypercharge Y (Q = T3 + Y): 0 the adjoint, 4 the 5bar (d^c, L), 2 the 10 (Q, u^c, e^c). On the 240
    roots: the class of the V_4 part is +- the textbook quintality of the root's name (dictionary.MULTIPLET), the depth is
    6Y mod 5 for the hypercharge the machine reads off the day's bits (dictionary.reading), and the tick keeps the depth
    (w moves a holon in its layer: it turns the five chronons among themselves)."""
    L = _L()
    from physics.modem import screen
    still = {dictionary.name(particles.particle(r)) for r in screen.still_roots()}
    assert still == {"gluon", "W", "X"}
    st = screen.a4_still_basis()
    w = L.tick()
    signs = set()
    for r in e8.ROOTS:
        y_text = dictionary.MULTIPLET[dictionary.name(particles.particle(r))].hypercharge[0]
        n = int(12 * y_text) % FIVE
        c4 = L.chain_class(r, st)
        if n:
            signs.add(c4 * pow(n, -1, FIVE) % FIVE)
        else:
            assert c4 == 0
        y = dictionary.reading(r).hypercharge
        assert (6 * y).denominator == 1 and L.depth(r) == int(6 * y) % FIVE
        assert L.depth(tuple(int(v) for v in w @ np.array(r))) == L.depth(r)
    assert len(signs) == 1 and next(iter(signs)) in (1, FIVE - 1)


# ------------------------------------------------------------------------------------- 7-9. inflation (BDF 2020)
def test_the_inflation_between_layers_is_the_ticks_sigma_a_pisot_unit() -> None:
    """Boyle, Dickens and Flicker 2020: the layers of depth are related by an inflation, an integer matrix of det +-1
    whose largest eigenvalue is a Pisot-Vijayaraghavan unit (Penrose: phi). Found in E8, not added: Sigma = I + w + w^-1
    (modem.screen.sigma_matrix, the tick's one-step symmetric sum) on A4*: in the coordinates n_j it is
    n_j -> n_(j-1) + n_j + n_(j+1), whole, det +-1 on A4*, characteristic polynomial (x^2 - x - 1)^2; it stretches the
    screen by phi and the hidden plane by -1/phi (|-1/phi| < 1: PV); and it carries depth k to 3k, a four-cycle of
    the layers 1 -> 3 -> 4 -> 2 -> 1."""
    L = _L()
    S = L.inflation()                                     # 5 x 5 on n, from the package's Sigma
    assert S.dtype.kind == 'i'
    shift = np.roll(np.eye(FIVE, dtype=int), 1, axis=0)
    assert (S == np.eye(FIVE, dtype=int) + shift + shift.T).all()
    B = S[:4, :4] - S[4, :4][None, :]                     # on A4* in the basis f_0..f_3 (f_4 = -sum)
    assert round(np.linalg.det(B)) in (1, -1)
    assert np.allclose(np.poly(B), np.polymul([1, -1, -1], [1, -1, -1]))
    ev = sorted(abs(np.linalg.eigvals(B)))
    phi = float(L.Golden(0, 1))
    assert np.allclose(ev, [1 / phi, 1 / phi, phi, phi])
    for n in _patch()[:50]:
        m = L.inflate(n)
        assert np.allclose(L.screen_xy(m), phi * np.array(L.screen_xy(n)))
        assert np.allclose(L.hidden_xy(L.hidden_n(m)), -np.array(L.hidden_xy(L.hidden_n(n))) / phi)
        assert sum(m) % FIVE == 3 * sum(n) % FIVE


def test_the_layered_screen_is_self_same_under_the_inflation() -> None:
    """Boyle, Dickens and Flicker 2020: the quasicrystal is self-same under its inflation, the window carried into
    itself by the Galois-conjugate scaling. Here: -W_(2k)/phi lies in W_k for every depth (equal for k = 1, 4), so
    Sigma carries the shown set into itself: the closed set into itself, the limit toward a chronon's shadow into the
    limit toward its opposite (Sigma turns the hidden plane by a half turn); and on the finite patch (RADIUS = 13) the
    images are 1/phi^2 of the shown points (Penrose's vertex count per inflation, BDF's phi^2) within boundary
    discrepancy < 0.012."""
    L = _L()
    G = L.Golden
    for k in range(1, FIVE):
        small = [(x / G(0, -1), y / G(0, -1)) for x, y in L.window(2 * k % FIVE)]
        assert all(L.in_polygon(v, L.window(k)) for v in small)
    closed = set(L.shown(RADIUS, None))
    assert {m for m in (L.normal(L.inflate(n)) for n in closed) if L.screen_norm(m) < RADIUS ** 2} <= closed
    fine = set(_patch((0, -1)))
    imgs = {m for m in (L.normal(L.inflate(n)) for n in _patch((0, 1))) if L.screen_norm(m) < RADIUS ** 2}
    assert imgs <= fine
    # tolerance: finite-patch (RADIUS = 13) boundary discrepancy O(1/R) (~0.003)
    assert abs(len(imgs) / len(fine) - 1 / float(G(0, 1)) ** 2) < 0.012


def test_deflation_is_local_and_lossless() -> None:
    """Boyle, Dickens and Flicker 2020 (the quasi-MERA): coarse-graining a quasicrystal by deflation keeps everything,
    unlike a periodic lattice. Here, fine = the shown set, coarse = its part Sigma(shown) (the test above): (a) which
    fine points are coarse is read off each point's own neighbours within one edge a: local; (b) every fine point
    lies within phi a (one coarse edge) of a coarse point, and the fine points there are a function of the coarse
    points within two coarse edges: lossless."""
    L = _L()
    fine = list(_patch((0, -1)))
    coarse = {m for m in (L.normal(L.inflate(n)) for n in _patch((0, 1))) if L.screen_norm(m) < RADIUS ** 2}
    a = float(L.screen_norm((1, 0, 0, 0, 0))) ** 0.5
    big = float(L.Golden(0, 1)) * a
    xy = {n: np.array(L.screen_xy(n)) for n in fine}
    inner = [n for n in fine if np.linalg.norm(xy[n]) < RADIUS - 2 * a]
    seen: dict = {}
    for n, key in zip(inner, L.neighbourhoods(inner, fine, a)):
        assert seen.setdefault(key, n in coarse) == (n in coarse)
    middle = [n for n in fine if np.linalg.norm(xy[n]) < RADIUS - 4 * big]
    near = L.neighbourhoods(middle, sorted(coarse), big)
    assert all(near_n or n in coarse for n, near_n in zip(middle, near))
    ys = [c for c in coarse if np.linalg.norm(xy[c]) < RADIUS - 3 * big]
    read: dict = {}
    for key, got in zip(L.neighbourhoods(ys, sorted(coarse), 2 * big), L.neighbourhoods(ys, fine, big)):
        assert read.setdefault(key, got) == got


def test_the_edges_and_rhombi_of_the_layered_screen() -> None:
    """Penrose 1974, de Bruijn 1981: the tiling's edges join vertices one chronon shadow apart, so an edge steps the
    depth by one (k -> k + 1 along +f_j); its tiles are rhombi of two kinds, thick and thin, areas and numbers both
    in the ratio phi. Here layers.edges and layers.rhombi list them for a patch: every edge has length a, joins
    depths k and k + 1 and no edge touches depth 0; every interior vertex has 3 to 7 edges; a rhombus is n, n + f_i,
    n + f_i + f_j, n + f_j, all shown; two areas a^2 sin 72 and a^2 sin 36 (ratio phi), thick to thin phi to 1; vertices - edges + tiles = 1 (a disc); and
    in the middle of the patch every edge lies on exactly two rhombi."""
    L = _L()
    pts = _patch()
    E = L.edges(pts)
    a2 = L.screen_norm((1, 0, 0, 0, 0))
    assert len(E) == len(set(E)) and all(i != k for i, _, k in E)
    deg: Counter = Counter()
    for i, j, k in E:
        d = tuple(q - p for p, q in zip(pts[i], pts[k]))
        assert L.normal(d) == L.normal(tuple(int(t == j) for t in range(FIVE)))
        assert L.screen_norm(d) == a2
        assert L.depth_n(pts[k]) == (L.depth_n(pts[i]) + 1) % FIVE and L.depth_n(pts[i]) != 0 != L.depth_n(pts[k])
        deg[i] += 1
        deg[k] += 1
    inner = [i for i, n in enumerate(pts) if L.screen_norm(n) < (RADIUS - 2) ** 2]
    assert {deg[i] for i in inner} == set(range(3, 8))
    R = L.rhombi(pts)
    xy = np.array([L.screen_xy(n) for n in pts])
    phi = float(L.Golden(0, 1))
    a = float(a2)
    areas = []
    on: Counter = Counter()
    for q in R:
        assert len(set(q)) == 4
        p = xy[list(q)]
        assert np.allclose(p[0] + p[2], p[1] + p[3])
        e1, e2 = p[1] - p[0], p[3] - p[0]
        assert np.isclose(e1 @ e1, a) and np.isclose(e2 @ e2, a)
        areas.append(abs(e1[0] * e2[1] - e1[1] * e2[0]))
        for s in range(4):
            on[frozenset((q[s], q[(s + 1) % 4]))] += 1
    kinds = sorted({round(v, 9) for v in areas})
    assert len(kinds) == 2 and np.isclose(kinds[1] / kinds[0], phi)
    thick = sum(1 for v in areas if v > (kinds[0] + kinds[1]) / 2)
    assert abs(thick / (len(areas) - thick) - phi) < 0.08     # a round patch of radius 13: the rim counts
    assert len(pts) - len(E) + len(R) == 1                    # Euler: the rhombi tile the patch, no hole, no overlap
    middle = set(inner)
    assert all(on[frozenset((i, k))] == 2 for i, _, k in E if i in middle and k in middle)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
