"""One screen, seen by depth (run 2747, CRY-NEW-542).

The owner, 16 Dec: "There's only one screen ... Do you mean which depth? ... it depends."

What was there: run 2729 (modem.screen.layers, CRY-NEW-525): E8's shadow on the tick's five-fold 4-space V_5 is A4*, five
classes (the depth k = sum n_j mod 5), each with its window W_k in the window plane V_(5,2): pentagons P, -phi P,
phi P, -P and a point; the shown points are Penrose's vertices; depth = 6Y mod 5. Runs 2737 and 2740: the tick w is
(x - 1)(x + 1) Phi_3 Phi_5 on E8, a still line, a -1 line, the clock of three's plane and the clock of five's block
(8 = 1 + 1 + 2 + 4). The package: physics.modem.screen.screen_depth (names nothing).

The targets, each with its source; misses stay expected failures stating the target:
    1. The star map is Galois conjugation: the physical and internal spaces of a cyclotomic model set are the two
       real embeddings of Z[zeta_5], x -> x* the Galois automorphism sqrt5 -> -sqrt5 (de Bruijn 1981, Indag. Math.
       43, 39 and 53, doi 10.1016/1385-7258(81)90016-0; Baake and Grimm, Aperiodic Order vol. 1, CUP 2013,
       doi 10.1017/CBO9781139025256, ch. 7): the two planes are each other's window.
    2. Each depth: a model set's density is dens(L) vol(W) (Baake and Grimm ch. 7); the vertex density of Penrose's
       rhombus tiling of edge a, thick to thin phi : 1 and one vertex a tile (Penrose 1974, Bull. Inst. Math. Appl.
       10, 266; de Bruijn 1981); along an edge the index changes by one (de Bruijn 1981); one family's left-handed
       fields are SU(5)'s 5bar + 10 (Georgi and Glashow 1974, Phys. Rev. Lett. 32, 438, doi 10.1103/PhysRevLett.32.438),
       and E8 > SU(5) x SU(5) is 248 = (24,1) + (1,24) + (10,5) + (5bar,10) + (5,10bar) + (10bar,5bar) (Slansky 1981,
       Phys. Rep. 79, 1, doi 10.1016/0370-1573(81)90092-2).
    3. The whole screen: the crystallographic restriction (a lattice of the plane admits turns of orders 1, 2, 3, 4, 6
       only; Baake and Grimm ch. 3): the three-fold plane is a hexagonal crystal, the five-fold block is not one;
       a lattice glued from sublattices (Conway and Sloane, Sphere Packings, Lattices and Groups, 3rd ed., Springer
       1999, doi 10.1007/978-1-4757-6568-7, ch. 4); one model set in a cut-and-project scheme with internal space
       R^2 x Z/5 as for Penrose's vertex set (Baake and Grimm ch. 7), or a product (the brief's alternative).
    4. Diffraction: a regular model set is pure point diffractive, its Bragg peaks on the Fourier module, the
       amplitude the window's Fourier transform (Baake and Grimm ch. 9); a decagonal quasicrystal's peaks are indexed
       by four whole numbers on five vectors at fifths of a turn, and its Laue class is 10/mmm, ten-fold with mirrors
       in the quasiperiodic plane (Steurer and Deloudi, Crystallography of Quasicrystals, Springer 2009,
       doi 10.1007/978-3-642-01899-2; decagonal Al-Ni-Co: Tsai, Inoue and Masumoto 1989, Mater. Trans. JIM 30, 463,
       doi 10.2320/matertrans1989.30.463); strong peaks related by tau scaling (Levine and Steinhardt 1984, Phys. Rev.
       Lett. 53, 2477, doi 10.1103/PhysRevLett.53.2477); the measured intensities of decagonal Al-Ni-Co (Weber et al.
       2008, Z. Kristallogr. 223, doi 10.1524/zkri.2008.1099: 835 unique reflections), when a table is in physics.data.

Run:  PYTHONPATH=src/python python src/python/physics/tests/modem/screen/test_screen_depth.py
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
from physics.tests.targets import expected_failure, run_module

FIVE = 5
RADIUS = 13.0            # the patch on the screen, E8 units


def _D():  # the package under test, imported late so a missing module turns every test red, not the file
    from physics.modem.screen import screen_depth
    return screen_depth


def _L():
    from physics.modem.screen import layers
    return layers


@lru_cache(maxsize=None)
def _patch(toward: tuple[int, int] | None = (0, 1)) -> tuple[tuple[int, ...], ...]:
    return tuple(_L().shown(RADIUS, toward))


# ------------------------------------------------------------------------------------- 1. the star map
def test_target_the_star_map_is_galois_conjugation() -> None:
    """de Bruijn 1981, Baake and Grimm ch. 7: for Penrose's set the internal coordinate of a point is the Galois
    conjugate of its physical one (sqrt5 -> -sqrt5, zeta -> zeta^2). On the package's planes: the Gram numbers of the
    window plane, <u_0, u_j>, are the conjugates of the screen plane's, <s_0, s_j>, exactly in Q(phi); so on every
    point of the patch the window-plane coordinates (basis u_0, u_1) are the conjugates of the screen coordinates
    (basis s_0, s_1), and |pi_h x|^2 = (|pi_s x|^2)*. A corollary: |pi_s x| = 0 forces |pi_h x| = 0, so the screen
    sees each point of A4* once."""
    D, L = _D(), _L()
    assert [g.conjugate() for g in D.screen_gram()] == list(D.hidden_gram())
    assert D.screen_gram() != D.hidden_gram()
    for n in _patch() + tuple(L.least_vectors(2)):
        assert D.conjugate(D.screen_n(n)) == L.hidden_n(n)
        assert L.screen_norm(n).conjugate() == L.hidden_norm(n)


def test_the_galois_swap_is_an_element_of_e8s_weyl_group() -> None:
    """Gal(Q(zeta_5)/Q) is cyclic of order 4, generated by sigma_2 (zeta -> zeta^2). On the lattice: f_j -> f_(2j), a
    4-cycle of the five chronon shadows. Found in E8, not added: it is whole on E8, keeps E8's form, is the identity on
    V_4, is the product of the reflections in three of E8's mover roots (so lies in W(A4) = S_5 inside W(E8)), has
    order 4, keeps every depth, and carries the screen plane onto the window plane and back
    (S P_(5,1) S^-1 = P_(5,2)); its square f_j -> f_(-j) is a mirror of each plane."""
    D, L = _D(), _L()
    from physics.modem import screen
    S = D.swap_matrix()
    assert S.dtype.kind == "i"
    assert (S.T @ e8.CARTAN @ S == e8.CARTAN).all()
    Sinv = np.round(np.linalg.inv(S)).astype(np.int64)
    assert (S @ Sinv == np.eye(RANK, dtype=np.int64)).all()
    assert e8.matrix_order(S) == 4
    prod = np.eye(RANK, dtype=np.int64)
    rs = D.swap_reflections()
    assert len(rs) == 3 and all(tuple(r) in {tuple(int(v) for v in m) for m in screen.movers()} for r in rs)
    for r in rs:
        prod = prod @ e8.reflection(r)
    assert (prod == S).all()
    PV4 = np.array([[float(v) for v in row] for row in screen.PV4()])
    assert np.allclose(S @ PV4, PV4)
    Pp, Pm = screen.P5_planes()
    assert np.allclose(S @ Pp @ Sinv, Pm) and np.allclose(S @ Pm @ Sinv, Pp)
    for n in _patch()[:200]:
        assert L.depth_n(D.swap_n(n)) == L.depth_n(n)


def test_target_the_two_planes_are_each_others_window() -> None:
    """The roles swapped: the window plane as the screen, the screen shadow of the same Delone cells as the windows.
    The model set it gives (closed windows, within radius 6 on the window plane) is the layered screen moved by
    sigma_2, point for point: one screen, and its depth is the other plane of the same block."""
    D, L = _D(), _L()
    R = 6.0
    swapped = {L.normal(n) for n in D.shown_swapped(R)}
    layered = {L.normal(n) for n in L.shown(R + 1.0, None)}
    moved = {D.swap_n(n) for n in layered}
    moved = {n for n in moved if float(L.hidden_norm(n)) <= R * R - 1e-9}
    assert len(swapped) > 200 and swapped == moved


# ------------------------------------------------------------------------------------- 2. each depth
def test_target_each_depths_density_is_its_windows_area() -> None:
    """Baake and Grimm ch. 7: dens = dens(L) vol(W). Depth k: area(W_k)/covol(A4), covol(A4) = sqrt5. The shares, exact:
    1/(2 sqrt5 phi) for the shallow depths 1, 4 and phi/(2 sqrt5) for the deep 2, 3 (deep = phi^2 shallow); the counts
    on the patch follow (within 0.012), and the patch's density is the sum."""
    D, L = _D(), _L()
    G = L.Golden
    phi = G(0, 1)
    root5 = 2 * phi - 1
    shallow, deep = G(1) / (2 * root5 * phi), phi / (2 * root5)
    assert [D.depth_share(k) for k in range(FIVE)] == [G(0), shallow, deep, deep, shallow]
    assert D.depth_share(2) == phi ** 2 * D.depth_share(1)
    pts = _patch()
    c = Counter(L.depth_n(n) for n in pts)
    assert all(abs(c[k] / len(pts) - float(D.depth_share(k))) < 0.012 for k in range(1, FIVE))
    area = alphabet.half_turn() * RADIUS ** 2
    assert abs(len(pts) / area / D.density() - 1) < 0.02


def test_target_the_density_is_penroses_rhombus_tiling() -> None:
    """Penrose 1974, de Bruijn 1981: the rhombus tiling of edge a has thick (a^2 sin 72 deg) and thin (a^2 sin 36 deg)
    tiles in the ratio phi : 1 and one vertex a tile (Euler, four edges a face), so its vertex density is
    (1 + phi)/(a^2 (phi sin 72 deg + sin 36 deg)). With a the chronon's screen shadow (a^2 = 2/5)."""
    D, L = _D(), _L()
    phi = alphabet.phi()
    a2 = float(L.screen_norm((1, 0, 0, 0, 0)))
    s72, s36 = alphabet.spiral(F(1, 5)).imag, alphabet.spiral(F(1, 10)).imag
    assert abs(D.density() - (1 + phi) / (a2 * (phi * s72 + s36))) < 1e-9


def test_target_an_edge_changes_the_index_by_one() -> None:
    """de Bruijn 1981: along every edge of the tiling the index (the height sum n) changes by one. On the patch: every
    pair at the edge length a differs by +-f_j, its depths by +-1, so depth 1 meets only 2, depth 4 only 3."""
    L = _L()
    pts = _patch()
    a2 = L.screen_norm((1, 0, 0, 0, 0))
    S = set(pts)
    meets = Counter()
    for n in pts:
        for j in range(FIVE):
            for s in (1, -1):
                m = L.normal(tuple(v + s * int(i == j) for i, v in enumerate(n)))
                if m in S:
                    assert L.screen_norm(tuple(p - q for p, q in zip(m, n))) == a2
                    meets[(L.depth_n(n), L.depth_n(m))] += 1
    assert set(meets) == {(1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3)}


def test_target_the_depths_carry_georgi_glashows_multiplets() -> None:
    """Georgi and Glashow 1974: one family's left-handed fields are 5bar = (d^c, L) and 10 = (Q, u^c, e^c); Slansky 1981:
    E8 > SU(5) x SU(5) puts 50 roots in each of (10,5), (5bar,10), (5,10bar), (10bar,5bar) and 40 in the two
    adjoints. On the 240 roots, by the dictionary's names: depth 1 = the 10, depth 2 = the 5bar, depth 3 = the 5,
    depth 4 = the 10bar, depth 0 = the gauge roots (gluon, W, X) and the ring; hands +1 at depths 1, 2 and -1 at 3, 4;
    counts 50, 50, 50, 50 and 40."""
    D = _D()
    want = {0: {"gluon", "W", "X", "ring"}, 1: {"Q", "u^c", "e^c"}, 2: {"L", "d^c"}, 3: {"Lbar", "d"},
            4: {"Qbar", "u", "e"}}
    hand = {1: 1, 2: 1, 3: -1, 4: -1}
    by = D.roots_by_depth()
    assert {k: len(v) for k, v in by.items()} == {0: 40, 1: 50, 2: 50, 3: 50, 4: 50}
    for k, rs in by.items():
        names = {dictionary.name(particles.particle(r)) for r in rs}
        assert names == want[k], (k, names)
        if k:
            assert {dictionary.MULTIPLET[nm].hand for nm in names} == {hand[k]}


# ------------------------------------------------------------------------------------- 3. the whole screen
def test_target_the_three_fold_plane_is_a_hexagonal_crystal() -> None:
    """Baake and Grimm ch. 3 (the crystallographic restriction): a lattice of the plane admits turns of orders 1, 2, 3,
    4, 6 only. The clock of three's plane: E8 cap V_3 is a lattice of rank 2 (det 3, an A2), E8's shadow on it is a
    lattice of rank 2 (discrete: E8 is a crystal there), its reduced Gram is hexagonal (a, a/2; a/2, a), and the tick
    turns it by a third. The clock of five's block: E8's shadow on the screen plane is a module of Z-rank 4 in a plane,
    not a lattice (five-fold is not crystallographic)."""
    D = _D()
    B = D.clock_lattice(3)
    assert B.shape == (RANK, 2) and D.det_exact(D.gram(B)) == 3
    G = D.shadow_gram(3)
    assert len(G) == 2
    a, b, c = (D.reduced_2d(G)[0][0], D.reduced_2d(G)[0][1], D.reduced_2d(G)[1][1])
    assert a == c and 2 * b == a
    w = _L().tick()
    assert (np.linalg.matrix_power(w, 3) @ B == B).all() and not (w @ B == B).all()
    assert D.clock_lattice(5).shape == (RANK, 4)
    S = D.generators_of_module()
    assert np.linalg.matrix_rank(S, tol=1e-9) == 2 and len(D.shadow_basis(5)) == 4


def test_target_the_two_lines_are_one_dimensional_crystals() -> None:
    """The still line ker(w - 1) and the line ker(w + 1): E8 meets each in a lattice of rank 1 (|y|^2 = 30 on the still
    line, |u2|^2 = 2 on the other) and its shadow on each is the dual lattice (1/30 and 1/2): discrete."""
    D = _D()
    assert D.det_exact(D.gram(D.clock_lattice(1))) == 30 and D.det_exact(D.gram(D.clock_lattice(2))) == 2
    assert D.shadow_gram(1) == [[F(1, 30)]] and D.shadow_gram(2) == [[F(1, 2)]]
    for d in CLOCKS_ALL:
        assert D.det_exact(np.array(D.shadow_gram(d), dtype=object)) * D.det_exact(D.gram(D.clock_lattice(d))) == 1


CLOCKS_ALL = (5, 3, 1, 2)


def test_target_the_four_clocks_are_glued_by_a_group_of_order_thirty() -> None:
    """Conway and Sloane ch. 4: a lattice is its sublattices plus glue. E8 over the sum of the four clock lattices
    (dets 5, 3, 30, 2): index sqrt(5 x 3 x 30 x 2) = 30, the glue group cyclic Z/30 = Z/2 x Z/3 x Z/5."""
    D = _D()
    idx, inv = D.clock_glue()
    assert idx == 30
    assert [v for v in inv if v != 1] == [30]


def test_target_the_whole_screen_is_one_model_set() -> None:
    """Baake and Grimm ch. 7: (R^d, H, L) is a cut-and-project scheme when pi_phys is one-to-one on L and pi_int(L) is
    dense in H; Penrose's vertex set is a model set with H = R^2 x Z/5. Here L = E8, R^d = the screen plane + V_4
    (6 dimensions), H = the window plane x Z/5 with the depth as the Z/5 part. (a) pi_phys is one-to-one: a point of
    E8 with no screen part and no V_4 part is nought (by the Galois swap); (b) the depth is a function of the V_4 part
    alone (the glue: depth = m c4 mod 5); (c) the window is the pentagons W_k x {k}; the whole screen is the set of
    x in E8 whose window part lies in W_(depth x), periodic along V_4 with the still roots' lattice A4'."""
    D, L = _D(), _L()
    from physics.modem import screen
    ball = screen.e8_ball(6)
    seen: dict = {}
    for x in ball:
        n = L.five_coords(x)
        if L.screen_norm(n) == L.Golden(0):
            assert all(v == 0 for v in n)
        c4 = L.chain_class(x, screen.a4_still_basis())
        seen.setdefault(c4, set()).add(L.depth_n(n))
    assert all(len(v) == 1 for v in seen.values()) and len(seen) == FIVE
    still = [tuple(int(v) for v in r) for r in screen.still_roots()]
    for x in ball[:300]:
        for r in still[:6]:
            y = tuple(a + b for a, b in zip(x, r))
            assert D.shown_in_e8(y, None) == D.shown_in_e8(x, None)


@expected_failure("the glue Z/5 ties the depth to the V_4 coset: a shown point's screen part with another shown "
                  "point's V_4 part is not in E8 (run 2747)")
def test_target_the_whole_screen_is_a_product() -> None:
    """The brief's alternative: the whole screen is the layered screen times a lattice of V_4: for shown x and y, the
    screen part of x with the V_4 part of y is again a point of E8 (then shown)."""
    D = _D()
    from physics.modem import screen
    from physics.modem.screen import layers
    by: dict = {}
    for x in screen.e8_ball(4):
        if D.shown_in_e8(x, None):
            by.setdefault(layers.depth(x), []).append(x)
    xs = [x for k in sorted(by) for x in by[k][:8]]
    for x in xs:
        for y in xs:
            v = [a + b for a, b in zip(D.v5_part(x), D.v4_part(y))]
            assert all(F(c).denominator == 1 for c in v)


@expected_failure("the tick-invariant forms on the five-fold block are a E8's form + b K (two of them), with signature "
                  "(4, 0), (2, 2) or (0, 4): each of the two Galois planes carries one sign (run 2747)")
def test_target_the_five_fold_block_carries_a_minkowski_form() -> None:
    """Minkowski 1908 (the form of a 4-momentum, E^2 - p^2, signature (1, 3)); run 2744 asks whether the clock of five's
    four Cartan directions are the four links' energy and momentum. As a target on the block: some symmetric form on
    E8 cap V_5 that the tick keeps has signature (1, 3) or (3, 1). Fact checked first: the tick keeps a two-dimensional
    family of forms there (E8's own form and the Galois-twisted one, <x, K y>)."""
    D = _D()
    forms = D.invariant_forms(5)
    assert len(forms) == 2
    found = set()
    for a in range(-4, 5):
        for b in range(-4, 5):
            X = [[a * p + b * q for p, q in zip(r1, r2)] for r1, r2 in zip(forms[0], forms[1])]
            found.add(D.signature(X))
    assert (1, 3) in found or (3, 1) in found


# ------------------------------------------------------------------------------------- 4. diffraction
@lru_cache(maxsize=1)
def _peaks() -> list:
    return _D().peaks(4.0, 1.2)


def test_target_the_peaks_are_the_windows_fourier_transforms() -> None:
    """Baake and Grimm ch. 9: a regular model set is pure point diffractive; the amplitude at q = pi_s(m) is the window's
    Fourier transform at the internal q* = pi_h(m) times dens(L), and nought off the module. Guard: the screen and
    window coordinates are orthonormal (<m, y> = pi_s m . pi_s y + pi_h m . pi_h y). The check on a regular member of
    the layered screen's hull (the windows moved by a generic gamma: no point on an edge; the same intensities, the
    amplitudes times e^(2 pi i <q*, gamma>)), on a Gaussian-tapered patch: the direct sum equals the formula at the
    centre (the density) and at each of the eight brightest non-central peaks (single places, within 5 per cent of the
    central amplitude), and is small at a point off the module."""
    D, L = _D(), _L()
    for n in [(1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (1, 1, 0, -1, 0)]:
        for m in [(1, 0, 0, 0, 0), (0, 0, 2, 1, 0)]:
            exact = float(sum(a * b for a, b in zip(n, m)) - F(sum(n) * sum(m), FIVE))
            assert abs(D.screen_vec(n) @ D.screen_vec(m) + D.hidden_vec(n) @ D.hidden_vec(m) - exact) < 1e-12
    gamma = (0.1713, -0.0931)
    pts = np.array([D.screen_vec(n) for n in D.shown_moved(RADIUS, gamma)])
    width = RADIUS / 3.6
    a0 = D.amplitude((0, 0, 0, 0, 0))
    assert abs(a0 - D.density()) < 1e-9
    assert abs(D.direct_amplitude((0.0, 0.0), pts, width) / a0 - 1) < 0.05
    bright = [n for I, n in _peaks() if any(n)][:8]
    for n in bright:
        q = D.screen_vec(n)
        assert abs(D.direct_amplitude(q, pts, width) - D.amplitude(n, gamma)) < 0.05 * abs(a0), n
    off = D.screen_vec(bright[0]) * 0.5 + np.array([0.137, 0.071])
    assert abs(D.direct_amplitude(off, pts, width)) < 0.05 * abs(a0)


def test_target_the_peaks_sit_on_a_decagonal_module() -> None:
    """Steurer and Deloudi 2009: a decagonal pattern's peaks are indexed by four whole numbers on five reciprocal
    vectors at fifths of a turn (summing to nought), a module of Z-rank 4 closed under multiplication by tau. Here: the
    Fourier module pi_s(A4*) is spanned by the five s_j (equal length, a fifth of a turn apart, sum nought), its
    Z-rank is 4 (the s_j obey one relation only: the Galois swap sends any other to the window plane), and the
    inflation Sigma multiplies every peak position by phi."""
    D, L = _D(), _L()
    S = D.generators_of_module()
    assert np.allclose(S.sum(0), 0)
    r = np.linalg.norm(S, axis=1)
    assert np.allclose(r, r[0])
    ang = np.arctan2(S[:, 1], S[:, 0]) / alphabet.turn() * FIVE
    steps = sorted(np.round((ang - ang[0]) % FIVE, 9))
    assert np.allclose(steps, range(FIVE))
    assert len(D.shadow_basis(5)) == 4
    phi = alphabet.phi()
    for I, n in _peaks():
        assert np.allclose(D.screen_vec(L.inflate(n)), phi * D.screen_vec(n))


def test_target_the_laue_symmetry_is_ten_fold_with_mirrors() -> None:
    """Steurer and Deloudi 2009: decagonal Al-Ni-Co has Laue class 10/mmm; in its quasiperiodic plane the intensities
    are kept by the ten-fold turn and by mirrors (Friedel's I(-q) = I(q) with the five-fold turn makes ten). Here, on the
    module points within the bounds: I(w m) = I(m), I(-m) = I(m), I(mirror m) = I(m)."""
    D = _D()
    for I, n in _peaks():
        for m in (D.turn_n(n), tuple(-v for v in n), D.mirror_n(n)):
            assert abs(D.intensity(m) - I) < 1e-9 * max(1.0, I), (n, m)


def test_target_the_strong_peaks_scale_by_phi() -> None:
    """Levine and Steinhardt 1984, Steurer and Deloudi 2009: the strong reflections of a decagonal (Penrose) pattern lie on
    tau-scaled sequences. Here: the brightest non-central peaks come in rings of ten (the ten-fold turn), and for each of
    the ten brightest non-central peaks q, the peak at phi^2 q (Sigma^2 of it, in the same module) is at least as bright."""
    D, L = _D(), _L()
    top = [(I, n) for I, n in _peaks() if any(n)][:10]
    assert abs(top[0][0] - top[9][0]) < 1e-9 * top[0][0]
    for I, n in top:
        m = L.inflate(L.inflate(n))
        assert D.intensity(m) >= I * (1 - 1e-9)


@expected_failure("no public table of decagonal Al-Ni-Co's measured reflections in physics.data (one search found "
                  "Weber et al. 2008, 835 unique reflections, not as a public table); positions and symmetry are "
                  "tested above (run 2747)")
def test_target_the_intensities_are_decagonal_al_ni_cos() -> None:
    """Weber et al. 2008 (and Steurer and Deloudi 2009): the measured intensities of decagonal Al-Ni-Co's strongest
    reflections in the quasiperiodic plane, against the layered screen's, peak for peak in ratio to the strongest, after
    one scale of length (the quasilattice constant).
    tolerance: 0.1 allows 10% experimental/dynamical-diffraction uncertainty on normalised strong-peak ratios."""
    from physics.data import decagonal_al_ni_co as data      # noqa: F401
    D = _D()
    ours = [I for I, n in _peaks() if any(n)]
    theirs = data.strongest_in_plane()
    assert all(abs(a / ours[0] - b / theirs[0]) < 0.1 for a, b in zip(ours, theirs))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
