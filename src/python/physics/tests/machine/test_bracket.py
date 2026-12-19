"""The meetings from E9's bracket (run 2727).

The owner, 16 Dec: "The raster's meeting rules are put in, but why are they put in? They should come out of the algebra
in E9 ... what we found in the screen is this algebraic raster with 5 rings and 10 rings ... and then we found how to
connect the holons via their edges. And both of those things should pop out from the algebra." And on the screen: "it
is a holographic screen, which fits with the holon picture ... there are ways to show that it is literally holographic."

E9 is affine E8: roots a + n delta. Its bracket (Kac 1990, ch. 7; Frenkel and Kac 1980), on the 248 = 240 + 8 of E8 and
on the levels with the central K:
    [E_(a + m delta), E_(b + n delta)] = eps(a, b) E_(a + b + (m + n) delta)          a + b a root,
                                       = eps(a, -a) H_a t^(m + n) + m delta_(m+n,0) (E_a|E_-a) K     b = -a,
                                       = 0                                               otherwise,
    eps(a, b) = (-1)^(a^T B b), B the upper half of E8's Cartan matrix with ones on the diagonal (bimultiplicative,
    eps(a, a) = (-1)^(|a|^2/2), eps(a, b) eps(b, a) = (-1)^<a, b>).
The package: physics.math.e8.bracket. The raster's meetings (modem.screen.raster: 'fuse', 'light', 'pass', True) are read here,
not edited.

The targets, each with its source (rule 22); misses stay expected failures stating the target:
    1. The algebra is E8's (Kac 1990, Infinite-Dimensional Lie Algebras, CUP, doi 10.1017/CBO9780511626234, sec. 7.8;
       Frenkel and Kac 1980, Invent. Math. 62, 23, doi 10.1007/BF01391662): antisymmetric, Jacobi on every triple,
       dimension 248, roots e8.ROOTS, Killing form 2 h^v (.|.) with h^v = 30, compact real form negative definite.
       The cocycle's class is forced (unique up to a coboundary); a representative is a gauge.
    2. The raster's three meetings are the bracket's three cases (the owner's reading), cell by cell.
    3. The meeting as a step: a unitary built from the bracket, keeping the weight, CPT whole (Lueders 1954, Pauli
       1955); every electron pair at rest annihilates (Dirac 1930).
    4. The central term: the 511 keV line, each light one electron's energy (Dirac 1930; the PDG's m_e).
    5. The rings of five and ten and the edges between holons come out of E9.
    6. The screen is holographic: the level-1 module carries the whole lattice (Frenkel and Kac 1980), its count grows
       by Cardy's formula (Cardy 1986, Nucl. Phys. B 270, 186, doi 10.1016/0550-3213(86)90552-3) with Sugawara's
       c = k dim g/(k + h^v); the area law S <= A/4 ('t Hooft 1993, gr-qc/9310026; Susskind 1995, J. Math. Phys. 36,
       6377, doi 10.1063/1.531249; Bekenstein 1973, Phys. Rev. D 7, 2333, doi 10.1103/PhysRevD.7.2333; Bousso 2002,
       Rev. Mod. Phys. 74, 825, doi 10.1103/RevModPhys.74.825); bulk from boundary, an isometric encoding (Pastawski,
       Yoshida, Harlow and Preskill 2015, JHEP 06, 149, doi 10.1007/JHEP06(2015)149); the part carries the whole,
       recovery from more than one boundary part (Almheiri, Dong and Harlow 2015, JHEP 04, 163,
       doi 10.1007/JHEP04(2015)163); Ryu-Takayanagi, S(A) = least cut / 4 (Ryu and Takayanagi 2006, PRL 96, 181602,
       doi 10.1103/PhysRevLett.96.181602). Already tested elsewhere and not repeated (one target, one test): S = A/4
       of a horizon (tests/observer/spacetime/test_horizons.py, test_jacobson.py) and the Bekenstein bound
       (tests/laws/test_views_of_the_basics.py).

Run:  PYTHONPATH=src/python python src/python/physics/tests/machine/test_bracket.py
"""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction as F

import numpy as np

from physics.math import alphabet, e8
from physics.math.counts import DAY, RANK, ROOT_COUNT
from physics.data import pdg
from physics.math.e8 import bracket as B
from physics.modem.screen import meetings as M
from physics.modem.screen import raster as E
from physics.machine import tick
from physics.math.e8 import orbits
from physics.modem import day_sums
from physics.math.e8 import coxeter
from physics.tests.targets import expected_failure, run_module
from physics.modem.screen import raster_meetings as MP
from physics.observer import dictionary

ROOTS = [e8.Root(r) for r in e8.ROOTS]
ZERO = e8.Root((0,) * RANK)


# ------------------------------------------------------------------------------------------- 1. the algebra is E8's
def test_the_bracket_is_antisymmetric_and_obeys_jacobi_on_every_triple() -> None:
    """Kac 1990 sec. 7.8, Frenkel and Kac 1980: [x, y] = -[y, x] and [x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0 on every
    triple of the 248 basis vectors (exhaustive: every ad x a derivation)."""
    assert B.antisymmetry_defect() == 0
    assert B.jacobi_defect() == 0


def test_the_algebra_has_dimension_248_and_its_roots_are_e8s() -> None:
    """dim = 240 + 8 = 248, and the weights of the Cartan on the root vectors are the package's e8.ROOTS:
    [H_i, E_a] = <alpha_i, a> E_a, [H_i, H_j] = 0."""
    assert B.dimension() == ROOT_COUNT + RANK == 248
    assert B.cartan_weights() == tuple(tuple(r) for r in e8.ROOTS)


def test_the_killing_form_is_2_hv_times_the_root_form_and_the_compact_form_is_negative_definite() -> None:
    """Killing K(x, y) = tr(ad x ad y) = 2 h^v (x|y), (H_i|H_j) = C_ij, (E_a|E_-a) = -1, with h^v = 30, E8's dual Coxeter
    number; the split (Chevalley) real form has signature (128, 120) = (8 + 120, 120); the compact real form spanned by
    i H_j, E_a + E_-a and i (E_a - E_-a) closes under the bracket and its Killing form is negative definite."""
    assert B.dual_coxeter_number() == 30 == DAY
    assert B.split_signature() == (128, 120)
    assert B.compact_form_closes()
    assert B.compact_killing_is_negative_definite()


def test_the_cocycles_class_is_forced_and_its_representative_is_a_gauge() -> None:
    """The cocycle: eps(a, a) = (-1)^(|a|^2/2) and eps(a, b) eps(b, a) = (-1)^<a, b> fix the diagonal and one of each
    off-diagonal pair of B; the other 28 = 8 . 7/2 bits are free: 2^28 bimultiplicative representatives. Any two differ by
    a coboundary f(a + b)/(f(a) f(b)), f(a) = (-1)^(a^T U a), and E_a -> f(a) E_a carries one algebra onto the other:
    the representative is a gauge (Frenkel and Kac 1980; Kac 1990 sec. 7.8), invisible to every rule that reads roots
    only (checked on three random representatives of the 2^28; full enumeration takes > 1 min, and the coboundary is
    linear in the 28 free bits mod 2)."""
    assert B.cocycle_free_bits() == RANK * (RANK - 1) // 2
    rng = np.random.default_rng(2727)
    for _ in range(3):
        other = B.random_cocycle_matrix(rng)
        assert B.cocycle_conditions_hold(other)
        f = B.coboundary(B.cocycle_matrix(), other)
        assert B.rescaled_structure_equals(f, other)


@expected_failure("every sign the cocycle gives a single root, a -> eps(a, x), is even (eps(-a, x) = eps(a, x)); the raster's "
                  "_SIGN is odd (sgn Q, then -sgn ht): it is no shadow of eps, and the cocycle's representative it could "
                  "have been read from is a gauge")
def test_target_the_rasters_sign_table_comes_from_the_cocycle() -> None:
    """The coordinator's reading: the raster's hidden sign table (modem.screen.raster._SIGN, run 2722) is the cocycle's shadow,
    a -> eps(a, x) for some lattice vector x (one per class of Q/2Q)."""
    sign = [int(s) for s in E._SIGN]
    assert any(all(B.cocycle(a, x) == sign[i] for i, a in enumerate(ROOTS)) for x in B.classes_mod_two())


# ------------------------------------------------------------------------------- 2. the meetings from the bracket
def test_the_brackets_three_cases_on_ordered_root_pairs() -> None:
    """For ordered root pairs: a + b a root (<a, b> = -1) on 240 . 56; b = -a on 240; zero on 240 . (126 + 56 + 1)."""
    c = B.case_counts()
    assert c == {'fuse': ROOT_COUNT * 56, 'annihilate': ROOT_COUNT, 'commute': ROOT_COUNT * (126 + 56 + 1)}


def _turn(a: e8.Root, b: e8.Root) -> tuple[e8.Root, e8.Root]:
    u, v = MP.pair_rule(True)(e8.INDEX[a], e8.INDEX[b])
    return ROOTS[u], ROOTS[v]


def _pass(a: e8.Root, b: e8.Root) -> tuple[e8.Root, e8.Root]:
    u, v = MP.pair_rule('pass')(e8.INDEX[a], e8.INDEX[b])
    return ROOTS[u], ROOTS[v]


def _fuse(a: e8.Root, b: e8.Root) -> tuple[e8.Root, e8.Root]:
    """modem.screen.raster 'fuse': <a, b> = -1 and a + b one wave only: one takes the sum, the other is hidden (no weight)."""
    i, j = e8.INDEX[a], e8.INDEX[b]
    if E.PROD[i, j] == -1 and E.PURE[e8.INDEX[a + b]] > 0:
        return a + b, ZERO
    return a, b


def _light(a: e8.Root, b: e8.Root) -> tuple[e8.Root, e8.Root]:
    """modem.screen.raster 'light' on fresh chronons at a tick on which light hops: an opposite pair whose hidden lights are
    opposite and |sigma(h)| + |sigma(a)| = 2 shows its hidden lights (h, -h), h = -_SIGN(a) u2."""
    i = e8.INDEX[a]
    if b == -a and E.SIGMA[i] == 0:
        h = E.U2NEG if E._SIGN[i] > 0 else E.U2POS
        return ROOTS[h], -ROOTS[h]
    return a, b


RULES = {'turn (True)': _turn, 'fuse': _fuse, 'light': _light, 'pass': _pass}
RULE_CASE = {'turn (True)': 'fuse', 'fuse': 'fuse', 'light': 'annihilate', 'pass': 'commute'}


@expected_failure("the raster's rules act on other pairs than their bracket case: 'turn' also exchanges on <a, b> = +1 (13440 "
                  "pairs the bracket commutes) and passes the 240 opposite pairs; 'fuse' acts on 1568 of the 13440 pairs "
                  "with a + b a root (a + b one wave only); 'light' on 126 of the 240 opposite pairs (sigma 0); 'pass' on "
                  "pairs of all three cases (3136 commuting, 3024 fusing, 112 opposite)")
def test_target_the_rasters_rules_act_exactly_where_their_bracket_case_holds() -> None:
    """The owner's reading as a target: each raster rule acts exactly on the pairs of its bracket case, with no put-in:
    fuse and turn where a + b is a root, light where b = -a, and passing where the bracket is zero."""
    for name, rule in RULES.items():
        table = B.agreement(rule)
        assert all((case == RULE_CASE[name]) == acts for (case, acts, _), n in table.items() if n), (name, table)


def test_the_agreement_table_cell_by_cell() -> None:
    """The table (a guard on the package's present rules; counts of ordered root pairs by (bracket case, rule acts,
    the rule's output is a term of the bracket's two-body meeting in one step))."""
    got = {name: dict(B.agreement(rule)) for name, rule in RULES.items()}
    assert got == AGREEMENT_SEEN, got


AGREEMENT_SEEN = {     # (bracket case, the rule acts, its output a one-step term of the bracket's meeting): ordered pairs
    'turn (True)': {('commute', False, None): 30480, ('commute', True, True): 13440, ('fuse', True, False): 13440,
                    ('annihilate', False, None): 240},
    'fuse': {('commute', False, None): 43920, ('fuse', False, None): 11872, ('fuse', True, True): 1568,
             ('annihilate', False, None): 240},
    'light': {('commute', False, None): 43920, ('fuse', False, None): 13440, ('annihilate', False, None): 114,
              ('annihilate', True, False): 126},
    'pass': {('commute', False, None): 40784, ('fuse', False, None): 10416, ('annihilate', False, None): 128,
             ('commute', True, True): 3136, ('fuse', True, True): 3024, ('annihilate', True, True): 112},
}


def test_light_is_reached_in_two_steps_of_the_brackets_meeting() -> None:
    """The light meeting's output (u2, -u2) from an electron pair (e, -e) is no one-step term (sigma(e) = 0, so u2 - e is no
    root) but a two-step one, through another opposite pair: (e, -e) -> (e + c, -e - c) -> (u2, -u2)."""
    u2 = ROOTS[E.U2POS]
    for e in M.electron_roots():
        a = ROOTS[e]
        assert not B.meeting_reaches(a, -a, u2, -u2, depth=1) and B.meeting_reaches(a, -a, u2, -u2, depth=2)


@expected_failure("the turning rule (a, b) -> (-b, -a) on <a, b> = -1 sends the weight a + b to -(a + b); every meeting "
                  "built from the bracket keeps the weight, so no amplitude ever reaches the turn's output")
def test_target_every_raster_rule_is_a_term_of_the_brackets_meeting() -> None:
    """The raster's rules come out of the bracket: for every pair a rule acts on, its output has amplitude in the
    bracket's two-body meeting exp(i theta Omega) for some theta (Omega = sum K^-1 ad (x) ad, the split Casimir)."""
    for name, rule in RULES.items():
        for a in ROOTS:
            for b in ROOTS:
                out = rule(a, b)
                if out != (a, b):
                    assert B.meeting_reaches(a, b, *out), (name, a, b, out)


# -------------------------------------------------------------------------------------- 3. the meeting as a step
def test_the_brackets_meeting_is_unitary_keeps_the_weight_and_is_cpt_whole() -> None:
    """U = exp(i theta Omega) on the pairs of weight nought (240 opposite pairs + 64 Cartan pairs): unitary in the
    Hermitian form -K(theta_c x*, y); it keeps the weight (Omega is a sum of ad (x) ad); it commutes with every lifted
    simple reflection of E9 (the nine n_k, node 0 as theta's) and with C (E_a <-> E_-a, H -> -H); Omega is real, so
    complex conjugation runs U backwards: Theta U Theta^-1 = U^-1 (Lueders 1954, Pauli 1955)."""
    for theta in (0.3, 1.7):
        assert B.meeting_unitarity_defect(theta) < 1e-9
    assert B.meeting_commutes_with_lifted_reflections()
    assert B.meeting_commutes_with_charge_conjugation()
    assert B.meeting_is_real()


def test_the_meetings_spectrum_and_its_period() -> None:
    """Omega on g (x) g = 1 + 248 + 3875 + 27000 + 30380 has eigenvalue (C_2(V) - 2 C_2(g))/2 on each part, C_2 in the
    Killing normalisation (C_2(g) = 1; (lambda, lambda + 2 rho)/60 = 0, 1, 96/60, 124/60, 120/60): -1, -1/2, -1/5, 1/30,
    0. On weight nought their multiplicities 1, 8, 35, 120, 140 (= 304: Sym^2 has 120 + 36, Lambda^2 120 + 28). With one
    full turn of theta a tick, exp(2 pi i t Omega) = 1 first at t = lcm(1, 2, 5, 30) = 30 ticks: one day."""
    spec = B.meeting_spectrum()
    assert spec == {F(-1): 1, F(-1, 2): 8, F(-1, 5): 35, F(1, 30): 120, F(0): 140}
    assert B.meeting_period() == DAY


def test_the_meeting_sends_an_opposite_pair_to_the_cartan_along_its_own_direction() -> None:
    """Omega (E_a (x) E_-a) has its Cartan (x) Cartan part along H_a (x) H_a, for all 240 roots: the direction run 2725's
    meeting K (a, -a) = (Z(H_a), Z(-H_a)) chose by uniqueness, here given by the bracket ([E_-a, E_a] = H_a)."""
    for a in range(ROOT_COUNT):
        part = B.cartan_part_of_meeting(a)
        h = np.array(e8.ROOTS[a], dtype=float)
        assert np.linalg.matrix_rank(part, tol=1e-9) == 1
        assert np.allclose(part / part.flat[np.argmax(np.abs(part))], np.outer(h, h) / np.outer(h, h).flat[np.argmax(np.abs(part))])


@expected_failure("the bracket's meeting leaves an electron pair a share in the other opposite pairs at every theta: the "
                  "largest share in the Cartan pairs over one period is below one")
def test_target_every_electron_pair_annihilates_with_certainty() -> None:
    """Dirac 1930 (Proc. Camb. Phil. Soc. 26, 361): an electron and a positron at rest annihilate; here: for some theta
    the bracket's meeting carries E_e (x) E_-e wholly into the Cartan pairs (two lights), for every electron root."""
    for e in M.electron_roots():
        assert B.best_annihilation(e) > 1 - 1e-6


# --------------------------------------------------------------------------------------------- 4. the central term
def test_the_affine_bracket_obeys_jacobi_with_its_central_term() -> None:
    """Kac 1990 ch. 7: [x t^m, y t^n] = [x, y] t^(m+n) + m delta_(m+n,0) (x|y) K satisfies Jacobi because (.|.) is
    invariant, ([x, y]|z) = (x|[y, z]) on every basis triple (exhaustive); and on sampled triples across levels -2..2."""
    assert B.invariance_defect() == 0
    assert B.affine_jacobi_defect(np.random.default_rng(1), 4000) == 0


def test_the_central_term_appears_exactly_on_opposite_levels() -> None:
    """For every opposite pair on levels m, n in -3..3 (infinite Z cannot be enumerated; the central term is linear in m):
    the central term is m delta_(m+n,0) (E_a|E_-a) = -m when n = -m, nought otherwise; it is odd under exchange of the
    two ([E_-a t^n, E_a t^m] gives +m)."""
    for a in range(ROOT_COUNT):
        for m in range(-3, 4):
            for n in range(-3, 4):
                k = B.central_term(a, m, n)
                assert k == (-m if m + n == 0 else 0)
                assert B.central_term(e8.INDEX[-ROOTS[a]], n, m) == -k


@expected_failure("the central term m delta_(m+n,0) (x|y) K is odd under exchange of the two chronons and depends on their "
                  "levels; two identical lights share an even energy, and the package's light carries 30 against the "
                  "electron's 6 whatever m is")
def test_target_the_central_term_gives_each_light_one_electrons_energy() -> None:
    """Dirac 1930 and the 511 keV line: an electron and a positron at rest on opposite levels annihilate into two lights
    at light's speed, each carrying one electron's rest energy m_e c^2 (the PDG's m_e): E(light)/E(electron) = 1, in the
    package's energy (modem.screen.meetings.energy, the turns a day) plus the central term."""
    me = pdg.mass('S003').value
    for e in M.electron_roots():
        for m in (1, 2, 3):
            light = M.energy(E.U2POS, M.TURNS) + B.central_term(e, m, -m)
            assert light * me == M.energy(e, M.TURNS) * me
            assert B.central_term(e, m, -m) == B.central_term(e8.INDEX[-ROOTS[e]], -m, m)


# ------------------------------------------------------------------------------------------ 5. the rings and edges
def test_the_rings_of_five_and_ten_are_e9s_coxeter_orbits_by_their_clocks() -> None:
    """The owner's raster (the screen, CRY-NEW-56): rings of five and of ten. The tick w (E9's Coxeter element, its
    finite part) splits E8 = V1 + V2 + V3 + V5 (clocks of period 1, 2, 3, 5); a root's ring length is the lcm of the
    periods of the clocks it has a part in. Rings of five: no period-2 or 3 part (6 rings, 30 roots, the five chronons
    of the screen among them); rings of ten: a period-2 and a period-5 part and no period-3 part (4 rings)."""
    w = tick.tick_matrix()
    lengths = Counter(len(r) for r in orbits(tick.tick_matrix()))
    assert lengths[5] == 6 and lengths[10] == 4
    for ring in orbits(tick.tick_matrix()):
        assert len(ring) == B.ring_length_from_clocks(w, ring[0])
    from physics.modem import screen
    five = [e8.Root(c) for c in screen.five_chi()]
    assert any(set(five) == set(map(e8.Root, r)) for r in orbits(tick.tick_matrix()) if len(r) == 5)


def test_the_screens_ten_is_the_five_with_its_opposites_an_orbit_of_minus_the_tick() -> None:
    """The screen's ring of ten (the five chronons shown and their opposites, CRY-NEW-56) is one orbit of -w, the tick
    times E8's central element -1 (the longest element of W(E8), C on the roots): (-w)^5 chi = -chi."""
    from physics.modem import screen
    five = [e8.Root(c) for c in screen.five_chi()]
    orbit = B.orbit(-tick.tick_matrix(), five[0])
    assert set(orbit) == set(five) | {-c for c in five} and len(orbit) == 10


def test_the_edges_join_holons_on_one_shell_by_the_bracket() -> None:
    """Frenkel and Kac 1980: in E9's level-1 module the holons are the points x of E8's lattice (e^x) and the root
    operator E_r's zero mode moves e^x to eps(r, x) e^(x + r) with no oscillator exactly when <r, x> = -1 (x and x + r
    on one shell, |x + r|^2 = |x|^2); for <r, x> >= 0 it vanishes. On the shell of the roots (grade 1) this is the
    bracket: [E_r, E_a] = eps(r, a) E_(r + a). So the edges between holons (modem.screen.quasicrystal: x to x + r) that the
    algebra moves along cleanly are the triangles of CRY-1888."""
    for r in ROOTS:
        for x in ROOTS:
            step = B.edge_step(r, x)
            if r @ x == -1:
                assert step == (B.cocycle(r, x), x + r)
                assert B.bracket_of_roots(r, x) == (B.cocycle(r, x), x + r)
            elif r @ x >= 0:
                assert step is None


def test_the_tick_lifted_to_the_algebra() -> None:
    """The tick lifted to E8's algebra by Tits (each reflection s_k as n_k = exp(ad E_k) exp(ad E_-k) exp(ad E_k), node 0
    by -theta, alpha_0 = delta - theta): an automorphism permuting the root lines along the rings, of order DAY = 30 on the
    algebra; on two of the six rings of five, w^5 E_a = -E_a: in the algebra those two return after ten ticks, the
    other four after five (and four of the six rings of fifteen after thirty)."""
    W = B.tick_lift(tick.order_in_use())
    assert B.is_automorphism(W)
    assert B.order(W) == DAY
    assert B.ring_signs(W, orbits(tick.tick_matrix())) == {(30, 1): 2, (15, -1): 4, (15, 1): 2, (10, 1): 4, (6, 1): 2, (5, -1): 2,
                                              (5, 1): 4, (3, 1): 2, (2, 1): 1}


def test_each_holon_touches_240_others_along_its_chronons() -> None:
    """Conway and Sloane (Sphere Packings, Lattices and Groups, ch. 4.8.1; Viazovska 2017, Ann. Math. 185, 991, for the
    densest packing): E8's kissing number is 240. On the screen (modem.screen.quasicrystal: a holon at every lattice point, its
    chronons the edges to x + r): no lattice vector is shorter than a root, and the vectors of the least norm 2 are
    exactly the 240 roots, so each holon touches exactly 240 others, every touching along one chronon."""
    pts = B.lattice_vectors_up_to(2)
    assert sorted(map(tuple, (p for p in pts if p @ p == 2))) == sorted(map(tuple, ROOTS))
    assert all(p @ p in (0, 2) for p in pts) and sum(1 for p in pts if p @ p == 0) == 1


def _screen_points(radius: float = 4) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """A4 = E8 cap V_5 (modem.screen.a4_basis), every point of norm <= radius^2 + 2 (so every shown point with its
    screen part within radius is listed: the window lies within norm 2): (lattice points, screen parts on V_(5,1),
    shown) with shown = the hidden part on V_(5,2) inside the window (modem.screen.quasicrystal.window)."""
    from physics.modem.screen import quasicrystal as holons
    from physics.modem import screen
    basis = np.array(screen.a4_basis(), dtype=np.int64)
    gram = basis @ e8.CARTAN @ basis.T
    coeffs = np.array(B.lattice_vectors_up_to(radius ** 2 + 2, gram), dtype=np.int64)
    pts = coeffs @ basis
    xy = np.array([screen.project_screen(p) for p in pts])
    hid = np.array([holons.hidden(p) for p in pts])
    win = np.array(holons.window())
    shown = np.array([_inside(h, win) for h in hid])
    return pts, xy, shown


def _inside(p: np.ndarray, poly: np.ndarray) -> bool:
    n = len(poly)
    cross = [(poly[(i + 1) % n, 0] - poly[i, 0]) * (p[1] - poly[i, 1]) - (poly[(i + 1) % n, 1] - poly[i, 1]) * (p[0] - poly[i, 0])
             for i in range(n)]
    return all(c >= -1e-12 for c in cross) or all(c <= 1e-12 for c in cross)


def test_the_shown_holons_have_five_and_tenfold_symmetry_and_no_period() -> None:
    """de Bruijn 1981 (Indag. Math. 43, 39 and 53), Penrose 1974: a cut-and-project of a rank-4 lattice through an
    irrational plane is a quasicrystal: a rotation symmetry no lattice allows and no period. The tick w keeps A4 and turns
    the screen V_(5,1) by a fifth of a turn while keeping the window, so the shown set is carried onto itself (five-fold);
    -1 (E8's central element) keeps it too (ten-fold); and no nonzero A4 vector has a nought hidden part, so no
    translation carries the shown set onto itself (not periodic)."""
    from physics.modem.screen import quasicrystal as holons
    from physics.modem import screen
    pts, xy, shown = _screen_points()
    w = tick.tick_matrix()
    win = np.array(holons.window())
    key = {tuple(p): s for p, s in zip(map(tuple, pts), shown)}
    turns = set()
    for p, q, s in zip(pts, xy, shown):
        wp = w @ p
        if tuple(wp) in key:
            assert key[tuple(wp)] == s                                          # the tick keeps the shown set
            assert key.get(tuple(-p), s) == s                                   # so does -1
            r = np.array(screen.project_screen(wp))
            if np.linalg.norm(q) > 1e-9:
                turns.add(round((np.arctan2(r[1], r[0]) - np.arctan2(q[1], q[0])) / alphabet.turn() % 1, 9))
    assert len(turns) == 1 and min(abs(t - k / 5) for t in turns for k in range(1, 5)) < 1e-9
    assert _inside(np.zeros(2), win)
    hid = np.array([holons.hidden(p) for p in pts if any(p)])
    assert np.linalg.norm(hid, axis=1).min() > 1e-6                              # no period


def test_the_tick_is_a_symmetry_of_e8s_crystal_allowed_in_eight_dimensions() -> None:
    """The crystal: the space is not three-dimensional, and in eight dimensions E8 is a crystal. The crystallographic restriction
    in n dimensions (Hiller 1985, Acta Cryst. A 41, 541, doi 10.1107/S0108767385001180; Koo 2003, Math. Mag. 76, 143,
    doi 10.1080/0025570X.2003.11953170): a lattice has a symmetry of order m iff psi(m) <= n, psi(m) the sum of
    phi(p^k) over m's prime powers, less one when m = 2 mod 4. In the plane the orders 1, 2, 3, 4, 6 alone; order 5
    from n = 4, order 30 from n = 6. E8's lattice is a crystal in eight dimensions and the tick w is one of its
    symmetries: an integer matrix keeping the E8 form, of order 30 = DAY, psi(30) = 6 <= 8; its characteristic
    polynomial is Phi_1 Phi_2 Phi_3 Phi_5 (the clocks of 1, 2, 3, 5), so it spends 1 + 1 + 2 + 4 = 8 dimensions."""
    assert {m for m in range(1, 61) if B.crystallographic_psi(m) <= 2} == {1, 2, 3, 4, 6}
    assert min(n for n in range(1, 9) if B.crystallographic_psi(5) <= n) == 4
    assert B.crystallographic_psi(DAY) == 6 <= RANK
    w = tick.tick_matrix()
    assert w.dtype.kind == 'i' and (w.T @ e8.CARTAN @ w == e8.CARTAN).all()
    assert min(k for k in range(1, DAY + 1) if (np.linalg.matrix_power(w, k) == np.eye(RANK, dtype=int)).all()) == DAY
    cyclo = np.polymul(np.polymul(np.polymul([1, -1], [1, 1]), [1, 1, 1]), [1, 1, 1, 1, 1])
    assert (np.round(np.poly(w)).astype(int) == cyclo).all()


def test_the_ticks_view_on_the_screen_is_a_turn_no_plane_lattice_has() -> None:
    """The view: on the screen plane V_(5,1) the same w is a fifth of a turn (with -1, a tenth), and psi(5) = psi(10)
    = 4 > 2: no lattice of the plane has it, so the shown holons cannot be periodic. The quasicrystal on the screen is the
    shadow of the crystal in eight dimensions (test above); the shown set's symmetry is in the shadow test."""
    from physics.modem import screen
    P = np.array([screen.project_screen(e) for e in np.eye(RANK)]).T          # 2 x 8, V_(5,1) parts of the unit vectors
    w = tick.tick_matrix().astype(float)
    pts = np.array(ROOTS, dtype=float)
    q, r = pts @ P.T, (pts @ w.T) @ P.T
    keep = np.linalg.norm(q, axis=1) > 1e-9
    ang = {round((np.arctan2(b[1], b[0]) - np.arctan2(a[1], a[0])) / alphabet.turn() % 1, 9) for a, b in zip(q[keep], r[keep])}
    assert len(ang) == 1 and any(abs(next(iter(ang)) - F(k, 5)) < 1e-9 for k in (1, 2, 3, 4))
    assert B.crystallographic_psi(5) == B.crystallographic_psi(10) == 4 > 2


def test_e8_on_its_golden_half_is_elser_and_sloanes_quasicrystal() -> None:
    """Elser and Sloane 1987 (J. Phys. A 20, 6161, doi 10.1088/0305-4470/20/18/016): E8 projected to four dimensions
    along its golden structure is a quasicrystal with the 600-cell's symmetry; the 240 roots go to two 600-cells whose
    radii stand in the golden ratio. On the package's icosians (math.e8.icosian, multiplication by phi built from the tick):
    on each Galois half the roots' norms are 120 of (5 + sqrt5)/5 and 120 of (5 - sqrt5)/5, ratio phi^2; each 120 is a
    600-cell (from a vertex: 12 at cos 36 deg, 20 at 60, 12 at 72, 30 at 90, and their opposites). The screen V_(5,1)
    lies in one half (test_icosian): the shown holons are a plane section of Elser and Sloane's quasicrystal's view."""
    from collections import Counter
    from physics.math.e8 import icosian
    from physics.math import alphabet
    phi = alphabet.phi()
    C = np.array(e8.CARTAN, dtype=float)
    R = np.array(ROOTS, dtype=float)
    for P in icosian.galois_halves(tick.applied()):
        X = R @ P.T
        nrm = np.einsum('ij,jk,ik->i', X, C, X)
        big, small = nrm.max(), nrm.min()
        assert np.isclose(big / small, phi ** 2) and np.isclose(nrm, big).sum() == np.isclose(nrm, small).sum() == 120
        for shell in (X[np.isclose(nrm, big)], X[np.isclose(nrm, small)]):
            G = shell @ C @ shell.T / (shell[0] @ C @ shell[0])
            cos = Counter(np.round(G[0], 6))
            want = {1: 1, phi / 2: 12, 0.5: 20, (phi - 1) / 2: 12, 0: 30, -(phi - 1) / 2: 12, -0.5: 20, -phi / 2: 12, -1: 1}
            assert sorted(cos.values()) == sorted(want.values())
            assert all(any(np.isclose(c, k) for k in want) for c in cos)


def _screen_turn() -> np.ndarray:
    """The tick w on the screen plane V_(5,1): the 2 x 2 matrix M with M P = P w on the lattice (P the screen part)."""
    from physics.modem import screen
    P = np.array([screen.project_screen(e) for e in np.eye(RANK)]).T
    return (P @ tick.tick_matrix().astype(float)) @ np.linalg.pinv(P)


def test_the_screens_far_view_is_isotropic_for_tensors_of_rank_two_and_four() -> None:
    """Hermann 1934 (Z. Kristallogr. 89, 32, doi 10.1524/zkri.1934.89.1.32): in a plane a medium with an n-fold axis has
    isotropic tensors of rank r when n > r; so n >= 3 makes conductivity and diffusion (rank 2) isotropic, and n = 5 or
    n >= 7 the elasticity (rank 4). Ding, Yang, Hu and Wang 1993 (Phys. Rev. B 48, 7003, doi 10.1103/PhysRevB.48.7003):
    decagonal quasicrystals are elastically isotropic in their plane. On the screen's own w on V_(5,1): the symmetric
    rank-2 tensors it keeps are the multiples of the unit (one, as for every turn of order >= 3); the elastic ones it keeps
    (C_ijkl = C_jikl = C_klij) are exactly the isotropic two, Lame's lambda and mu; a quarter turn keeps four (C11 =
    C22, C12, C66, C16 = -C26), not isotropic."""
    M = _screen_turn()
    assert np.allclose(M @ M.T, np.eye(2)) and np.allclose(np.linalg.matrix_power(M, 5), np.eye(2))
    assert B.invariant_tensor_dimension(M, 2) == B.isotropic_tensor_dimension(2) == 1
    assert B.invariant_tensor_dimension(M, 4) == B.isotropic_tensor_dimension(4) == 2
    quarter = np.array([[0.0, -1.0], [1.0, 0.0]])
    assert B.invariant_tensor_dimension(quarter, 2) == 1 and B.invariant_tensor_dimension(quarter, 4) == 4


def test_the_shown_holons_have_one_density_the_same_in_every_direction() -> None:
    """Uniform distribution of a cut-and-project set (Baake and Grimm, Aperiodic Order 1, Cambridge 2013, ch. 7; Meyer
    1972): the shown points have the density area(W) / covolume, here holons.area(window) / sqrt5 (A4's covolume, the
    determinant 5 of its Gram matrix), with counts over a disc of radius R equal to density x pi R^2 plus a remainder
    that grows slower than R^2 (on the finite disc R = 12, relative discrepancy < 0.035 and shrinking from R = 3 to
    R = 12); and the same share in every direction (seven sectors, a number the five-fold turn does not divide, each
    holds a seventh within finite-disc sampling < 0.02 at R = 12)."""
    from physics.modem.screen import quasicrystal as holons
    rho = holons.area(holons.window()) / np.sqrt(5)
    pts, xy, shown = _screen_points(12)
    p = xy[shown]
    r = np.linalg.norm(p, axis=1)
    rel = [abs((r <= R).sum() - rho * alphabet.half_turn() * R * R) / (rho * alphabet.half_turn() * R * R) for R in (3, 6, 12)]
    assert rel[-1] < rel[0] and rel[-1] < 0.035  # tolerance: finite-disc R = 12 boundary remainder (O(1/R), ~0.029)
    ang = np.arctan2(p[:, 1], p[:, 0])[r <= 12]
    shares = np.bincount(((ang + alphabet.half_turn()) / alphabet.turn() * 7).astype(int) % 7, minlength=7) / len(ang)
    assert np.abs(shares - 1 / 7).max() < 0.02  # tolerance: finite-disc R = 12 (641 points) 7-sector sampling (~0.009)


def test_the_depth_blind_screen_is_not_penrose_and_the_layered_one_is() -> None:
    """de Bruijn 1981: Penrose's vertices are a cut-and-project with four pentagon windows on four layers. Read through
    one decagon (the depth-blind window, run 2727) the shown holons have edges at three lengths and stars of 3 or 4
    edges; read by depth (run 2729, physics.modem.screen.layers: E8 = A4 + A4' glued by 5, the depth k = 6Y mod 5, one
    pentagon window a depth) they are Penrose's vertex set: the target is reached there,
    tests/machine/test_screen_layers.py::test_target_the_layered_screen_is_the_vertex_set_of_a_penrose_tiling."""
    lengths, degrees, stars = B.screen_patterns(*_screen_points(9))
    assert len(lengths) > 1 and not degrees <= set(range(3, 8))


# ------------------------------------------------------------------------------------------- 6. the holographic screen
def test_the_level_one_module_carries_the_whole_lattice() -> None:
    """Frenkel and Kac 1980 (Kac 1990, Prop. 12.13): E9's basic module L(Lambda_0) is S(oscillators) (x) C[E8 lattice],
    every holon e^x at grade |x|^2/2; its character is Theta_E8 / eta^8, grade by grade 1, 248, 4124, 34752, 213126,
    1057504 (the coefficients of j^(1/3)). The lattice's shells counted on the package's roots: 240 at norm 2, 2160 at
    norm 4 (Theta_E8 = E4, 240 sigma_3(n)); grade 1 is the bracket's algebra."""
    assert B.lattice_shell_counts(2) == (1, ROOT_COUNT, 2160)
    assert B.level_one_dimensions(5) == (1, 248, 4124, 34752, 213126, 1057504)
    assert B.level_one_dimensions(1)[1] == B.dimension()


def test_the_level_one_central_charge_is_the_rank() -> None:
    """Sugawara (Kac 1990 sec. 12.8): c = k dim g / (k + h^v); at E9's level k = 1 with the bracket's dim 248 and
    h^v = 30: c = 248/31 = 8 = the rank, the condition of Frenkel and Kac's construction."""
    assert B.sugawara_central_charge(1) == RANK


def test_the_level_one_states_grow_by_cardys_formula() -> None:
    """Cardy 1986: a modular invariant count with vacuum q^(-c/24) grows as d_n ~ (c/96)^(1/4) n^(-3/4)
    exp(2 pi sqrt(c n/6)) / sqrt 2 ... here (c/24)^(1/4)/(sqrt2 n^(3/4)) exp(4 pi sqrt(c n/24)); with c = 8 the ratio
    of the module's count to it tends to 1 (within 2 per cent at n = 400, closer than at n = 100)."""
    r100, r400 = B.cardy_ratio(100), B.cardy_ratio(400)
    assert abs(r400 - 1) < 0.02 and abs(r400 - 1) < abs(r100 - 1)


def _e8_ball_counts(n_max: int) -> list[tuple[int, int]]:
    """Exact (inside, crossing) for E8 balls |x|^2 <= 2n, n = 1..n_max, via E8 = D8 union (D8 + s) and one fixed root
    r0 = (1, 1, 0..0) (all 240 roots lie in one W(E8) orbit, so each root sees the same <x, r> distribution on |x|^2 = 2k)."""
    m2 = 2 * n_max
    e, o = np.zeros(m2 + 1, dtype=np.int64), np.zeros(m2 + 1, dtype=np.int64)
    for m in range(math.isqrt(m2) + 1):
        (e if m % 2 == 0 else o)[m * m] += 1 if m == 0 else 2
    e6, o6 = np.zeros(m2 + 1, dtype=np.int64), np.zeros(m2 + 1, dtype=np.int64)
    e6[0] = 1
    for _ in range(6):
        e6, o6 = (np.convolve(e6, e)[:m2 + 1] + np.convolve(o6, o)[:m2 + 1],
                  np.convolve(e6, o)[:m2 + 1] + np.convolve(o6, e)[:m2 + 1])

    te, to = np.zeros(n_max + 1, dtype=np.int64), np.zeros(n_max + 1, dtype=np.int64)
    m_bound = math.isqrt(2 * n_max) + 2
    for m in range(-m_bound, m_bound + 1):
        t = ((2 * m + 1) ** 2 - 1) // 8
        if t <= n_max:
            (te if m % 2 == 0 else to)[t] += 1
    he6, ho6 = np.zeros(n_max + 1, dtype=np.int64), np.zeros(n_max + 1, dtype=np.int64)
    he6[0] = 1
    for _ in range(6):
        he6, ho6 = (np.convolve(he6, te)[:n_max + 1] + np.convolve(ho6, to)[:n_max + 1],
                    np.convolve(he6, to)[:n_max + 1] + np.convolve(ho6, te)[:n_max + 1])

    umax = int(math.ceil(2 * math.sqrt(n_max))) + 2
    dist = np.zeros((n_max + 1, 2 * umax + 1), dtype=object)
    dist[:] = 0
    lim = int(math.isqrt(m2)) + 1
    for x1 in range(-lim, lim + 1):
        for x2 in range(-lim, lim + 1):
            n12 = x1 * x1 + x2 * x2
            if n12 > m2:
                continue
            src6 = e6 if (x1 + x2) % 2 == 0 else o6
            u = x1 + x2
            for k in range(n_max + 1):
                rem = 2 * k - n12
                if 0 <= rem <= m2:
                    dist[k, u + umax] += int(src6[rem])
    for m1 in range(-lim - 1, lim + 1):
        for m2_ in range(-lim - 1, lim + 1):
            s = ((2 * m1 + 1) ** 2 + (2 * m2_ + 1) ** 2 - 2) // 8
            if 1 + s > n_max:
                continue
            src6 = he6 if (m1 + m2_) % 2 == 0 else ho6
            u = m1 + m2_ + 1
            for k in range(1 + s, n_max + 1):
                dist[k, u + umax] += int(src6[k - 1 - s])

    out = []
    for n in range(1, n_max + 1):
        inside = int(dist[:n + 1, :].sum())
        crossing = sum(ROOT_COUNT * int(dist[k, max(0, n - k + umax):].sum())
                       for k in range(n + 1) if n - k <= umax)
        out.append((inside, crossing))
    return out


def test_e8_ball_counts_match_bfs_for_small_balls() -> None:
    """Fact (CRY-NEW-524, CRY-NEW-587): exact (inside, crossing) counts for E8 balls |x|^2 <= 2n, n = 1, 2, 3,
    match both the direct BFS ball_counts and the theta-series helper _e8_ball_counts."""
    expected = [(241, 43_920), (2_401, 363_600), (9_121, 1_223_760)]
    got_bfs = [B.ball_counts(n) for n in (1, 2, 3)]
    assert got_bfs == expected
    assert _e8_ball_counts(3) == got_bfs


def _area_bound_today() -> str:
    counts = _e8_ball_counts(160)
    log_dim = math.log(B.dimension())
    i159, c159 = counts[158]
    i160, c160 = counts[159]
    s159, a159 = i159 * log_dim, c159 / 4
    s160, a160 = i160 * log_dim, c160 / 4
    return (f"holds for n = 1..159 (S/(A/4) = {s159 / a159:.6f} at n = 159), then fails from n = 160: "
            f"inside = {i160:,}, crossing = {c160:,}, so S = {s160:,.0f} > A/4 = {a160:,.0f} "
            f"(S/(A/4) = {s160 / a160:.6f}); volume law N ~ n^4 beats area A ~ n^(7/2)")


def _area_scaling_today() -> str:
    log_dim = math.log(B.dimension())
    ratios = [i * log_dim / (c / 4) for i, c in _e8_ball_counts(4)]
    counts = _e8_ball_counts(160)
    r159 = counts[158][0] * log_dim / (counts[158][1] / 4)
    r160 = counts[159][0] * log_dim / (counts[159][1] / 4)
    return (f"a volume law: S/(A/4) grows with the ball, {ratios[0]:.3f}, {ratios[1]:.3f}, {ratios[2]:.3f} for "
            f"n = 1..3 ({ratios[3]:.3f} at 4), as n^(1/2) (holons inside ~ n^4, links crossing ~ n^(7/2)); the "
            f"bound itself first fails at n = 160 (S/(A/4) = {r159:.4f} at n = 159, {r160:.4f} at n = 160)")


@expected_failure(_area_bound_today)
def test_target_the_states_of_a_region_are_bounded_by_its_boundary() -> None:
    """'t Hooft 1993, Susskind 1995, Bekenstein 1973 (Bousso 2002's review): the states of a region are bounded by its
    boundary, S <= A/4 for all n >= 1, A in Planck units (one link crossing the boundary one unit, as
    tests/observer/spacetime/test_jacobson.py reads a quarter per link). On the screen (E8's lattice, links the roots),
    balls |x|^2 <= 2n: the region's states, one of 248 a holon, S = N log 248, against the links that cross its boundary."""
    counts = _e8_ball_counts(160)
    for n in (1, 2, 3):
        assert counts[n - 1] == B.ball_counts(n)
    for inside, crossing in counts:
        assert inside * math.log(B.dimension()) <= crossing / 4


@expected_failure(_area_scaling_today)
def test_target_the_states_of_a_region_scale_with_its_boundary() -> None:
    """'t Hooft 1993, Susskind 1995: the holographic principle, the number of degrees of freedom of a region grows as the
    area of its boundary, not its volume: S/(A/4) does not grow as the ball grows (n = 1..3)."""
    r = [B.ball_counts(n) for n in (1, 2, 3)]
    s = [i * math.log(B.dimension()) / (c / 4) for i, c in r]
    assert s[-1] <= s[0]


def test_the_bracket_encodes_one_leg_isometrically_into_the_other_two() -> None:
    """Pastawski, Yoshida, Harlow and Preskill 2015 build their holographic code from tensors that map a bulk leg
    isometrically onto boundary legs. The bracket's structure constants, in an orthonormal basis of the compact form,
    f_abc / sqrt(C), are such a tensor: sum_bc f_abc f_a'bc = C delta_aa' for every one of its three legs (f is totally
    antisymmetric): one leg is encoded into the other two with no loss, V^dagger V = 1."""
    assert B.leg_isometry_defect() < 1e-9


def test_the_screen_recovers_a_holons_hidden_part() -> None:
    """Bulk from boundary, classically: on the screen (A4 = E8 cap V_5 cut onto V_(5,1), modem.screen) the projection is
    injective on the lattice, and the hidden part in V_(5,2) is a function of the screen's part (its Galois conjugate):
    the screen's data recover the holon."""
    from physics.modem import screen
    five = np.array(screen.five_chi(), dtype=np.int64)
    gens = five[1:] - five[0]                                            # A4 = E8 cap V_5, spanned by chi_k - chi_0
    plus, minus = screen.P5_planes()
    span = range(-3, 4)
    pts = np.array([np.array(c) @ gens for c in np.ndindex(*(len(span),) * 4)]) - 3 * gens.sum(axis=0)
    shown = pts @ plus.T
    hidden = pts @ minus.T
    assert np.abs(pts @ (plus + minus).T - pts).max() < 1e-9                       # A4 lies in V_5 = V_(5,1) + V_(5,2)
    assert len({tuple(p) for p in pts}) == len(pts)
    assert len({tuple(np.round(s, 9)) for s in shown}) == len(pts)                # injective: the screen part decides
    assert len({(tuple(np.round(s, 9)), tuple(np.round(h, 9))) for s, h in zip(shown, hidden)}) == len(pts)


@expected_failure("one bracket node has three legs: a bulk leg is recovered from the two others together and from neither "
                  "alone (the leg left out still carries the adjoint action of the state); a node with more legs, or a "
                  "net of nodes on the screen, is not built")
def test_target_a_bulk_chronon_is_recovered_from_more_than_one_part_of_the_boundary() -> None:
    """Almheiri, Dong and Harlow 2015: bulk locality as quantum error correction, a bulk operator is reconstructed on
    more than one region of the boundary. Here: the bulk leg of the bracket's tensor is recoverable from each of two
    disjoint parts of its boundary legs (the reduced state on the complement does not depend on the bulk state)."""
    assert B.recoverable_from_one_leg()


@expected_failure("the bracket's node is an isometry but not a perfect tensor: with the bulk leg in a state x the boundary "
                  "leg's entropy is that of ad x, whose centraliser (at least the 8 of a Cartan) has no weight, so "
                  "S < log 248 = the least cut of one link")
def test_target_ryu_takayanagi_on_the_holon_node() -> None:
    """Ryu and Takayanagi 2006: the entropy of a boundary part equals the least cut through the bulk that bounds it,
    over 4G (on a tensor net, the least number of links cut, log D each). On one bracket node with its bulk leg in a
    state x: S(one boundary leg) = log 248, one link cut."""
    rng = np.random.default_rng(6)
    for _ in range(3):
        assert abs(B.boundary_leg_entropy(rng.normal(size=B.dimension())) - math.log(B.dimension())) < 1e-6


# ------------------------------------------- 7. what E9 already has, used for the light run's reds (rule 22c)
# Run 2728 (modem.screen.photon, tests/machine/test_light_lead.py) left two reds: lights of more than one energy (Planck 1900)
# and the proton as a body (de Broglie 1924). Their targets are tested there (one target, one test); here each piece of
# E9 tried is pinned as what it gives, read with E = nu (h = 1, nu in turns a tick; Planck 1900, Einstein 1905).

def test_the_algebras_tick_makes_the_electrons_ring_of_five_a_ring_of_ten() -> None:
    """The tick lifted to the algebra (test_the_tick_lifted_to_the_algebra) signs exactly two of the six rings of five:
    the electron's and the positron's (physics.math.kind names). On them w^5 E_e = -E_e, so their modes are the tenths
    (2k + 1)/10 turns a tick, among them 1/2, light's own frequency; the four neutral rings of five have the fifths k/5,
    never 1/2. The sign is forced: the same with node 0 lifted by theta or -theta, with every n_k inverted, and in other
    orders of the nine reflections."""
    from physics.math import kind as particles
    W = B.tick_lift(tick.order_in_use())
    signed = [r for r in orbits(tick.tick_matrix()) if len(r) == 5 and B.ring_signs(W, [r]) == {(5, -1): 1}]
    assert sorted(dictionary.name(particles.particle(e8.Root(r[0]))) for r in signed) == ['e', 'e^c']
    e = M.electron_roots()[0]
    assert B.ring_modes(W, e) == {F(k, 10) for k in (1, 3, 5, 7, 9)}
    neutral = next(r for r in orbits(tick.tick_matrix()) if len(r) == 5 and r not in signed)
    assert B.ring_modes(W, e8.INDEX[e8.Root(neutral[0])]) == {F(k, 5) for k in range(5)}
    assert B.ring_modes(W, E.U2POS) == {F(0), F(1, 2)}
    assert B.ring_signs(B.tick_lift(tick.order_in_use(), node_zero='theta'), orbits(tick.tick_matrix())) == B.ring_signs(W, orbits(tick.tick_matrix()))
    for o in coxeter.all_orders()[::64]:
        assert B.ring_signs(B.tick_lift(o), orbits(tick.tick_matrix(o)))[(5, -1)] == 2


@expected_failure("the electron's ring carries five modes, (2k + 1)/10 turns a tick; one of them is light's 1/2, the others "
                  "are not: the electron is not one frequency, so E = h nu does not give it one rest energy")
def test_target_the_electron_and_its_light_have_one_frequency() -> None:
    """Dirac 1930 and Planck-Einstein (E = h nu, one h): an electron and a positron at rest annihilate into two lights,
    each with the electron's rest energy, so the electron at rest has one frequency, light's (1/2 turn a tick)."""
    W = B.tick_lift(tick.order_in_use())
    for e in M.electron_roots():
        assert B.ring_modes(W, e) == {F(1, 2)}


def test_the_levels_give_a_continuum_of_frequencies_to_bodies_and_none_to_light() -> None:
    """E9's levels, read through the spectral parameter z = e^(2 pi i phi) (a state spread over the levels a + n delta with
    phase phi a level): the tick at z (node 0 lifted with E_-theta t, E_theta t^-1 at t = z) has
    w(z)^DAY E_a = s_a z^(-f(a)) E_a, f(a) = the day sum (the level moves n -> n - f a day, CRY-NEW-2): the levels give every root with a steady part (f != 0) a
    frequency f(a) phi / DAY a tick on top of its ring's, any value as phi runs; light (+-u2, f = 0) and the neutral
    rings keep theirs (0 and 1/2 for light, for every phi). The levels give bodies a continuum, light none."""
    for phi in (F(1, 7), F(2, 9)):
        z = complex(np.exp(alphabet.i() * alphabet.turn() * float(phi)))
        Wz = B.tick_lift_at(tick.order_in_use(), z)
        Wd = np.linalg.matrix_power(Wz, DAY)
        W1 = np.linalg.matrix_power(B.tick_lift(tick.order_in_use()).astype(float), DAY)
        for a in range(ROOT_COUNT):
            f = day_sums.day_sum(ROOTS[a])
            assert abs(Wd[a, a] - W1[a, a] * z ** -f) < 1e-9
        assert B.ring_modes_at(tick.order_in_use(), z, E.U2POS) == {F(0), F(1, 2)}


def test_the_brackets_fusion_holds_no_baryon() -> None:
    """The bracket's fusion case on the package's hadrons (observer.particles.composites): a hadron's quarks become one root when
    the nested bracket of its quark roots is not nought, i.e. the quark roots fuse step by step into a root. No baryon
    does (p, n, Delta++, Omega- have no fusing pair at all; Lambda, Sigma+, Xi0 one, but their sum has norm 4); of the
    mesons pi+ fuses into u2 (light's root, the W) and K0 into a root at rest; the others are opposite pairs or commute."""
    from physics.observer.particles import composites as CP
    fused = {name: B.fuses_to_one_root([e8.Root(p.root) for p in CP.quark_roots(name)]) for name in CP.HADRONS}
    assert {n for n, r in fused.items() if r is not None} == {'pi+', 'K0'}
    assert fused['pi+'] == ROOTS[E.U2POS] and E.SIGMA[e8.INDEX[fused['K0']]] == 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
