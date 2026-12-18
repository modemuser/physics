"""The icosahedral honeycomb {3,5,3} in E10's lattice (run 2734, CRY-NEW-530).

Run 2730 (physics.math.e8.bulk) found that [3,5,3], the group of the {3,5,3} honeycomb of hyperbolic space (icosahedral
cells, three around each edge), has a Gram form over Q(sqrt5) of signature (3, 1) whose Galois conjugate is (4, 0):
restricted to Q, (7, 1) in eight dimensions, which no storey has. Here a (7, 1) sublattice of E10's lattice is looked
for.

The targets, each with its source:
    1. Conway and Sloane, SPLAG ch. 16; Serre, A Course in Arithmetic ch. V: an even unimodular lattice of indefinite
       signature (p, q) exists iff p - q = 0 mod 8 and is unique: II_(9,1) = E8 + U. E10's root lattice (the Cartan
       matrix of T(2,3,7)) is it; W(E10) acts on it. The icosians (Conway and Sloane ch. 8; math.e8.icosian): H4's
       Z[phi]-lattice with the weight Tr((4 + 2 phi)/5 S(x y*)) is E8.
    2. Nikulin 1980, Math. USSR Izv. 14, 103-167, doi 10.1070/IM1980v014n01ABEH001060 (checked at Crossref), Cor.
       1.12.3: an even lattice (t+, t-, q) embeds primitively in an even unimodular lattice (l+, l-) if l+ - l- = 0
       mod 8, l+ >= t+, l- >= t-, l+ + l- - t+ - t- > l(A_q). Milgram's formula: sum_x exp(pi i q(x)) =
       |A|^(1/2) exp(2 pi i sign/8).
    3. Vinberg 1972, Math. USSR Sb. 16, 17-35, doi 10.1070/SM1972v016n01ABEH001346: the reflection group of II_(9,1)
       has the diagram E10 and is of index 2 in O(II_(9,1)) (O+ = W(E10)).
    4. Boyle, Dickens and Flicker, Phys. Rev. X 10, 011009 (2020) sec. VIII; Nemeth 2017: the {3,5,3} boundary
       quasicrystal grows by phi^8 a layer; run 2729 (CRY-NEW-525): the layered screen is Penrose's vertex set,
       inflated by Sigma with unit phi.

Run:  PYTHONPATH=src/python python -m physics.tests.math.e8.test_honeycomb_in_e10

Since 18 Dec (math reads nothing of physics, tests/test_sides.py) the tests of this chapter that read the modem stand in
tests/modem/test_honeycomb_in_e10_modem.py; here stays what is math alone.
"""
from __future__ import annotations

import sys
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.math.e8 import honeycomb as H
from physics.math.e8 import en
from physics.tests.targets import run_module


HONEYCOMB = (3, 5, 3)


H4 = (3, 3, 5)


def _gram(M: np.ndarray, G: np.ndarray) -> np.ndarray:
    return M.T @ G @ M


# ------------------------------------------------------------------------------ 1. E10's lattice; the icosian weight

def test_e10s_lattice_is_the_even_unimodular_lorentzian_lattice_e8_plus_u() -> None:
    """Target (SPLAG ch. 16; Serre ch. V): E10's root lattice is even, unimodular, of signature (9, 1): II_(9,1). It
    splits as E8 + U explicitly: a_1..a_8 (E8) and U = span(delta, a_10), delta = theta + a_9 E9's null root, Gram
    [[0, -1], [-1, 2]] (even, det -1, a hyperbolic plane), by a unimodular change of basis."""
    C = np.array(en.cartan(10), dtype=np.int64)
    assert H.det(C) == -1 and H.is_even(C) and H.signature(C) == (9, 1, 0)
    B = H.e8_plus_u_basis()
    assert abs(H.det(B)) == 1
    G = _gram(B, C)
    assert (G[:8, :8] == np.array(en.cartan(8))).all() and (G[:8, 8:] == 0).all()
    assert G[8:, 8:].tolist() == [[0, -1], [-1, 2]]


def test_e10s_reflections_are_automorphisms_of_its_lattice() -> None:
    """Fact: each simple reflection s_i x = x - (x . a_i) a_i of E10 is an integer matrix keeping the Gram matrix, an
    involution: W(E10) is in O(II_(9,1))."""
    C = np.array(en.cartan(10), dtype=np.int64)
    for i in range(10):
        S = H.e10_reflection(i)
        assert (_gram(S, C) == C).all() and (S @ S == np.eye(10, dtype=np.int64)).all()


def test_the_icosian_weight_restricts_h4_to_e8() -> None:
    """Target (SPLAG ch. 8; math.e8.icosian): the weight of the package's icosian form, Tr((4 + 2 phi)/5 S(x y*)) with
    (4 + 2 phi)/5 = 2 phi/sqrt5, read on a Z[phi]-lattice whose Cartan-like matrix A (2 on the diagonal) is 2 S,
    is Tr(phi/sqrt5 A) = a + b for an entry a + b phi. On H4's matrix it gives an even unimodular positive definite
    lattice of rank 8: E8 (unique, SPLAG ch. 16), with 240 vectors of norm 2. Nothing is chosen for [3,5,3] below:
    the same weight."""
    G = H.trace_gram(H4)
    assert H.det(G) == 1 and H.is_even(G) and H.signature(G) == (8, 0, 0)
    assert H.count_norm(G, 2) == 240
    assert H.icosian_weight(Fraction(2), Fraction(0)) == 2 and H.icosian_weight(Fraction(2), Fraction(2)) == 4


# ------------------------------------------------------------------------------ 2. the restricted lattice of [3,5,3]

def test_the_restricted_353_lattice_is_even_of_signature_7_1_and_determinant_minus_11() -> None:
    """Fact computed (Coxeter 1954 for [3,5,3]'s form): A = [[2, -1, 0, 0], [-1, 2, -phi, 0], [0, -phi, 2, -1],
    [0, 0, -1, 2]], det A = 5 - 4 phi, norm N(5 - 4 phi) = -11; the restriction L = (Z[phi]^4, Tr(phi/sqrt5 A)) has
    det N(det A) = -11, is even, of signature (3,1) + (4,0) = (7,1). Multiplication by phi is an integer matrix Phi_L,
    self-adjoint, Phi_L^2 = Phi_L + 1; its phi-eigenspace carries the honeycomb's (3, 1), the other (4, 0)."""
    G = H.trace_gram(HONEYCOMB)
    assert H.golden_det(HONEYCOMB) == (5, -4)
    assert H.det(G) == -11 and H.is_even(G) and H.signature(G) == (7, 1, 0)
    P = H.phi_on_trace_lattice(4)
    assert (G @ P == P.T @ G).all() and (P @ P == P + np.eye(8, dtype=np.int64)).all()
    assert H.eigenspace_signatures(G, P) == {"phi": (3, 1, 0), "-1/phi": (4, 0, 0)}


def test_its_discriminant_form_is_z11_with_a_non_residue() -> None:
    """Target (Milgram's formula): A_L = L*/L = Z/11; q_L(g) = 2u/11 mod 2 with sum_x exp(pi i q(x)) =
    sqrt11 exp(2 pi i (7 - 1)/8) = -i sqrt11, which for 11 = 3 mod 4 needs u a non-residue mod 11."""
    G = H.trace_gram(HONEYCOMB)
    inv, q = H.discriminant_form(G)
    assert inv == (11,)
    u = (q * 11 / 2) % 11
    assert u.denominator == 1 and pow(int(u), 5, 11) == 10                 # Euler's criterion: a non-residue
    gauss = sum(np.exp(1j * alphabet.half_turn() * float(q * k * k)) for k in range(11))
    want = 11 ** 0.5 * np.exp(1j * alphabet.turn() * 6 / 8)
    # tolerance: 1e-9 allows complex float64 np.exp summation rounding across the 11 terms
    assert abs(gauss - want) < 1e-9


def test_nikulins_criterion_holds_and_the_complement_is_the_form_2_1_1_6() -> None:
    """Target (Nikulin 1980, Cor. 1.12.3): (t+, t-) = (7, 1), l(A_L) = 1 into (l+, l-) = (9, 1): 8 = 0 mod 8,
    9 >= 7, 1 >= 1, 10 - 8 = 2 > 1: the embedding exists. Its complement is even, positive, rank 2, det 11, with
    q_K = -q_L: the reduced even binary forms of det 11 are [[2, 1], [1, 6]] alone (class number h(-11) = 1), and its
    discriminant form is -q_L."""
    G = H.trace_gram(HONEYCOMB)
    inv, q = H.discriminant_form(G)
    assert H.nikulin_embeds((7, 1), len(inv), (9, 1))
    forms = H.even_binary_forms(11)
    assert forms == [((2, 1), (1, 6))]
    K = np.array(forms[0], dtype=np.int64)
    invK, qK = H.discriminant_form(K)
    assert invK == (11,) and H.forms_are_opposite(q, qK, 11)


def test_target_the_353_lattice_embeds_primitively_in_e10s_lattice() -> None:
    """Target (Nikulin 1980, the brief): L embeds primitively in II_(9,1) with orthogonal complement of signature
    (2, 0); found explicitly in E10's root lattice: an integer 10 x 8 matrix E (columns: L's basis in E10's simple
    roots) with E^T C10 E = Gram(L), all Smith invariants 1 (primitive), the complement [[2, 1], [1, 6]]."""
    C = np.array(en.cartan(10), dtype=np.int64)
    G = H.trace_gram(HONEYCOMB)
    emb = H.embedding_in_e10(HONEYCOMB)
    E, Kb = emb.lattice, emb.complement
    assert E.shape == (10, 8) and (_gram(E, C) == G).all()
    assert H.smith_invariants(E) == [1] * 8
    assert (E.T @ C @ Kb == 0).all()
    assert H.reduced_binary(_gram(Kb, C)) == ((2, 1), (1, 6))
    assert H.signature(_gram(Kb, C)) == (2, 0, 0)
    assert abs(H.det(np.hstack([E, Kb]))) == 11                        # L + K has index 11 in II_(9,1)


# ------------------------------------------------------------------------------ 3. [3,5,3] inside W(E10)

def test_target_353_acts_on_e10s_hyperbolic_space_inside_w_e10() -> None:
    """Target (the brief; Vinberg 1972: O+(II_(9,1)) = W(E10)): [3,5,3]'s four reflections s_i x = x - B(x, a_i) a_i
    over Z[phi] are integer isometries of L commuting with Phi_L; they satisfy the Coxeter relations of [3,5,3]
    ((s_1 s_2)^5 = 1 and the others); each extends to II_(9,1) (by +-1 on the complement, the sign it has on
    A_L = Z/11), keeps E10's future cone, and is a word in E10's simple reflections, found and multiplied back."""
    C = np.array(en.cartan(10), dtype=np.int64)
    G = H.trace_gram(HONEYCOMB)
    P = H.phi_on_trace_lattice(4)
    S = H.reflections_on_trace_lattice(HONEYCOMB)
    assert len(S) == 4
    for s in S:
        assert (_gram(s, G) == G).all() and (s @ P == P @ s).all() and (s @ s == np.eye(8, dtype=np.int64)).all()
    orders = {(i, j): H.matrix_order(S[i] @ S[j]) for i in range(4) for j in range(i + 1, 4)}
    assert orders == {(0, 1): 3, (1, 2): 5, (2, 3): 3, (0, 2): 2, (0, 3): 2, (1, 3): 2}
    emb = H.embedding_in_e10(HONEYCOMB)
    for s in S:
        X = H.extend_to_e10(s, emb)
        assert (_gram(X, C) == C).all()
        assert (X @ emb.lattice == emb.lattice @ s).all()
        assert H.keeps_future_cone(X)
        word = H.e10_word(X)
        assert (H.word_matrix(word) == X).all(), word


# ------------------------------------------------------------------------------ 4. the boundary against the screen

def test_the_seed_icosahedrons_group_keeps_every_ring() -> None:
    """Fact (BDF sec. IV; Coxeter): vertex completion from one icosahedron commutes with the icosahedron's group
    [3,5] = <s_0, s_1, s_2> (order 120): every ring is kept by it. Ring 1 has 20 face-adjacent (type-3) plus
    12 * (12 - 1 - 5) = 72 vertex-only (type-1) tiles = 92; on B_1's boundary, 30 + 12 * 20 = 270 internal faces
    leave 92 * 20 - 20 - 2 * 270 = 1280 exposed faces and 240 boundary edges on 2 Ring-1 tiles, giving 240 type-4,
    800 type-3, and 3372 type-1 Ring-2 tiles = 4412. The seed group holds rotations of order 5 (s_1 s_2), 3 (s_0 s_1)
    and 2 (s_0 s_2); each fixes an axis through the seed's centre whose two ends on the boundary sphere are centres of
    the pattern: twelve five-fold (D5) points, twenty three-fold, thirty two-fold (the icosahedron's axes)."""
    v_ico, e_ico, f_ico = 12, 30, 20                      # {3,5} icosahedron
    f_vf, e_vf, v_vf = 12, 30, 20                         # {5,3} dodecahedral vertex figure (12 cells/vertex)
    r1_type3 = f_ico                                      # 20 face-adjacent tiles
    r1_type1 = v_ico * (f_vf - 1 - 5)                     # 12 vertices * 6 vertex-only tiles = 72
    r1_total = r1_type3 + r1_type1                        # 92
    internal_r1_faces = e_ico + v_ico * (e_vf - 5 - 5)    # 30 (type-3,type-3) + 12*20 touching 1 seed vertex = 270
    exposed_faces = r1_total * f_ico - f_ico - 2 * internal_r1_faces
    r2_type4 = v_ico * (e_vf - 5 - 5)                     # 240 boundary edges shared by 2 Ring-1 tiles
    r2_type3 = exposed_faces - 2 * r2_type4               # 800 remaining exposed faces
    b1_incidences = r1_type3 * (v_ico - 3) + r1_type1 * (v_ico - 1)
    b1_boundary_verts = b1_incidences - e_ico * 3 - v_ico * (v_vf - 10) * 2
    r2_incidences = f_vf * b1_boundary_verts - b1_incidences
    r2_type1 = r2_incidences - 3 * r2_type3 - 4 * r2_type4
    r2_total = r2_type4 + r2_type3 + r2_type1             # 4412
    rings = H.ring_tiles(HONEYCOMB, layers=2)
    assert [len(r) for r in rings] == [r1_total, r2_total]
    for i in range(3):
        assert H.ring_kept_by(HONEYCOMB, rings, (i,))
    assert H.group_word_order(HONEYCOMB, (1, 2)) == 5
    assert H.group_word_order(HONEYCOMB, (0, 1)) == 3
    assert H.group_word_order(HONEYCOMB, (0, 2)) == 2
    assert H.icosahedral_axes() == {5: 6, 3: 10, 2: 15}                 # axes; each has two ends on the sphere


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
