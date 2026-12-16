# Run 2734: does the icosahedral honeycomb {3,5,3} live in E10?

Test-driven physics: the targets come first as tests (src/python/physics/tests/e8/test_honeycomb_in_e10.py), seen
red, then the physics goes into the package (a new module physics.e8.honeycomb). No scripts here; the tests are the
run. Record CRY-NEW-530.

Run 2730 (CRY-NEW-526, physics.e8.bulk) left one door open: the group [3,5,3] of the {3,5,3} honeycomb (compact
hyperbolic, icosahedral cells, Gram signature (3,1) over Q(sqrt5), Galois conjugate (4,0)) restricts from Q(sqrt5) to
Q with signature (7,1) in eight dimensions; no storey has that, but a (7,1) sublattice of E10's lattice II_(9,1) was not
looked for.

## Searched first

The coordinator's brief: `registry.py find` and `seen.py` with `353 honeycomb icosahedral E10` and `Lorentzian lattice
embedding II91`, this repository and the private tree. Found: CRY-NEW-526 (run 2730: {3,5,3} rings 92, 4412, 207362,
ratio to phi^8; the (7,1) restriction; the expected failure "[3,5,3] acts on a storey as H4 on E8"), CRY-NEW-525
(run 2729: the layered screen is Penrose's vertex set, Sigma the inflation with unit phi), CRY-1914..1916 (the
complements of E_k in E_n, Lorentzian from n >= 10), CRY-NEW-19, CRY-1413 (E12's indefinite forms). None embeds a
Q(sqrt5)-form's restriction in E10's lattice. New here: the restricted lattice of [3,5,3], its discriminant form, its
primitive embedding in II_(9,1) = E10's root lattice, [3,5,3] inside W(E10), and the boundary pattern against the
screen.

## Tested, and why (the targets, each a test)

1. Published facts: E10's root lattice (Cartan matrix of T(2,3,7)) is even, unimodular, of signature (9,1): it is
   II_(9,1) = E8 + U (Conway and Sloane, SPLAG ch. 16; Serre: one even unimodular lattice of each indefinite
   signature with p - q = 0 mod 8), split explicitly as E8 + span(delta, a_10), delta E9's null root; its reflections
   are integral automorphisms (W(E10) in O(II_(9,1))). Control for the restriction: the icosians' own weight
   (e8.icosian: <x, y> = Tr((4 + 2 phi)/5 S(x y*)), (4 + 2 phi)/5 = 2 phi/sqrt5) applied to H4's Cartan matrix
   gives an even unimodular positive lattice of rank 8: E8. The same weight is then applied to [3,5,3]'s, nothing
   chosen: L = (Z[phi]^4, Tr(phi/sqrt5 x^T A y)), A the Cartan-like matrix of [3,5,3] (2 on the diagonal, -1, -phi,
   -1 off it).
2. Nikulin 1980 (Math. USSR Izv. 14, 103-167, doi 10.1070/IM1980v014n01ABEH001060, checked at Crossref), Cor. 1.12.3:
   an even lattice of signature (t+, t-) and discriminant form q embeds primitively in an even unimodular lattice of
   signature (l+, l-) if l+ - l- = 0 mod 8, l+ >= t+, l- >= t-, and l+ + l- - t+ - t- > l(A_q). Target: L embeds
   primitively in II_(9,1) with orthogonal complement of signature (2,0); the embedding found explicitly in E10's
   root lattice (gluing L + K along A_L = -A_K, then an explicit isometry onto E10's lattice).
3. Target: [3,5,3] acts on E10's hyperbolic space through L: its four reflections are integral isometries of L,
   extend to II_(9,1), keep the future cone, so lie in W(E10) (Vinberg 1972, Math. USSR Sb. 16, 17, doi
   10.1070/SM1972v016n01ABEH001346: II_(9,1)'s reflection group has the E10 diagram; O+(II_(9,1)) = W(E10)), each
   written as a word in E10's ten simple reflections. Its H^3 is a totally geodesic slice of E10's H^9.
4. Target: the boundary quasicrystal of {3,5,3} is run 2729's layered screen (Penrose). The comparable invariants:
   the local point symmetries (the seed icosahedron's group [3,5] keeps every ring of vertex completion, so the
   boundary pattern has twelve five-fold (D5) points, twenty three-fold, thirty two-fold), against the screen's: a
   turn maps the screen's module (sum n_j s_j, coordinates in Q(phi)) into itself only if sin^2(turn/m) det g is a
   square in Q(phi), g the screen's Gram. And the inflation: phi^8 (rings, Nemeth) against Sigma (phi in length,
   phi^2 in count).

## Predictions (written before any computation of this run)

1. E10: det -1, even, signature (9,1); E8 + U with U = span(delta, a_10), Gram [[0, -1], [-1, 2]]; reflections
   integral. H4 control: det of H4's matrix 5 - 3 phi, norm 1: the restriction has det 1, even, positive: E8.
2. L: Gram in the basis (e_i, phi e_i) has entries Tr(phi/sqrt5 (a + b phi)) = a + b; even (the e_i have norm 2,
   the phi e_i norm 4, since 2 phi^2 = 2 + 2 phi; slip while writing: first written 6, corrected before any
   computation); det A = 5 - 4 phi, N(5 - 4 phi)
   = 25 - 20 - 16 = -11; so det L = -11, signature (7,1), A_L = Z/11. Milgram's formula fixes its class: the Gauss
   sum must be sqrt11 e^(2 pi i 6/8) = -i sqrt11, and for q(g) = 2u/11 the sum is (u/11) i sqrt11 (11 = 3 mod 4),
   so u is a non-residue mod 11: q_L(g) in {4, 12, 14, 16, 20}/11 mod 2.
   Nikulin: 10 - 8 = 2 > l(A_L) = 1, (9 - 1) = 0 mod 8, 9 >= 7, 1 >= 1: the embedding exists. Its complement K: even,
   positive, rank 2, det 11, q_K = -q_L; the only such binary form is [[2, 1], [1, 6]] (class number h(-11) = 1),
   whose q values 2/11, 6/11 are residues times 2: -q_L, as needed. The glued lattice is even unimodular (9,1), and an
   explicit isometry onto E10's lattice exists (uniqueness); I expect to find it by an isotropic vector of L, its
   hyperbolic partner, the E8 left over (240 roots, a simple system, E8's Cartan matrix).
3. The reflections s_i(x) = x - B(x, a_i) a_i over Z[phi] are Z-linear on L, integral, Gram-preserving; on A_L = Z/11
   each acts by +-1 (O(q_L) = {+-1}); extended by the same sign on K they are integral on the glue; they keep the
   future cone (a reflection in a space-like vector of the real part, or of the positive conjugate part) and so lie
   in W(E10); words found by reflecting a chamber point back. Expect all four to hold; word lengths unknown (guess:
   tens of letters).
4. The {3,5,3} boundary pattern is NOT Penrose's vertex set: the seed's [3,5] (order 120, holding elements of order 3)
   keeps every ring, so the boundary has exact three-fold centres; the screen's module admits the fifth turn
   (sin^2(turn/5) = (2 + phi)/4) but not the third (sin^2 = 3/4): 3 det g not a square in Q(phi) because its norm is
   not a rational square. So the target "the boundary quasicrystal is the layered screen" stays an EXPECTED FAILURE,
   blocked by the third turn (a local invariant of the pattern, not of the lattice). What they share: Q(sqrt5), D5
   points, and the inflation: one layer multiplies the count by phi^8 = (phi^2)^4, Sigma's count factor phi^2 to the
   fourth: one layer is Sigma^4 in count (phi^4 in length), not Sigma^8. The brief's "phi^8 = Sigma^8" holds for the
   eigenvalue (lambda(Sigma)^8 = phi^8) and I predict it fails as a statement on counts (Sigma^8 multiplies counts by
   phi^16).

## Red first

The tests were written first (tests/e8/test_honeycomb_in_e10.py) and run against an empty physics.e8.honeycomb:
12 FAIL (every target and fact that needs the module) and 2 xfail (the two expected failures, red on the missing
module before any physics was written).

## Results (computed; exact: integers, Z[phi] and sympy rationals throughout, floats only for signatures)

All 14 tests: 12 ok, 2 expected failures. Modules: physics.e8.honeycomb (the lattices, the embedding, the words, the
rings' symmetry), physics.modem.screen_turns (the screen's side: its turns, Sigma on its plane; on the modem side,
since e8 may not read the modem).

1. E10's root lattice: det -1, even, signature (9, 1) = II_(9,1). The basis (a_1..a_8, delta, a_10), delta the null
   root of E9 with coefficient 1 on a_9 (delta = theta + a_9, read off E9's Cartan matrix's kernel), is unimodular and
   splits E10 = E8 + U, U = [[0, -1], [-1, 2]]. The ten simple reflections are integral involutions keeping C10.
   Control: the icosian weight Tr((4 + 2 phi)/5 S) = Tr(2 phi/sqrt5 S) on H4's matrix: det A_H4 = 5 - 3 phi,
   N = 1; the 8 x 8 trace Gram has det 1, even, positive, 240 vectors of norm 2: E8. The weight on an entry
   a + b phi of A = 2 S is a + b (so e_i have norm 2, phi e_i norm 4).
2. L = restriction of [3,5,3]: det A = 5 - 4 phi, N(5 - 4 phi) = -11; det L = -11; even; signature (7, 1); Phi_L
   (multiplication by phi, [[0, I], [I, I]]) self-adjoint, Phi_L^2 = Phi_L + 1; the form on its phi-eigenspace is
   (3, 1) (the honeycomb's hyperbolic space H^3), on its -1/phi-eigenspace (4, 0).
   A_L = Z/11, q_L(g) = 14/11 mod 2: u = 7, a non-residue mod 11 (7^5 = -1 mod 11); the Gauss sum
   sum_k exp(i pi 14 k^2/11) = -i sqrt11 = sqrt11 exp(2 pi i 6/8): Milgram's formula with sign 7 - 1 = 6. As predicted.
   Nikulin's Cor. 1.12.3: (9 - 1) = 0 mod 8, 9 >= 7, 1 >= 1, 10 - 8 = 2 > l(A_L) = 1: holds. The reduced even
   positive binary forms of det 11: [[2, 1], [1, 6]] only; its q values 6/11 (and 2/11 on the other dual vector);
   q_K(k g) = -q_L(g) for a unit k: the complement exists and is unique.
3. THE EMBEDDING, EXPLICIT. N = L + K + Z(g_L + k g_K) is even unimodular (9, 1). An isotropic vector of L (in the
   basis (e; phi e): (-1, -1, -1, -1, 0, -1, -1, 0), i.e. -(e_1 + e_2 + e_3 + e_4) - phi (e_2 + e_3), Q = 0 over Q),
   its partner f (e.f = 1, f^2 = 0), the E8 left over (240 roots, a simple system by a functional, ordered to E8's
   Cartan matrix), mapped to (a_1..a_8, delta, -a_10 - delta). L's basis in E10's simple roots (rows):
       e_1    ( 0,  0, -1, -1,  0,  0,  0,  0,  0,  0)
       e_2    ( 0,  1,  1,  2,  1,  1,  0,  0,  0,  0)
       e_3    (-2, -4, -5, -8, -7, -5, -3, -2, -1,  0)
       e_4    ( 4,  6,  8, 13, 11,  8,  6,  4,  2,  0)
       phi e_1 (-5, -9, -12, -19, -15, -11, -9, -7, -3, -1)
       phi e_2 ( 0,  2,  2,  3,  2,  1,  0,  0,  0,  0)
       phi e_3 (-4, -8, -9, -15, -12, -9, -6, -4, -2,  0)
       phi e_4 ( 2,  3,  4,  6,  5,  4,  3,  2,  1, -1)
   E^T C10 E = Gram(L) exactly; Smith invariants all 1 (primitive); complement spanned by
   (2, 2, 3, 4, 3, 2, 1, 1, 0, 0) and (4, 6, 8, 12, 10, 8, 6, 3, 0, 0) (no a_9, a_10 part: K sits in E8, so L holds
   all of U and a (6, 0) part of det 11 in E8), Gram [[2, 1], [1, 6]]; [II_(9,1) : L + K] = 11. TARGET REACHED: the {3,5,3}
   honeycomb's lattice is a primitive sublattice of E10's lattice, of signature (7, 1), with complement the binary
   form x^2 + xy + 3y^2 (doubled).
4. [3,5,3] INSIDE W(E10). The four Z[phi]-reflections are integral isometries of L, commute with Phi_L, are
   involutions, and satisfy the Coxeter relations (orders of s_i s_j: 3, 5, 3 along the diagram, 2 elsewhere). Each
   acts on A_L as +1, so it extends by +1 on K; the extensions are integral, keep C10 and E10's future cone
   (rho with rho.a_i = 1, rho^2 = -1240), and are words in E10's simple reflections (reflecting X rho back into the
   chamber, multiplied back and compared):
       s_0: 144 letters, s_1: 16, s_2: 108, s_3: 120,
   all even, as they must be: each is a reflection in a_i on the (3, 1) part and in its conjugate on the (4, 0) part,
   two real reflections, det +1. TARGET REACHED: [3,5,3] is a subgroup of W(E10); it acts on E10's H^9 keeping the
   totally geodesic H^3 of L's phi-eigenspace (and a compact group on the (4,0) part). Vinberg's O+ = W(E10) is not
   needed: the words are explicit.
5. THE BOUNDARY AGAINST THE SCREEN. The seed icosahedron's group [3,5] = <s_0, s_1, s_2> fixes the seed and keeps
   rings 1 and 2 (92 and 4412 tiles) exactly; its rotations by order: 5 (6 axes), 3 (10 axes), 2 (15 axes), so the
   boundary pattern has 12 five-fold, 20 three-fold and 30 two-fold centres. The screen: det g = (2 + phi)/25 in the
   basis (s_0, s_1); sin^2(turn/5) det g = (1 + phi)/20, a square: ((2 + phi)/10)^2; the fifth turn's matrix
   [[0, -1], [1, phi - 1]] maps s_j to s_(j+1). sin^2(turn/3) det g = 3(2 + phi)/100, norm 9/2000, not a rational
   square: no third turn. EXPECTED FAILURE: the {3,5,3} boundary quasicrystal is not run 2729's layered screen; the
   invariant that blocks it is local, the three-fold centre (zeta_3 not in Q(zeta_5)); they share the field Q(phi)
   and the five-fold (D5) points.
6. Sigma on the screen plane: eigenvalue 1.6180339887 = phi; count factor phi^2. Rings 92, 4412, 207362: the last
   ratio 46.99955 against (phi^2)^4 = phi^8 = 46.97871, 4.4e-4 off (run 2730's number). One layer is Sigma^4 in count
   (phi^4 in length). lambda(Sigma)^8 = phi^8 as numbers. EXPECTED FAILURE as predicted: read on counts, Sigma^8
   would multiply by phi^16 = 2207.0, not 47.

## Predictions against results

Held: 1, 2 (det -11, the non-residue class, q in {4, 12, 14, 16, 20}/11: it is 14/11), the existence and the form of
the complement, the explicit isometry, 3 (all four in W(E10), each acting as +1 on A_L), 4 (no third turn; Penrose
blocked by it), and the inflation read (Sigma^4 in count; Sigma^8 fails on counts). Partly: the word lengths, guessed
"tens of letters": 16 for the golden node s_1, 108 to 144 for the others. Not predicted: every reflection acts as +1 on
A_L (I allowed +-1); the complement K lies inside E8 in E10's basis (no a_9, a_10 components).

## Slips

- In prediction 2 the norm of phi e_i was first written 6 (it is 4: 2 phi^2 = 2 + 2 phi, weight a + b); corrected
  before any computation, noted there.
- The screen's functions were first put in physics.e8.honeycomb; test_sides refused it (the math side may not read
  the modem). Moved to physics.modem.screen_turns; the targets unchanged.
- test_numbers refused the typed weight (4/5, 2/5); it is now computed as 2 phi/sqrt5 with sqrt5 = 2 phi - 1, and a
  typed 240 and 120 became counts.ROOT_COUNT and no assertion.

## Limits

- The boundary comparison uses one local invariant (point symmetry); the {3,5,3} boundary pattern itself is not drawn
  and its diffraction not computed. "Penrose-like" in BDF may mean the field and the five-fold points only; in that
  reading the two agree.
- The brief's "D5 neighbour" of the screen (the D5 + A3 split of E8, e8.lattice) was not built as a screen; a flat
  pattern with both five- and three-fold centres needs a Z[zeta_15]-module of rank 8: a lead (E8 projected on a plane
  where an element of order 15 or 30 acts, the tick's or the Coxeter element's), not tested here.
- The embedding is one of many (any element of O(II_(9,1)) moves it); whether it is unique up to O(II_(9,1)) was not
  examined.
- No Lean; no hostile read.
