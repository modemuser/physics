# run2189: predictions (written before any code ran)

Our idea (9 Dec): deal the frames of the stack onto E12's four null links, frame k on link k mod 4 at
height k div 4, and on each link combine the frames by a product instead of a sum.

Notation. E12 = E8 + L exactly (det E8 = 1, det L = det(-(J - I)) = -3 = det E12), basis
(a_1..a_8, n_1..n_4), Gram diag(C_E8, -(J - I)). A frame on link i at height c with E8 content a is the
vector X = a + c n_i; for a root a it is a real root of E12 (CRY-1703), norm 2.

Products tried together:
- P1 (Weyl): link i carries W_i = product of the reflections s_(a_k + c_k n_i) of its frames, in stack
  order, as a 12x12 integer matrix. W_i fixes n_i; its E8 block w_i is the product of the s_(a_k) in
  W(E8); the rest is a translation tau_i in E8 read off the n_i-row (an Eichler map E(n_i, .)).
- P2 (geometric): the Clifford product of the vectors X_k in Cl(E12), orthogonal basis over Q
  (E8 in standard coordinates; L with f_0^2 = -3, f_1, f_2, f_3, n_i = (f_0 + w_i)/2, w_i the tetrahedron).
- P3 (quaternion): only if a chi-as-quaternion map of E8 roots is in src/python/physics/. I expect it is not; then skipped.

## Predictions

A. Clifford (by hand, before computing; confident).
 A1. (a + c n_i)(a' + c' n_i) = a a' + (c' a - c a') n_i exactly: the c c' term is gone (n_i^2 = 0) but the
     cross terms c' a n_i, c n_i a' SURVIVE as bivectors a ^ n_i. So "only the product of the E8 parts
     survives" is half right: the scalar and E8 bivector are the product of the E8 parts; the link leaves a
     nilpotent term linear in n_i.
 A2. The m-fold product on one link is V = a_1...a_m + B n_i with (V - a_1...a_m) n_i = 0: an E8 versor
     times (1 + u n_i), u in E8, and (u n_i)^2 = 0, so 1 + u n_i = exp(u ^ n_i) is a null rotation.
     So each link carries an element of the affine Weyl group of E8 along n_i: a Weyl element times a
     translation. The product on a null link turns each link into a copy of the stack (affine E8):
     our construction reproduces the four stacks of CRY-830(b), CRY-552, CRY-1022.
 A3. Sandwich action x -> (-1)^m V x V~ / (V V~) equals the 12x12 Weyl product of P1 on all 12 basis vectors.
 A4. On two links, (a + c n_i)(a' + c' n_j) keeps c c' n_i n_j = c c' (-1 + n_i ^ n_j): a scalar -c c'
     and a link bivector; nothing collapses across links.

B. Q1, one root (level reading: frame = a level of the stack, its content the roots W^t alpha at the
   ticks t the root spends there).
 B1. A frame holding one root gives a reflection; a link closes in E8 (w_i = +-1) only with an even number
     of reflections; -1 needs at least 8 (fixed space 0). Over 4 frames each link holds 1 or a few roots:
     no link closes (90%).
 B2. Light vs body: roots at rest (f = 0, 28 of them) stay in few levels and light up fewer than four
     links over a day; moving roots light all four (55%, a guess).
 B3. Body reading (frame k = generation k mod 4 of a matter root, one day each, height k div 4): each link
     carries one root repeated, so w_i = 1 after an even number of layers, s_a after an odd number, and
     tau_i = (number of pairs) * a: all four links close in E8 at 8 frames (two days a link), with a
     translation of norm 2 per pair; never closed in E12 (95%).

C. Q2 closure.
 C1. Free chain (one linked p-n pair alternating, one nucleon a frame): links 0, 2 carry the proton
     root, links 1, 3 the neutron root; all four close in E8 exactly at A = 8, 16, 24, ...
     (4, 8, 12 a kind), never in E12 (tau grows linearly) (90%).
 C2. Alphas one a frame (a closed four a frame): an alpha's reflections commute (members orthogonal),
     w = -1 on its 4-space, +1 across: the same form as the four arms of CRY-123. Two alphas on a link
     close in E8 iff their 4-spaces are equal (w = 1) or complementary (w = -1). Earliest all-link
     closure 8 alphas (A = 32, 16 a kind), if equal or complementary spans exist among the 30 fours;
     guess: they do (70%).
 C3. Closures, wherever they fall, are periodic in A (period 8 nucleons or 8 alphas) from the parity
     of dealing round four links; no closure at 28, 50, 82, 126 a kind that is not on that period (80%).

D. Q3 binding. Define B = sum over links of (m_i - l_R(w_i)), m_i the number of reflections on link i,
   l_R(w) = rank(w - 1) the reflection length in W(E8) (Carter): the number of reflections that cancel.
 D1. Since l_R <= 8, B >= A - 32: B/A -> 1, a saturating binding with a bounded deficit (a "surface"),
     but from the size of E8 (rank 8), not from dynamics (90%).
 D2. A sawtooth from parity, period 8 in A, with no growing gaps at magic numbers (80%).

E. Across links. The whole product in stack order (frames interleaved on four links) differs from the
   product grouped by link (reflections on different links do not commute; n_i n_j != 0), and is not
   the identity even when every link is closed in E8 (60%).
