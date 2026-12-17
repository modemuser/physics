# Run 2756: the screen in E8's algebra (record CRY-NEW-551)

The owner (16 Dec): "I wonder if that screen somehow lives in E8 in the algebra, because then it would be literally true how
the whole net comes from E8, like the part is the whole and the whole is the part. Can we find it?"

## Searched first

`registry.py find` and `seen.py`, twice, in this repository and the private tree (the brief's search):
"Penrose screen depth" and "basic module affine E8 grading". Found: CRY-NEW-525 (the layered screen = E8 cut and
projected on the tick's five-fold plane, Penrose's rhombus vertices, depth = class in A4*/A4), CRY-NEW-542 (screen and
window Galois conjugates swapped by a Weyl element; 40 roots at depth 0, 50 at each other depth; expected failure (a):
the whole screen is not the layered screen times a lattice of V_4), CRY-NEW-533 (the order-30 cyclotomic screen),
CRY-NEW-524 (E8's bracket in e8/bracket.py, E9's level-one grade dimensions as a total, Theta_E8/eta^8). Nothing on the
depth as an automorphism of the algebra, nor on the basic module's weights point by point. New relative to CRY-NEW-524:
the module's multiplicities from Freudenthal's formula and the weights' shadow; relative to CRY-NEW-542: the depth as a
grading of the 248.

## Tested

The targets (written first, red: 1 ok, 3 xfail), `src/python/physics/tests/modem/test_screen_algebra.py`:
1. the depth as an inner automorphism of order 5 of e8, eigenspaces 48 + 4 x 50 (Kac ch. 8; Slansky's table), its root
   grading = modem.screen_depth's depth;
2. E9's basic module: multiplicity p_8(n) = 1, 8, 44, 192, 726, 2464 at n steps below the top (Frenkel and Kac 1980;
   Kac ch. 12), point by point;
3. the layered screen = the cut-and-project shadow of the module's weights at one grade, in a disc of radius 6.

## Predictions (before computing)

- P1. The grading element is forced by the tick up to the Galois relabelling k -> a k, a in (Z/5)*: it must fix the
  40 roots of A4 + A4' (the tick's five-fold part and its rest), so x/5 lies in (A4 + A4')*/E8 = Z/5, whose four
  non-trivial classes give the four relabellings; the chronon shadow picks one: h = -f_j (any j, f_j = P_5 chi_j), and
  then the grading equals the depth exactly, with no relabelling. Kac coordinates: 1 on the node of mark 5 (the node
  whose removal from affine E8 leaves A4 + A4), 0 elsewhere, s_0 = 0.
- P2. Freudenthal's formula on affine E8 at the dominant weights Lambda_0 - n delta, with real roots of multiplicity 1,
  imaginary roots n delta of multiplicity 8 (the Cartan's dimension) and h^v = 30 from the bracket, gives 1, 8, 44, 192,
  726, 2464; every other weight Lambda_0 + lambda - d delta is affine-Weyl conjugate to Lambda_0 - (d - |lambda|^2/2)
  delta, so its multiplicity is p_8(d - |lambda|^2/2); Freudenthal run directly at non-dominant points agrees.
- P3. The module's weights at one grade D have support the E8 ball |lambda|^2 <= 2D; their shadow with the windows
  equals the layered screen as a set once D covers the disc (a REFINEMENT, not a new set): each screen point carries a
  multiplicity (how many module states sit on it), a function of the point's full five-fold norm |s|^2 + |h|^2 and its
  depth only. The module does not make the pentagons: without the window the shadow is all of A4*'s (dense) shadow.
  So the target can turn green, but the windows stay the lattice's Delone cells, not the module's.
- P4. CRY-NEW-542's expected failure (a) in the module's language: restricted to su(5) + su(5) the basic module is not
  one product but five, sum_k L(Lambda_k) (x) L'(Lambda_sigma(k)) (the conformal embedding SU(5)_1 x SU(5)_1 in
  (E8)_1): the depth k of a screen point names which level-one module of the screen's su(5) it carries, tied by the
  glue to one module of the other su(5).

## Results

Module: `src/python/physics/modem/screen_algebra.py`. Tests: 1 ok, 3 xfail before; now 10 ok, 1 xfail (the three
targets reached, their marks removed; six guards and one new target added, nothing loosened).

1. **The depth is a grading of the algebra.** h = -f_4 = -P_5 chi_4, 5h = (-3, -6, -8, -10, -10, -6, -3, -1) in E8 (root
   coordinates). ad(5h) built from e8.bracket's structure constants is diagonal; theta = exp(2 pi i ad h):
   $$\theta E_a = e^{2\pi i \langle a, h\rangle} E_a,\quad \theta H_i = H_i,\qquad \dim\mathfrak g_k = 48, 50, 50, 50, 50\ (k = 0..4).$$
   It keeps every structure constant (grades add mod 5 on all nonzero F_ijk), and the grade of each root is exactly
   screen_depth's depth (no relabelling). Fixed roots: two orthogonal A4, 20 + 20, E8's roots in V_5 and in V_4.
   Forced: [E8 : span(fixed roots)] = 5, so the torus elements of order 5 fixing the split are c h, c in Z/5, grading
   by c . depth: the Galois relabellings k -> c k. **Kac coordinates (s_0; s_1..s_8) = (0; 0, 0, 0, 0, 1, 0, 0, 0)**:
   1 on node 5, whose mark is 5 (THETA = (2, 3, 4, 6, 5, 4, 3, 2)); sum a_i s_i = 5. P1 holds.
2. **The basic module, point by point.** Freudenthal on affine E8 (Kac 11.14.1), real roots beta + m delta with
   multiplicity 1, imaginary m delta with multiplicity 8 (read off the bracket: the basis vectors of weight nought),
   h^v = 30 (bracket's Killing form). At mu = Lambda_0 - n delta:
   $$62\,n\,P(n) = 2\Big[\sum_{m\ge1,j\ge1} 240\,(m+2j)\,P(n-jm-j^2) + \sum_{j\ge1}120\cdot 2j\,P(n-j^2) + \sum_{m,j\ge1} 8m\,P(n-jm)\Big]$$
   gives P = 1, 8, 44, 192, 726, 2464, 7704, 22528, ..., P(20) = 1052316364 (equal to prod (1 - q^k)^-8, used only as
   a check, outside the package). Solved directly at non-dominant weights (lambda = 0, roots, theta, norm 4, norm 8;
   d <= 3) it agrees with P(d - |lambda|^2/2), zero outside the support. Summed over E8's points: grades 1, 248, 4124,
   34752 = Theta_E8/eta^8 (bracket.level_one_dimensions). Method: Freudenthal's formula, not the vertex-operator
   construction. P2 holds.
3. **The shadow.** Over a five-fold point n the module's weights form a coset of A4' fixed by the depth (five depths,
   five cosets, a bijection); least norms of the cosets 0, 6/5, 4/5, 4/5, 6/5 at depths 0..4 (a root's lift: 4/5 + 6/5).
   $$w_D(n) = \sum_{v\in A4' + v_k} P\big(D - (|n|^2 + |v|^2)/2\big).$$
   Cut by the windows (toward (0, 1)), the module's weights at grade D = 18 give exactly the 346 points of the layered
   screen in the disc of radius 6; grade by grade the disc fills 0, 16, 36, 56, 76, 96, 106, 136, 156, 176, 186, 206,
   236, 246, 266, 296, 296, 326, 346 (D = 0..18; the origin, depth 0, is left out by the window's limit toward (0, 1)).
   **What the multiplicity means on the screen:** how many module states sit on the point; it depends only on
   |s|^2 + |h|^2 (the full five-fold norm) and the depth: at D = 18 about 5.9e9 at the centre down to 5 at the rim (the
   five least vectors of the fibre's coset), log w ~ -0.58 (|s|^2 + |h|^2) roughly (rms 0.94): a soft radial taper,
   the same in the screen plane and in the window plane. It is kept by the star map sigma_2, which swaps the planes.
4. **CRY-NEW-542's (a) in the module's language:** the glue pairs the depth k with one coset of A4'; Theta_E8 =
   sum_k Theta_(A4+k) Theta_(A4'+sigma(k)) (checked to norm 6), i.e. the conformal embedding SU(5)_1 x SU(5)_1 in
   (E8)_1: five glued products of level-one modules, not one product. P4 holds.

## Failed predictions, slips, limits

- P3 held as stated, and that is the limit: the third target is green because the module's support at grade D is
  E8's ball |lambda|^2 <= 2D, which covers the disc at D = 18; the pentagonal windows are APPLIED, not derived. The
  module cannot make them: its weight is blind to which plane is the screen. New expected failure stating the target:
  `test_the_windows_are_the_modules_own` (some point's weight changes under the star map). Kept as an open lead.
- Slip: a first version of the Freudenthal loop over j for m = 0 used a stopping heuristic; replaced by the exact
  bound 2j^2 + 2j(lambda|beta) + |lambda|^2 <= 2d before any result was read. A first freudenthal test list had no
  norm-4 point (alpha_1 + alpha_3 is a root in the package's labelling); two norm-4 points added.
- The fibre theta enumeration and the shadow are exact (Fractions); the log-slope of the taper is a float fit,
  descriptive only.
- The machine was loaded (load ~80, swap ~19 GB): only this test module was run.
