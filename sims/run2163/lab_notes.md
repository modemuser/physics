# run2163: rasters inside the raster: which scaled copies of E8's lattice a turn of order 30 keeps (9 Dec 2026)

One exploratory run to a brief (a subagent's run; our lead of 9 Dec: the raster of E8s is nested like Sierpinski's
triangle, all layers at once, 'the whole is the one and the one is the whole'). `predictions.md` (closed before `run.py`
was written), `run.py` (26 s; `PYTHONPATH=. .venv/bin/python sims/run2163/run.py > sims/run2163/out.txt`), `out.txt`,
`results.json`, `err.txt` (empty, exit 0), `draft_record.json` (a list of two drafts). Nothing outside `sims/run2163/`
touched; nothing filed; no git. 49 checks in the final script, none failing (two failed on the first pass: see FAILED).
Raster: E8's root lattice, a pixel at each point, adjacent when they differ by a root (CRY-1835). No labels are used
except the names of run 2161's objects (places, kinds P and N, closed fours: the tick's frame). Both orders of the
reflections in `src/python/physics/` (standard and literal) for the counts.

## Searched first
`registry.py find` and `seen.py`: 'sublattice', 'similar', 'index 81', 'mod 2', 'coset', 'nest', 'self-similar',
'icosian', 'Eisenstein'. On file: CRY-1835 and CRY-975 (W on R^8 is 1 + 1 + 2 + 4; Zb + A1 + A2 + A4 of index 30),
CRY-1127 (E8 as icosians under the clock of five), CRY-1102 (the clocks generate S3, SL(2,3), SL(2,5) x C5), CRY-1759
(kappa), CRY-684 (E38 pocket not similar), MAT-130 (roots up to sign and the diagram mod 2), CRY-278 (mod-2 classes at
level two), CRY-1887 to 1889 (the simplex). Not on file (0 hits for 'index 81'; nothing under 'self-similar' but the
plate's stretch): 1 - W^k, sublattices kept by the tick, scaled copies of the raster, E8/2E8 = 1 + 120 + 135 on the
raster, the classes 1 + 80, 1 + 24, 1 + 15, the bracket on classes.

## The main result, and the main correction to the brief
The brief's by-hand expectation (det(1 - W) = 1, 1 - W^15 = 2, indices 256, 81, 25) is FALSE for the tick W and TRUE
for the other element of order 30, E8's own Coxeter element c = the eight reflections with s_0 left out, W = s_theta c.

    tick W:  char. polynomial (x - 1)(x + 1)(x^2 + x + 1)(x^4 + x^3 + x^2 + x + 1);  det(1 - W^k) = 0 for every k;
             rank(1 - W^k) = 7 (k prime to 30), 6, 5, 3 (mixed), 4 (k = 6, 12, 18, 24), 2 (k = 10, 20), 1 (k = 15)
    c:       char. polynomial x^8 + x^7 - x^5 - x^4 - x^3 + x + 1 (all eight primitive 30th roots);
             |det(1 - c^k)| = 1 except 256 (k = 15; 1 - c^15 = 2), 81 (k = 10, 20), 25 (k = 6, 12, 18, 24)

So no L_k = (1 - W^k)E8 is a raster in the raster: the tick has a fixed vector (the day vector b, f(a) = <a, b>).

## STRUCTURE (exact integers; every line asserted in run.py unless marked 'by hand')

**A. The tick W.** E8/(1 - W)E8 = Z (Smith form 0, 1, .., 1): the only additive label of a pixel that every tick
keeps is the day sum <x, b>, b = (3,6,8,15,10,6,3,1) in simple-root coordinates, |b|^2 = 30, <root, b> = -6..6.
The four eigenlattices Z b, A1 (u2), A2, A4 have Gram determinants 30, 2, 3, 5; E8 over their sum is CYCLIC of order
30 and the class of a root there is its day sum mod 30 (240 of 240). The three clocks give, for the tick,

    L_15 = (1 - W^15)E8: rank 1, a line;   L_10: rank 2;   L_6: rank 4;   L_k + (fixed lattice of W^k): index 2, 3, 5,

three LABELS (f mod 2, mod 3, mod 5), not three scaled copies. Sublattices kept by W (all of them, by chains of steps
with a simple quotient): 12,692 of index <= 625 (1, 2, 4, 2, 2, 4, 6, 6, .. at index 2, 3, 4, 5, 6, 7, 8, 9; 12 at 16,
24 at 81, 49 at 256, 44 at 625). Among them the ONLY scaled copies of E8 are E8 and 2 E8. So the tick keeps no copy of
ratio sqrt2, sqrt3 or sqrt5 (both orders of the reflections). By hand (not run): a similarity commuting with W is a
polynomial in W, a P1 + a' P2 + z3 P3 + z5 P5, and the fixed line forces a whole-number ratio.
Index 9 and 12: W keeps six sublattices of index 9 (quotients Z/9 four times, Z/3 x Z/3 twice) and eight of index 12
(Z/12 four, Z/2 x Z/6 four). For none of them are the nine pixels of the tick's simplex S_a or S_b one of each class,
nor the tick's twelve pixels (S_a with S_b); nor the five places for index 5, nor the eight for index 8. In Z/30 the
nine pixels are three classes only: 0 (origin), 6 (the five places), 5 (the three added, of S_a and of S_b alike); the
P and the N roots are all in class 3.

**B. The Coxeter element c: three clocks, four generators of nesting.** Sublattices kept by c of index <= 100:

    index 1: 1;  16: 2 (Q, Q');  25: 1 (F = (1 - c^6)E8);  31: 8;  61: 8;  81: 1 (T = (1 - c^10)E8).  None of index 9 or 12.

(As ideals of Z[zeta_30], by hand: E8 is a module of rank one; the run agrees to index 100.) Q and Q' both contain
2 E8, their intersection; Q + Q' = E8. The L_k of c are only 2 E8, T, F; none contains another; any two add to E8.

    lattice          index  scaled E8?           minimal norm, vectors   by the map (commutes with c)
    Q, Q'            16     yes, ratio sqrt2     4, 240                  pi, pi*:  pi* pi = 2,  pi = -1 - c + c^5 + c^6 - c^7
    T                81     yes, ratio sqrt3     6, 240                  1 - c^10:  |1 - omega|^2 = 3
    F                25     NO                   4, 120                  1 - c^6:  squared stretches 3 - phi and phi + 2
    sqrt5 E8 = F^2   625    yes, ratio sqrt5     10, 240                 1 + 2(c^6 + c^-6), square 5
    2 E8 = Q Q'      256    yes, ratio 2         8, 240                  2 = 1 - c^15
    Q^2, Q'^2        256    yes, ratio 2 (not 2 E8)  8, 240              pi^2
    the eight of 31, of 61: not scaled copies (90 and 30 vectors of norm 4)

Products: (1 - c^10)^2 = -3 c^10, so T^2 = 3 E8; F^2 = sqrt5 E8, F^4 = 5 E8; indices multiply (20,736; 6400; 2025).
So: the clock of three nests by sqrt3 (81 fine pixels to a coarse one), the clock of two by sqrt2 in TWO ways (16
each; both together are the doubling, 256), the clock of five by sqrt5 only every second step (625; the single step
of 25 stretches two four-spaces unequally and is not a copy).
det(1 - c) = 1: x -> x - c x is a bijection of the pixels: every pixel is the hop y - c y of exactly one pixel, there
is no additive label kept by c, and the affine turn x -> c x + t has exactly one fixed pixel for every t (for
t = theta it is b's coordinate vector (3,6,8,15,10,6,3,1)). For the tick: no fixed pixel, and the label f (CRY-1835).

**C. Classes of a coarse pixel** (E8 / L by minimal norm; all classes reached):

    E8 / 2E8  = 1 + 120 + 135:  120 chronons (a root and its opposite), 135 classes of sixteen vectors of norm 4
    E8 / T    = 1 + 80:   each class is the three roots a, c^10 a, c^20 a: sum zero, products -1 (a closed three)
    E8 / F    = 1 + 24:   each class is ten roots = TWO rings of five of c^6, from two different rings of thirty of c
                          (products inside: -1 ten times, 0 thirty-five times); a root and its opposite never together
    E8 / Q, Q' = 1 + 15:  each class is eight mutually orthogonal roots with their opposites (a frame of chronons)
    E8 / sqrt5 E8 = 1 + 240 + 384: every root its own class; 384 classes of five vectors of norm 4
    E8 / Q^2  = 1 + 240 + 15;   modulo Q.T, Q.F, T.F, 2.T: every root is its own class.

THE RULE OF NESTING (the exact form of 'like Sierpinski'):

    ratio 2:      fine = coarse  +  the MIDPOINTS of the coarse edges (120 a pixel: a is the midpoint of 0 -- 2a)
                                 +  the centres of the coarse cross-polytopes (135 a pixel: norm 4 from sixteen coarse pixels)
    ratio sqrt3:  fine = coarse  +  the CENTRES of coarse triangles 0, (1 - c^10)a, (1 - c^20)a  (80 a pixel)
    ratio sqrt2:  fine = coarse  +  the centres of coarse cross-polytopes (15 a pixel; sixteen coarse pixels at norm 2)

The first line needs no turn at all (2 E8 is kept by every symmetry); it is Sierpinski's own rule (midpoints of edges)
with a third kind of point the triangle does not have.

**D. The bracket on classes.**
- mod 2: 'a + b or a - b is a root' iff <a, b> is odd iff the sum of the two classes is a chronon class: well defined.
  q(x) = |x|^2/2 mod 2 is a quadratic form on F_2^8 with 135 zeros and 120 non-zeros; each chronon has 56 partners
  with a root sum and 63 without (sum = a frame class); 1120 lines of three chronons = the closed threes up to sign.
- mod T: A3(x, y) = <x, (c^10 - c^20) y> mod 3 is a well-defined alternating form on E8/T = F_3^4. Two classes
  A, B (B not +-A): if A3 is not 0 (54 of the other 78 classes) exactly 3 of the 9 pairs of roots add to a root, and
  the three sums are the class A + B; if A3 = 0 (24 classes) all nine products are 0: the two threes are orthogonal.
  So the bracket of two classes is non-zero exactly when A3 is: 80 vectors, 40 points, each perpendicular to 12 others.
- mod F: A5(x, y) = <x, sqrt5 (c^6 - c^-6) y> mod 5, alternating on F_5^2 (a determinant). The 24 classes are 6 lines
  of 4. A5 not 0 (240 pairs of classes): 25 of the 100 pairs of roots add to a root; on one line, B = +-2A: 20 of 100;
  B = -A: none (10 opposite pairs, 20 products +1). Root sums exist between any two classes but A and -A: no
  selection rule.
- mod Q: any two of the 15 classes: 64 of 256 root pairs add to a root. No selection rule.
PUBLISHED, from memory, NOT opened: E8/2E8 with its 120 + 135 and the orthogonal group O8+(2) = W(E8)/+-1 (Conway and
Sloane; the ATLAS); E8 over the Eisenstein integers with Sp4(3) on E8/(1 - omega)E8, the 40 points being those of the
symplectic space over F_3; E8 as icosians with SL(2,5) (CRY-1127 has the icosians in the repo); similarities of E8 of
every norm (it is the Hurwitz-type argument). None of this is ours. What is ours is the reading on the raster and the
comparison with the tick.

**E. The nucleus's objects (run 2161's, defined by the tick W) at each level.** c here is W with s_0 dropped; lines
marked (c) depend on that choice, the others do not.
- chronon: a single class mod 2 (and at no other level: elsewhere a root and its opposite are apart).
- closed three: a single class mod T when it is a ring of c^10 (80 of them) (c); of the 84 triangles of the tick's
  simplex 3 are.
- ring of ten (a nucleon root's ring under W): never a class; ten classes mod 2, 7 or 8 mod F (c).
- the nine pixels of the simplex: nine distinct classes at EVERY level (differences are roots and no root is coarse).
  Not a subgroup anywhere. mod 2 they are the origin and a BASIS of F_2^8: the 256 classes of a doubled pixel are the
  SUBSETS of the eight places; a subset of n places is a chronon for n = 1, 2, 5, 6 (8 + 28 + 56 + 28 = 120) and a
  frame for n = 3, 4, 7, 8 (56 + 70 + 8 + 1 = 135): q = C(n+1, 2) mod 2.
- the tick's twelve pixels: twelve distinct classes mod 2, Q, Q', T; eleven mod F (c).
- closed four: p + p' + n + n' = 2h, and 2h is a MINIMAL VECTOR of 2 E8: a closed four is four fine steps that add
  to one step of the doubled raster. mod 2 its four chronons sum to zero and span 8 classes: zero, the four, and three
  frame classes (p + p' = n + n', p + n = p' + n', p + n' = p' + n); the class of p + p' is the same for the six fours
  of a place. Each closed four lies in exactly three frames of eight orthogonal chronons; none lies in a class of Q, Q' (c).
- place, mover: a mover is the chronon class {h_i, h_j}; the five places generate 32 classes mod 2, everything mod T, F.

**F. Self-similarity proper.** phi = 1 - c^10: E8 -> T is onto, <phi x, phi y> = 3 <x, y>, carries the 240 roots onto
the 240 minimal vectors of T and commutes with c. So T with 'differ by a minimal vector of T' and the turn c is the
fine raster with c again: adjacency, triangles, the bracket (phi is linear, so a + b a root iff phi a + phi b minimal).
The same for pi (sqrt2), sqrt5, and 2. The nesting repeats for ever:

    T^m = (1 - c^10)^m E8:  ratio 3^(m/2), index 81^m (= 3^m E8 turned, for even m);   Q^m: 2^(m/2), 16^m;
    (sqrt5)^m E8: 5^(m/2), 625^m;   mixed: every pi^a (1 - c^10)^b sqrt5^d, ratio^2 = 2^a 3^b 5^d.

The tick W commutes with none of pi, 1 - c^10, sqrt5 and keeps none of Q, Q', T, F, sqrt5 E8 as a set; it keeps 2 E8
(and n E8) only. So for the tick the one nesting is by whole numbers; for the eight reflections alone it is by the
square roots of 2, 3, 5: the three clocks.
COMPARISON (marked as such). kappa of CRY-1759 at E9, 3, 4 and the roots of k^2 - 5k + 5, are |1 - zeta|^2 for zeta of
order 3, 2, 5: 3, 4, 3 - phi, phi + 2, and they are exactly the squared stretches of 1 - W^10, 1 - W^15, 1 - W^6 of the
TICK on its plane, line and four-space (checked: char. polynomials x^6 (x - 3)^2, x^7 (x - 4), x^4 (x^2 - 5x + 5)^2).
E38's quartic of CRY-1759 (roots 3.23, 4.37, 5.92, 20.48) is NOT |1 - zeta_30^m|^2 (0.044, 1.79, 3.34, 3.83). In
digits: sqrt2 = 1.4142, sqrt3 = 1.7321, sqrt5 = 2.2361; the single step of five stretches by sqrt(3 - phi) = 1.17557
and sqrt(phi + 2) = 1.90211; the turn's lambda_n = 1.17628 (E10), 1.23039, 1.26123 (E12), 1.28064, 1.29349, 1.32469
(E38). 1.17557 against 1.17628 is close and not equal (2 sin 36 degrees against Lehmer's number); kept as a look.

**G. Order of the reflections.** Standard and literal order: the same ranks, determinants, numbers of stable
sublattices by index (c to 100, W to 625) and the same verdict on scaled copies. The lattices themselves differ (of
the 21 c-stable ones only E8 is shared): which pixels are coarse depends on the order; how many, and what the classes
are, does not. All 256 orders are conjugate (CRY-258), so this holds for all, by that record and not run here.

## READING (kept apart)
A 'second layer' is a scaled copy of the raster inside it: the pixels of 2 E8 (or of Q, T, sqrt5 E8), adjacent when
they differ by a minimal vector of that copy; its bracket is the fine one carried over, so 'groups of pixels interact
by E8's algebra' is exact there. A 'third layer' is the next power. The group of fine pixels belonging to one coarse
pixel is not a block: at ratio 2 it is the pixel, the midpoints of its 240 coarse edges (each shared with the other
end) and the centres of cross-polytopes (each shared by sixteen coarse pixels); a fine pixel between coarse ones is SHARED (by 2, by 3 at sqrt3, by 16), as the
corners of Sierpinski's small triangles are. 'The whole is the one': exact for the eight reflections (the copy with
the same turn); for the tick only the doubling, tripling, .. survive. What of run 2162 could come from a coarser
layer: (i) the closed four is special: it is exactly one step of the doubled raster, so a nucleus of whole fours is a
set of pixels of the SECOND layer, and since that layer is an E8 again, nine fours could be mutually adjacent there
too; (ii) saturation (nine mutually linked refused, twelve neighbours fit): not found here. No kept sublattice of
index 9 or 12 has the nine or the twelve as its classes, and no class structure of twelve appeared; (iii) 5 and 8 not
holding: at ratio 2, five steps is a coarse step and one fine one; eight is two coarse steps. Nothing here says two
coarse steps do not hold while three do. The one exact count that would test (i) with (iii): for two closed fours at
adjacent places h, h' (coarse steps 2h, 2h', coarse-adjacent because <h, h'> = 1), count the fine closed threes
a + b + c = 0 with a in one four, b in the other, and the same for three fours on a coarse triangle; if the count for
three is more than three times the count for two (or the pair's is zero), the second layer tells 8 from 12.

## Predictions: held and FAILED
Held: the main one (the brief's expectation false for W, true for c: every item P1, P2, P5); P3 (two of index 16,
both scaled by sqrt2, eight of 31, eight of 61, none of 9 or 12; a commuting pi with pi* pi = 2 EXISTS, which I did
not know); P4; P6 (1 + 120 + 135, 1 + 80, 1 + 24 as two rings of five and not a ring of ten, 1 + 15); P7 (basis of
F_2^8, sizes 1, 2, 5, 6; not a subgroup); P8 (forms well defined; mod T the root sums are a function of A3); P9;
T1 (the finite part is trivial: E8/(1 - W)E8 = Z); T2 (<x, b> takes all integers; index 9 and 12 exist, none fits the
simplex); T3 (no scaled copy but 2 E8 up to index 625).
**FAILED of the brief's by-hand list, for the tick W**: det(1 - W) = 1 (it is 0); 1 - W^15 = 2 (rank 1); index 81 and
25 (ranks 2 and 4); '24 rings of ten roots under -W^6' (for c: two rings of five; a and -a are never congruent).
**FAILED of mine**: (1) 'the six pair sums of a closed four are ONE frame class': they are three (asserted wrongly in
the first script, corrected, results unchanged otherwise). (2) I expected mod F a selection rule like mod T; there is
none. (3) My first check for ratio 2 expected the search box -1..1 to find 2 itself; it cannot (coefficient 2); the
check was reworded. (4) P3's 'ratio-2 copy that is not 2 E8 from (1 + sqrt(-15))/2': found as Q^2, Q'^2, but I did
not identify the element; the run only shows the two lattices.
Did not know, now known: W keeps 12,692 sublattices to index 625; Z/30's class is the day sum; mod T the split 54 + 24.

## Limits
Computed, not proven. 'c-stable sublattices are ideals' is by hand; the enumeration stops at index 100 (c) and 625 (W).
The search for pi used coefficients -1..1 only. The lines marked (c) depend on which Coxeter element is taken beside
the tick (here the tick with s_0 dropped, standard order). The published structures are named from memory, not
opened. Whether W keeps a scaled copy above index 625 other than n E8 is by hand only (whole-number ratio for
commuting similarities; a non-commuting similarity onto a W-stable copy is not excluded by that argument). No
energies, no amounts, no measurement used. Not read by a hostile referee.

## New relative to which record
CRY-1835, CRY-975 (W = 1 + 1 + 2 + 4, index 30): new: the quotient is cyclic and its class is the day sum; all kept
sublattices to index 625; no scaled copy. CRY-1887 to 1889 (the simplex): new: the nine pixels as a basis mod 2 and
the subsets rule; the closed four as one step of 2 E8. CRY-1759: new: kappa at E9 = |1 - zeta|^2 = the tick's own
squared stretches. CRY-1127, CRY-1102 (icosians, the clocks' groups): new here only the lattices and classes on the
raster. Nothing on file had scaled copies of the raster or the rule midpoints / centres.

Next computation: the count in the READING (closed threes between two and among three closed fours on adjacent
places), and the same nesting for the affine tick (does x -> W x + theta pass to the classes mod 2 E8 as a permutation
of the 256 subsets of the eight places, and with which cycles).
