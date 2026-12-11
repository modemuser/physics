# run2163: predictions, closed before run.py was written (9 Dec 2026)

Tested: our lead of 9 Dec (the raster of E8s is nested like Sierpinski's triangle, all layers at once), made exact as
"which sublattices of E8's lattice are kept by the tick, which of them are scaled copies of E8, and what are the classes of
a coarse pixel". Why: if the tick itself gives scaled copies of the raster inside the raster, the nesting is structure, not
a picture.

Searched first (registry.py find, seen.py: sublattice, similar, index 81, mod 2, coset, nest, self-similar, icosian,
Eisenstein): on file CRY-1835 (W on R^8 is 1 + 1 + 2 + 4: a fixed vector b, a reversed u2, a plane of thirds, a four-space
of fifths; Zb + A1 + A2 + A4 has index 30), CRY-1127 (icosians under the clock of five), CRY-1102 (SL(2,3), SL(2,5) x C5
from the clocks), CRY-1759 (kappa), CRY-684 (E38 pocket not similar), MAT-130 (roots up to sign mod 2), CRY-278 (mod-2
classes of level two). 0 records for 'index 81'; no record on 1 - W^k, on tick-stable sublattices, on E8/2E8 = 1+120+135
with the tick, or on scaled copies of the raster.

## The main prediction: the brief's by-hand expectation FAILS for the tick W and HOLDS for E8's Coxeter element c
By CRY-1835 the tick W has the fixed vector b. Hence det(1 - W^k) = 0 for every k: no L_k = (1 - W^k)E8 has full rank,
none is a raster in the raster. Expected ranks: 7 (k prime to 30 and generally whenever W^k keeps only b), 1 at k = 15
(1 - W^15 = 2 P2), 2 at k = 10, 20, 4 at k = 6, 12, 18, 24, and 3, 5, 6 for the mixed k. The expectation of the brief is
the truth about the OTHER element of order 30, c = the eight reflections without s_0 (W = s_theta c), all of whose
eigenvalues are primitive 30th roots:
- P1. det(1 - c^k) = 1 except k = 15 (256; 1 - c^15 = 2), k = 10, 20 (81), k = 6, 12, 18, 24 (25).
- P2. (1 - c^10)E8 is a scaled E8, ratio sqrt3 (Gram/3 even, det 1; 240 vectors of norm 6). (1 - c^6)E8, index 25, is NOT
  a scaled E8 (25 = r^4 gives r = sqrt5, minimal norm would be 2 sqrt5); its squared stretches are 3 - phi and phi + 2 on
  two four-spaces. sqrt5 = 1 + 2(c^6 + c^-6) is a similarity of ratio sqrt5, index 625 = two levels of the clock of five.
- P3. E8 is a module of rank one over Z[zeta_30] (by hand: class number one, from memory), so the c-stable sublattices are
  ideals. 2 = P2 P2' with two ideals of index 16 (2 has order 4 mod 15): two c-stable sublattices of index 16; I expect
  each to be a scaled E8 of ratio sqrt2, but I do not know whether a similarity COMMUTING with c gives it (whether
  pi pibar = 2 has a solution in Z[c]); (1 + sqrt(-15))/2 of norm 4 should give a ratio-2 copy that is not 2 E8.
  c-stable sublattices of index < 100: 1, 16 (two), 25, 31 (eight), 61 (eight), 81. None of index 9 or 12.
- P4. Independent nestings of c: three prime ideals above 2, 3, 5 (four counting P2 and P2' apart): 'the three clocks',
  with the clock of two split in two. Inclusion: L_15 = 2E8 inside both P2 E8; nothing else comparable.
- P5. Products: (1 - c^10)^2 = -3 c^10 (two levels of the clock of three = 3 E8 turned); (1 - c^6)^4 = 5 x unit.
- P6. Classes. E8/2E8 = 1 + 120 + 135. E8/(1 - c^10)E8: 1 + 80, each class three roots a, c^10 a, c^20 a with sum zero.
  E8/(1 - c^6)E8: 1 + 24 classes of ten roots; NOT a ring of ten under -c^6 (a is not congruent to -a): two rings of five
  from different rings of c. Mod P2 (16): 15 classes of 16 roots.
- P7. The nine pixels of the simplex mod 2: the origin and a BASIS of F_2^8 (the eight places have index 3, odd), so the 256
  classes are the subsets of the eight places; chronon classes are the subsets of size 1, 2, 5, 6 (8 + 28 + 56 + 28 = 120),
  frames those of size 3, 4, 7, 8 (135). Mod the other levels: nine distinct classes (differences are roots); whether they
  are a subgroup F_3^2 of F_3^4: I do not know; I guess not.
- P8. The bracket on classes. Mod 2: [a] + [b] is a chronon class iff <a,b> is odd: the 120 points off a quadric of plus
  type in F_2^8, 1120 lines of three chronons = the closed threes up to sign. Mod sqrt3: <x, (c^10 - c^20) y> mod 3 is a
  well-defined alternating form on F_3^4; I expect the number of root sums between two classes to be a function of it.
  Mod (1 - c^6): <x, sqrt5 (c^6 - c^-6) y> mod 5, alternating on F_5^2 (a determinant).
- P9. kappa of CRY-1759 for E9: 3, 4 and the roots of k^2 - 5k + 5 are |1 - zeta|^2 for zeta of order 3, 2, 5, and these
  are the squared stretches of 1 - W^10, 1 - W^15, 1 - W^6 of the TICK on its plane, line and four-space. Expect: exact.
  For E38's quartic I expect NO such match with |1 - zeta_30^m|^2 (sum of roots 34 against 9).

## The tick W itself
- T1. E8/(1 - W)E8 = Z x (finite): the tick has an additive label kept by every tick (the day sum <x, b>); I do not know
  the finite part. The affine tick has no fixed pixel (CRY-1835), as theta is not in the image.
- T2. Full-rank tick-stable sublattices exist at every index n: {x : <x, b> = 0 mod n} if <x, b> takes all integers (I
  expect gcd 1 or 3). So an index 9 and an index 12 exist, as layers of the day sum, not as nine or twelve pixels of a
  simplex. Whether some tick-stable sublattice of index 9 has the nine pixels of S_a as a full set of classes: I do not
  know; guess no (the tick does not keep S_a).
- T3. Tick-commuting similarities of E8 into itself have a whole-number ratio (the fixed line forces it): no sqrt2, sqrt3
  or sqrt5 copy is kept by the tick. Index 2, 3, 5 sublattices from the three clocks (E8 over Zb + A1 + A2 + A4 is Z/30).

## Do not know
Counts of tick-stable sublattices by index for W; root sums between classes mod sqrt3; where the tick's twelve pixels fall.
Order of the reflections: all 256 orders are conjugate (CRY-258), so every count is the same; which roots sit where is not.
