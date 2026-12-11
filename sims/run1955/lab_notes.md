# Run 1955: the three generations as the three pairings of four

new: (against CRY-1619, CRY-1512, CRY-1576, CRY-1578, CRY-997, CRY-052) the four generations written in the basis of the whole and the
three pairings (the Hadamard basis); every four-generation object on file in that basis; the joining matrices S1, S2 of run 1952 in
that basis; which Higgs-type root belongs to which pairing.
reproduced: CRY-1619 (Gram 3 I - J, signature (3, 1)); CRY-1512 (Gram (30, 24, 22, 24), turning generations turns links);
CRY-1515 (interval -(3/4) T^2 + 5); CRY-1578 (the joins, S1 = c (J - 1), S2); CRY-1576 (the Z alike on four).

## Searched first
`registry.py find pairings Klein four three generations` (131 records at half the words; none with all) and
`registry.py find Hadamard generations` (194 at half; none on a Hadamard basis of the generations); `seen.py Hadamard pairings generations`.
On file, nearest: CRY-997 (the turn of three and the half-day exchange generate the 24 symmetries of the tetrahedron of generations;
tri-bimaximal pattern), CRY-052 (old map: each four is one direction and three), CRY-1512 (frame's Gram, tetrahedral only on average),
CRY-1576 (turn of four improper quarter turn, turn of three a proper third of a turn), CRY-1578 (S1, S2 on places), CRY-1007 (reading A:
Koide's Q at most 1/2), CRY-664 (Lean: Koide's 2/3 from three balanced mixings). NOT on file: the generations an observer sees taken as
the three pairings (the three sign patterns), the whole as the fourth; any matrix in that basis.

## Definitions (before running)
- Places 1..4: the four generations (run 1937's translation gN; tick's-frame labels for the joins; older labels for the frames).
- H: rows whole (+ + + +), x (+ + - -) = {12|34}, y (+ - + -) = {13|24}, z (+ - - +) = {14|23}. H H^T = 4.
  A second sign convention with place 4 positive (the turn of three fixes 4): p1 = (+ - - +) = {14|23}, p2 = (- + - +) = {24|13},
  p3 = (- - + +) = {34|12}; the turn of three (1 -> 2 -> 3 -> 1) cycles p1 -> p2 -> p3 with no sign. Circulant tests use this one.
- A matrix M over (generation of left, of right) goes to H M H^T / 4 (H/2 is orthogonal: the four singular values CANNOT change;
  only the 3 x 3 block on the pairings, the whole left out, is a new object).
- Koide parameters of three numbers s_k read as square roots of masses: s_k = a (1 + A cos(delta + 2 pi k/3)); A^2 = 2 (3 Q - 1),
  Q = sum s^2/(sum s)^2; cos 3 delta = 4 sum (s_k/a - 1)^3/(3 A^3). Koide: A = sqrt2; leptons: delta = 2/9. Checked on the measured masses first.
- S1, S2 as in run 1952 (code copied).

## Predicted (before running)
1. w norm -12; x, y, z norm 4, all perpendicular. I - J -> 4 diag(-3, 1, 1, 1)/4; 3 I - J -> diag(-1, 3, 3, 3). Turn of three: a proper
   third of a turn of (x, y, z) (det +1); turn of four: det -1, fixes y = {13|24} up to sign, swaps x and z; double swaps: diagonal signs
   (half turns), invisible to anything quadratic.
2. (a) every matter root: whole 4F + 6, pairings {4, 2, 0} in absolute value; so the space part of every body is the same vector up to
   the cube's symmetries and 5 = (16 + 4 + 0)/4 in -(3/4) T^2 + 5. Guess: which pairing carries 4, 2, 0 is the same for all kinds.
   (b) the circulant (30, 24, 22, 24): diag(100, 8, 4, 8): two alike and one apart, the odd one y = {13|24} (the pairing the turn of
   four keeps); average over the six turns: (100, 20/3, 20/3, 20/3). (c) steps (+1, -1, 0, 0): whole 0, pairings (0, 2, 2)/.. by position.
   (d) Gram I + J: whole norm 20, pairing vectors norm 4, perpendicular; each is a sum of two perpendicular roots (a lattice vector,
   not a root); half of each is an axis of D3 = A3 (the weights e_i + e_j of the joint's A3): the three pairings are the three axes of
   SO(6) = SU(4); neutral; day sums 4, 2, 0 in absolute value.
3. (a) c (J - 1): whole 3c, pairings -c each (a theorem for anything symmetric in the four). (b) S2: the whole mixes with the pairings
   (not block diagonal); the 3 x 3 block on the pairings is NOT circulant for any kind (S2 is not kept by the turn of three). By hand:
   a real circulant has two equal singular values, so integers alone could never give Koide's three different roots: a phase needs a
   complex entry. Koide's A far from sqrt2. (c) places 1, 2, 3: as run 1952.
4. Every join has its Higgs on a pair of the same pairing as {j, k} (2 of the 6 pairs qualify; for e, d the complement, for u, nu the
   pair itself). No pairing distinguished by the blind sums; by S2 the three differ, no clean rule (guess).
5. Ratios of at most tens against 206.77 and 3477.
6. The Z: 1/2 times the identity on four, the identity in every basis: four.


## Extra (extra.py; written AFTER run.py's results, to say what the structure is; predictions here were written before extra.py ran)
Seen in run.py: the pairing vectors are the same three lattice vectors for every kind, in the joint's A3 only. By hand: A3 = D3, the
four generations are the four of SU(4) (the spinor of SO(6): the points (+-1/2, +-1/2, +-1/2) with an even number of minus signs, a
tetrahedron in a cube, norm 3/4) and the three pairings are the three axes of the six (the vector of SO(6)), where E8 = D5 x A3 puts the
ten-type roots: 248 = (45,1) + (1,15) + (10,6) + (16,4) + (16bar,4bar). Tests:
E1. coordinates of all 240 roots on the three axes (x, y, z)/2: predicted: 128 matter roots at (+-1/2)^3 (norm 3/4), 60 roots on one
    axis at +-1 (the ten-type, among them the twelve neutral Higgs-type roots between generations, each pairing's four on its own axis),
    12 at (+-1, +-1, 0) (the carriers), 40 at the origin. The join rule a + b + h = 0 is then conservation of the place in this cube.
E2. the bracket's signs: with E8's own structure constants (the lattice cocycle eps(a, b); [e_a, e_b] = eps(a, b) e_(a+b)) the matrix
    over (generation of left, of right) is N_jk = eps(a_j, b_k) v_h with ANY amounts v_h on the six Higgs-type roots a kind uses.
    Predicted by hand: 4 x 4 = 6 is the antisymmetric square, so N is antisymmetric up to signs of the basis vectors, its singular
    values come in two equal pairs for any v (2 + 2, never 3 + 1), with squares (s +- sqrt(s^2 - 4 Pf^2))/2, s = sum v^2,
    Pf = v_12 v_34 - v_13 v_24 + v_14 v_23 (up to signs): one term for each PAIRING. With all v = 1: (sqrt2 + 1, sqrt2 + 1, sqrt2 - 1,
    sqrt2 - 1) or four times sqrt3, by the signs.
E3. which simultaneous permutations of the four generations keep S2 (and S1 of the neutrino): predicted: none but the identity for S2.

## Results (run.py: out.txt, results.json; extra.py: out_extra.txt, results_extra.json). Exact unless a decimal is shown.

Standing: items 1, 2: mathematics and machine side (E8, the day sums; the links are E12's lattice, no tick there). Items 3, 4: machine
side, tick's-frame labels, the standard order. Item 5: a guide. E2: E8's bracket (the lattice cocycle), exact.

1. Basics. Gram of the links I - J; (w, x, y, z) computed in E12 coordinates: diag(-12, 4, 4, 4). H(I - J)H^T/4 = diag(-3, 1, 1, 1);
   H(3I - J)H^T/4 = diag(-1, 3, 3, 3); H(I + J)H^T/4 = diag(5, 1, 1, 1). On (x, y, z): the turn of three (1>2>3>1, 4 fixed) is
   [[0,1,0],[0,0,-1],[-1,0,0]], det +1, trace 0 (a proper third of a turn about the diagonal; with place 4 positive it is the plain
   cyclic shift of p1, p2, p3); the turn of four is [[0,0,-1],[0,-1,0],[1,0,0]], det -1, trace -1 (an improper quarter turn: y -> -y,
   x and z exchanged); the links' own turn s_10 s_11 s_12 is its inverse; the double swaps are diag(1,-1,-1), (-1,1,-1), (-1,-1,1):
   half turns about x, y, z. Told apart: on the three SPLITS (a pairing up to sign) the double swaps do nothing, so S4 acts through
   S3; a quantity quadratic and diagonal in (x, y, z) cannot see them; a single swap is a mirror.
2. (a) All 32 orbits of the turn of four among the 128 matter roots: day sums by generation label (F, F+1, F+2, F+3) for particles,
   reversed for antiparticles; whole 4F + 6 = T; (x, y, z) = (4, 2, 0) for EVERY kind (minus that for antiparticles): the same
   pairing carries the same number for all kinds. Interval = -12 (T/4)^2 + 4 (16 + 4 + 0)/16 = -(3/4) T^2 + 5 (CRY-1515's 5 is
   (4^2 + 2^2 + 0^2)/4): every body has the same space part, the vector (1, 1/2, 0) on the axes x, y, z.
   (b) Gram (30, 24, 22, 24) -> diag(100, 8, 4, 8): two alike and one apart, the odd one y = {13|24}, the pairing the turn of four
   keeps. The other cyclic orders: (100, 10, 0, 10) and (100, 2, 16, 2); the tetrahedral mean: (100, 20/3, 20/3, 20/3).
   (c) steps (+1, -1, 0, 0): whole 0; two of the three pairings +-2, one 0, by position.
   (d) Gram I + J for all orbits: whole norm 20, pairing vectors norm 4, mutually perpendicular, and THE SAME three lattice vectors
   for every kind: x = -a7 - 2 a8 + theta, y = -a7 + theta, z = -a7 - theta (in the carriers a7, a8, -theta: (-1,-2,-1), (-1,0,-1),
   (-1,0,1)); not roots; each a sum of two perpendicular roots in 7 ways; neutral in every label; day sums 4, 2, 0; dots on 18, 23,
   20 ticks. In the weights of the joint's A3: e_1 + e_2 - e_3 - e_4 = 2 (e_1 + e_2), |e_1 + e_2|^2 = 1.
   Extra E1: on the unit axes x/2, y/2, z/2 the 240 roots are: 128 matter roots at (+-1/2, +-1/2, +-1/2) (generations 1..4 at
   (+,+,+), (+,-,-), (-,+,-), (-,-,+)/2: a tetrahedron in a cube; antiparticles the opposite tetrahedron); 60 on one axis at +-1 (the
   ten-type roots: 24 Higgs-type and 36 triplets); 12 at (+-1, +-1, 0) (the carriers); 40 at the origin. That is A3 = D3: the
   generations are the four (the spinor of SO(6)), the three pairings are the axes of the six (its vector). The twelve neutral
   Higgs-type roots between generations sit on the axes: pairs 12 and 34 on x, 13 and 24 on y, 14 and 23 on z, as predicted.
3. (a) c (J - 1) -> diag(3c, -c, -c, -c) for e (9), d (7), u (6): three exactly alike, the whole three times and opposite. The
   neutrino's S1 is NOT of that form (entries 12 and 6): diag(30, -6, -6, -18): z = {14|23} apart (its symmetry group has 8 elements).
   (b) S2: for every kind H M H^T/4 is neither diagonal nor block diagonal: the whole mixes with the pairings. The 3 x 3 block on the
   pairings is not symmetric and not circulant under the turn of three for any kind; S2 is kept by NO permutation of the generations
   but the identity (E3). So there is no (a, b, delta) to give. What there is:
   e: block [[0,0,3],[-3,3,3],[-3,0,0]], eigenvalues 3, 3i, -3i; singular values 3 sqrt(2 - sqrt3), 3, 3 sqrt(2 + sqrt3)
      = 3 (2 sin 15deg, 1, 2 cos 15deg) = 1.553, 3, 5.796: ratios 1 : 1.932 : 3.732; as roots of masses A = 0.722, delta = 0.342.
   d: block [[1,0,9],[0,-5,3],[-6,0,4]]; B B^T: x^3 - 168 x^2 + 7047 x - 84100; 4.665, 5.884, 10.565; A = 0.511, delta = 0.197.
   u: block [[1,3,-3],[-9,1,3],[3,-3,-5]]/2; singular values 2, 2, 11/2 exactly: two alike; A = 14/19, delta = 0.
   nu: block of rank 3 (the null direction of the 4 x 4 is place 4 on the right, not the whole): 3.373, 10.619, 13.569.
   The circulant share of the block (squared entries): e 1/15, d 5/28, u 35/51, nu 227/411; a real circulant has two equal singular
   values in any case (by hand), so Koide's phase would need a complex entry.
   The four singular values are those of run 1952 (H/2 is orthogonal). Is the whole a singular vector of S2? No: squared overlaps
   with the smallest: e 0.06/0.18, d 0.90/0.74, u 0.08/0.13, nu 0.70/0.25 (left/right): near the lightest state for d only.
   (c) places 1, 2, 3 (run 1952): e 3, 3, 6; d 1, 4.623, 5.623; u 2, 3.583, 5.583; nu 3.387, 9.213, 13.844. For S1: places give
   (2c, c, c), pairings (c, c, c): only here do pairings and places differ in kind.
4. Every join has its Higgs-type root on a pair of the same pairing as (left, right): e 12/12 and d 36/36 on the other pair,
   u 36/36 and nu 12/12 on the pair itself; each pairing owns four of the twelve. With E1 this is conservation of the place in the
   cube (the weight of the joint's A3), nothing more. Sum of |S2| over a pairing's own four entries (x, y, z): e 12, 12, 18;
   d 12, 10, 18; u 10, 12, 12; nu 24, 18, 12: no pairing is distinguished alike for all kinds.
   Extra E2 (E8's own bracket): with eps(a, b) the lattice cocycle and ANY amounts v on the six Higgs-type roots a kind uses, the
   matrix over (generation of left, of right) is antisymmetric after sign changes of the basis (never symmetric), and N N^T has
   characteristic polynomial (x^2 - s x + Pf^2)^2 (to the power 6 for quarks), s = sum v^2, Pf = v_12 v_34 - v_13 v_24 - v_14 v_23:
   one term for each pairing. Masses in two equal pairs for all four kinds (six random integer amounts each); all v = 1:
   (x^2 - 6x + 1)^2: sqrt2 + 1 twice and sqrt2 - 1 twice. So the bracket gives 2 + 2, not 3 + 1; 'three alike and a fourth' belongs
   to unsigned counts (S1) only.
5. Guide (cache of run 1926). Measured 1 : 206.77 : 3477.4 (e), 1 : 19.77 : 890.6 (d), 1 : 589.3 : 79909 (u); Koide (A, delta) of the
   measured roots: e (1.41421, 0.22222), d (1.546, 0.110), u (1.759, 0.075). Pairings under S2: e 1 : 1.93 : 3.73 (squared 13.9);
   d 1 : 1.26 : 2.26; u 1 : 1 : 2.75; under S1: 1 : 1 : 1. Misfit: two to four orders of magnitude; A at most 0.74 against sqrt2.
   The whole: under S1 a state three times as heavy with the opposite sign; under S2 not a state at all (it mixes).
6. The Z: T3 - (3/8) Q = 1/2 on all four neutrinos: 1/2 times the identity, the same in the Hadamard basis: four. The proposal needs
   the whole to be heavy (beyond half the Z's mass: a factor of some 10^11 over the others) or not a state; items 1 to 4 supply a
   factor 3 (S1) and nothing (S2, the bracket).

7. The paragraph. What is exact: the generations sit on the joint's A3 = D3 as the four corners of a tetrahedron in a cube, and the
   three pairings are the cube's three axes; the 3 + 1 of space and time (Gram I - J -> (-3, 1, 1, 1)) and the generations' own
   (I + J -> (5, 1, 1, 1)) are the same Hadamard split, the turn of three is the proper third of a turn of both, and every body's
   space part is the same vector (1, 1/2, 0) on those axes. But the axes are where the Higgs-type roots live (the six), not the
   matter (the four): changing basis among four states leaves four states and four singular values; the whole of the four roots as
   a vector is the kind (the part in D5, norm 5/4 each), the same for all four, so it is not a fourth particle but not a removal of
   one either. Explained: which Higgs-type root belongs to which pair (conservation of the place in the cube); three alike and a
   fourth for unsigned counts; the turn of three as a turn of space. Not explained: any hierarchy (ratios below 4), Koide's
   amplitude or phase, the count of neutrinos (four), and with E8's own signs the masses come 2 + 2. The computation that would
   decide: the three amounts per pairing. With the bracket the masses are fixed by s = sum v^2 and Pf = sum over the three pairings
   of (+-) v v'; three observed generations need a rule that sets the amounts on the Higgs-type roots AND removes one of four
   states; if the tick's own stationary amounts on the twelve (the day's fixed vector of the bracket's action on them) give Pf = 0,
   two of the four are massless and two alike: that is the next exact computation.

## Failed predictions
- 'No pairing distinguished by the blind sums': false for the neutrino, whose S1 is not blind (diag(30, -6, -6, -18)); I had not
  carried run 1952's neutrino S1 forward.
- Not foreseen: u's block has two equal singular values (2, 2, 11/2); e's block has eigenvalues 3 (1, i, -i) and singular values
  3 (2 sin 15deg, 1, 2 cos 15deg).
- The brief's 'three alike and a fourth as a theorem about any generation-blind joining' holds for symmetric joinings only; E8's own
  bracket is antisymmetric in the generations and gives two equal pairs (predicted by hand before extra.py, not before run.py).
Held: 1, 2(a) with the guess, 2(b), 2(c), 2(d), 3(a) for e, d, u, 3(b), 4's rule, 5, 6, E1, E2, E3.

## Slips
- First run stopped in sympy's root finder on a triple root; digits for display now come from numpy, the exact objects are the
  characteristic polynomials. extra.py's first run stopped on the neutrino's 4 x 8 matrix (two right roots a generation); fixed.
- The item 3 printout shows the whole's row in the convention with place 1 positive and the block in the one with place 4 positive.

## Limits
- S1 and S2 are run 1952's definitions (counts over a day); the bracket's amounts v were free integers, not derived.
- The cocycle fixes the bracket up to signs of basis vectors; only sign-free statements (the pairs, s, Pf^2) are reported.
- Tick's-frame labels through gN for the joins; older labels for the frames; one order (the standard one).
- Koide parameters of non-circulant blocks are those of the three singular values, a description only.
