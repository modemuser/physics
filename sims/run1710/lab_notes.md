# Run 1710: the isometry group of the pocket forms on the four copies, S(t_a,t_b) as a second difference, copies as masses (a guide), E61's double pocket

Files: <local-path> (lib.py; partA1.py, partA2.py, partA3.py (stabilisers); partB1.py, partB2.py (S on the copies); partC.py, partC2.py (masses); partD.py, partD2.py, partD3.py (E61); the json files hold the numbers). Exact integers / sympy / Fraction for everything stated as exact; floating point only for the eigenvalues in C. Machine: one process, under 15 s each, nothing left running. Not Lean, no hostile read, no registry edit. Folder sims/run1710 was free (ls). Conventions of runs 1705 and 1703 (S_N from sims/run1705/S_matrices.json, 8x8 in simple-root coordinates, ||P r||^2 = r^T S_N r; nodes of tower/e8.py; copies LAB; the tower's bipartite order).

## Searched first
registry.py find: "copies" (156 records, none about a stabiliser of S_N on copies), "E61" (4: WAL-073, CRY-321, CRY-323, CRY-684), "isometry" (21, all about other isometries), "stabiliser pocket" (43; BOT-238 is the old box's 96 symmetries, not this). seen.py: "double pocket" (MAP.md, BOXES.md, runs 1527 to 1539, 1534), "copies stabiliser Weyl". Read: sims/run1705/lab_notes.md and part2a.py/lib.py, sims/run1703/lab_notes.md, sims/run1698/lab_notes.md (key paragraphs), notes/atlas-stack-web/higher-pockets-all-cuts-and-e61-double-pocket.md (headings and section 4). Found before any prediction: run 1705 stated "next place: the pocket's isometry group acting on the A3 weights"; no record states it. The E61 construction IS determined by run 1703 (f) and the atlas note (Phi_8 and Phi_18 of the tower's turn T_61): nothing is missing, nothing was a "most natural candidate".

## What is tested
A. For each rung N in 9, 13, 18, 25, 38: the group G_N = {w in W(E8) : w^T S_N w = S_N}. Method: W(E8) = Aut of the root system, so w is fixed by the images of nine base roots (e7, e8, theta, e1..e6, which span Q^8); each image must be a root with the same E8 pairings and the same S_N pairings as the base (backtracking over the 240 roots). Order by the stabiliser chain: |G| = product over base levels of the number of images (given the identity on earlier levels) that extend to a full solution. Cross-checks: (i) order again with the base in reversed order; (ii) all |G| elements enumerated (<= 28800), each checked integral, w^T C w = C, w^T S w = S, distinct; (iii) 20000 random products of 60 root reflections tried against S_N. Action on copies: does w map the 64 matter roots onto themselves (then it permutes the four copies); does it permute the four exact barycentres t_a. Also W(A3) of the commutant (reflections in e7, e8, theta): all 24 elements, which keep S_N.
B. t_a as A3 weights; S(t_a,t_b) through the Cartan inverse; blind roots (null space of S_N); the time components <t_a, theta>.
C. A guide: the diagonal, and the eigenvalues of the 3x3 block (copies 1 to 3), as masses or as amplitudes (m = amplitude squared); Q = (sum m)/(sum sqrt m)^2.
D. E61: ker Phi_8(T_61) and ker Phi_18(T_61): dimension, signature, determinant, order of T and half turn, S forms, blind roots, gap, copies' reading of theta, isometry group, exchange.

## Predictions (written before the probes)
P1 (coordinator's guess, which I shared): no element of G_N permutes copies 1, 2, 3 cyclically; the copies differ.
P2 the groups are small (order below a few hundred), except possibly E9 where S_9 has rank 4 and a 4-dimensional pocket.
P3 the copy action is Z2 at most; the blind-root reflections (E18: s7, E25: s8) are in G and are the transpositions of the merged copies.
P4 no Q = 2/3 at any rung from these readings (Koide's Q comes from a phase, which the copies' form S does not have).
P5 E61: two orthogonal pockets of different dimension (4 and 6), not exchanged by a symmetry; Phi_8 pocket looks like E13's, Phi_18 like E25's (periodic repeats).
Not predicted (so finds): the E9 group order 28800; the stabiliser at E38 is the dihedral group of order 60; the blind roots form A4, A2, A1+A1, A1 (and none at E38); the second-difference form of S(t_a,t_b); that the two E61 pockets have no common half turn.

## Results

### A. The pocket's isometry group G_N (computed, exact)
| rung N | order of G_N | element orders | elements keeping the matter set (64 roots) | action on copies 1..4 |
|---|---|---|---|---|
| E9  | 28800 = 2 x 14400 (14400 = order of W(H4); identification not tested) | 1, 2 (1351), 3 (440), 4, 5, 6, 10, 12, 15, 20, 30 | 8 | identity and (12)(34): 4 elements each |
| E13 | 32 | 1, 2 (23), 4 (8) | 2 | identity and (23) |
| E18 | 16 | 1, 2 (11), 4 (4) | 2 | identity and (12) |
| E25 | 8 = (Z2)^3 | 1, 2 (7) | 2 | identity and (23) |
| E38 | 60 = dihedral D30 (31 involutions, cyclic part of order 30, orders 3, 5, 6, 10, 15, 30 as in Z30) | as D30 | 2 | identity and (12) |
All rest on: every element integral, w^T C w = C, w^T S_N w = S_N, distinct (checked on every element); the order again with the reversed base agrees (28800, 32, 16, 8, 60). Random check: 20000 random products of 60 root reflections: 0 of 20000 preserve S_N at every rung, consistent with the expected 0.8 (E9) and below 0.002 (others). (A first random test with short words of simple reflections gave 9 to 11 "hits" per 20000 at every rung: those words cancel to short words and are not uniform; the test was wrong, not the groups; replaced.)
Elements that permute the four barycentres t_a (as vectors) are exactly the matter-preserving ones (8, 2, 2, 2, 2): the same list.
THE FAMILY CYCLE: no element of any G_N cycles copies 1, 2, 3 (nor any order-3 permutation of copies); E9 has 440 elements of order 3 and E38 has 2, none keeps the matter set. The three families are NOT alike at any of the five rungs: at E13, E18, E25 two of them are exchanged (23), (12), (23); at E38 copies 1 and 2 (12); at E9 pairs (12)(34). P1 held.
Contrast (computed): W(A3) of the commutant (reflections in e7, e8, theta) realises all 24 permutations of the four copies on the matter roots, including the 3-cycle P. S_N keeps among them: E9: only the identity; E13: only the identity; E18: identity and (12) (the reflection s7); E25: identity and (23) (s8); E38: only the identity. So the pocket breaks S4 down to at most Z2 inside W(A3). At E13, E9 and E38 the swap that survives is NOT a reflection in a root (root reflections keeping S_N: E9 20 pairs of which 2 keep matter, E13 3 pairs / 0, E18 2 / 1, E25 1 / 1, E38 0 / 0): it is a product.
Invariants that distinguish the copies (exact, in 1705's part2a and here): the 4x4 matrix S(t_a,t_b) (B below) and the copy means (5/4) s_D5 + S(t_a,t_a). Orbits of the copy action: E9 {1,2}{3,4}; E13 {1}{2,3}{4}; E18 {1,2}{3}{4}; E25 {1}{2,3}{4}; E38 {1,2}{3}{4}. Compare the observed means of run 1705: E13 {123}{4} (so the group is smaller than the mean split), E25 {123}{4}, E38 and E18 {12}{3}{4}, E9 {12}{34}: the group orbits equal the mean splits at E9, E18, E38 and are finer than them at E13 and E25 (in those two, copy 1 has the same mean as copies 2, 3 without any symmetry of S_N exchanging it).
Blind roots (roots r with S_N(r,r) = 0): E9 20 roots (10 pairs, a root system A4), E13 6 (A2), E18 4 (A1 + A1), E25 2 (A1), E38 none. Found, not predicted; Not tested: why the blind subsystem is A4, A2, 2A1, A1 (it follows the number of zero nodes in the rung's decomposition of the null space of S_N: dimensions 4, 4, 4, 2, 0).

### B. S(t_a,t_b), the mechanism (computed; the closed form is exact; the rung data resist)
The four copies are the four weights of A3 (checked exactly: the barycentre of each copy = X t with X = columns e7, e8, -theta): with fundamental weights omega_1, omega_2, omega_3 of A3 (omega_i = (A3 Cartan inverse) column i, in root coordinates of the chain e7, e8, -theta; the inverse Cartan matrix is [[3/4,1/2,1/4],[1/2,1,1/2],[1/4,1/2,3/4]]):
    t_1 = -omega_1, t_2 = omega_1 - omega_2, t_3 = omega_2 - omega_3, t_4 = omega_3   (Dynkin labels (-1,0,0), (1,-1,0), (0,1,-1), (0,0,1); checked).
Hence for EVERY form S (every rung, E61 too):
    S(t_a,t_b) = R_{a-1,b-1} - R_{a-1,b} - R_{a,b-1} + R_{a,b},   R_ij = S(omega_i,omega_j), R_{0,.} = R_{4,.} = 0,
i.e. S_t = D^T R D with D the 3x4 difference matrix and R = CA^{-1} SA CA^{-1}, SA the 3x3 form on the chain roots (e7, e8, -theta). Verified at all five rungs and the three E61 forms (assertion in partB2.py). Consequences: zero row sums (sum of the t_a is 0; checked); the diagonal S(t_a,t_a) = R_{a-1,a-1} - 2 R_{a-1,a} + R_{aa}.
The blind root: S e_z = 0 for a chain root makes SA's row and column zero: E18 (z = e7: alpha_1): S_t rows 1 and 2 equal; E25 (z = e8: alpha_2): rows 2 and 3 equal. In R: the root alpha_1 = 2 omega_1 - omega_2 gives S(alpha_1, .) = 0, i.e. R_2j = 2 R_1j for all j (and alpha_2 = -omega_1 + 2 omega_2 - omega_3 for E25). Check E18: rows 1 and 2 of R are (27/208, 27/104, 51/208) and (27/104, 27/52, 51/104): row 2 = 2 x row 1 exactly. At E38, where no root is blind, the pocket is still blind to the coupling of alpha_1 to omega_2 and omega_3 (R_22 = 2 R_12, R_23 = 2 R_13, i.e. S(alpha_1, omega_2) = S(alpha_1, omega_3) = 0, SA_13 = 0, SA tridiagonal): an exact fact, no reason found.
The time components: <t_a, theta> = (0, 0, +1, -1) (E8 reading, the same at every rung and for the E61 pockets); the third Dynkin label of t_a is -<t_a,theta>, so the time component enters S_t only through the closing root -theta of the chain (third column of SA). The three labels together are the one-hot difference D e_a. The values R_ij per rung (exact):
E9: [[17/40, 1/4, 9/40],[1/4, 1/2, 1/4],[9/40, 1/4, 13/40]]; E13: [[2/7, 5/14, 3/7],[5/14, 5/7, 11/14],[3/7, 11/14, 8/7]]; E18: [[27/208, 27/104, 51/208],[27/104, 27/52, 51/104],[51/208, 51/104, 11/16]]; E25: [[59/438, 5/73, 1/438],[5/73, 10/73, 15/73],[1/438, 15/73, 179/438]]; E38: [[949/6844, 323/3422, 121/6844],[323/3422, 323/1711, 121/3422],[121/6844, 121/3422, 289/6844]].
SA (chain-root form): E9 [[6/5,-4/5,2/5],[-4/5,6/5,-3/5],[2/5,-3/5,4/5]]; E13 [[3/7,-2/7,1/7],[-2/7,4/7,-2/7],[1/7,-2/7,15/7]]; E18 [[0,0,0],[0,5/13,-5/26],[0,-5/26,17/13]]; E25 [[88/219,0,-88/219],[0,0,0],[-88/219,0,208/219]]; E38 [[626,-313,0],[-313,774,-387],[0,-387,370]]/1711.
WHAT RESISTS: the six numbers R_ij (or SA's six) as functions of (N, h): no closed formula in N, h found; the characteristic polynomials of CA^{-1} SA (E9 (2x-1)(5x^2-5x+1)/10, E13 (7x-2)(7x^2-12x+2)/49, E18 x(1352x^2-1586x+315), E25 x(15987x^2-12994x+1760), E38 (1711x-313)(1711x^2-508x+23)) have different splitting fields and no common shape. At E38 alone a mechanism exists: S_38 = (1+M)^{-1} = sum_j Pi_j/(1+g_j) (run 1705), so S_t(a,b) = sum_j (t_a, Pi_j t_b)/(1+g_j) over the four Coxeter planes; the Gram of the t_a's plane components was not computed here. NOT FOUND HERE: a rung-independent formula for SA; tried: the second-difference form (exact but only a rewriting), the blind-root reduction (explains rows 1=2 at E18 and 2=3 at E25), tridiagonality (only E38); not tried: P_V as a polynomial in T for the finite-order rungs.

### C. Copies as masses (a guide, not a result; Koide's Q = 2/3 as the aim)
Q = (sum m)/(sum sqrt m)^2 (equal masses give 1/3, the lower bound; one dominant mass gives 1). Values (exact S_t; eigenvalues by floating point):
| rung | diag S(t_a,t_a) a=1..3 as masses: Q, max/min | eigenvalues of the 3x3 block as masses: Q, max/min | block eigenvalues as amplitudes (m = e^2): Q, max/min |
| E9  | 0.3346, 1.31 (0.425, 0.425, 0.325) | 0.3783, 7.46 (0.0902, 0.4118, 0.6730) | 0.4568, 55.7 |
| E13 | 0.3333, 1 (all 2/7) | 0.3407, 2.09 (0.1847, 0.2857, 0.3867) | 0.3611, 4.38 |
| E18 | 0.3395, 1.74 | one eigenvalue 0 (copies 1 = 2): Q undefined as masses; amplitudes 0.5059 on the two nonzero (0.2163, 0.2692) | ratio 1.55 |
| E25 | 0.3333, 1 (all 59/438) | one eigenvalue 0 (copies 2 = 3): (0.0867, 0.3174) | amplitudes of the two nonzero: ratio 13.4 |
| E38 | 0.3337, 1.16 | 0.4073, 17.2 (0.0140, 0.1829, 0.2407) | 0.4783, 297 |
Other readings tried: diagonal as amplitudes (m = d^2): Q 0.3382, 0.3333, 0.3595, 0.3333, 0.3350 (E9..E38), ratios below 3.1. The three largest nonzero eigenvalues of the full 4x4 (a rank-3 matrix): E9 (0.2764, 0.5, 0.7236 = (5 -+ sqrt5)/10, 1/2): Q 0.3455 as masses, 0.3778 as amplitudes; E13 (0.1871, 0.2857, 1.5272): 0.4122 / 0.6122 (the largest value; not 2/3); E38 (0.0557, 0.1829, 0.2412): 0.3598 / 0.4114; E18 and E25 have only two nonzero eigenvalues.
Verdict: NOT FOUND HERE: no reading above gives Q = 2/3 (nearest 0.6122 at E13, the amplitudes of the 4x4's top three eigenvalues: 0.054 below 2/3, so not equal, and the reading is one of nine tried); no large hierarchy: the widest, at E38, is a factor 17 in mass (block eigenvalues as masses) or 297 (as amplitudes squared), and E9/E13/E25 diagonals are equal or within 1.74. Tried: the nine readings above; not tried: the weights put into the family triangle's K as run 1698's K = M_R Phi M_L^+ (the copies would have to enter as the amplitude u or as a frame phase, neither of which S_t supplies); the copies' form on the 16 members (member-dependent weights: run 1703's 0.32 to 0.46).

### D. E61's double pocket (rebuilt, computed; same as run 1703, now with the checklist)
What I built (exactly as in run 1703; nothing in the notes was missing): the diagram E61 = E8 nodes 1..8, node 9 on node 8, chain 10..61 (E8 plus 53 null links, 61 - 8 = 53); the turn T = G F, the tower's bipartite order (F = nodes 2, 3 and odd i >= 5, G = the rest), an integer 61x61 matrix; the pockets V8 = ker Phi_8(T) and V18 = ker Phi_18(T) (rational nullspace) with the Cartan form. Zero nodes and components: V8: nodes 6, 14, ..., 54 (D5 on 1..5 plus seven A7); V18: nodes 8, 26, 44 (E7 plus three A17): the periodic repeats of E13's Phi_8 and E25's Phi_18 pockets (their null spaces in E8 are IDENTICAL: V8: e5-e2, e6, e2+e7, e4+e8 as at E13; V18: e8, e2-e5+e7 as at E25).
Checklist (all computed; the 10D row follows from orthogonality):
| | V8 (Phi_8) | V18 (Phi_18) | joint 10D |
|---|---|---|---|
| dimension | 4 | 6 | 10 |
| signature (leading minors of the Gram all positive) | (4,0) | (6,0) | (10,0) |
| determinant | 64516 = 254^2 | 3054243 = 3 x 1009^2 | 197047541388 = 3 (254 x 1009)^2 (cross Gram zero, saturation index 1: run 1703) |
| order of T | 8 (charpoly x^4 + 1) | 18 (x^6 - x^3 + 1) | 72 = lcm |
| half turn | T^4 = -1 on V8 (checked) | T^9 = -1 on V18 (checked) | NO power of T is -1 on both (needs k = 4 mod 8 and k = 9 mod 18: odd and even). T^36 = (-1 on V8, +1 on V18). |
| rank of S on E8 (S = projection form on E8 vectors) | 4 | 6 | 8 (S10 = S8 + S18) |
| blind roots (null space of S) | 6 roots (A2): null space dim 4 | 2 roots (A1: e8): dim 2 | none |
| s_colour, s_hub | 59/381, 17/381 | 185/1009, 110/1009 | 130016/384429, 59063/384429 |
| gap (2/3)(s_colour - s_hub) | 28/381 | 50/1009 | 47302/384429 (= 28/381 + 50/1009: additive, S10 = S8 + S18) |
| direct gap (quark mean - lepton mean) in each copy | 28/381, same in all four | 50/1009, all four | 47302/384429, all four (the formula holds) |
| copy means | 23/127 x3, 41/127 | 1333/6054 x3, 1957/6054 | 308533/768858 x3, 496753/768858 |
| order of the isometry group in W(E8) | 32 | 8 | 4 |
| copy action of the group (matter-keeping elements) | identity and (23) | identity and (23) | identity only |
The reading of theta: <t_a, theta>_E8 = (0, 0, 1, -1), as at every rung. Through the pockets: S(t_a, theta) = (19, 17, 33, -69)/254 (V8), (-116, 428, 428, -740)/3027 (V18), (28049, 160171, 208603, -396823)/768858 (10D). Unlike E38 (where the pocket has no node-9 component) the pockets carry proper time: the node-9 coefficient of the projection of each matter root is NOT constant on a copy (e.g. V8: nine values per copy); at the barycentres (-18, -17, -17, 52)/254 (V8) and (58, -214, -214, 370)/3027 (V18). No clean 0, 0, +1, -1 there.
S(t_a,t_b) with R = S(omega_i,omega_j): V8: S_t = [[8/127, 1/254, 1/254, -9/127],[1/254, 8/127, 0, -17/254],[1/254, 0, 8/127, -17/254],[-9/127, -17/254, -17/254, 26/127]] (E13's shape, S(t_2,t_3) = 0); V18: rows 2 and 3 equal (blind e8, as E25): [[175, -97, -97, 19],[-97, 175, 175, -253],[-97, 175, 175, -253],[19, -253, -253, 487]]/3027. 10D (exact in partD2.json): S_t = [[46441/384429, -21611/768858, -21611/768858, -24830/384429], [., 46441/384429, 175/3027, -115721/768858], [., ., 46441/384429, -115721/768858], [., ., ., 140551/384429]].
Are the two pockets exchanged by a symmetry? NO: they differ in dimension (4 and 6) and determinant, S8 has rank 4 and S18 rank 6, and T has order 8 on one and 18 on the other. A symmetry that is NOT an exchange but is hidden: the 10D matrix S_t is symmetric under 2 <-> 3 (equal diagonal entries 46441/384429, S(1,2) = S(1,3), S(2,4) = S(3,4)); this is not an isometry of the pocket: each pocket is invariant under ITS OWN Weyl element that swaps copies 2 and 3 (V8: an element of G(V8), V18: s8 with the blind root), the 10D group has order 4 and keeps no copy swap. (Cause not tested: that the two swaps are different Weyl elements was read from the orders, not by comparing the elements.) Also the "2+1+1" of the 16-root multiset in the notes is the multiset, not a symmetry.
Gap sign: both pockets see the colour plane more than the hub axis (s_colour > s_hub), so the gap is positive, as at E13, E25, E38.

## Predictions vs results
P1 held (no 3-cycle anywhere). P2 failed at E9 (28800, the large group: the 4-dimensional pocket; "a few hundred" was wrong; the others held). P3 half held: E18 and E25 transpositions are the blind-root reflections s7 and s8 (as predicted); E13 and E38 have a transposition that is not a root reflection; E9 has (12)(34). P4 held (no Q = 2/3). P5 held (not exchanged; periodic repeats of E13's and E25's null spaces; the half turn is missing for the joint pocket: not predicted).

## Slips and failed predictions
- First random-element check (short words) was not uniform and reported 9 to 11 hits per 20000; recognised as a bad test, replaced by 60-reflection products (0 hits).
- partB1.py wrote its json one folder up (moved by hand).
- P2 at E9 failed (28800).
- Near-miss 0.6122 (E13) is reported as a miss, no claim made.

## Limits
Only the tower's bipartite order. The labels (colour nodes 1, 3, hub node 4, copies LAB, members) are put-in readings of run 1705 and the tower. The group G_N is the stabiliser of the exact form S_N in W(E8); it says nothing about the dynamics (the walk, T) acting on the pocket, and does not include elements outside W(E8) (Aut of the E8 lattice is W(E8), so none exist for the E8 part). The E9 identification with W(H4) is a guess from the order. The masses reading C is a guide: no K matrix, no phase. No hostile read, no Lean, no registry or map edit, no comparison with measurement except Koide's Q = 2/3 as the guide stated above.

## Put-ins (ledger)
The tower's bipartite order and E8 labelling; the rungs (N, h); LAB, colour nodes, hub, members (readings); the chain e7, e8, -theta as the commutant A3 (reading, run 1705); mass = amplitude squared and Q = 2/3 (the guide); nothing else.

## Checklist of verified items
- [x] G_N orders 28800, 32, 16, 8, 60: chain method and reversed-base chain agree; every element enumerated and checked (integral, preserves C and S, distinct).
- [x] Copy actions per rung from the full list; no order-3 copy permutation; the W(A3) comparison (24 permutations, S4 realised; S_N keeps at most one transposition).
- [x] t_a = omega differences, S_t = D^T R D at all five rungs and three E61 forms; row sums zero.
- [x] Blind root counts 20, 6, 4, 2, 0 (roots with S(r,r) = 0) and 6, 2, 0 at E61.
- [x] C table (all nine readings) recomputed from exact S_t.
- [x] E61: dims, definiteness, determinants, orders 8 and 18, half turns, no joint half turn, gaps by formula and directly, group orders 32, 8, 4.
- [ ] not done: Lean, hostile read, the Gram of the t_a in the E38 Coxeter planes, identification of G_9, whether the E61 swaps are the same Weyl element.
