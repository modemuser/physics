# Run 1355: which net grows like three? (28 Nov, box B of notes/storeys/rebase-rule-at-rest)

## Searched first
`registry.py find` (shifts roots net growth; wires roof two fours; frame holds; three dimensions space grows; A3 body-centred) and
`seen.py` (growth exponent net shift; ball growth dimension; four alike sum nought). Found: CRY-024 (the roof's eight wires are the place's
eight links, two fours; the frame is put in: 3 of 135), CRY-019/038 (the 20 roots of rank four), BOT-051 (eight links are two fours; the event
exchanges the two sums), BOT-052 (LATTICE), run 1346 (mirror balls of E8, E9, E10), Physics/Tick/FrameHolds (the place rule v -> <v,rho>rho - v turns
exactly the seven directions at right angles to rho). No record counts the growth of a net of places built from the clean crystal.
Not answered anywhere: so this is a new measurement. No Lean.

## Tested
Each net is a step set and nothing else. Ball sizes B(n) by breadth-first search in graph distance, exact, on orbits of the net's symmetry group
(Weyl group for root systems, sign changes and permutations for cubic and body-centred nets; orbit sizes by |W|/|W_stab|; checked against a
brute-force ball: E8 B(0..3) = 1, 241, 9361, 131041 both ways). Potential: the neighbour-mean equation at every place but the centre, centre held at 1,
every place outside a Euclidean radius held at nought; exact sparse solve on orbits. Fit U(r) = A r^-p - c (the c is the far wall's
shift) over r from 3 to 0.6 of the cut radius; the plain log-log slope is also stored but is biased by the wall (it reads -1.5 for a true 1/r).
Coordinates: E8 in the roof's wire coordinates (the frame is put in, Mixed/Bridge/RoofIsThePlace). Python, no random numbers.
Nets with no symmetry (the four-alike nets, E9, E10 mirror graphs, the hub's level-one roots) are done place by place.

## Predicted before
`predicted.md` (saved before the first real run). Headline: only nets from one four's four alike grow like three; E8 shifts eight (p = 6);
nothing selects the three.

## Results (computed unless said)
Exponent = fit of log B against log n over the stated n; p = fall-off of the harmonic potential U ~ r^-p (with the far wall's shift).
| net | steps | B exponent (range n) | rank | potential |
|---|---|---|---|---|
| (1) control Z^3, eight steps (+-1,+-1,+-1) | 8 | 2.94 (10..60); B(n) = (n+1)^3 + n^3 exactly, n = 0..60 | 3 | p = 1.00 (r 3..36); U r tends to const |
| control Z^3, six steps +-e_i | 6 | 2.94 (10..60) | 3 | p = 1.00 |
| (2) E8 shifts, all 240 roots | 240 | 7.84 (8..24), local slope 7.90 at n = 24 and rising; B(1..3) = 241, 9361, 131041 | 8 | p = 6.00 (r 3..15.6, rel. rms 0.0007) |
| (3a) eight wires +-w_i: cubic Z^8 | 16 | 7.49 (8..30), 7.66 between n = 15 and 30 | 8 | p = 6.03 (r 3..8.4 only, rel. rms 0.11: weak) |
| (3b, 3c) four wires +-w_i: cubic Z^4 | 8 | 3.89 (10..40) | 4 | p = 2.01 |
| (3d) four alike, sum nought, from one four: Z^4 mod (1,1,1,1) = body-centred | 8 | 2.90 (8..30), 2.93 between 15 and 30; B(n) the same as the control's up to n = 30 (1, 9, 35, 91, ...) | 3 | p = 0.99 (r 3..9, small ball) |
| (3d') the same with the norm-6 vectors of D4 | 8 | identical ball counts to (3d) | 3 | p = 0.99 |
| (3d'') roots of E8 in the sum-zero space of one four: A3 (12 roots, face-centred) | 12 | 2.93 (10..40) | 3 | p = 1.00 |
| the hub's three arms: roots of nodes 2, 3, 5 (6 roots: all roots in their span): simple cubic | 6 | 2.92 (10..40) | 3 | p = 1.00 |
| (3e) hub's level-one roots (30), directed sums | 30 | 5.65 at n 5 to 6, 6.27 at n 8 to 9, rising (n up to 9: 63987 at n = 6, 752752 at n = 9) | 8 | not computed |
| (3e) level-one roots with opposites (60) | 60 | 6.81 at n 5 to 6 (rising; n up to 6) | 8 | not computed |
| (3f) D4 = hub with its three arms' first nodes (24 roots; = the first four) | 24 | 3.86 (7..30) | 4 | p = 2.00 |
| (3f) arm of node 5: A4 (20 roots) | 20 | 3.86 (7..30) | 4 | p = 2.00 |
| (3f) arm of node 3: A2 (6 roots) | 6 | 1.95 (10..40) | 2 | U linear in ln r (rms 1e-4); no power |
| (3f) arm of node 2: A1 | 2 | 0.98 (10..40) | 1 | U exactly linear in r (rms 4e-16) |
| (3g) roots at right angles to the top root: E7 (126) | 126 | 6.53 (4..14), rising | 7 | p = 5.00 (r 3..9.6) |
| (3g) the 20 roots of the room no force touches: A4 | 20 | same net as the A4 arm (CRY-019: Roof.leftover_is_A4) | 4 | p = 2.00 |
| (4) E9 frames, a line (step +-1) | 2 | 0.99 (20..100) | 1 | U exactly linear |
| (4') E9 mirror graph from one simple root | 9 mirrors | B(k) = 1, 3, 6, 11, 19, ... 1002 at k = 60; 0.985 (k 20..60); about +17 a step | line | U close to linear in distance (rms 0.006), exp fit worse (0.015) |
| (5) (level, frame) plane Z^2, steps (+-1,0),(0,+-1) | 4 | 1.98 (20..100) | 2 | U = a - 0.156 ln r (rms 1.4e-4), 'log' |
| (5') E10 mirror graph from one simple root | 10 mirrors | B(45) = 2990; ln B straight in k (rms 0.015, slope 0.073) better than in ln k (rms 0.10, exponent 2.0); ratio B(k+1)/B(k) 1.082 to 1.087 at k = 40 to 45, still creeping up | exponential reading (textbook: hyperbolic Coxeter group) | interior of the ball: ln U straight in k (rms 0.03) better than ln U in ln k (0.04 to 0.14); wall in the way: a reading |

By hand (textbook, with the numbers above): the ball of a net with a symmetric step set grows like n^(rank of the lattice the steps generate), the
potential of a point source falls as r^-(rank - 2) for rank 3 and up, like ln r for rank 2, linear for rank 1. The computed exponents approach the
rank from below at the n reached (E8 7.84 to 7.91, E7 6.5, Z^4 and D4 3.9); the fall-offs p come out as rank - 2 to two decimals except the weak Z^8 one.

(3d) in detail (computed in exact integers / fractions, script `part_bcc4`):
* In wire coordinates the wires w_i are the unit vectors; w_i is NOT a vector of E8 (norm 1; E8's smallest norm is 2). Four alike vectors with sum nought
  in the span of the first four wires: the projections a_i = w_i - (1/4)(w_0 + w_1 + w_2 + w_3): norm 3/4, pairings -1/4, coordinates 3/4 and -1/4: NOT in the
  E8 lattice (weights of A3, the dual lattice side), not roots, not halves (the halves are the 128 roots with all eight coordinates +-1/2). Four times them,
  (3,-1,-1,-1) and its permutations, ARE lattice vectors (D4, norm 12, pairing -4).
* Smallest lattice vectors that can be four alike with sum nought: norm 6 and pairing -2 (norm 2 and 4 forced pairings -2/3 and -4/3). In D4 (the E8 lattice
  inside the span of the first four wires) there are 96 vectors of norm 6, 24 sets of four alike with sum nought; example (-2,-1,-1,0), (0,1,1,-2), (0,1,1,2), (2,-1,-1,0).
* Among the 240 roots: 164640 splits of four distinct roots summing to nought into two pairs exist, none with all six pairings equal: no four alike roots (checked).
* The roots of E8 in the sum-zero space of the first four: 12 = the roots w_i - w_j (A3, face-centred); roots in the whole span of the first four: 24 (D4).
* The graph made by the four a_i and their opposites (any four alike with sum nought and rank three) is the same abstract graph for every choice: Z^4 / (1,1,1,1) with
  steps +-e_i = the old map's body-centred net (kernel of (x_i) -> sum x_i e_i is exactly the multiples of (1,1,1,1); same ball counts to n = 30; B(n) = (n+1)^3 + n^3).
* The place rule: minus the mirror in rho, rho = (1/2)^8 in wire coordinates, is the matrix J/4 - I on the eight wire amounts, which is the old scattering
  "a quarter of the sum of the eight less the own amount" on the eight wires (so the old map's eight links are the roof's eight wires, CRY-024, not the +-a_i).
  Exact: it sends each a_i to -a_i (the sum-zero part of a four is turned round), sends the sum of the first four to the sum of the second four and back (BOT-051's exchange of the two sums),
  and its eigenvalues are +1 once (rho) and -1 seven times (rho's complement); the -1 space is 3 (sum-zero of the first four) + 3 (sum-zero of the second four) + 1 (the two fours' sums, differenced).
  So the rule leaves the three-dimensional sum-zero space of each four alone (as -1), but it picks 3 + 3 + 1, not one three, and a four is picked by the frame (3 of 135).
  Not shown: any map of the eight links to the eight steps that carries both the rule and the net.

## Failed predictions and slips
* My B(n) = (n+1)^3 for the control was wrong; the ball of the eight-step net is (n+1)^3 + n^3 (both parities of coordinates; checked n = 0..60). The exponent is right.
* My headline ("only nets built from one four's four alike grow like three") is false: the A3 roots (12) in the same sum-zero space, the hub's three arms (6 roots), and any
  rank-three set of steps grow like three. Dimension is the rank of the steps, so any natural subdiagram of rank 3 gives it.
* Slips in the run: bicgstab broke down (info -10) on the orbit systems, replaced by the direct sparse solve; E8 at radius 36 would have 1.2 million orbits (stopped after 6 minutes, rerun at 26);
  Z^8 at 20 and E7 at 22 had more than 80000 orbits (rerun at 14 and 16, so the Z^8 range is short: weak fit). A broad `pkill` was refused by the tool; I stopped only my own two processes.
* E10 mirror graph: at k up to 45 the exponential reading is better than the power reading but the growth ratio is still creeping up; not settled by this range.

## Limits
Radial ranges are short for rank 8 (E8: r 3 to 15.6, about eleven steps; Z^8 r 3 to 8.4). Ball exponents at reachable n are below the rank for rank 4 and up. Potentials for the level-one nets are not computed. The wall is at nought (Dirichlet), a choice of the
finite solve. Mirror-graph potentials are in graph distance with the wall in the interior. Nothing here is Lean; all is computed, with the rank argument by hand.

## What it is and is not
It measures how places grow and how a harmonic field falls round a point source for nets the clean crystal can build. It does not show that any of these is the space of the world, that a frame holds such a net,
or that the field of the rule at rest lives on one of them. Which rank is chosen is put in (a choice of steps), not forced.
