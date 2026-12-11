# Run 1990: predictions (written before any computation; 7 Dec 2026)

**Tested.** The construction that gives a body at E12 (four day sums of a root under the turn of the chain A3 on
nodes 7, 8 and the affine node, on four null links), repeated unchanged on the longer chains A4 (nodes 6, 7, 8, 0),
A5 (5, 6, 7, 8, 0) and on into the hub, with k = 5, 6, ... null links (E13, E14, ...; E16 for eight). Question: do
generations get more than a direction there (does own time, or m^2, see the generation)?

**Searched first.** `registry.py find` ("frames above twelve", "chain five links turn order five", "E13 five null links
generation direction", "own time generation": 0 records each) and `seen.py` ("E13 five links", "turn of five generations
frame"). On file and related: CRY-1735, CRY-1737, CRY-1741 (b = m + y, y = -rho(A3), own time a charge), CRY-1611,
CRY-1751, CRY-251 (the line of six on nodes 5, 6, 7, 8, 0 in Lean: swaps on six wires), CRY-663 / CRY-673 / CRY-700 /
CRY-693 (E13, E14: shapes, no step), CRY-1516 / CRY-877 (a step only for 1, 2, 4, 8 links), CRY-1616 (order 9),
CRY-1209, CRY-1225. Not on file: frames with five or more day sums; the split of b under the longer chains; own time
at k > 4.

**Predictions** (reasoned by hand; where I do not know I say so).
1. Turns. C_k has order k for every chain of k - 1 nodes. None fixes b. Day sums on the chain's simple roots: -1 on
   alpha_5..alpha_8 and -theta, +6 on the hub (so the recipe "day sum -1" stops at k = 6, the chain of five nodes), -3 on
   node 2, -2 on nodes 3 and 1. For k = 4, 5, 6: y = -rho(A_(k-1)), |y|^2 = k(k^2-1)/12 = 5, 10, 35/2, so
   |m|^2 = 25, 20, 25/2. A ladder needs |y|^2 = k(k^2-1)/12 <= 30 = |b|^2: possible for k <= 7 (28), impossible for
   k = 8 (42) and 9 (60) in ANY A7 or A8 of E8, whatever the chain. Whether some other A6 in E8 (not along the
   diagram) has day sums -1 (k = 7, |m|^2 = 2): I do not know; the diagram's own chain of six nodes (4..0) does not.
   C5 cycles all five older chi (o_X included); C6: alpha_5 is in the chain, so the five are not permuted as a set
   (guess). The four older generations: C5 sends generation 4 -> ... through a fifth set that is not matter (guess: 16
   roots of the other 112 for the ten-type states only). What the turns do to the tick's own places: I do not know.
2. Frames. Ladders = roots whose restriction to the chain is the vector of A_(k-1) or its dual. From E8 > A4 x A4:
   100 ladders at k = 5 ((5,10) and its three relatives: wait, only (5,10) and (5b,10b) are vectors of the CHAIN's
   A4; the (10,5b), (10b,5) are two-index: so 100 ladders if the chain's A4 is the '5' factor in both pairs; by symmetry
   of the decomposition each A4 is vector in 100 roots). k = 6, E8 > A5 x A2 x A1: (6,3,2) + conjugate = 72 ladders.
   Identity m^2 = ((k-1)/k) T^2 - |s|^2 holds on all 240. Ladder m^2 = (4/5) T^2 - 10 (k = 5), (5/6) T^2 - 35/2
   (k = 6). Counts of time-like / space-like: not predicted.
3. Own time. T_k = k <a, m>, m in the complement of the chain's plane. The complement is the Cartan of the commutant:
   D5 at k = 4 (rank 5: Y, T3, colour, B - L), A4 = SU(5) on nodes 1, 2, 3, 4 at k = 5 (rank 4: Y, T3, colour; the
   B - L term must go), A2 x A1 = SU(3) x SU(2) on nodes 1, 3 and 2 at k = 6 (rank 3: T3 and colour only; the
   hypercharge term must go). The roots between generations (older labels) lie in the chain's plane, so own time has
   NO term for the generation at any k (older labels). This is a firm prediction: the answer to THE QUESTION for the
   older labels is no, for a structural reason. Tick's own places: I expect T_k to depend on the place already at
   k = 4 (run 1977) and still at k = 5, 6; no pattern predicted.
4. Spatial parts. For ladders: the k cyclic shifts of ((k-1)/2, ..., -(k-1)/2); at k = 5 five vertices with products
   (10, 0, -5, -5, 0), at k = 6 six with (35/2, 5/2, -13/2, -19/2, -13/2, 5/2). At k = 5 the four older generations are
   four of the five vertices and the fifth vertex is o_X's (it gets one). But at k = 5 only the ten-type states
   (Q, u^c, e^c in SU(5)'s 10) are ladders; d^c and L (the 5-bar) should sit on PAIRS of vertices (generation, fifth),
   |s|^2 = 20 + 2 s_i.s_X = 20 or 10, and nu^c on a difference (a root of the chain). So I predict: at k = 5 the m^2
   of the frame of d^c and L takes two values across the four generations (the first sign of a generation in a
   number, not only a direction), while own time does not.
5. Mass terms. Frames close (linear). Lepton against down: the joining root is the same root for the lepton and the
   down triple of a given pair (older labels: 12 joining roots for 96 triples; tick's labels: the ten), so its numbers
   are equal at every k by construction: lepton = down persists in the joining root. Whether the left and right
   frames (T_a, m2_a, T_b, m2_b) differ between lepton and down more than at k = 4: I do not know. I expect more
   distinct values of m^2 of the joining root at k = 5, 6 than at k = 4 (4 and 8 there) but all of order ten, no wide
   spread: nothing like 1 : 200 : 3500.
6. Colour (nodes 1, 3) and the weak reflection (node 2) are perpendicular to every chain up to k = 6: still shifts
   along time only, spacing of own times k f(g): 2k for colour (8, 10, 12), 3k for weak. What leaves the fixed set:
   at k = 5 the roots of D5 with node 5 (B - L's direction, SO(10) outside SU(5)); at k = 6 the roots through the hub
   (SU(5)'s leptoquarks, hypercharge). At k = 7 (hub in the chain) colour and weak both break. One colour space-like:
   not predicted.
7. No step for five and six links (CRY-1516). An eight-link ladder frame does not exist by this recipe (length bound).
