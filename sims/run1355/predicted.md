# run 1355: which net grows like three? Predictions (saved before the first run, 28 Nov)

Searched first (`registry.py find`: "shifts roots net growth", "wires roof two fours", "frame holds",
"three dimensions space grows", "A3 body-centred"; `seen.py`: "growth exponent net shift", "ball growth dimension",
"four alike sum nought"): CRY-024 (roof's wires are the place's eight links, two fours; the frame is put in),
CRY-019/038 (the 20 roots of rank four), BOT-051 (eight links are two fours; the event exchanges the two sums),
BOT-052 (LATTICE), run 1346 (mirror balls of E8, E9, E10), Physics/Tick/FrameHolds (the place rule v -> <v,rho>rho - v and its
seven turned directions). Nobody has counted the growth of a net of places built from the clean crystal.
Note rebase-rule-at-rest (box B) says: by hand 8, 1, exponential; the old eight steps are four alike with sum nought.

Method: nets given exactly by a step set; ball sizes B(n) by breadth-first search in graph distance (exact, with the
Weyl-group orbit trick where the net is symmetric: B(n) = sum of orbit sizes); potential = the neighbour-mean equation
on the finite part inside a Euclidean radius, centre held at 1, outside held at 0; orbits of the symmetry group
as unknowns (exact linear solve). Fit U(r) = A r^-p - c (c from the far wall) and the plain log-log slope.

Predictions (all by textbook reasoning, nothing run):
1. Control, Z^3 with the eight steps (+-1,+-1,+-1): B(n) = (n+1)^3 exactly, exponent 3; U falls as 1/r (p = 1, fit between 0.9 and 1.1).
2. E8 shift net (240 roots): exponent 8 (n^8 with a large constant); p about 6 (the fit will give 5.5 to 6.5 given the walls).
3a. eight wires +-w_i: cubic Z^8: 8 and p = 6.  3b, 3c: Z^4: 4 and p = 2.
3d. four alike summing to nought from one four: BCC net, exponent 3, p = 1. They are weights, not roots, not halves:
    the projections of the four wires, w_i - (1/4)(sum of the four), norm 3/4, pairings -1/4; times 4 they are vectors
    of D4 of norm 12. The smallest E8 vectors that can be four alike with sum nought have norm 6 (pairings -2);
    no four roots can. The place rule (minus the mirror in rho) is -1 on the sum-zero part of each four and swaps the
    two fours' sums (so it acts on them as the old scattering "sum over four less own", by hand: to be confirmed exactly).
3e. the hub's level-one roots (30, with opposites 60): rank 8: exponent 8 (small n will read higher or lower).
3f. one arm: A1: 1 (line, potential linear); A2: 2 (log); A4 (20 roots): 4, p = 2.
3g. roots orthogonal to a root (E7, 126): 7, p = 5; "the room no force touches" (20, A4): 4, p = 2.
Additional, from the clean crystal's own objects: the hub's three arms give three mutually orthogonal roots (nodes 2, 3, 5):
    simple cubic Z^3 with six steps: 3 and p = 1. The roots of E8 inside the sum-zero space of one four are exactly A3
    (12 roots, face-centred net): 3 and p = 1. Sets of k mutually orthogonal roots give Z^k for every k up to 8.
4. E9 frames: a line (mirror graph from one root: ball growth linear, as in run 1346); potential linear (no fall).
5. E10: (level, frame) plane Z^2: 2, potential like log (not a power); mirror graph: exponential growth, potential
   falls exponentially in graph distance.
Overall: the exponent of a net of steps is the rank of the span of its steps (dimension of the lattice), and the harmonic
potential from a point source falls as r^-(rank-2) for rank >= 3. So many nets built from clean objects grow like three
(A3, three orthogonal arms, four alike), each by a choice of rank; the full shift net is 8; nothing in the clean crystal
selects 3 over 4 or 7 (the place rule singles out 1 + 7 directions: rho and its complement; the 7 is 3 + 3 + 1 by the two fours).
My prediction against the brief: ONLY (3d) is wrong: other natural nets (A3 roots, three arms) also give three.
Failures will be reported plainly.
