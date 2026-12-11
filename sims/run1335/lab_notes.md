# Run 1335: signs round the independent closed loops of the nets the map uses (BOT-336 box, 28 Nov)

## Searched first
`registry.py find odd loop sign`, `find NOT pairs eight links`; `seen.py loop sign nots`, `seen.py parity of nots`. Found: BOT-336 (open; hostile read batch-read-g), BOT-333 to BOT-338, BOT-217 and its tests (BOT-218 to 222, 233 to 236, 254 to 258), TopDown/Bridge/LoopSign + run 1329 (the Z2 gauge fact, proven; "no net of the map is shown to have an odd loop": exactly what this run tests), Mixed/Bridge/NotsInPairs, TopDown/Bridge/RoundsParity (route counts), TopDown/Horizon/MirrorIsSignFlip (BOT-246: mirrored stretch = plain rule + flip E on the links crossing the edge, conjugated by G), TopDown/Horizon/ReplayByQuarterTurn, TopDown/Quantum/TwoSlits, TopDown/Bridge/SignedCounts (dark and bright ports), TopDown/Bridge/DifferenceTwoLayers (nor_sign), TopDown/Floor/RingClocks (rings of NOTs). No record answers the nets test. Names sims/run1335 free.

## Tested
For a net (places, links), a sign on each link; sign round a closed walk = product; independent loops = links - places + components (proven in LoopSign.classes_count); odd ones counted on the fundamental loops of a BFS tree (the COUNT of odd fundamental loops depends on the tree; what does not depend on it is whether the sign class is zero: all loops even in a suitable frame; if not zero, half of all loops are odd).
The sign of a link is NOT given by the model; each reading below is PUT IN.
(a) places with eight links (tick8 / scatter8: out = (1/4)(sum) - own, rows of M = J/4 - I: off-diagonal +1/4, diagonal -3/4), tori with hops (+-1,+-1,+-1): plain torus period 2,3,4,5; body-centred torus (coordinates all of one parity) period 4,6,8. Link = pair {(x,s),(x+s,-s)}.
 R1 a link's sign is the sign of the rule's own-entry on it (-1): every link -1 (a NOT on each link's count, EightWires.not_is_minus).
 R2 sign of the off-diagonal entries (+).
 R3 a sign on a CORNER, not a link: arrive on slot k, leave on slot k': -1 if k'=k (the own entry), + else. Graph of arrival states (place, slot), 8 successors each.
 R4 the whole place rule is minus a reflection (BOT-333): a minus on all eight links, eight NOTs a place, even.
(b) rings of NOT gates (TopDown/Floor/RingClocks), n=2..12; the two-slit net at wire level (source wires S (3), V (2); port count: dark = P ++ flip Q, bright = P ++ Q; P = S++V, Q = S++flip V; each source wire has one route through each path, joined at the port's count); NOR gate nets of runs 1257/1277 (W-a1, a2, a3, a4 to layer 8; W-b three pairings, carry and fresh, to layer 9) with R5: a wire into a NOR carries -1 (nor_sign: -1/2 on each input, Fourier first order), put in; Fourier coefficients of NOR and NAND.
(c) horizon as BOT-246: stretch S, flip E on links crossing the edge of S: ring of 12 with S = 6 places; 3D torus 4^3 with a slab, one place, a 2x2x2 block; bcc period 6 with R1 plus a slab's edge flips; and, as a contrast, a single seam (one cut that is not the edge of a set) on the ring and on the 3D torus.

## Predicted before
predictions.md (saved before the first real run). The lead's three predictions are quoted there.

## Results (computed; run.py, results.json; nothing random)
(a) loops = links - places + 1 (one component): cubic 2: 28 (multigraph, 8 parallel links per pair), cubic 3: 82, cubic 4: 196, cubic 5: 376; bcc 4: 49, bcc 6: 163, bcc 8: 385.
 R1: odd class ZERO on cubic 2, cubic 4 and all bcc nets (bipartite: relabel one sublattice); NONZERO on cubic 3 (52 of 82 BFS loops odd) and cubic 5 (148 of 376). The odd loops are the odd-length loops, i.e. wrap-arounds of an odd period: a fact of the boundary condition, not of the rule. R2, R4: zero everywhere (trivial).
 R3: class NONZERO in every net (336 of 452, 858 of 1513, 2688 of 3588, 3714 of 7001, 672 of 897, 1980 of 3025, 4296 of 7169 BFS loops odd). An odd loop here is a closed walk with an odd number of turn-arounds (reflections). No relabelling of the arrival states makes every reflection +: the non-reversal transitions tie the states together and the reversal then needs opposite labels. So the lead's prediction "free nets have only even loops" FAILS for the reading that takes the rule's own entries as they stand; it holds for R1 on even-period/bcc nets and trivially for R2, R4.
(b) rings of NOTs n=2..12: one loop, odd exactly for odd n (matches TopDown/Floor/Twist, BOT-217's odd ring).
 Two-slit wire net: the loop at a source wire (route through path 1 and path 2 to the port's count) is odd exactly when that wire's coefficient in the port's signed count is 0 (cancels, a difference), even exactly when it is +-2. Dark port: the 3 S loops odd, the 2 V loops even; bright port: S even, V odd. (Both ports have odd loops; each wire is odd at one of the two ports. The dark port's count is sc P - sc Q = 2 sc V; the bright port's 2 sc S: SignedCounts.dark_port, bright_port.) By hand for two routes: the coefficient is (+-1) + (+-1), zero iff the two NOT counts differ in parity. For three or more routes the coefficient is not decided by the loop sign.
 NOR nets with R5 (-1 on every wire): layered nets with wires only to the next layer (W-a1, a2, a4) and W-b fresh: no odd loop (bipartite by layer: relabel alternate layers, i.e. read them as NAND: De Morgan; this is the tower's NOR at the floor, NAND above). W-a3 (a wire from two layers back): odd loops (340 of 510 BFS loops). W-b carry (wire carried to a later layer): 10, 38, 30 odd of 91 for consecutive, halves, fold. 
 NAND has the same first-order coefficients (-1/2, -1/2) as NOR; they differ in the constant (+1/2, -1/2) and the product term (-1/2, +1/2): a NAND stretch in a NOR net cannot be read as a sign on a wire at all.
(c) With E on the edge of S: every loop even (ring: the one loop crosses twice, even; 3D torus: loops cross 0 or 2 times, all even, slab, one place, block; bcc6 with R1 and slab: even, same as without a horizon). So "loops that cross the horizon twice are odd" is FALSE: E is the coboundary of S's indicator (a vertex gauge) and a loop crosses the edge of a set an even number of times. A single seam gives odd loops exactly those crossing it once (ring: 1 of 1; torus 4^3 plane: 16 odd, all with cross=1; cross 0 or 2 all even). That is true by construction and is the TopDown/Floor/Twist ring; it is not the mirrored stretch.

## Slips
First draft of the bcc/slab sign line had a leftover conditional expression; value checked by hand (R1 -1, flipped to +1 on crossing). W-b fresh: I predicted odd loops there; none (they read only the layer before). Counts of odd fundamental loops depend on the BFS tree; only zero or nonzero is invariant.

## Limits
Every sign is a reading put in. Not read as a sign: the magnitudes 1/4, -3/4; the quarter-turn phase -i of ReplayByQuarterTurn (Z4, not Z2); the NAND/NOR difference; q=2 places (own entry 0). Torus periods are finite checks (listed); R1's odd loops depend on the period. No net with the loop's frame at the places (BOT-336's slots and "off-loop slots carried plain") was built: link signs only. The Z4 or gate-level (not wire-level) horizon of GateSeam is not tested. One BFS tree per net.

## What it is and is not
A computation of the Z2 holonomy in the map's nets under stated readings. Nothing derived from bits and ticks; no horizon is derived; the readings R1 to R5 are not adopted.
