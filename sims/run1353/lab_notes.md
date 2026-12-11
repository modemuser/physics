# Run 1353: "slightly different to the one before"; the rule at one frame count and at the next

## Searched first
Searched first (28 Nov): `registry.py find` with "frame holds", "amounts on the 240", "sum over roots sixty", "neuron 240 weights", "mean of roots hull", "240 weights", "neuron", "roof frame amounts", "sixty roots"; `seen.py` with "moment roots", "minus mirror rho", "Gosset", "240 numbers", "mirror rho", "mean roots". Found: CRY-020, CRY-021, CRY-022, CRY-023, CRY-024, CRY-025, CRY-033, CRY-034, CRY-036, CRY-039 (the frame, the aim, the shift by a root, the roof as the place, 240 numbers one grain, E9, one family of chi, alpha and omega as shares of a root and its opposite); BOT-268 (holon; its note on the holon as 8 inputs and 240 weights); notes/holon-map-2026-11-26.md ("240 numbers per holon are the learned record" in one holon run). Nothing on the map about an amount on each root, a first or second moment of such amounts, the number 60, or what a frame holds: that question is listed as NOT shown in Physics/Stack/Nine.
Read: Physics/Stack/Nine (frames, shiftBy, mirrorRoot, frame_move), SpaceTwo (closing mirror after theta's mirror is the shift by theta), HubArms (the turn of 30).

## Tested
How many dots a mirror, the rule, E8's turn and a shift move. Mirrors, and the rule, at two frame counts. Exact. Part a (run.py), then part b (run_b.py) after part a's last check failed.

## Predicted before
See predicted.md (saved before the first run).

## Results (computed)
- A mirror in any of the 240 roots moves 114 dots and leaves 126. The rule moves 238. Held.
- E8's turn moves all 240: 8 rings of 30. Held. Round rho's ring the kept number reads 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 0, -1, -1, 0, -2 and back.
- Rule then turn: rings of 4 (five), 10 (six), 20 (eight). Not predicted; reported.
- A shift by any of the 240 roots: 126 dots stay in their frame, 56 go one on, 56 one back, 1 two on, 1 two back. Held.
- Mirror in rho at count 0, then at count 1 = shift by rho. Held. In general (part b) mirror at m then at m + k = shift by k times the pairing, the same for every m. Proven for every root and every nine-vector: FrameHolds.two_mirrors.
- The rule with its minus read as "turn the E8 part round, keep the count": at 0 then at 1 the root comes back and the count moves by minus the pairing; both orders the same. Held as predicted.

## Failed
- An extra check in run.py (not in predicted.md, written from the same expectation): that this reading gives the same move at every pair of counts. FALSE: at m then m + k the count moves by minus (2m + k) times the pairing (part b: m = 1, k = 1 gives -3, m = 3 gives -7). So with the minus on the E8 part only, the frames are not alike.
- With the minus on all nine numbers (it turns the count round too) the two minus signs cancel and the rule at m then at m + k is the same shift as the mirrors, for every m (part b; proven: FrameHolds.two_rules). A single such rule sends count n to minus n plus (its own count) times the pairing.

## Part c (run_c.py; predictions 5 to 8 added to predicted.md before it ran): the grain as frame 0 moved by shifts
- The shift by the top root leaves in their frame exactly the 126 roots of storey 7 and moves exactly the 114 roots of the roof's slab. Held (already in Nine.frame_move with E8Storeys.grade_zero).
- Frame 0 moved by the shift by a root b is the set of roots a + (a, b) delta (checked for 40 of the b against stack.shift_by). It shares exactly 126 of its 240 roots with frame 0, for every one of the 240 b; with b the top root the shared ones are storey 7. Inside such a neighbour the frame counts are -2 (1), -1 (56), 0 (126), 1 (56), 2 (1). Held.
- Frame 0 moved by a doubled wire (square 4; all 2160) shares 84. The guess held.
- 240 distinct neighbours; within two steps 9361 points: squares 0 (1), 2 (240), 4 (2160), 6 (6720), 8 (240).
- Nine's frame 1 (all roots at count 1) is not frame 0 moved by any of those; it shares 56 roots with each neighbour. Held. (By hand it is not frame 0 moved by any shift at all: a moved frame holds a root at count c and its opposite at count minus c.)
- The turn's 8 rings of 30: each holds every root with its opposite; each adds to nought. Held. Nodes by ring: {1, 3}, {2}, {6, 7, 8}, {4}, {5}, and three rings with no node.
So there are two things called "the next frame" on the map: Nine's frame n + 1 (all roots at the next count; a line), and frame 0 moved by a shift by a root (CRY-022; 240 neighbours, a lattice of eight dimensions). They are not the same sets. Under "a frame holds an amount on each of its 240 roots", a frame and its neighbour by a shift have 126 of their 240 numbers in common (the same roots of the stack) and 114 not; for the top root the 114 are the roof's slab.

## Slips
Prediction 4 was stated only for counts 0 and 1 and I took it for a statement about any two neighbouring frames. It is not.

## Limits
Nothing says the machine does a rule, or two, in a day. The shift is Nine's; that a day is a shift is put in (stack.py says so).

## What it is and is not
It is the textbook fact that two mirrors a step apart make a shift, checked and proven on the crystal's own objects with the place rule's root. It is not a derivation of what a day does.
