# Run 1351: an amount on each of the 240 (candidate C)

## Searched first
Searched first (28 Nov): `registry.py find` with "frame holds", "amounts on the 240", "sum over roots sixty", "neuron 240 weights", "mean of roots hull", "240 weights", "neuron", "roof frame amounts", "sixty roots"; `seen.py` with "moment roots", "minus mirror rho", "Gosset", "240 numbers", "mirror rho", "mean roots". Found: CRY-020, CRY-021, CRY-022, CRY-023, CRY-024, CRY-025, CRY-033, CRY-034, CRY-036, CRY-039 (the frame, the aim, the shift by a root, the roof as the place, 240 numbers one grain, E9, one family of chi, alpha and omega as shares of a root and its opposite); BOT-268 (holon; its note on the holon as 8 inputs and 240 weights); notes/holon-map-2026-11-26.md ("240 numbers per holon are the learned record" in one holon run). Nothing on the map about an amount on each root, a first or second moment of such amounts, the number 60, or what a frame holds: that question is listed as NOT shown in Physics/Stack/Nine.

## Tested
An amount on each root (240 numbers). The first moment (sum of amount times root, a vector of eight). Whether moving amounts with the roots goes with moving the vector. How the 240 numbers split. Exact integers; ranks modulo the prime 2147483629, made exact because the kernels found add to exactly 240. Test patterns: a random choice with fixed seed 1351 (settings, not chance in the model).

## Predicted before
See predicted.md (saved before the first run).

## Results (computed)
- Moving then summing = summing then moving, for the rule and the eight node mirrors on 20 patterns. Held. (Proven for every pattern and any such map: FrameHolds.moment_moved.)
- First moment: rank 8, kernel 232. Held.
- A vector spread by pairing and summed back: 60 times itself (eight nodes). Held. (Proven for all: FrameHolds.spread_and_back.)
- Pairings from one root: 2 (1), 1 (56), 0 (126), -1 (56), -2 (1): five kinds.
- The pairing to the power k as a 240 x 240 table, eigenvalue (how often): k=1: 60 (8), 0 (232). k=2: 120 (1), 24 (35), 0 (204). k=3: 72 (8), 12 (112), 0 (120). k=4: 144 (1), 48 (35), 24 (84), 0 (120). Sums 240 each, traces agree. All as predicted.
- So the 240 numbers are 1 + 35 + 84 (alike on a root and its opposite) and 8 + 112 (opposite on them). The total sees the 1, the second moment (a symmetric 8 x 8 table, rank 36) the 1 and the 35, the first moment the 8, the third the 8 and the 112, the fourth the 1, 35 and 84. The four moments fix all 240 numbers.
- The vector of eight is among the 240 numbers once. The refuting outcome (twice or not at all) did not occur.

## Slips
"Exactly five parts that the mirrors do not mix, each once" in predicted.md needs that the mirrors keeping one root carry each of the 56 and the 126 around as one family. That is textbook and was not checked here. What is computed: the five joint eigenspaces of the pairing tables have sizes 1, 35, 84, 8, 112.

## Limits
Sizes computed, not in Lean. Nothing says a frame does hold 240 amounts.

## What it is and is not
It is linear algebra on functions on the 240 roots. It is not a dynamics: nothing here says which pattern a frame has or how it changes.
