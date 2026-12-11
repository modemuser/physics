# Run 1432: sixteen positions (eight wires and their NOTs), the pair grid, and the body's turn

Part of the eight-wires exploration of 28 Nov (the integrator's guess, not ours, not adopted).

## Searched first
As runs 1430 and 1431. BOT-311 (the square of a signed count is the grid of all ordered pairs), BOT-318 and TopDown/Bridge/LayerParity (a difference needs wires of both parities of depth in one bundle), BOT-240 (the Z2 grading as a lead), MAT-135 (the piano's sixteen is four kept pair parities), TopDown/Floor/HubAndBox.parity_is_key_parity.

## Tested
1. Sixteen positions: wire i and NOT wire i for i = 1..8, with weights +e_i and -e_i. Count the unordered pairs of different positions and their summed weights; count the choices of one position from each wire and its NOT, with half the summed weight.
2. The grading: for roots a, b whose sum is a root, is the kind of the sum the sum of the kinds (pair 0, sign pattern 1).
3. What the pair grid of one bundle of eight single wires holds: the 64 products of signs; how many different grids over the 256 patterns; whether the grid tells the even patterns from the odd; the tie to the piano's four pair parities (pairing k with k+4).
4. The sign patterns the event of two itself makes: the rows of one, two and three rounds; how many minus signs.
5. The body's turn: the rule (2cos θ/8)·(sum) − e^{iθ}·(own) with wire swaps and NOTs in pairs; exact test whether the product with a pair reflection can have finite order (its trace must be an algebraic integer), for turns θ = k·π/24.

## Predicted before (written before the first run)
The integrator's: "a link is eight wires and their eight NOTs: sixteen positions; all pairs of sixteen: 120; the even sign patterns: 128".
Mine:
- R1. 120 pairs of positions = 8 (a wire with its own NOT, weight nought) + 112, and the 112 summed weights are the 112 signed pairs, each once. 256 choices, 128 even, and those are E8's sign-pattern roots.
- R2. The grading holds for every such pair of roots (it must: by run 1430 the kind is the parity of the node-1 coefficient, which adds).
- R3. The grid of one bundle sees the pattern only up to a NOT on all eight: 128 different grids, each from a pattern and its opposite. It does tell even from odd (eight is even: the product of four pair products is the parity). With the piano's pairing the parity is the product of its four pair parities; E8's 128 patterns are the chords of the 8 renders whose key is even.
- R4. Rows of one round: one minus sign in the difference rows (odd). Two rounds: 0 or 2. Three rounds: 0 or 4. So from the second round on, the event of two puts its NOTs on an even number of wires.
- R5. Finite order is possible only at θ = 0, π/2, π (mod π): the light rule, and the pure own-turn. For every other tested turn the trace is not an algebraic integer, so the patterns do not close. This is a limit of the guess: it is about the rule without a turn.

## Results
All computed, exact, one round (`run.py`, `results.json`).
- R1 holds: 120 = 8 + 112, the 112 summed weights are the 112 signed pairs each once; 256 choices, 128 even.
- R2 holds: for all 13440 ordered pairs of roots whose sum is a root the kinds add (2688 pair + pair, 3584 each of the other three). As said, this follows from run 1430's P2.
- R3 holds: 128 different grids, each from a pattern and its opposite; the parity is the product of the four pair products of the pairing k with k+4; 16 renders, each all even or all odd, 8 even; the sum over the grid is the square of the signed count for all 256.
- R4 holds: minus signs a row: one round 0 or 1; two rounds 0 or 2; three rounds 0 or 4. The eight rows of three rounds and their opposites are 16 of E8's 128 patterns.
- R5 holds for the 25 turns tested (θ = k·π/24, k = 0..24): (λ − 1)/2 with λ = −e^(−2iθ) is an algebraic integer only at k = 0, 12, 24.

## Slips
- The last check (the trace formula at θ = π/3 on the actual matrices) printed `1/2 - (-1)**(1/3)/2 + (-1)**(2/3)/2` instead of 0: sympy did not simplify. By hand it is (1 − e^(iπ/3) + e^(2iπ/3))/2 = 0. Not rerun.

## Limits
- R5 tests a necessary condition on 25 turns; the general statement (only θ = 0 and π/2 mod π) is by hand in the notes.
- The sixteen positions are a count. In signed counts a NOT is a minus sign, so a wire and its NOT carry one number, not two.

## What it is and is not
It is the counting behind "sixteen positions, 120 pairs, 128 even patterns", with what speaks against reading the 120 as meetings. It is not a construction of E8's algebra from a bundle.

