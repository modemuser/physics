# Run 1329: what a loop with an odd sign does to a place's 240 roots (BOT-336 box, 28 Nov)

## Searched first
`registry.py find loop sign relabelling` and `find holonomy gauge`: BOT-217 (the twist; ring of one-wire gates, TopDown/Floor/Twist), BOT-219 (wire signs pinned), BOT-254/256, BOT-333 to BOT-338 (eight wires; one NOT breaks the tie, NOTs in pairs keep it), Mixed/Bridge/NotsInPairs (odd copy `WRo`, `twisted_scatter_keeps_odd`), TopDown/Bridge/RoundsParity. Hostile read batch-read-g piece 3 asks exactly this. No record states the Z2 gauge fact or the holonomy of a lap on the eight slots. Names `TopDown/Bridge/LoopSign.lean` and `sims/run1329` were free.

## Tested
Places with 8 link slots. A hop across a link is a signed permutation of the 8 slots (put in, a reading); the link's NOT is a minus sign on one slot, all other slots carried plain (put in, a convention). Lap = product of hops. Loops: two places two links, triangle, square; 40 random trials each (numpy seed 1329; slot identifications, which link carries the NOT, and frames at every place are random). Roots rebuilt by meaning (112 pairs, 128 even patterns), checked to be 240 vectors with E8's inner products {-8,-4,0,4,8}.

## Predicted before
See `predictions.md` (saved before the run): odd loop sends the 240 to the odd copy, even loop to itself, whatever the length, slot identifications or frames; two laps return; per-place frames are not invariant, loop sign is; off-loop NOT flips parity (convention).

## Results
All six cells (3 loops x 2 signs, 15 to 25 trials each) as predicted: odd loop: lap = onto the odd copy (112 pairs + 128 odd patterns) in every trial, two laps = onto the 240; even loop: onto the 240. With random frames at every place (about half of them odd, so those places' own copy is the odd one) the lap's parity is still the loop sign. One NOT on an off-loop slot of an even loop sends the roots to the odd copy. A single NOT keeps 112 pairs, sends the 128 to odd patterns (as EightWires.one_not_breaks). Any signed permutation keeps the pairs (2000 random).

## Slips
The run only confirms what the Lean theorems `sp_pat_odd` and `relabel_lap_sign` prove for every hop; it is a check, not a discovery. The first draft of the Lean sum_relabel proofs had placeholder lines, replaced before the check.

## Limits
The hop as a signed permutation of the eight slots is put in: nothing shows a net of the map carries a place's frame that way. The six off-loop slots are carried plain by convention; a NOT there changes the answer, so "loop sign" is the loop links' own only under that convention. No loop with an odd sign is shown to occur in a net of the map (BOT-336's test of the nets is not done here).

## What it is and is not
A by-meaning check of a proven counting fact. Not a derivation of anything from bits and ticks; not a test of the map's nets.
