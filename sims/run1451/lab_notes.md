# Run 1451: the place of four by wiring, exclusive outputs, and what a single meeting can mark (top-down bridge, 28 Nov)

Part of the top-down attack on BOT-131 (notes/nuts/top-down-bridge-2026-11-28.md). One worked
check by exhaustive count of the requirements on a small net: a place of four links, each link a
bundle of W wires read by noughts minus ones (TopDown/Bridge/SignedCounts), and the two-slit net of
BOT-312 at two wires a bundle.

## Searched first

As run 1450 (same day, same searches). Found: BOT-310 (the event of two by wiring), BOT-312 (the
two-slit count), BOT-330 (what a mark sees; cross meetings exclusive, wrong shares), BOT-332 (one
mark for one source, open), BOT-333 (the place rule at eight links). Not found: the four-link
place rule by wiring on bundles; when an output of a place is exactly nothing; a count of which
single gates could be a mark that is absent on nothing.

## Tested

- Part A: four incoming bundles of W wires, every pattern (W = 1, 2, 3, 4: 16, 256, 4096, 65536
  starts). Outgoing on link j: a NOT of the own bundle joined with the three others. Checked:
  count = (sum) − 2(own) on 4W wires; the sum of count²/wires over the four links is kept; done
  twice it is 4 times what came in on 16W wires. Counted: for how many starts k of the four
  outgoing links are exactly nothing, and when all of what leaves is on one link.
- Part B: the same with unequal bundles (one link of W' ≠ W wires): is the sum of count²/wires
  kept?
- Part C: the two-slit net at two wires a bundle (source S of 2 wires, nothing V = w ++ NOT w,
  paths S ++ V and S ++ NOT V, a shutter any balanced bundle of 4 wires, ports of 8 wires). For
  every gate g of two inputs (16) and every ordered address (i, j) in a port (64): over all starts,
  does the gate at that address, the same at both ports, (1) never fire at either port when both
  paths are shut (nothing there), and (2) fire at the bright port for some start with both open?
  A mark that is one firing of one gate would need both.

## Predicted before (saved before the first run)

- A: all three identities hold for every start (they are algebra: by hand before the run). For
  W = 1 (single wires): 8 of the 16 starts are three alike and one against, and for exactly those
  everything leaves on the odd one's link (count 4 on 4 wires, a saturated link) with the other
  three exactly nothing; the 2 starts all alike spread evenly (count 2 on each); the 6 starts two
  against two send back minus what came (count −2·own). In general: three outputs nothing exactly
  when three counts are equal and the fourth is their minus.
- B: not kept with unequal bundles (a single wire joined to a two-wire nothing: 1 goes to 2/3).
- C: none. No gate at any address is absent on nothing and present on a source: a balanced bundle
  of four wires shows every pattern on any two of its wires, so "never fires on nothing" forces a
  gate that never fires on two different wires; at an address (i, i) the gate sees one wire twice
  and can only read that wire. I expect the only survivors of (1) to be gates that never fire at
  all there, so (2) fails.

## Results (computed, exhaustive; run.py, results.json)

Part A, the place of four by wiring (outgoing = NOT of own, joined with the three others):

| W | starts | identities broken | outputs exactly nothing: 0 / 1 / 2 / 3 / 4 links | three nothing | of them three equal counts and one their minus | lit link saturated |
|---|---|---|---|---|---|---|
| 1 | 16 | 0 | 8 / 0 / 0 / 8 / 0 | 8 | 8 | 8 |
| 2 | 256 | 0 | 136 / 0 / 96 / 8 / 16 | 8 | 8 | 8 |
| 3 | 4096 | 0 | 2144 / 864 / 432 / 656 / 0 | 656 | 656 | 8 |
| 4 | 65536 | 0 | 37512 / 9216 / 15456 / 2056 / 1296 | 2056 | 2056 | 8 |

The three identities (count = sum − 2·own on 4W wires; sum of count²/wires kept; done twice
4 times what came in on 16W wires) hold for every start. Single wires (W = 1): all alike (2
starts) leave 2 on each link; three and one (8 starts) leave 4 on the odd one's link and nothing
on the other three; two and two (6 starts) leave ±2 on each. Three outputs are nothing exactly
when three counts are equal and the fourth is their minus (every case, W = 1 to 4). As predicted.
(Lean, any size: `TopDown/Bridge/TopDownRequirements.place_four_count`, `place_four_squares`,
`place_four_odd_one_out`.)

Part B, unequal bundles at one event of two: wires (1, 2): kept in 0 of 8 starts; (2, 3): 0 of
32; (1, 3): 0 of 16; (2, 4): 12 of 64. One nought (share 1) joined with the nothing (nought, one)
leaves 2/3. As predicted: the budget is kept in general only between bundles of equal wires.

Part C, one gate at one address as a mark, two-slit net at two wires a bundle: of the 1024
(gate, address) pairs, 88 never fire at either port when both paths are shut: the gate that never
fires (64 addresses) and the gates false on equal inputs (XOR and the two "one and not the other")
at the 8 addresses (i, i). None of the 88 fires anywhere when a source is present (both open, or
one path shut). So no single gate at a fixed address is absent on nothing and present on a
source. As predicted.

## Slips

None in the run. The histogram at W = 2 shows 16 starts with all four outputs nothing (all four
counts nought), which I had not listed in the prediction; it is the trivial case.

## Limits

- Part A: W ≤ 4. Part C: two wires a bundle only, one gate of two inputs at one fixed address, the
  same at both ports; marks made of several gates, of a count over meetings (BOT-330's sorted
  grid), or with a level, are outside this test.
- The place of four here is the four-link rule (1/2)(sum) − (own); the adopted place has eight
  links (two fours joined), not built on bundles in this run.

## What it is and is not

It is: the four-link place rule done by wiring alone on signed counts, with no balanced wire
added (fan-out four and one row of NOTs), exactly, for every start to four wires a bundle; an
exact condition for when everything leaves on one link; a count showing that a mark cannot be one
firing of one gate. It is not: the eight-link place, a mark, or anything that makes the bundles.
