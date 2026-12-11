# Run 1334 predictions (saved before the first run, 27 Nov for 28 Nov)

Tested: the middle reading between a bag and an order: each wire carries a tag (new, not on the map) saying only where it came
from; a link is a bag within each tag class. Tags: last1 (side A/B of the last event only), last2 (last two sides),
roundB (the round of the last arrival as the B side, 0 if never), rotor (that round mod 3: values 1,2,0 then 1,...),
parB2 / parB3 / weightB (number of B-sides in the history mod 2 / mod 3 / exactly), path (full history: the order reading).

Searched first: registry find (tag round bag order; hand cyclic order thirds), seen.py (origin tag wires; rotor cyclic): nothing
tests an origin tag. Related: BOT-339 (fixed order, a hand), run 1450 B, run 1328, TopDown/Bridge/RoundsParity (counts are order blind).

Predictions:
1. Part 1 (share rules kept, dimension of the solution space, nothing at nought): bag 1; path (order) 3 below the top at 4 wires.
   last1: 1 below the top (lower levels forced onto the bag by the sum of the two outputs), but extra free weights at the top
   level (a function odd in the B total), so the total dimension is more than 1. Every tag that sees more than the last round
   (last2, roundB, rotor, weightB) keeps more than the square below the top too. So I expect: the square is NOT the only kept share
   for any reading that sees the order of more than the last round; unique only within the lowest classes.
2. Part 2 (six orders on eight links, three rounds, tagged counts): the untagged counts are the same in all six orders (known).
   last1 sees only the last axis: no hand (the two cyclic classes coincide up to a turn of the axes). parity and weight tags: no hand.
   roundB (names exact) sees all six orders as different, and the two cyclic classes differ: it sees a hand.
3. Part 3: the three-valued rotor tag sees the cyclic order at three rounds (two classes) but keeps more than the square below
   the top. If it does, the middle reading does not give "square unique and an order seen": the tension stays.
