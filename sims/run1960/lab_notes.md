# Run 1960: are the five places literally five χ?

Context: the old map's 'five χ a cell'
(BOT-067, 076 to 078: n lines carry 2n amounts and have n(n-1)/2 meetings, equal only at five) and CRY-1622's five places.

## Searched first
`registry.py find` (rings chi five; day vector sum five roots) and `seen.py` (five rings chi; sum of five roots): BOT-067/076/077/078,
MAT-049 (five χ a cell), CRY-1619 (k χ that all meet: products -1, none of four in E8), CRY-1622 (places, tens, five-bars, movers),
CRY-056 (f = <α, b>), CRY-1508/1509 (classes of counts). Nothing says the day vector is a sum of five roots.

## Tested
Tick's-frame labels, standard order, exact integers. For each ten-type state (kind and gauge weight) the five roots, one per place:
Gram matrix, sum, differences, the tick's action; all sets of five roots with mutual products +1; the five-type roots; all 256 orders.

## Predicted (before running)
P1 the place weights themselves are not roots (a simplex of norm 4/5), so 'literally' must mean five roots, one per place.
P2 the five roots of one ten-type state have all mutual products +1 (Gram I + J), sum of norm 30.
P3 for the charged antilepton the sum is the day vector b or its opposite (b has norm 30 and lies in the gauge five as (2,2,2,-3,-3)).
P4 their differences are the movers.

## Results (out.txt)
All four held. P1 was not separately computed (it is by hand: the place part of a ten is one corner of a simplex).
- 20 ten-type states, each on all five places; in every one the five roots have all mutual products +1; the sum has norm 30.
- For e^c the sum is exactly -b; for its opposite, b. So b = sum of five roots, one per place, pairwise +1, and the day sum of any
  root is f(α) = <α, b> = sum over the five of <α, χ_k>. For Q and u^c the sums are other vectors of norm 30 (<sum, b> = -5, 20).
- Of the 483,840 sets of five roots with all mutual products +1 (all have a sum of norm 30) exactly 2 sum to +b or -b: these.
- The five have day sum -6 each, counts (24, 6): they are the whole class (24, 6) x 10 with their opposites; in the standard order
  exactly five roots have day sum 6.
- The tick itself carries them round: 1 -> 2 -> 3 -> 4 -> X -> 1 (W, and W^6 the same ring).
- Their 20 differences are roots and are exactly the 20 movers (true for every ten-type state).
- A neutral lepton-doublet root on the pair {i, j} has product 0 with χ_i and χ_j and -1 with the other three: it meets exactly three
  of the five. On {4, X}: it meets χ_1, χ_2, χ_3. This is CRY-1622's 'three is five minus two' as meetings.
- Orbits of the turn of five: ten-type (1, 1; sum norm 30) x 100 roots; five-type (products 0 and 1; norm 20) x 100; movers (-1, 0;
  sum 0) x 20; 20 gauge roots fixed.
- Each such five has six further roots with product +1 to all five.
- In all 256 orders of the tick b is a sum of five roots with mutual products +1.

## Slips
None found. The file's preamble is copied from run 1956.

## Limits
'A χ is a root with its opposite' is the new map's naming; that these five are the five χ of the old 'five χ a cell' is a READING:
the count matches (five, ten meetings = the ten pairs, on which the five-bars sit), the old statement was about lines and amounts.
Mutual products are +1, not -1: with one of each pair replaced by its opposite the product is -1 (a meeting in CRY-1619's sense),
but five roots pairwise -1 do not exist in E8. Not in Lean. Not tried: the same for the old labels; what the six further roots are.
