# run 1333: what keeps the budget, redone where the test has force (28 Nov box)

## Searched first
registry find (budget kept event two wires; gate layer budget count function), seen.py (count squares gate layer bundle; gate one layer count to count; parallelogram event of two).
Found: QUA-022, BOT-009 (square is the only kept power; event of two), the corrected share
record (TopDown/Bridge/TopDownRequirements.share_is_square, run 1450), run 1452 (copies, NOTs and fixed wires
only: 8 of 511225 wirings at W = 2, 8 of 736145424 at W = 3 by the second read), and the second
read's finding that with one layer of two-input gates at W = 2, 24 non-event count pairs keep the
budget because n^4 = 4 n^2 for |n| <= 2. Not found: a test at W >= 3 with gates. Name sims/run1333 was free.

## Tested
A link is a bag of wires, count n = noughts minus ones. Two incoming bundles of W wires, counts
(n1, n2); two outgoing bundles of 2W wires, each wire a source: a constant, an incoming wire or its
NOT, or one gate of two incoming wires (one layer). Budget kept: m1^2 + m2^2 = 2 (n1^2 + n2^2)
for every start (the sum of count^2/wires, put in from the top as a guide). Outputs must be
functions of (n1, n2) alone (bags). Gate sets: (A) all 16 gates; (B) NOR with NOTs on wires and outputs
(= the 8 AND-type gates, no XOR); (C) strict NOR: NOR of two raw wires, NOT only on a whole
output wire (so NOR and OR), plus wires, NOTs of wires, constants.
Exact search at W = 2 (check against the second read) and W = 3 (meet in the middle over half bags,
keys = the part of the count vector that is not a function of the counts). Hand argument for W >= 4.
Two levels: the step is applied twice (the bundles doubled); for each W = 3 survivor the count map
is fitted as a polynomial and the budget checked at level 2 on the reachable counts and on all
counts of 6-wire bundles.

## Predicted before (saved before the first real run)
- By hand: every two-input gate is a polynomial of degree <= 2 in the signs of its wires; a sum that
  is a function of the counts is then a quadratic polynomial q(n1, n2). q1^2 + q2^2 = 2(n1^2 + n2^2) is
  degree 4 against 2. On the grid of counts (W + 1 values per count) a degree 4 identity is forced to a
  polynomial identity once W + 1 >= 5, i.e. W >= 4, and then q is linear, c = 0, L^T L = 2 I with
  entries in half integers, so entries are +-1: the event of two up to signs. At W = 3 a count takes
  4 values and n^4 = 10 n^2 - 9 aliases, so non-event survivors are possible at one level.
- W = 2: reproduce the second read: 32 count pairs, 24 not the event (all 16 gates).
- W = 3, all 16 gates: I predict the event only, 8 ordered count pairs (4 sign choices of the first
  output, 2 of the second). If there are others, they are aliases (n^4 = 10 n^2 - 9), they are quadratic,
  and they die at level 2 (6-wire bundles: counts -6..6, 7 values).
- NOR-only: the same or fewer; the event needs XOR-free realisation (wires only), so it stays.
- W >= 4: only the event (proof by hand); no search.

## Results (computed, exact: run.py, results.json; by hand where said)
Count maps (m1, m2) from 2W-wire output bundles whose wires are sources of one layer, each a function of (n1, n2); budget kept for every start:

| W | gates | sources | distinct count functions (all quadratic polynomials) | pairs keeping the budget | the event (up to signs) | not the event |
|---|---|---|---|---|---|---|
| 2 | A all 16 | 70 | 1025 | 32 | 8 | 24 (second read reproduced) |
| 2 | B NOR with free NOTs (8 AND-types) | 58 | 631 | 32 | 8 | 24 |
| 2 | C strict NOR | 22 | 171 | 8 | 8 | 0 |
| 3 | A all 16 | 164 | 287 | 72 | 8 | 64 |
| 3 | B NOR with free NOTs | 134 | 223 | 32 | 8 | 24 |
| 3 | C strict NOR | 44 | 71 | 8 | 8 | 0 |

- Prediction failed in part: at W = 3 with all 16 gates (and with NOR plus free NOTs) the event is NOT alone: 64 (24) other count pairs keep the budget at one level. They are the aliases predicted as possible: for example m1 = 3/4 - n1 + n2^2/4, m2 = -3/4 - n1 - n2^2/4 at W = 3 (n2^2 in {1, 9}, so n2^4 = 10 n2^2 - 9). Strict NOR (C): the event only, at W = 2 and 3.
- All of them fail at level 2: every non-event pair (24 at W = 2, 64 and 24 at W = 3) was fitted as the exact quadratic polynomial and the step applied again: the budget is broken on the reachable counts (the images) and on all counts of the doubled bundles, for every one of them (0 survive).
- By hand (proof), W >= 4, all gates of two inputs, one layer: each source is a polynomial of degree <= 2 in the signs; an output that is a function of the counts is a symmetric one, so a quadratic polynomial q(n1, n2) (e2 = (n^2 - W)/2). q1^2 + q2^2 - 2(n1^2 + n2^2) has degree <= 4 in each count and vanishes on the grid of W + 1 >= 5 values, so it is zero as a polynomial. Top degree: h1^2 + h2^2 = 0, so h = 0; then c1^2 + c2^2 = 0 gives c = 0; the linear part L has L^T L = 2 I. The coefficients of n are in half integers (a two-input gate's signs polynomial has coefficients 0, +-1/2, +-1; checked on every one of the quadratics found), so each column has k^2 + l^2 = 8, i.e. +-1, +-1, and rows are orthogonal: (m1, m2) = (e1 n1 + e2 n2, +-(e2 n1 - e1 n2)), the event of two up to signs and the order of the outputs: 8 count pairs. Not searched at W = 4 (about 3 x 10^8 half bags); the proof is by hand and the W = 2, 3 searches show every realisable count map is quadratic (287, 223, 71 and 1025, 631, 171 of them) and all coefficients are in half integers.
- Two levels, by hand beyond W = 3: the step applied twice has to keep the budget at the doubled bundles (2W wires, counts -2W..2W). For W = 3 that is 6 wires, W >= 4 in the proof: the budget at level 2 forces the event for any realisation there, so no aliasing map survives two levels, whatever the gate set A or B.

## Slips
- First prediction ("W = 3: the event only") was too strong for A and B; the aliasing it allowed for did occur. Gate sets A and B at W = 3 are not clean at one level.

## Limits
- One layer of two-input gates only (a gate of gates would give degree 4 outputs; not tested). Outputs of exactly 2W wires each (the event's doubling); constants padded. Counts only through bags; ordered or tagged readings (BOT path item 2) not touched.
- Level 2 for the W = 3 aliases is by the fitted polynomial of the count map and by the W >= 4 proof at the doubled size (6 wires); the literal gate layer at 6 wires was not searched (not needed: no non-event map keeps the budget there).
- The budget (sum of count^2/wires) is the top's square, put in from the top as a guide; this run does not derive it. Strict NOR (C) is the narrowest reading of "NOR only"; B lets NOTs on inputs, which makes all eight AND-type gates.
- W = 4 not searched exactly; W >= 4 rests on the hand proof (an elementary polynomial argument).

## What it is and is not
It is: the first job of the corrected path, where the test has force: the event of two is the only count-to-count step of one gate layer on bags that keeps the budget over two levels (W >= 3 by search plus level 2, W >= 4 by proof at one level). It is not: a derivation of the budget, a statement about gates of gates, ordered readings, or real amounts. No Lean.
