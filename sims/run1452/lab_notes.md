# Run 1452: which wirings of two bundles into two doubled bundles keep the budget? (top-down bridge, 28 Nov)

Part of the top-down attack on BOT-131 (notes/nuts/top-down-bridge-2026-11-28.md). The amounts
level forces the event of two from "adds, takes as much of one as of the other, done twice gives
back" (BOT-008) or from "adds, keeps the squares, alike" (BOT-010; "without alike any angle would
do"). Question here, on whole counts: among ALL wirings by fan-out and NOTs, which keep the budget
(the sum of count²/wires)?

## Searched first

As run 1450 (same day). BOT-310 (the event of two by wiring), BOT-313 (whole-number turns: only
|a|, |b| ≤ 1 need no balanced wires), BOT-008, BOT-010. Not found: a classification of the
budget-keeping wirings; bare fan-out against the budget.

## Tested

Two incoming bundles A, B of W = 2 wires (and W = 1 beside it). Two outgoing bundles of 2W wires.
Every outgoing wire is one of: an incoming wire, its NOT, a fixed nought, a fixed one (10 sources
at W = 2). An outgoing bundle is a bag, so the wirings are pairs of multisets of 4 from 10
(715 × 715 = 511225). Kept: count(out1)²/4 + count(out2)²/4 = count(A)²/2 + count(B)²/2 for all
16 starts. Counted: the kept wirings, and what their counts are as functions of the incoming
counts. Also: the bare copy (out1 = A twice, out2 = B twice; and A, B each handed to two links).

## Predicted before (saved before the first run)

- At W = 2 every kept wiring has counts (± n_A ± n_B, ± n_A ∓ n_B) (the event of two up to a
  NOT on a whole output and the order of outputs), built as: each outgoing bundle holds every
  incoming wire exactly once, bare or through a NOT, with the NOTs such that it reads ±n_A ± n_B
  and the two outputs have opposite relative sign. No fixed wires. By hand before the run: the
  kept form 2(n_A² + n_B²) has rank two, so the two outgoing counts are whole-number combinations
  p n_A + q n_B, r n_A + t n_B with p² + r² = 2 = q² + t², pq + rt = 0, so all four are ±1.
  That gives 2·2·2 = 8 sign choices for (p, q, r, t) ... each realised by one bag pair, so I
  predict 8 kept wirings (as ordered pairs of bags). I am not sure no wiring mixes single wires
  of a bundle unevenly (e.g. one wire of A twice): the rank argument says no.
- At W = 1 the test is empty of force (every count squared is 1): many wirings keep it. Predicted:
  more than 8.
- Bare fan-out (a bundle handed on twice with no doubling) doubles the budget; never kept except
  from nothing.

## Results (computed, exhaustive; run.py, results.json)

| W | bags | wirings (ordered pairs of bags) | keep the budget for every start | their counts |
|---|---|---|---|---|
| 1 | 21 | 441 | 60 | 8 are (±n_A ± n_B, ±n_A ∓ n_B); 52 others (among them ±2n_A with a balanced pair, and forms that are no whole combination of the counts) |
| 2 | 715 | 511225 | 8 | all 8 are (±n_A ± n_B, ±n_A ∓ n_B): the event of two, up to a NOT on a whole output and the order of the outputs |

At W = 2 the kept wirings are exactly the eight predicted: each outgoing bundle holds every
incoming wire once, bare or through a NOT, no fixed wire. At W = 1 the test has no force (every
count squared is one) and 60 wirings pass, as predicted (more than 8).

Bare fan-out (a bundle handed to two links, no doubling): the budget doubles; kept only from a
balanced bundle (2 of 4 starts at W = 2, 6 of 16 at W = 4, none at odd W).

Predictions: all held. (Lean for the whole-number step: `TopDown/Bridge/TopDownRequirements.doubling_forces_event`.)

## Slips

None.

## Limits

- W = 2 only as the case with force; W = 4 has 20 sources and about 10^7 bags, not run. The
  rank argument (by hand) and the Lean theorem on whole-number combinations cover every W for
  outputs whose counts are whole combinations of the incoming counts; that a kept wiring at
  larger W must be such a combination is by hand (the kept form has rank two).
- Outgoing wires are copies, NOTs and fixed wires only: no gate of two inputs inside the event.
  A wiring through gates of two inputs is outside this class.

## What it is and is not

It is: on whole counts, with the wires of a link doubling once, the event of two is the ONLY
wiring that keeps the budget; "takes as much of one as of the other" is not asked, it follows.
It is not: a reason from the machine why the budget is kept, nor why wires double.
