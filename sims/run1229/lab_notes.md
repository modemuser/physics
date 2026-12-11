# Run 1229: the tick as a graph of events of two

Lean: `TopDown/Rule/TickAsGraph.lean`.

**Searched first.** `TickAsRounds` (25 Nov) is the only place the tick is written as rounds of meetings of two; BOXES had "thirds: not shown" as a lead. Run 1040 (18 Nov) has thirds for a body's move (three moves along one axis, a third of a turn after each). `Kinds.mass_law`: rules "these pass, the rest bounce" with a phase on what bounces. No run of a graph of events.

**Built.** No rule at a place with a sum over its links. Only:
- an event: two amounts in, two out, (sum, difference)/√2. A round is one layer of events: every pair of wires at a place that differ in one sign;
- a turn on a single wire: the sum's wire turned back by the body's angle θ, each difference's wire turned forward by θ and flipped (θ = 0: the wave, plain flips);
- travel.
Three forms, each against the plain rule of `netlib` (`sent out = (2cos θ/q)·sum − e^{iθ}·own`), amount by amount on every link at every tick:
1. eight links, rounds, turns, rounds at the place, then travel;
2. eight links, in thirds: rounds at the place, turns, then for each axis its round and one step along that axis. The amounts pass through whole-number points between the places;
3. four links (diamond): two rounds, turns, two rounds at the place, then travel.

**Predicted before.** All three agree with the plain rule to rounding (they must if `rounds_then_turns` and `tick_in_thirds` are right; a difference would be my bookkeeping). So a check of the graph, not a new measurement.

**Results** (box 56; tests of run 1228: a wave, a fall in a heavy body's laid-down field, a lone body with its own field in time).
| Form | Wave: roundness, rule / graph | Fall in 60 ticks, rule / graph | Lone body moved, rule / graph | Largest difference of any amount on any link |
|---|---|---|---|---|
| eight, at the place | 0.6074 / 0.6074 | 4.151629 / 4.151629 | 0.000420 / 0.000420 | 3e-14 |
| eight, in thirds | 0.6074 / 0.6074 | 4.151629 / 4.151629 | 0.000420 / 0.000420 | 3e-14 |
| four, at the place | 0.6081 / 0.6081 | 4.160479 / 4.160479 | 0.000420 / 0.000420 | 2e-14 |

One tick on the eight links: 24 events of two a place (six rounds of four) and eight single turns. In thirds: after the first and the second third nothing is on a place (share 0), after the third all of it is back on places.

**Prediction held.** The graph is the rule, for the wave, the falling body and the body with its own field.

**What it is and is not.** By construction once the two theorems hold: it checks my wiring, it measures nothing new. It shows the rule we use, with the body's turn and travel, IS a graph of events of two in, two out with turns on single wires. It does not show that what is underneath is such a graph, nor that a third of the travel is a third of a tick.

**Slip.** First go printed the "share between places" unnormalised (a meaningless −3.7e3); fixed before the full run.

**Limits.** One box. The four-link net only at the place: its travel does not split into thirds this way (a step along the third axis goes by the product of the two signs). The push test left out (same rule, nothing new).
