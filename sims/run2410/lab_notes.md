# Run 2410: meetings on the holon net: do the mixed-hand proton triples hold? (13 Dec 2026)

**Searched first.** Run 2409 (CRY-NEW-198: meetings on one plate pixel bind nothing; CRY-NEW-199: on the holon net the
18 Q Q Q triples move as one, the 72 with right-handed quarks part). The plate's meeting rules (machine.plate, put-ins):
reflect (<a,b> = -1: (a, b) -> (-b, -a); +1: (a, b) -> (b, a); CRY-1579) and pass (opposite bits, <a,theta> = -<b,theta>
= +-1: both reflected in theta, a + b kept).

**Tested.** `holons.Net` with meetings, two places a meeting can happen ('the obvious one or all'): on one holon
(exactly two chronons at one lattice point), or across an edge (two chronons whose holons differ by a root, each with
exactly one such partner). Rules reflect and pass, crossing rules bit, signed, every. The 72 mixed triples (66 Q d u,
6 X u u), started on one holon, run four years; held = the spread at the end of the fourth year is no larger than the
largest spread in the first year.

**Predicted.**
- N1: meetings on one holon bind none of the 72 (three start together, so no pair is alone; once apart they do not
  meet again), as on the plate.
- N2: meetings across an edge fire far more often, and at least one rule holds some of the 72.
- N3: pass keeps the triple's sum (the proton root), so its charges; reflect does not.

## Results (out.txt; engine `holons.Net` with `meet`, `where`; test `test_loop.test_meetings_on_the_holon_net_do_not_hold_the_mixed_triples`)

Held: **0 of 72 in all twelve settings** (where holon or edge x meet reflect or pass x crossing bit, signed, every).
Meetings summed over the 72 triples and four years: holon reflect 60, 62, 0; holon pass 2, 2, 2; edge reflect 32, 96,
0; edge pass 89, 19, 4 (crossing bit, signed, every).

- N1 (one holon binds none): **confirmed**.
- N2 (edge meetings fire far more and some rule holds some): **failed**. Across an edge they fire somewhat more for pass
  and signed reflect, never more than about one meeting per triple over four years, and none holds.
- N3: true by construction (pass removes g theta from one and adds it to the other; reflect at +1 swaps, at -1 negates
  the sum); not a finding. The run script's own check of it was a placeholder (`or True`): a slip, nothing rests on it.

**Reading.** The triples part within the first day (different hypercharge, different steady drift, CRY-NEW-199), and
a meeting needs two chronons on one holon or one edge apart: after the first day they are too far apart to meet. A rule
that holds a mixed-hand proton has to act before they part, or between holons more than one edge apart.
**Limits.** Meetings only between pairs with exactly one partner; the plate's two rules only; started on one holon.
