# Run 2771: the machine is labels on E8

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Branch run/2771 from line/13 (ec12fddd). Procedure rule 3 (16 Dec): the machine's files are labels on E8's parts, the
holon E8, the chronon a root, the tick w; each file holds only that definition; whatever is computed from them lives in
a module of its own, named by what it computes.

## Searched first
`scripts/registry.py find` (machine labels; machine/tick.py; test_layout_names) and `scripts/seen.py` (test_layout_names;
labels on E8; 16 Dec split): no record of this move. Found: run 2759 (the four-way move, test_layout_names: machine is
three modules tick, chronon, holon; the holon a thin wrapper of math.e8; machine.holon added by the coordinator) and
run 2751's table. New here: the label files are cut to their definitions, the readings leave the machine, and what
cannot yet come from E8 is stated as targets. test_layout_names already held "the machine is three things"; it said
nothing about what the three files hold.

## Tested (targets first: src/python/physics/tests/machine/test_labels.py)
1 (a) each label file defines only its label: tick {STANDARD_ORDER, LITERAL_ORDER, applied, tick_matrix, tick_order}
  (+ DAY by import), chronon {step}, holon {State, start, step};
1 (b) each reads physics.math.e8, physics.math.counts (which itself reads math.e8 alone), its sibling labels and the
  settings (config tick_element) and nothing else;
1 (c) no name in machine/ says a reading (bit, count, level, ring, sum, frame, generation, latch, turn, orbit, log,
  meet, bond);
the holon steps its chronons (holon.step(s) = (w alpha for alpha in s), DAY steps bring it home); the chronon is a root
carried by w;
3 what cannot yet come from E8 alone: E8's roots from its diagram; theta found, not typed; DAY = order(w) = 30 = h; and
the expected failures: the diagram, the order of the nine reflections, theta as the read-out, the tick being the nine
reflections rather than E8's own Coxeter element.

## Predictions
(a), (b), (c), the holon and chronon tests RED before the move, green after. Roots from the diagram green already (the
closure in math.e8). theta typed: RED, and green if math.e8 finds it as the highest root (no cycle: the closure uses
s_1..s_8 only). The order target fails because bits of a named root differ across the 256 orders; the theta target fails
because reading against other roots gives another census. Held, with one slip (below).

## Results
RED (before the move): FAIL (a) 24 extra names in tick.py; FAIL (b) tick reads physics.cache and physics.math.counts,
chronon physics.bus and physics.math.counts; FAIL (c) 24 reading names; FAIL holon/chronon (no chronon.step); FAIL theta
typed; ok the three labels, ok roots from the diagram, ok DAY; 4 xfail.
GREEN (after): 9 ok, 4 xfail.

The table (old -> new), each with its side and reason:

| old (physics.machine...) | new | side | reason |
|---|---|---|---|
| tick.bits, counts, mean_square_bit, _THETA_ROW, _powers(_of) | modem.readout | modem | g_t = <w^t alpha, theta> reads where w carried alpha against theta: the read-out, not a Weyl fact (theta is chosen, see the target) |
| tick.day_vector, day_sum, alternating_sum | modem.day_sums | modem | sums of the read-out over a day: f = <alpha, b>, b = sum_t w^-t theta, s2 = sum_t (-1)^t g_t |
| tick.latch_frame, latch_parts, generation_day_sums | modem.day_sums | modem | frames of four day sums: (f(alpha), f(s1 alpha), f(s1 s2 alpha), f(s2 alpha)), f(C4^i alpha) |
| tick.level_after, stack_level_after, level_after_a_day | modem.stack.levels | modem (stack) | the level n on E9's stack (alpha, n): s_0 (alpha, n) = (s_theta alpha, n + <alpha, theta>) |
| tick.rings | math.e8.orbits(tick_matrix(o)) | math | the rings of w are orbits of a Weyl element: one object, already in math.e8; no second name |
| tick.all_orders, RING_ORDER, ring_of_nine, tick_from_ring, ring_lengths_of_nine | math.e8.coxeter | math | E9's 256 orientations and A8's Coxeter element R9, R9 s_2 = w: Weyl-group facts, words of S only |
| tick.turn_of_three, turn_of_four, generations | math.e8.turns | math | P = s_7 s_8, C4 = s_0 s_8 s_7 and C4^i alpha: words of E8's reflections |
| tick.HOUR, tick.YEAR (re-exports) | math.counts | math | their one home; the tick keeps DAY, its order |
| tick.act (re-export of e8.act) | math.e8.act | math | one name, one place |
| chronon.Chronon, Chronons, _ring_tables | modem.screen.chronons | modem (screen) | a log of bits, births, deaths, undo stacks and bonds is what the modem keeps of the ticking roots; their places and meetings are the screen's (places, chronon_meetings) beside it |
| (new) chronon.step | machine.chronon | machine | the label: alpha -> w alpha |
| holon.step via chronon.step | machine.holon | machine | the holon is E8: every chronon stepped |
| THETA typed (2,3,4,6,5,4,3,2) | math.e8: max(ROOTS, key=sum) | math | found as the highest root (height 29 = h - 1) |

Line counts (label files): before holon 24, tick 242, chronon 189 (455); after holon 22, tick 53, chronon 18 (93).
The tick's 53 are mostly its docstring; its code is the two orders, applied (the setting), w and its order.

Imports updated: the package, its tests, tools/ (build_visuals, test_visuals, test_modem_page, test_holodeck),
visuals/modem/build.py, paper/OUTLINE.md, the package README; no alias kept. sides.DEBTS: Root.bits now reads
modem.readout (was machine.tick), the same debt moved with its function. test_cache's sample call moved with _powers_of.
Article appendix B and the letter's group "The three sides" carry the four new expected failures; paper/counts.tex
regenerated (it was already out of date on line/13).

What still cannot come from E8 (rated):
- E8's roots from its diagram: FORCED (closure of the simple roots under s_1..s_8, C the Cartan matrix).
- theta: FORCED (the one root of greatest height); that the modem reads against it: PUT IN. Census of empty ticks
  #{t : <w^t alpha, beta> = 0} over the 240 alpha is theta's for 60 roots beta (the rings of +-theta) only.
- DAY = order(w) = 30 = 240/8 = h: FORCED once w is the tick (counted in math.counts).
- the order of the nine reflections: PUT IN (one of 256; all conjugate, CRY-258). Conjugacy buys the day, ring lengths,
  characteristic polynomial; it does not buy the bits of a named root: 238 of 240 roots read otherwise across the orders
  (only +-theta's bits are the same).
- the tick as the nine reflections (E9's Coxeter element) and not c' = s_theta w: PUT IN (config tick_element).
- E8's diagram itself (EDGES typed): PUT IN.

## Slips
- A first body for the order target used e8.ROOTS[0], which is one of the two roots whose bits do not depend on the
  order: the body would have passed and called the target reached. Probed first (238 of 240 differ), changed to the
  simple root of node 1.
- The import rewrite put a needed import only into the first function that imported the tick; caught by an AST check
  for unbound names before any test ran, fixed with module-level imports (7 files).
- The rewrite also changed docstrings in places.py (run 2770's file): reverted, only its import changed.
- First version of tick.py computed its own DAY; test_counts holds that the day has one home (math.counts) read by
  import. tick now imports DAY from math.counts, and test (b) admits math.counts after checking it reads math.e8 alone.

## Limits
- tests/machine/ still holds the Chronons tests (test_chronon, test_cpt, test_found_meetings, ...): they test the
  modem's record now; not moved (book comments and cheat sheets name them).
- The Lean comment in TheFiveChi.lean names `core.tick.day_vector()` (an older name still); not touched (no Lean build).
- sims/ keep the old imports (history; they ran on the commits their notes name).
- The touched tests (240 modules) ran three at a time; see Results below for the outcome.

## Touched tests (at the budget)
tools/touched_tests.py: 240 modules (touching tick.py touches nearly the whole package). Run three at a time: the guards
first (test_labels, test_sides, test_layout_names, test_three_sides, test_objects, test_one_text, test_numbers,
test_procedure, test_targets, test_counts, test_cache, test_config, test_turn, test_chronon, test_two_coxeter_elements:
all ok), then the rest; at the budget 63 had run, 1 red: test_paper, whose two failures are line/13's own (appendix B
misses other runs' targets; the letter's groups miss bit_readings and size_two), unchanged by this run except that
paper/counts.tex is now current. The remaining modules are left to the train.
An import of every module of the package and its tests: 0 failures.
