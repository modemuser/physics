# Run 1275: the seam between the gate's NOR form and its NAND form

Probe, one round, exact (integers only, no chance). numpy. Lean beside it: `TopDown/Floor/GateSeam.lean`.

## Searched first
- `registry.py find` and `seen.py` with "seam NAND NOR", "mixed gate stretch", "clock nothing put in", "one-way wall",
  then "NAND form written wire", "complement stretch relabel", "empty state clock", "twist flip seam": no record and no line
  at half-match except WAL-135 (neither side of a cut steps alone in the scattering; a one-way wall is not in it) and the
  BOXES lines on WAL-135 and WAL-139 (one-way wall, TopDown/Horizon/WallOneWay). Nothing on a stretch of NAND gates inside NOR gates.
- Read: BOT-183 to BOT-189, BOT-217 to BOT-222, `TopDown/Floor/GateOfThree` (G3 stepEquiv, background_cycle, all_bits_fixed),
  `TopDown/Floor/Twist` header, run 1273 lab notes and run.py (the machine code reused here, with the gate made place by place).

## Tested
The map's lossless gate (GateOfThree): three wires p, q, r a place; each tick r takes r xor g_m(p, q), then the turn
p from q, q from r, r from p, then the wires move by (-1, 1, -1). Here g_m is NOR at some places and NAND at others
(a stretch of k places runs NAND, the rest NOR). "Written" is the value of r after the gate.
1. S1: is the tick one-to-one? Exhaustive on rings N = 1 to 7, every contiguous stretch (k = 0 .. N), and on N <= 5 every
   subset of places (Lean proves it for every placing, any group, any turn, any shifts).
2. S2: still states and the clock of the empty start (all noughts): fixed points of the mixed ring, exhaustive N <= 7; the
   empty start's period at each place on rings and on the open line.
3. S3: open line (a ring of more than w + 2T places, so by the one-place-a-tick bound nothing wraps within T ticks),
   empty start, NAND stretch of width w = 1, 2, 3, 4, 8, 16 in a NOR sea (and the mirror, NOR stretch in a NAND sea),
   T = 4096. Edges of the region that differs from each side's own uniform clock; share and period of the written stream
   at single places outside.
4. S4: one bit flipped at tick 0, at a NOR place at distance d = 5, 20 from the stretch, on two backgrounds: the all-bits
   still state and the empty start. Follow the set of places where the two runs differ: its edges each tick, does it enter
   the stretch, pass to the far side, come back.
5. S5: exhaustive search on rings N = 2 to 5 (N = 6 with a filter) for fixed relabellings (x to x xor s, one pattern s of
   3N bits) that turn the mixed machine into a machine with one gate class everywhere: compared against uniform NOR, AND, NAND, OR.
   And the exact relabelled machine when the stretch's places are complemented (Lean).
6. S6: ones on each side, under the plain labelling and with the stretch complemented, from the empty start.
7. S7: the exact shares and periods found in 3.

## Predicted before
Written before the first run. Some is known by hand already from BOT-183, said here so it is not passed off as found.
- S1: held, every placing (by hand: each place's gate r to r xor g(p, q) undoes itself whatever g is; the move and turn
  are one-to-one). Lean proof expected.
- S2: FAILS as worded, by hand from BOT-183: in the NOR form the empty state is NOT still (a place started all ticks runs
  the four-tick clock, writing 1, 0, 0, 0); the still uniform state of the NOR form is all bits. In the NAND form all bits
  is also still (NAND(1,1) = 0), and the empty start also runs a four-tick clock, writing 1, 1, 0, 0 (by hand:
  (0,0,0) to (0,1,0) to (1,1,0) to (1,0,1) to (0,0,0)). So: both sides still at all bits, both sides four-tick clocks at
  all ticks, the clocks differ (share 1/4 on the NOR side, 1/2 on the NAND side). Prediction: the mixed machine at all bits
  stands still for every placing (the seam is invisible there); on rings there are few other still states.
- S3: from the empty start the two clocks clash at the seam and a stirred region grows; I predict its edges move as in
  BOT-185 (about t/2 one way, t/3 the other), not one place a tick, and inside it the written stream is stirred with
  share near a half (BOT-188), not a periodic stream. On both sides. Guess: no exact cone at speed one.
- S4: the difference spreads at most one place a tick (proven). On the all-bits background a lone flip on the NOR side
  drifts (BOT-188: a block in a sea of bits drifts one link in three ticks); guess it reaches and enters the stretch,
  and what happens inside is changed (NAND near all bits is not NOR near all bits). On the empty-start background the flip
  is swallowed in the stirred region. So "not one-way" is my guess too, but weakly.
- S5: FAILS, by hand: complementing every wire of the stretch's places turns its NAND gates into OR gates (NAND of the
  complements is OR), which is NAND's class (BOT-221), not NOR's; the seam shows as flips on the links that cross the edge
  of the complemented set. Predict the search finds no relabelling to a one-class machine, at every N tried.
- S6: holds trivially (a definition): under the complemented labelling the stretch's count is 3k minus the plain count,
  so each one written there is a nought taken back in the other labelling. Nothing about the seam's dynamics in it.
- S7: no guess. If the region is stirred, near a half (BOT-188); the clocks give 1/4 and 1/2.

## Results
Files: `run.py` (16 s, `results.json`, `run.log`), `run_b.py` (`results_b.json`) and `run_c.py` (`results_c.json`), both added
in the same round after S2 failed (see Slips); `run_lib.py` is run.py's functions, cut out so B and C use the same machine.
Lean: `TopDown/Floor/GateSeam.lean`, checked with `lake env lean -DautoImplicit=false`, exit 0, no sorry.
All numbers below are computed and exact (integer counts, exact periods) unless said otherwise.

S1, HELD. Proven in Lean for every placing, any group of places, any turn, any shifts, indeed any two-input function at
every place (`mixEquiv`, `seam_bijective`). Counted: rings N = 1 to 7, every contiguous stretch, and N = 1 to 5 every
subset of places: every tick one-to-one.

S2, FAILED as worded, but the NOR half of the failure was on the map before the run (BOT-183: a place started all ticks runs a four-tick clock, all bits is fixed) and was predicted by hand; only the NAND five-tick clock is new. Proven (Lean, `nor_empty_clock`, `nand_empty_clock`, `empty_clocks_written`, `seam_allBits_still`):
- all bits is still on both sides, for every placing (NOR and NAND both give nought on two ones); the seam is invisible there.
- the empty state is NOT still on the NOR side: a four-tick clock writing 1, 0, 0, 0 (share 1/4), as BOT-183 had.
- on the NAND side the empty state is a FIVE-tick clock, (0,0,0) to (0,1,0) to (1,1,0) to (1,0,1) to (0,0,1) to (0,0,0),
  writing 1, 1, 0, 0, 0 (share 2/5). (My prediction said four ticks and 1, 1, 0, 0: a slip by hand.)
So both sides are clocks with nothing put in, of periods 4 and 5. The exact form of "still on one side, a clock on the
other": start all bits on the NOR side and all ticks in the NAND stretch. (In the labelling that calls the NOR side the
other way round, where it is the AND form, that start is the empty state; but that labelling complements only the NOR side and so puts a flip on each link crossing the edge (relabel_formula): it is not the plain empty state of one labelling. Under the full swap of ones and noughts NOR and NAND become AND and OR, and then all ticks is still on BOTH sides and all bits a clock on both (4 and 5 ticks): no uniform state is still on one side and a clock on the other in any labelling that is the same everywhere.)
Rings, exhaustive N <= 7: all bits is a still state for every k; besides it at most two more still states (e.g. N = 3, k = 1:
one more; pure NAND rings of 2, 4, 6: two more). The empty start's period on mixed rings is long and irregular:
N = 2, k = 1: 14; N = 3: 379, 9; N = 4: 96, 126, 14; N = 5: 18411, 18163, 16553, 12539; N = 6: 538, 914, 682, 886, 942;
N = 7: more than 65535 for every mixed k. Pure NOR 4, pure NAND 5 at every N.

S3, FAILED as worded (no cone at speed one), and what holds is sharper. Open line, T = 4096 (and 8192 in part C).
- From the empty start (NAND stretch of w = 1, 2, 3, 4, 8, 16 in a NOR sea) the region that differs from each side's own
  clock has edges at exactly -t/3 (left) and t/2 (right) from the stretch (e.g. -1364 and +2047 at t = 4095, for every w):
  BOT-185's speeds, the same as for any small disturbance of the all-ticks background. Inside, single places' streams have
  no period up to 341 in the last 1024 ticks and ones 477 to 549 of 1024 (near a half, BOT-188). The mirror (NOR stretch in
  a NAND sea): left edge -t/3, right edge near t/5 (818 at 4095, 411 at 2048, 203 at 1024); places right of the stretch
  differ from the NAND clock in only about a quarter of ticks (238 to 271 of 1024) for w >= 3. Edge speeds computed, not proven.
- Part B and C, the start S2 meant (all bits on the NOR side, all ticks in the stretch): the seam radiates to ONE side only.
  Right of the stretch every written value is a one at every tick (computed for every w tried; PROVEN for any start and
  any gates to the left, `shield`, see S4). Left of it a stream runs away with its front at exactly -t/3 (-1365 at 4095).
  Speed one place in three ticks, which is the wiring's drift (shifts -1, 1, -1 add to -1 over a three-tick lap).
- The stream (part C, exact periods and patterns at single places, T = 8192):
  w = 4: from about tick 2055 every place from -1 to -1000 reached repeats 0, 1, 1 (up to phase), period 3, share 2/3; the
  stretch itself repeats 1, 1, 0.
  w = 2 and w = 6: period 6, 1, 1, 0, 0, 1, 1 up to phase, share 2/3, at every place read (-1 to -100, and -1000 for w = 2);
  w = 6 settles only at tick about 4365.
  w = 1: period 10 at -1, -2 (share 7/10), -3 (share 4/5); period 180 at -10 (131/180), 360 at -100 (29/40); none at -1000.
  w = 3 and w = 5: period 5 or 10 next to the stretch (shares 2/5, 2/5, 3/5), 180 at -10 (41/90), 360 at -100 (9/20);
  the stretch itself goes to all ticks (period 1, written 0).
  w = 7 (second reader): exactly the pattern of w = 3 and 5 (2/5, 2/5, 3/5, 41/90, 9/20; the stretch writes nought every tick). For the odd widths 3, 5, 7 the stretch does not blink; it settles to writing nought.
  w = 8, 16: no period up to 400 in the last 2048 ticks; for w = 16 the ones are 1353 to 1364 of 2048 at -1 to -100
  (at T = 4096 it had looked like period 3, share 2/3: a passing stretch, not the end).

S4, mixed; two predictions FAILED: a flip on the NOR side left of the stretch never reaches it (predicted: reaches and enters), and on the empty-start background a flip 20 places left was not swallowed in 5 of 6 cases (predicted: swallowed). The bound of one place a tick is proven (`cone`, `far_side_is_own_clock`, line, shifts in {-1, 0, 1}).
- All-bits background (still), one bit flipped at distance d = 5, 20 from a stretch of w = 4, 16, each slot:
  flipped LEFT of the stretch: the difference drifts left, away, one place in three ticks, and never reaches the stretch
  in 2048 ticks (all 12 cases). Flipped RIGHT of it: it drifts left, reaches the stretch at tick 3d - 2 (13, 58; slot 1: 11, 56;
  slot 2: 15, 60), crosses it at three ticks a place (w = 4: 12 ticks, w = 16: 48), and comes out on the left (12 of 12
  cases). Crossing changes it: for a flip in slot 0 the difference grows into a region of 158 to 340 places running left;
  for slots 1, 2 a difference of 2 to 8 places stays inside the stretch for a while (at tick 1000), gone by 2047 in some cases.
- Empty-start background: the flip mostly joins the stirred region; a flip 20 places left of the stretch never entered it
  in 2048 ticks in 5 of 6 cases (w = 16, slot 0: entered at tick 224).
- Proven (`shield`): with this wiring a NOR region at all bits lets nothing in from its left, whatever is there.
So the seam is one-way in the plain sense that across it, from the NAND side to an all-bits NOR side on its right, nothing
passes, while from that side a flip enters the stretch and passes through. But the one-wayness is the wiring's drift and
the all-bits NOR state's: it holds with no seam at all. Nothing found that is one-way because of the seam itself. Second reader (own code): the shielded side flips with the mirror wiring (1, -1, 1); with the other turn an all-bits NAND region shields too; with the zero-drift shifts (-1, 0, 1) an all-bits NOR region is entered from neither side and the seam leaks to neither side; with shifts (1, 1, -1) the leak runs right at one place a tick while a lone flip drifts one place in three. So the one-wayness is the wiring's, not only its drift, and the leak's speed is not always the drift.

S5, FAILED, proven. Complementing every wire at the stretch's places gives OR gates there (`nand_both_flipped`), NOR
outside, and a flip on every link whose two ends differ in the complemented set (`relabel_formula`): those are the links
crossing the stretch's edge (with shifts -1, 1, -1 every wire moves each tick, so three links cross each edge each tick, one rightward and two leftward). The OR form is in
NAND's class (BOT-221), and no complementing of inputs moves a NAND table into NOR's class (`input_flips_keep_class`).
Exhaustive search, rings N = 2 to 6, every stretch k = 1 .. N - 1: no fixed relabelling (x to x xor s, all 2^(3N) patterns
s, by a filter on the empty state then every state) turns the mixed machine into the uniform NOR, AND, NAND or OR machine.
The relabelling's own seam (the link flips) moves with the complemented set, one place at a time; the class boundary does not.
So the stretch is not "the same machine with ones and noughts swapped": it differs at every place, not only at the seam. Exactly: complemented, each place of the stretch runs r xor NOR(p, q) xor 1, the NOR form plus one flip of the written wire every tick (BOT-221's flip, once a place a tick), with a flip on each of the three links crossing each edge each tick. Second reader: on rings of 2 to 5 places the cycle type differs for every count of NAND places, so no fixed relabelling of states of any kind changes the count (computed).

S6, HELD, but only as a definition (by hand): complemented, the stretch's count of ones is 3w minus the plain count, so
a one written there is a nought taken back in the other labelling (w = 16 from the empty start: 0/48, 16/32, 31/17,
33/15, 17/31 at ticks 0 to 4). Nothing about the seam's dynamics is in it.

S7. Exact shares found: 1/4 and 2/5 (the two clocks, proven); 2/3 with period 3 or 6 (w = 2, 4, 6, every place read
left of the stretch, computed); 7/10, 4/5, 2/5, 3/5 next to the stretch for w = 1, 3, 5; 131/180, 29/40, 41/90, 9/20 farther
out; near a half in stirred regions; all ones on the shielded side. A half exactly: not found as a period's share with this wiring; with the other turn (second reader) it occurs (w = 1 and 4), and the shares there are 3/4, 1/2 and 0, so the shares are the wiring's as much as the seam's. The w = 4 stream 0, 1, 1 is exactly G1's NAND fed its own last two answers (BOT-183): a match, not tested, not to be called a coincidence.

## Slips
- Predicted by hand that the NAND form's empty start is a four-tick clock writing 1, 1, 0, 0: it is five ticks, 1, 1, 0, 0, 0.
- In part B at T = 4096 the w = 16 stream looked like period 3, share 2/3 near the stretch; at T = 8192 it has no period.
  Reported in part C; not chased further.
- Parts B and C were added after S2 failed, to test S3 with the start S2 meant. Same round, written up here, not a second chase.

## Limits
One wiring (turn p from q, q from r, r from p; shifts -1, 1, -1). NOR outside, NAND in one contiguous stretch (and the mirror
in part A). Rings to 7 places exhaustive (relabelling to 6); line runs to 8192 ticks, stretches w = 1 to 6, 8, 16; starts:
empty, all bits, bits outside with ticks inside; one-flip tests at d = 5, 20, w = 4, 16. Only fixed relabellings by flipping
bits. Edge speeds and periods computed, not proven, except the bound of one place a tick and the shield. Other wirings only in the second reader's check (mirror, the other turn, (1, 1, -1), (0, 1, -1), (-1, 0, 1)), one start, T to 1500 or 2048.

## What it is and is not
The seam between NOR and NAND loses nothing (proven). It is not a horizon in the sense "still on one side, a clock on the
other" with the empty start; it is with the start bits outside, ticks inside, and then it sends a stream one way only. But
the one-wayness comes from the wiring and from the all-bits NOR state, not from the seam. The two forms cannot be relabelled
into each other on the stretch (proven at the level of tables, computed for whole small rings), so what sits there is a
stretch of the other class, not only a seam. Whether any of this is the map's horizon: not shown.
