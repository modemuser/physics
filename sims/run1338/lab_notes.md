# Run 1338: the rotor tag of run 1334 made by a ring of three NOTs (gates on ones and noughts)

## Searched first
`registry.py find rotor ring three`, `find ring NOT six states`, `find tag wire round bag`; `seen.py rotor ring`, `seen.py six states NOT ring`.
Found: BOT-164 / TopDown/Floor/RotorSixth (ring of three NOTs, six states, a sixth of a turn a tick), BOT-190 / RingClocks (a ring is a shift with a
flip), BOT-354 / Mixed/Quantum/FixedOrderHand (odd one out steps with the wires; reversed wires, the other way), run 1334 (the put-in tag) and
its hand-back. Nothing builds the tag from gates. Predictions: predicted.md (saved before the first run).

## The gate construction (what is wired, what is put in)
* The ring: three NOT gates (NOR on both inputs), gate i reads gate i-1; it steps once per round (one ring step = one round = a third of
  the tick, BOT-059). Unrolled in time it is a feed-forward layer of three NOTs a round. Start state (1,0,0). Its six states are one orbit
  (computed: period 6; odd one out at gates 0,1,2,0,1,2; reversed wires: 0,2,1,0,2,1).
* Each member of a bundle (a "wire, source, sign" of run 1334) carries beside it a 3-bit latch copy t of the ring. At an event of two
  in round l, a member arriving on the B side reloads the copy from the ring, a member on the A side keeps it: t' = (s AND R_l) OR (NOT s AND t),
  a mux of NOR gates per bit (the truth table is asserted in run.py, all 8 inputs). The side s is the event's wiring (which port).
  Feed-forward, one layer a round, ones and noughts only. "Never arrived as B" is the initial copy, the ring's state at round 0.
* A reading is a bag over (wire, copy): counts per pair, as run 1334 (share depends on the counts per tag class, nothing else; same
  function on every link; nought where the total count is nought; an event keeps the sum).
* The three-valued tag of run 1334 is a function of the copy: which gate of the copy is the odd one out (the one that differs from the
  other two); that is a boolean function of three bits, so gate-expressible; it identifies a state with its flip (R_{l+3} = NOT R_l).
  Checked: its level sizes equal run 1334's rotor for K = 3, 4, and the kept-share numbers are 1 as before (computed).
* STILL PUT IN: (1) one ring step per round, the same ring for every wire (a shared clock beside the wires); (2) that a member keeps a
  copy of three more bits and that a reading may pair a wire with that copy (the bag is over pairs); (3) the side s of each member;
  (4) the start state and, for the reading, the view (the full state, or the odd one out, or an even/odd class); (5) that links
  are bags per tag class (run 1334's put-in); (6) the odd-one-out view is written as a boolean function, not built in code from NORs.
  The tag is no longer a counter's number on a wire but three bits made by gates; the clock is the ring, itself put in.

## Tested (Part 1: kept-share rank, exact rational algebra, run 1334's code reused; Part 2: six orders on eight links)
Tags: ringQ (odd one out, 3 values, initial = start's), ring6 (the full state, 6 values), ringQ_never / ring6_never (initial value 'N' of its own),
ringQ_init1 / init2 (initial = the odd one out of ring state 1 / 2), ringEven / ringOdd (full state kept only on the three states with one
one / two ones, the others one value 'x'), ringEven_never, and ringQrev / ring6rev (every wire of the ring reversed).
Part 1 cases: W0=1, K=2,3,4; W0=2, K=3; (W0=2, K=4 for ringQ only). A first start also tried W0=1, K=5 for ringQ and sat six minutes: stopped by
me, dropped (run 1334 has rotor K=5: 1). Part 2: passes 1 and 2 (three and six rounds), all six orders, names exact / free, axes turned or not.

## Results (computed unless said)
Kept shares (dimension of the solution space; 1 = the square only):
| tag | W0=1,K=2 | W0=1,K=3 | W0=2,K=3 | W0=1,K=4 | W0=2,K=4 |
| ringQ (3 values, init = round 0) | 3 | **1** | **1** | **1** | **1** |
| ringQrev | 3 | 1 | 1 | 1 | |
| ring6 (6 states) | 3 | 17 | 145 | 193 | |
| ring6rev | 3 | 17 | 145 | 193 | |
| ring6_never | 3 | 17 | 145 | 193 | |
| ringQ_never (3 values + 'N') | 3 | 17 | 145 | **1** | |
| ringQ_init1 | 2 | 13 | 81 | **1** | |
| ringQ_init2 | 1 | 11 | 67 | **1** | |
| ringEven | 3 | **1** | **1** | 115 | |
| ringEven_never | 3 | **1** | **1** | 115 | |
| ringOdd | 1 | 11 | 67 | **1** | |
1. The put-in tag is replaced: ringQ gives the same numbers as run 1334's rotor (levels equal, 1 for K=3,4 at W0=1, K=3,4 at W0=2).
2. Six states (ring6): K=2..4 keeps 3, 17 (145), 193: exactly run 1334's roundB, more than the square. At K<=5 no state repeats
   (period 6), so the wrap is not reached; K=6 (the first repeat) NOT run (too large).
3. Wrap: the square is the only share in every case where the name given at the LAST round K was already used (by the initial copy or an earlier
   round): 37 of 37 Part 1 cases agree (analysis.py; fitted after seeing the output, a pattern, NOT a proof). ringQ: round 3 = initial (K=3), round 4 = round 1 (K=4).
   Give 'never' a value of its own, or another ring phase (init1, init2): K=3 not unique (17, 13, 11) and K=4 unique (round 4 meets round 1).
   So the collision at the wrap is what carries it, and with three names it happens at the third round or the fourth; it is not an accident of
   the initial name 0, but it is not forced by the ring either: it is that three names run out. Even/odd: ringEven unique at K=3 (round 3 and 1 both 'x'),
   not at K=4 (round 4 a new even state); ringOdd the other way round.
4. Part 2: for every ring tag (3, 6, never, even/odd, reversed; three and six rounds) six classes of orders with the names exact (also free),
   two after turning the axes cyclically (012,120,201 | 021,102,210), also with names free. The hand is seen with the six-state tag as well.
5. Direction: with names exact, the reversed ring's tagged counts of an order equal those of NO order of the forward ring (even after turning
   the axes). With names free, order o under the reversed ring equals the forward ring's counts of an order in the SAME class (rev(012) matches
   012, 120, 201). So the class does not swap: for an independent ring the class is blind to the ring's direction. (analysis.py, by hand) Only if
   the ring's gates are tied to the axes (the odd one out is the axis of that third: BOT-354's naming) does the direction fix the class:
   forward ring then names the order 1,2,0 (class 012), reversed the order 2,1,0 (class 021): this is the tie put in, not a result.

## Predictions scored
1 right. 2 right (17, 145, 193; 1 below the top). 3 right. 4 WRONG in shape: ringEven is unique at K=3, more at K=4; ringOdd the reverse (uniqueness depends on
whether round K's name was used, not on 'three of six'). 5 half right: 'never' separate keeps more at K=3 (17) but is unique again at K=4; init1/init2 are NOT unique at K=3 (13, 11),
I predicted unique. 6 right. 7 WRONG: the class does not swap on reversing the ring (see 5). Headline prediction (the square's uniqueness survives only with three of the
six states): wrong as worded: it survives with the three-valued view (identifying a state with its flip), but also with a 'never'-separate tag at K=4 and with ringOdd; what it
needs is a repeated name at the last round, which the six-state view cannot have before K=6 (not run).

## Slips
First start: K=5 for the ring tags sat six minutes, stopped, cases cut (see Tested). Part 2 then crashed on a name clash (my lambda `cyc` hid run 1334's function `cyc`);
renamed, part 2 rerun with part 1 loaded from the saved results.json (no part-1 number was rerun). Logs: out_aborted_first_start.txt, out_part1_then_crash.txt, out_part2.txt.

## Limits
Finite: W0 <= 2, K <= 4 (K=2..4 listed). K=5 and K=6 for the ring tags not run; so six states at their first repeat (K=6) is untested. Part 2 has no NOT row between thirds
and no body turn; counts of tagged links only. The start state (1,0,0) only; the odd-one-out view is a boolean function, not built from NORs in code (the mux is). The ring is
put in as a clock shared by all wires; nothing says the machine's ring steps once per round of a bundle, that wires copy it, or that a reading may pair a wire with the copy.

## What it is and is not
A computed result that the tag of run 1334 needs no counter: three bits copied from a ring of three NOTs at each arrival on the B side do the work, with ones and noughts. It is
not a derivation of the ring, the copy or the pairing; no Lean; no bridge to amounts on links.
