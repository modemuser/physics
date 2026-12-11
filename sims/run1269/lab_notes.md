# Run 1269: the tower's hub and its eight-slot box, rebuilt (stage 4)

First reader. Lean: `TopDown/Floor/HubAndBox.lean`. Results: `results.json`. Code: `run.py`
(numpy and plain Python integers; settings read from the register through `sims/params.py`).

## Searched first

- `registry.py find nine boxes`: BOT-160, BOT-161, BOT-204, BOT-213, BOT-214. `registry.py find chord`:
  only graph chords (BOT-207 and others), nothing on the box's chords. `registry.py find mutual three`:
  BOT-157, BOT-159, BOT-206, BOT-208. Longer phrases ("hub box nine", "eight slots render sixteen",
  "box chord flush", "mutual three memory generation") found nothing: the search wants half the words.
- `seen.py render`: MAP.md lines of WAL-154, WAL-156, MAT-094, BOT-182, BOT-131; notes/lab_notes.md
  line 4552 (the look-up of 26 Nov); notes/tower-box-wiring-2026-11-26.md (the extract this stage builds
  from). `seen.py chord`: 74 lines, the box's ones are the same records. `seen.py eighth turn latch`: none.
- Found and used: ArmLoops (hubStep, box, nine_boxes_five, three_boxes_three, hub_five_forgets: the hub
  as the listening loop at entry 0..2), RegionBehindHorizon (box B, already on the map as BOT-062),
  HubCount and MatterNumbers (the map's sixteen kinds and the charges). Nothing on the map rebuilds box A.

## Tested

A. The hub of run 794 built from gates: triangle clock, two mutual threes, taps, one bus, entries, a ring
   of H. Within six chosen gate forms (three of the ten two-input tap gates that read both the clock gate and the memory gate, two bus forms; the enable AND and the entry NOR fixed) every choice of taps and entries is enumerated (see Results for the list); H = 1 to 15; three
   readings of "box" (a cycle locked to the clock; a hub cycle up to a shift in time; the set of hub states).
B. The eight-slot box as a wave (amounts), exact arithmetic in the numbers built from the 24th roots of
   one (all amounts are sums of such roots over powers of root two). Variants: three mixers, chord
   pressed every round or once, inputs before or after the layer. Renders, odds, refocusing, conserved
   weighted counts.
C. The same box at 6, 7, 9, 10, 12 slots and with a latch of a twelfth and a twenty-fourth of a turn;
   the 240 other chords split by every natural count; the sixteen against the map's sixteen kinds.
D. Where bits are lost: box B from the Lean; the hub gate by gate.
E. Every three in these machines: put in or come out.

## Predicted before (saved before the first real run)

The comparison is fixed here: a property counts for E8 only if it holds at 8 slots and fails at 6, 10
and 12 slots (same rule) and, for odd sizes, where the rule exists. A split of the 240 counts only if a
quantity the machine computes (a render, an output, a conserved count, a phase) separates the chords,
and the separation is 112 + 128 in the way E8 makes it (28 pairs times 4 signs, and 128 even halves).
A count equal to 2^(n/2), 2^n - 2^(n/2), a binomial or a parity count at every n is arithmetic.

The lead's guesses:
1. The hub gives nine boxes for every natural choice of taps and entries when the hub ring shares no
   factor with 6; the choice of gates changes which nine, not that there are nine.
2. The box's sixteen renders are arithmetic of the pairing of opposite slots: 2^(n/2) at every even n;
   nothing singles out eight there.
3. The four odds are exactly p², p(1−p), p(1−p), (1−p)² with p = cos²(π/8), from one eighth-turn
   latch read on two slots or twice.
4. The refocusing every third round does depend on the size or the angle: least sure; if it holds only
   at eight slots it is the stage's most important finding.
5. The 240 other chords do not split as 112 + 128 in any way the machine makes; the even chords are 128
   and that is parity.
6. The box's sixteen match the map's sixteen kinds in many equally good ways unless the conserved count
   pins the match.
7. Nothing in these machines makes a family of three that was not put in; the nearest is the box's
   flush every third round.

The first reader's own, added before running:
8. Under the reading "a box is a hub cycle up to a shift in time", the three generations merge (a tap
   only shifts the clock's phase), so that reading gives three boxes, not nine; nine needs the box to be
   locked to the clock.
9. The mutual three is not a clean memory: of its 8 starts only the 3 one-hot ones hold; 000 and 111
   swap each tick, and the other three fall into that pair. So the memory itself merges starts.
10. In the box that mixes only opposite slots, the count on each key is kept exactly; so two chords
    that differ by an opposite pair CANNOT give the same outputs (one has the key at 0, the other at 2).
    "Render alike" can then only mean alike up to that pair being flipped in the outputs too.
11. Arithmetic, said before running: among the 256 chords, the 16 that render like the empty chord are
    the ones with slot k equal to slot k+4; all are even; so the other 240 are 128 odd and 112 even,
    and 112 = 128 − 16 at n = 8 equals 2·8·7 only at n = 8 among even n. This is a coincidence of
    counts unless the machine separates the 112 into 28 times 4.
12. The refocus every third round comes from H next to S ((HS)³ a phase) and holds at every size where
    the layer is the same; it does not need eight.
13. The odds come from p = cos²(angle/2) for a latch of `angle`: a twelfth of a turn gives cos²(π/12).

## Results

Files: `results.json` (parts A, B, D, F, S), `results_sizes.json` (part C), `results_rounds.json`
(renders round by round), `results_latch.json` (which latch clicks make the odds). `crosscheck.py`
(floats, said as such) checks the exact engine against a plain dense complex simulation: largest
difference 6e-15 over 12 variants and 5 chords. Logs `log_*.txt`.

### A. The hub (gates, exhaustive)

- The mutual three (computed and Lean `mutual_fixed`, `mutual_image`): still states exactly the three
  one-hot ones; 000 and 111 swap each tick; 011, 101, 110 all go to 000; one tick maps 8 starts onto 5.
  Prediction 9 held.
- GAPs enumerated: which clock gate each generation taps (6), where each row enters (H(H-1)(H-2)),
  tap form (AND, AND with the clock inverted, the literal NOR with the memory gate, which passes the two
  gates NOT chosen), bus form (OR, NOR): 6 forms; H = 1 to 15; every hub start, the triangle ticking or
  still. The tap, bus and enable gates forget their starts (all 128 starts checked at H = 5, every form).
- Three readings of "a box". D1, a cycle of the joint (clock, hub) state, the box locked to the clock;
  D2, a hub cycle up to a shift in time; D3, the set of hub states. Under D2 and D3 a hub of five gives
  THREE boxes, never nine, for five of the six forms, and one for the literal NOR with a NOR bus (a tap only shifts the clock's phase: under D2 the box depends on the entry alone, only 5 of the 15 elementary (clock gate, entry) boxes differ, the generation is invisible; second reader). Prediction 8 held. Nine
  needs the box locked to the clock, as ArmLoops' `box` is.
- Under D1, the four forms whose bus is one clock gate (AND / AND-inverted, OR / NOR bus): nine boxes for
  every one of the 360 choices at H = 5, and for all choices at 7, 11, 13; three at 3, 9, 15; one or two
  at 4, 8, 10, 14; at 6 and 12 it depends on the form (three or six with an OR bus; NINE for all 720
  choices at H = 6 with the plain tap and a NOR bus, nine for 5760 of 7920 at 12). The fifteen pairs
  (clock gate, entry anywhere on the ring of five) give fifteen different boxes (Lean
  `fifteen_boxes_five`, also inverted `fifteen_boxes_five_not`; seven: `twentyone_boxes_seven`), so
  nine follows for every one-to-one choice (`nine_for_every_choice`).
- The literal NOR tap with an OR bus (bus on 5 ticks in 6): nine at EVERY odd H, 3 to 15, so the ring of
  three no longer collapses. With a NOR bus (on 1 tick in 6): ONE box at 5, 7, 11, 13. Prediction 1 holds
  for the four forms where the bus carries one clock gate and FAILS for the two literal-NOR forms.
- No two hub gates repeating in any of the nine boxes: all 360 choices at H = 5 for the five forms
  with nine, none at 7, 11, 13 (BOT-213 holds across forms).
- The 3 x 3 charged table held apart: computed in gates, as "nine different boxes". The two mixing
  tables of the combined hub (run 805, 807, 819): NOT rebuilt; the extract does not say how a table was
  read from the gates, nor the roof's windows. Not testable here.

### B. The eight-slot box (amounts, exact)

Variants: mixer Hall (H on every slot, runs 833 to 845), sqiswap (half swap on each diameter, runs
874, 917), HSd (H.S on each diameter's 01/10 block, run 919, my reading of "H.S on each diameter
pair"); chord every round or once; inputs after or before the layer. Layer = quarter turn on every
slot, a sign on every ring link, then the mixer. Round = tick A (layer, chord flips), tick B (layer,
eighth turn on slot 6). Flush at round 3. Every chord, exact.
1. Norm kept exactly in all 12 variants (and every gate is unitary by construction).
2. Renders (R1: the exact odds of all 256 outputs): Hall, chord every round, layer first: 16 renders of
   16 chords each, the render a function of the four key bits exactly (slot k XOR slot k+4): the
   tower's claim reproduced. Other variants: 32, 1, 256 (Hall); 81, 256 (sqiswap); 256, 108 (HSd). In the
   two mixers that keep the count on each key, R1 can never be 16 (prediction 10 held); alike up to
   flipping an opposite pair in the outputs too (R2) they give 16 in every one of their variants except
   HSd / every / input first (24).
3. Odds: in the Hall box all 256 chords give four outputs with odds exactly p², p(1-p), p(1-p), (1-p)²,
   p = cos²(π/8) (0.7286, 0.125, 0.125, 0.0214). Which clicks: the eighth turn on rounds 1 and 2 each add
   one yes/no; the click on round 3, just before the flush, adds nothing; one click gives
   0.854/0.146 (`results_latch.json`). Two clicks of the one latch slot, each mixed once: prediction 3
   held in the form "two clicks", not "read on two slots".
4. Refocus (Hall): at rounds 3, 6, 9, 12 every chord sits on 3 or 4 outputs; in between all 256. HSd:
   one output at rounds 3, 6, 9 from the 01/10 block's (HS)³ (period 3 at every even size). sqiswap:
   period 2.
5. Conserved weighted counts (null space of all moves of one layer tick, exact; and mod 2): Hall: none,
   not even a parity. sqiswap and HSd: exactly the four key counts (slot k + slot k+4), and mod 2 the
   four key parities. The tower's "exact charge once the mixer is made charge-respecting" is this: any
   weights on the keys are kept, so charge is kept for ANY weights; nothing picks the tower's.

### C. Other sizes and angles (the fair test fixed before)

- Count-keeping mixers: R2 = 8, 16, 32 at 6, 8, 10 slots (and sqiswap R1 = 3^(n/2): 27, 81, 243, 729):
  2^(n/2) at every even n, arithmetic of the pairing. They do not exist at odd n (no diameters).
- Hall mixer at flush round 3: ONE render at 6, 7, 9, 10 and 12 slots (12 by floats), 16 at 8. Round by
  round (every round to each size's own refocus): the renders are a function of the key bits with 2^(n/2)
  of them at the refocus only at n = 8 (n = 4: one render; n = 6 at its refocus round 6: 6 renders, not a
  function of the key bits; n = 10 at round 15: 8). Hash counts (sha256 of the exact odds), said as such.
- Why: the Hall layer turns sign-type moves into sign-type moves at tick k exactly when U_k(A + 1) = 0
  mod 2 (A the ring's links; derivation by hand, matches the float layer powers for rings 2 to 10). For
  rings 2 to 16 the first such tick is 4, 6, 3, 15, 12, 9, 6, 42, 15, 93, 24, 63, 9, none up to 100, 12 (a dash first meant none up to tick 48; second reader, binary count to 100): three rounds
  (6 ticks) only for rings 3, 4 and 8. For eight: the links taken four times vanish mod 2 and taken
  twice vanish exactly on the sixteen chords with slot k = slot k+4 (Lean `ring_four_zero`,
  `ring_two_kernel`). Closed form (second reader, by hand, checked on 200000 random graphs): the block at tick 6 is (A + 1) A^4 over two values; rings 4 and 8 by A^4 = 0 (sixteen needs tick 12), ring 3 by A^2 = A. So the criterion is exact, not only float-checked. The three is the order of quarter turn then Hadamard on one slot ((HS)^3 a phase: with no links the layer refocuses at tick 3), as the tower said (MAT-097); the eight-ring's links double it to six ticks, the two-tick round makes it three rounds. Among graphs on eight nodes the ring is not alone: at least 257 connected shapes refocus at six ticks (random sample, second reader); E8's diagram is not one of them. With E8's diagram as the links instead of the ring: first
  at tick 17; none of the 23 trees on eight nodes refocuses at 6.
- Latch a twelfth or a twenty-fourth of a turn: still 16 renders, four outputs, odds exactly p², p(1-p),
  p(1-p), (1-p)² with p = cos²(angle/2) (0.933, 0.983): the angle sets only p. Prediction 13 held. Not said plainly before (second reader): prediction 12 FAILED for the mixer that reproduces the tower (its three-round refocus holds at rings 3, 4 and 8 only, not at every size; the three does come from (HS)^3, the size from the ring); prediction 2 FAILED for that mixer (sixteen key-bit renders only at eight) and held only for the count-keeping mixers.
- The 240: the 16 chords rendering like the empty chord are exactly the 16 with slot k = slot k+4, all
  even; so the other 240 are 128 odd and 112 even (Lean `others_split`); by slots on 8, 24, 56, 64, 56,
  24, 8; by keys on 64, 96, 64, 16; by the pair form q 112 + 128 again. Parity is a function of the
  render class (7 even classes, 8 odd); NO render property tried separates even from odd chords (the
  parities and weights of the four outputs are the same sets for both). 112 = 128 - 16 equals 2n(n-1)
  only at n = 8 (Lean `only_eight`); the 112 come as 7 classes of 16, not as 28 pairs times 4 signs.
  Prediction 5 holds: no split the machine makes; the 112 + 128 is parity plus a match of counts at eight with no mechanism found in what was tried (render properties; the render does not carry E8's form mod 2 either: the pair form q takes both values on 15 of 16 render classes, second reader); the 28-pairs-times-4 shape was looked for only among render classes, so a mechanism is not excluded
  at eight.
- The sixteen against the map's sixteen kinds: 120 coordinate matches (drop one χ as the parity fill,
  keys onto the other four), 20160 linear ones. With the tower's weights put in on the keys (three colour
  keys -1/3, the weak key 1), 6 of either kind keep charge, for each choice of weak key: the 3! orders of
  the colour keys. The box itself keeps no charge (Hall) or keeps every weighting (diameter mixers), so it
  does not pin the match; the weights do, by being put in on both sides. Prediction 6 held.

### D. Loss

- Box B (Lean, RegionBehindHorizon): the block rule is a bijection (`critters_bijective`,
  `boxStep_bijective`); the clean step with uncompute is a bijection on all its wires and returns the
  scratch wires to 0 (`cleanStep_equiv`, `bennett_correct`); the skin bit is NAND of two cells computed
  into a new wire (`nandCirc_correct`), the cells untouched. Inside nothing is lost; the skin only
  copies a function of the state; what is thrown away outside is that copy. The straight NOR circuit
  (`critCirc`, 77 gates) leaves 73 scratch wires that are functions of the inputs; resetting them
  would erase, the clean step does not.
- Hub, H = 5, plain tap and OR bus, 21 gates, all 2^21 starts: one tick maps them onto 39936; after 23
  ticks 1130 states remain (10.86 bits forgotten once); on those the step is one-to-one. Mean old bits
  overwritten without trace per tick, all states: triangle 0, generation memory 0.31, row memory 0.34,
  taps 2.0, bus 0.125, entry enables 1.5, hub ring 1.5 (the entry NOR, while the bus is on).
  The hub loses only while settling: its start and the memories' non-one-hot starts. "Running, nothing" holds for every finite map on its recurrent states (they are cycles), so it is not a finding about this hub. The overwrite means above are over all 2^21 states, transients included. Of the 1130 recurrent states only 72 have both memories one-hot (9 boxes x 8); 1058 have a memory in its 000/111 swap (second reader).

### E. The threes

Put in: the clock triangle (FLOOR_RING), the two mutual threes (GEN_RING, CHARGED_ROWS), three colour
keys (COLOUR_KEYS), the rows. Come out: the six-tick day and its thirds (from the triangle, BOT-211);
the Hall box's refocus every three rounds (the order three of quarter turn then Hadamard, (HS)^3, doubled by the ring of eight's links mod 2 and made three rounds by the two-tick round: put in with the layer, not out of nothing; it holds also
at rings 3 and 4, fails at 5 to 7, 9 to 16); HSd's period 3 ((HS)³ a phase, at every size). Not
found: no three among the render classes under the ring's symmetries (orbits 1, 1, 2, 4, 4, 4; with the
latch fixed 1 and 2), none in the charge-keeping box. The colours split 2 + 1 on the square of keys.

## Slips

- First run of part A stopped at H = 14: the window was shorter than two hub periods (lcm(2H, 6)).
  Fixed; all H rerun.
- `mutual` is a Lean keyword; renamed `mutualThree`. Chord theorems needed `decide +kernel`.
- The run wrote results from several processes at once; save() now merges, and parts C, R write their
  own files. Parts F, S, B were rerun after A.
- An early phase test compared states with different powers of root two; fixed (scaled first). States
  of one render class are equal up to a sign on each output, not up to one overall phase.

## Limits

- The tower's gate list (run 794) and box code are not on disk; the forms and variants are the
  extract's quotes, enumerated, and my reading of "H.S on each diameter pair" (on the 01/10 block).
- The render counts round by round are hash counts of exact values; the counts at round 3 are exact.
- 12 slots by floats only. The refocus criterion is by hand, cross-checked by floats for rings 2 to 10.
- The roof windows, the neutrino row and the reading of mixing tables were not rebuilt.

## What it is and is not

It is a rebuild, from the extract, of the hub (gates) and of the eight-slot box (amounts) with every
open choice enumerated. It reproduces the nine boxes (for the forms where the bus carries one clock
gate, and only with the box locked to the clock), and the box's sixteen renders, four outputs, exact
odds p², p(1-p), p(1-p), (1-p)² and refocus every third round, for one mixer (H on every slot). In that
mixer eight is special among 4 to 12 slots, by the ring's links mod 2 (among rings 5 to 16 only eight; rings 3 and 4 too), the three itself from (HS)^3; no mechanism was found tying it to E8's
diagram. It is not a derivation of particles, charges or families; no mechanism was found by which a property of E8 does work here, in what was tried; the matches of counts (112 + 128 at eight, the sixteen) stay open leads.
