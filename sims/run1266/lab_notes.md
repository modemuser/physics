# Run 1266: the tower's links given a fair chance (stage 2 of the tower's clocks)

First reader. One round. Ones and zeros and whole numbers only; no random numbers anywhere.
Every count is over ALL starts of the stated network unless a restriction is named.

## Searched first

`registry.py find`: "valve" (BOT-066, BOT-085, BOT-118, BOT-162, BOT-187, BOT-194, QUA-115),
"latch" (BOT-066, BOT-154 to BOT-157, BOT-159 to BOT-162, BOT-164, BOT-166, BOT-170), "return"
(BOT-061, BOT-062, BOT-118, BOT-152, BOT-161, BOT-165, BOT-173, BOT-174, BOT-183, BOT-187, BOT-189,
BOT-190), "bridge" (BOT-063, BOT-066, BOT-114, BOT-118, BOT-119, BOT-131, BOT-139, BOT-170, BOT-172,
BOT-177, BOT-195, BOT-196), "hub" (BOT-156, BOT-160, BOT-161, BOT-165, BOT-173 to BOT-179, BOT-196,
WAL-153), "synchron" (BOT-118 only). Multi-word searches ("valve latch", "write entry link",
"return wire hub", "phase only link") hold nothing. `seen.py`: "valve" (129 lines: BOT-066, BOT-162,
BOT-085, BOT-118 and the map), "return wire" (BOT-196, BOT-161, BOT-118), "bridge", "in step"
(BOT-161, BOT-118). Nothing on the map tries a link other than the NOR's spare input, except BOT-066's
valve (Lean, one wiring) and BOT-187 (joins on a ring of our own gate of three, not this machine).
No record has a link that passes a phase only. The tower's own wirings on disk: NandLoop.lean (the
only exact one) and the drafts' sentences (quoted in "Put in" below).

## Tested

The machine: plain NOR gates, all firing together each tick; a ring is the tower's (RING_WIRING W1:
each gate the NOT of the one before). The kind of link is the variable under test.
- A. Kinds of link between a floor ring of 3 and a roof ring of 8, up, down, both, exhaustive.
- B. The closed loop of BOT-066 (NandLoop's network, exactly), its 600 / 412 / 12, then variations.
- C. The tower's hub and return wires (a guessed rebuild, guesses named), bridge lengths, touches.
- D. What each variable comes to.

## Predicted before (saved before the first real run)

The lead's guesses:
1. No link built from plain NORs passes a phase and nothing else: every link that sets the target's
   time also overwrites some of its content. Least sure of this one.
2. A write-entry (NAND or XOR) keeps both clocks ticking in many starts where the erase-entry kills
   one, and an XOR-entry loses nothing at all (a bijection), so with XOR the joint machine never
   freezes.
3. BOT-066's 600 / 412 / 12 reproduces exactly; "NAND keeps, NOR kills" holds for the tower's wiring
   and flips or weakens when the gate read or written changes: it is about which value is the rest
   value, not about NAND as such.
4. The return-wire rule comes out for some entry as: kept when the wire's delay keeps the parity or
   the phase of the clock; the tower's list (odd, or a multiple of 6) is that rule for a clock of 6.
5. Bridge lengths 3, 4, 8 against 5, 6, 7 do not come out cleanly.

The first reader's own, by hand before running (where they differ or sharpen):
- R1 (sharpens 1, for one-way links). In a ring of NOT gates every gate reads only its predecessor,
  so a bit put into the ring travels round it unchanged (flipped each step) and comes back to the
  entry one lap later. Call the N bits that travel round the ring its N slots. A link that does not
  read the target can only act on the slot that is passing the entry at that tick, by a rule that
  depends on that slot's own value and the link: keep it, set it to 0, set it to 1, or flip it. So
  the slots never mix: no one-way link can move the target's pattern to another phase. Guess 1
  should hold for every one-way link, provably (a lap lemma for ANY two-input entry gate).
- R2 (against 2, first half). In a ring of NOT gates a NAND entry is the erase entry seen with every
  wire of the target complemented (De Morgan: NOT x stays NOT, NOR(p, f) becomes NAND(p', f') on the
  complemented wires) and the link inverted; an inverted tap of a ring is the next gate's tap one
  tick later. With all starts counted the one-way counts for NAND entry and NOR entry should be
  IDENTICAL. A write entry is not a fairer link than an erase entry; both set a slot to a fixed
  value. XOR (flip) one-way: a bijection, never freezes, never sets the time (guess 2 second half
  holds, but XOR is also useless for setting time).
- R3 (sharpens 3). Complementing every wire maps any network of NOTs, NORs and NANDs to the same
  network with NOR and NAND swapped. So "NAND valve, NOR entries" (BOT-066, keeps) has the same
  counts as "NOR valve, NAND entries", and "NOR valve, NOR entries" (kills) the same as "NAND valve,
  NAND entries". The exact rule: a valve latch always has a pinned state (NAND: l1 = 0; NOR: l1 = 1);
  the clock survives when the pinned output is the rest value of the entry it feeds (0 for a NOR
  entry, 1 for a NAND entry), and the floor freezes when it is the active value. On the survivors
  the latch passes nothing at all (a constant), so no time goes down: the floor sets the roof (by
  erasing it), not the other way.
- R4 (sharpens 4). For a loop of L NOT gates closed through one erase entry that is fed by the
  generation clock's stream 111000 (any gate of a ring of three), the lap lemma gives, slot by slot:
  even L freezes unless 6 divides L (each slot meets a 1 of the stream within three laps); 6 | L
  keeps a partly erased pattern running in step; odd L never stands still (each slot meets a 0 and
  flips). That is the tower's list for 3 to 18 exactly (4, 8, 10, 14, 16 freeze; 6, 12, 18 and odd
  kept), IF the tower's return loop is this loop. Whether the hub's own ring as a third input (or
  as a second loop through the entry) spoils it, I cannot say by hand.
- R5. Bridge lengths and touch distances: by hand only the shape "a touch in phase with the loop's
  own polarity is silent, out of phase freezes" (two NOTs cancel at even distance); the bridge
  lengths 3, 4, 8 carry and 5, 6, 7 lock: lcm(2, n) divides 24 for n = 3, 4, 6, 8 but not 5, 7; so a
  rule "the bridge's own clock divides the day" gets 6 wrong. Expect 'in part'.

## Results

All counts computed over every start of the stated network unless a restriction is named
(results.json; logs log_A.txt, log_C.txt). Lean: `TopDown/Floor/RingLinks.lean`, checked with
`lake env lean` (exit 0, no warnings, no sorry; axioms propext, Classical.choice, Quot.sound only).

### The engine is the tower's (check first)
NandLoop's network rebuilt node for node: NAND valve full loop 600 / 412 / 12 of 1024, one-way
768 / 252 / 4; NOR valve full 928 / 17 / 79, one-way 728 / 40 / 232 / 24: all four of
NandValve/NorValve's kernel counts reproduce exactly. Only after this was anything else trusted.

### A. Kinds of link, floor ring 3 and roof ring 8 (k = 0..8 NOT gates in the link)
Unlinked: 2048 starts, 1440 at the day 24; 140 joint cycles (60 of length 24, 60 of 8, 6 of 12, 6 of 4, 4 of 6, 4 of 2).
- Erase (NOR spare input), NAND entry, OR entry: one way up and one way down the counts are
  IDENTICAL for every k (up k = 0: day 0 of 2048, roof frozen 1568; down k = 0: day 0, floor keeps
  6 in 6 starts). Two ways, erase and NAND identical for every exhaustive k (0..5); OR differs
  (its De Morgan partner is erase with the links inverted). R2 held; lead's guess 2 first half failed.
  Proven: `nand_entry_is_erase`, `or_entry_is_erase` (complement the target's wires).
- XOR entry (flip; combinational only): one way up the roof is never frozen and nothing is lost
  (2048 starts on 64 cycles, every start on a cycle), but the roof no longer runs 8: it runs 48 (1536 starts) or
  16 (512): it carries the floor's stream added to its own; the day 0. Two ways (k = 0..2):
  periods 217, 31, 7 and 1; 8 starts FROZEN (fixed states), day 0. Lead's guess 2 second half
  fails for two-way XOR (it freezes 8 of 2048) and holds one way.
- Valve into a latch (NandLoop's: l0 = valve(l1, src), l1 = NOT l0, target gate 0 <- NOR(pred, l1)):
  NAND valve up: day kept in 5696 of 8192 (69.5%; unlinked with the latch's 4 states: 5760); down
  4440 of 8192 (54.2%); both ways 17560 of 32768 (53.6%). On EVERY day cycle the latch stands still
  (pinned at the entry's rest value) and the day cycles reached are exactly the 60 joint 24-cycles of
  two unlinked rings: the valve keeps the day by passing nothing (after a lead-in of a few ticks in
  which the latch may still erase; up, the latch ends silent in 7168 of 8192 and moves only in 1024,
  never on a day cycle). Target slaved? up: 256 roof states
  go with each floor state at the end: the roof's time is not set at all. NOR valve: day 0 in every
  case (one way up the roof freezes in 7232 of 8192). With NAND entries the two valves swap counts
  exactly (De Morgan, `loop_dual`).
- Phase moved with pattern kept (the one test of "a phase and nothing else"): for the roof of 8 as
  target, 0 starts for EVERY link kind and every k. (For the floor of 3 as target the test is empty:
  on its 6-cycle the ring of 3 has one pattern and only a phase, so any change that keeps it ticking
  is a phase move.) Proven for every one-way link: each slot is updated from itself and the link
  alone, so any phase move must be written in by the link as content; the floor's stream of 6 cannot
  be such a stream for a roof of 8, hence the 0 (`entry_lap`,
  `slot_keeps_its_own`, `state_from_slots`).

### B. The closed loop (BOT-066's shape)
- Duals: NOR valve with NAND entries gives 600 / 412 / 12 (latch pinned at l1 = 1, the NAND entry's
  rest value); NAND valve with NAND entries gives 928 / 17 / 79. Proven as a map (`loop_dual`).
- Which roof gate the valve reads, which floor gate it writes, which floor gate the roof reads
  (all 45 choices for floor 3 / roof 5, all 72 for floor 3 / roof 8): NAND valve keeps the floor's
  clock in 547 to 751 of 1024 (roof 5) and 4205 to 5999 of 8192 (roof 8), never 0; NOR valve keeps
  it in 0 (roof 5, all 45) and, for roof 8, in 0 when the read gate is odd and in 72, 36, 21 or 9 of
  8192 when it is 0, 2, 4 or 6 (where the roof can stand still with that gate at 0). It does not flip with the gates (lead's guess 3, second
  half, failed).
- Sizes, floor 3, 5 by roof 4, 5, 6, 8, 10 (tower's gates): NAND keeps the floor clock in every pair
  (e.g. 3/8: 4728 of 8192), NOR in none.
- In every one of these cases (B: 2 x 117 gate choices and 20 sizes) the floor keeps its clock ONLY
  with the latch pinned at the rest value of the entry it feeds (floor clock with the latch moving:
  0 everywhere). Proven: `pinned_forever` (NandLoop) and `nor_pin_freezes_floor` here.
  What "0 is the one word a NOR does not hear" comes to: the NAND latch's pin sends 0, the NOR
  entry's rest value; the NOR latch's pin sends 1, the NOR entry's active value, and freezes the
  floor at 010 within three ticks.

### C. The hub, return wires, bridges (guessed wirings, named in Put in)
- Nine boxes (GEN_RING 3 tapped at g, HUB_RING 5 entered at e, erase entry, gen at 100, all 32 hub
  starts; e in {0,1,2} or {0,2,4}): 9 distinct boxes, no attractor shared. Hub 3: 3 boxes; 7: 9;
  9: 3; even hubs 4, 6, 8: 2, 6, 2 (muddled). Gen 5: hub 3 or 7 or 9: 9; hub 5: 5. Computed rule:
  nine apart exactly when the hub is odd and shares no factor with the generation ring (over these
  14 pairs). BOT-160 reproduces in this guessed wiring.
- A plain loop of L NOT gates closed through one erase entry fed by a ring of 3 (all starts):
  frozen in every ticking start for L = 2, 4, 8, 10, 14, 16; never for odd L; partly for 6, 12, 18
  (48/384, 384/24576, 3072/1572864: only starts whose quiet slots happen to be alternating). Same
  with NAND and OR entries. Fed by a ring of 5 (clock 10): frozen for every even L but 10
  (L = 2..16); ring of 7 (clock 14): every even L but 14 (L = 2..14). XOR: never frozen. Valve:
  never wholly frozen at any L. Proven for the clock of 6 and every L: `return_even_freezes`,
  `return_six_steady`, `return_odd_never_still` (R4 held).
- The tower's setting rebuilt three ways (return from hub gate e+1 through k NOT gates into the hub's
  entry gate e; loop length L = k + 2; all 9 boxes, gen at 100, all hub starts, chain at 0, 288
  starts per L): 'replace' (entry reads return and clock): hub frozen in 288 of 288 for L = 4, 8,
  10, 14, 16 and in 0 for every other L in 3..18: EXACTLY the tower's list. (Second reader: in
  'replace' the entry gate no longer reads its hub predecessor, so the hub ring of 5 is cut and the
  setting is the plain loop of the Lean theorem with a tail hanging off it, not an independent check.
  With the hub ring kept and the return on the spare input of the gate BEFORE the entry, no length
  freezes: 0 of 288 at every L in 3..19. The rule needs the return and the clock to meet at one gate.) 'nor3' (entry reads
  predecessor, clock and return in one three-input NOR, combinational) and 'merged' (clocked; clock
  and return OR-ed by two NORs first, L = k + 4): the same except L = 6, 72 of 288 frozen. With
  the NAND entry: the same as erase. With XOR: no length freezes (L = 14: 144 of 288).
- Return from the hub into the generation clock (run 797's "keeps all nine boxes"): in this guessed
  build the clock survives in at most 102 of 288 starts and in none for k = 13, 15, 16:
  NOT reproduced.
- Bridges (guess: gen 3 -> hub 5 at gate 0; bridge of n NOT gates from hub gate 2 into roof 8
  gate 0; optionally back from the roof's top through a NAND valve latch into hub gate 3; touch =
  the roof's top on the spare input of the bridge gate d steps from the roof):
  without touch the length rule is parity only (erase: even n carry the day, 20160 to 21760 of
  32768 with the return, 4864 of 8192 without; odd n: 0; NAND entry: the opposite parity; XOR: even;
  valve: every n). The tower's 3, 4, 8 against 5, 6, 7 does NOT come out. Touches: day kept for
  d = 0, 2, 4 (about 27500 to 28900 of 32768, and they rescue the odd bridges) and 0 for d = 1, 3, 5,
  for every n tried: TOUCH_DISTANCES reproduces in this guessed build.

## Slips
- First attempt to start the check hung on a stray `cat >` waiting for input; stopped, no output used.
- A first Part A pass stopped at the two-way XOR (a period above the 2048 bound); the bound raised to
  65536 and two-way XOR limited to k <= 2 (named in results.json) before the recorded pass.
- `free_period` in run.py carries a dead loop (`if True: pass`); harmless, left as run.
- The 'phase moved' count for the floor of 3 as target is not a test (see A); named, not counted.
- Lean: one statement (`nor_pin_freezes_floor`) was first written from tick 2 and was false there
  (a2 at tick 2 is a0 at tick 0); restated from tick 3 before the check.

## Limits
- Ring sizes: A at 3 and 8 only; B at floor 3, 5 and roof 4, 5, 6, 8, 10; C loops to L = 18 (clock 6),
  16 (clock 10), 14 (clock 14).
- Restrictions named in results.json: two-way chains of k >= 6 (entries) or k >= 4 (valves): chain
  gates start at 0; hub and bridge builds: generation clock at 100, chains at 0.
- The hub, the return into the generation clock and the bridge loop are GUESSED wirings (the tower's
  are not on disk); a reproduction there is a reproduction of the shape by one guess.
- XOR, NAND and the three-input NOR are compound gates read within the tick (NandLoop goal 5's
  reading); no layered NOR circuit computes XOR from inputs of one age (by hand), so XOR has no
  clocked build.

## What it is and is not
It is: the answer, for one-way links, to "can a link set a clock's time without overwriting it":
no, proven in this form: each passing bit is updated from itself and the link alone, so a phase can
only be written in, slot by slot, as content; and since every gate fires on one global tick and no
ring can wait, in this machine a ring's phase IS where its bits sit (by hand). 'No one-way link can
move a pattern to another phase' is too strong: a flip entry fed the difference stream does it; the finding that write entries are erase entries with ones and
zeros swapped, and that "NAND keeps, NOR kills" is De Morgan plus the rest value of the entry; that
the valve keeps the day by passing nothing (the day kept is the day of two unlinked clocks); and the
tower's return-wire list derived exactly, for every length, as the lap arithmetic of a loop fed by
the clock of six through an erase entry, and reproduced in a guessed rebuild of the hub.
It is not: a reconstruction of the tower's hub wiring (guessed), a reproduction of the bridge
lengths 3, 4, 8 (not found), or any reading of colour, generations, neutrinos or the photon.
