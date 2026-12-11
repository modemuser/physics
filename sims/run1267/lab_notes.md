# Run 1267: NOR nets, their still states, the tower's memories, and E8's first fair test (stage 3)

Stage 3 of putting the tower on a solid footing (after runs 1265 and 1266, `TopDown/Floor/RingClocks`,
`TopDown/Floor/RingLinks`). Lean beside it: `TopDown/Floor/NorNets.lean`.

## Searched first

- `scripts/registry.py find`: "kernel fixed NOR", "latch basin", "E8 shape thirds", "drawing rule Dynkin",
  "tree settles": nothing. "mutual four": BOT-157, BOT-158, MAT-089 (the tower's records, not redone).
- `scripts/seen.py`: "maximal independent", "triangle pentagon chord", "acyclic settles", "latch heat":
  nothing. "kernel": only the word in other senses (a Lean kernel check, a smoothing kernel).
  "basins 4:2:1": BOT-159 and the tower import notes only.
- So the kernel theorem, the settling of nets without directed loops and the E8 test are not on the map.
  On the map already: `RingClocks` (rings of NOT gates: odd rings never still, even rings exactly two still
  states, the W1 wiring), `RingLinks`, `NandLoop` (our wiring of the triangle, the listening pentagon
  and the latch, runs 679-680, the one wiring of an E8 drawing confirmed), BOT-147 and
  `GateOfThree` (one NOR fed its last two answers runs 1, 0, 0), `TopDown/Horizon/GateHeat` (WAL-143, what a NOR
  must keep).
- The wirings: the records (BOT-154 to BOT-159, BOT-163, BOT-166, the import drafts reader1 rows 0 to 8 and
  12, reader2 rows 11 to 16) and a text copy of the earlier private drafts on the tower in the session scratchpad
  (`tower_plain.txt`). They give the shapes in words only; no gate list except NandLoop's.

## Tested

Part A: the general theorem (a NOR net is still exactly on a kernel), its NAND mirror, nets with no
directed loop settle, kernel counts. Part B: the tower's memory shapes, every start. Part C: the drawing
rules, applied to E8's storeys and to A8, D8 and all 23 trees on eight nodes. Part D: a latch from the
lossless gate, kept bits a tick.

The machine: plain gates, all firing together each tick. A gate reads the wires that point at it. A gate
with one input is NOT. A gate with k inputs is the NOR of all k in ONE tick (put in: built from two-input
NORs it needs 2k - 3 of them and 2k - 3 ticks of depth; that delay is ignored). A gate with no input
outputs 1 (NOR of nothing; NAND of nothing is 0). No random numbers anywhere: every count is over all
starts.

## Predicted before (saved before the first real run)

The lead's guesses:
1. A1 and A2 hold; they are textbook.
2. Basins 4 : 2 : 1 come out exactly for some natural reading of the generation latch, as shares of starts;
   which reading is not known.
3. A share of a third does not come from a ring of NOTs; it comes from a two-input NOR fed by a ring or by
   its own past, and the smallest such net is BOT-147's.
4. The drawing rule is not fully determined by the records.
5. Nothing singles out E8 among eight-node diagrams under the drawing rule: the properties follow from the
   loop lengths (a triangle and a pentagon), which the drawing puts in. (The lead is least sure of this.)
6. A latch built from the lossless gate needs heat only when written, not while it holds.

The first reader's own, where they differ or add:
- 3': BOT-147's net is not a pure NOR net as it stands (it needs a copy and a delay). In pure NOR gates
  I expect the smallest net with a node on a third of the time to have three gates: a ring of two NOTs
  feeding... or a NOR reading itself and a NOT of itself delayed. I expect 3 gates; 2 gates cannot do it.
- The tower's two-gate latch under its own ring wiring is two NOTs: a one-to-one map (01, 10 still; 00 and
  11 swap). So that latch remembers WITHOUT losing anything; only basins (several starts to one state)
  need loss. Expected: true, by hand.
- B3: the hexagon with a chord, under the reading "triangle and pentagon as two one-way loops sharing the
  chord", gives thirds on the pentagon side in its main basin; the triangle side halves. The 2/9 and the
  1/4 classes will come out; 5/36 (sixths) I expect from a cycle of period 6 with one node on once.
- C: I expect the drawing rule to be "a colour triangle plus one more loop of n - 3 gates, listening at one
  wire" (runs 665-669) or "two loops a + b sharing a chord" (runs 692-693), and both to put the loop
  lengths in by hand, so that the diagram's shape (E8 against A8, D8 and the trees) does not enter at all:
  then every eight-node diagram gets the same net, and the test cannot single out E8. If a rule that reads
  the diagram's branch lengths (2, 3, 5 for E8; 1, 1, 5 for D8; a path for A8) is tried, E8 is singled out
  only by its branch lengths, which is a naming of counts.
- D: holding costs no kept bit a tick only with a keep that puts "nothing" on (partner on, line quiet);
  with `GateHeat.keep3` ("nothing" only on two ticks in) the gate that is off hands on a tick every tick, so
  a held bit costs one keep a tick. I expect the answer to depend on that choice and to say so.

## Results

All counts computed over every start (`run.py`, `results.json`, 4 seconds); the ones marked Lean are
kernel-checked in `TopDown/Floor/NorNets.lean`.

### Part A (the general theorem)
- A1 proven for every finite net (Lean `norNet_still_iff`, `nandNet_still_iff`; textbook). Checked in the
  run on every digraph on 1 to 3 gates (self-loops allowed) and on 4 gates (no self-loops), NOR and NAND,
  every state: 139400 states, 0 disagreements.
- A2: latch (two NOTs reading each other): still at 01 and 10 only, and its tick is ONE-TO-ONE (00 and 11
  swap): it remembers without losing anything (Lean). One-way ring of three: no still state (Lean). Mutual
  three / four / five (each gate reads all others): exactly 3 / 4 / 5 still states, the states with one gate
  on (Lean for 3 and 4); every other start goes to the blink 000..0 <-> 111..1 (5 of 8, 12 of 16, 27 of 32
  starts). Nets with no directed loop: one still state, reached by every start within K ticks for a
  grading below K (Lean `settles`, `one_still`). E8's diagram, all 128 orientations: one still state each,
  longest lead-in 7 ticks, no thirds. Closed roof to floor (a wire between node 8 and node 1), all 256
  orientations: 254 settle; the 2 in which the loop 1-3-4-5-6-7-8 is one-way tick with periods 2 and 14,
  shares 1/2 only. No thirds anywhere: run 743 is automatic.
- Undirected nets (each gate reads its neighbours): every one of the 1099 graphs on 1 to 5 gates has only
  periods 1 and 2 (textbook: Goles and Olivos, symmetric threshold nets have periods 1 or 2). So the
  diagram wired both ways can never tick in thirds, for ANY graph.
- A3 kernel counts: one-way rings: 2 still states for even, 0 for odd (n = 2..12). Both-neighbour rings:
  3, 2, 5, 5, 7, 10, 12, 17, 22, 29, 39, 51, 68, 90 for n = 3..16: the Perrin numbers P(n) = P(n-2) +
  P(n-3) (textbook: maximal independent sets of a cycle, Fueredi 1987). Periods 1 and 2 only.

### The smallest net with a third
- No net of 1 or 2 NOR gates, wired any way, has a gate on a third of the time (run: all 2 and 16 nets;
  Lean `two_gates_no_period_three`). Of the 512 nets of 3 gates, exactly 2 do (the two orientations of the
  same net): `x_i <- NOR(x_i, x_{i-1})`, each gate reading itself and the one before. It runs 100, 001, 010
  (Lean `third_net_cycle`), each gate's stream is 1, 0, 0, and x_{i-1}(t) = x_i(t-1) on that cycle, so it is
  BOT-147's NOR fed its last two answers, three times over. Only 3 of its 8 starts are on that cycle (no
  lead-in into it); the other 5 blink.
- And a plain one-way ring of SIX NOT gates already has every gate on a third or two thirds on 30 of its 64
  starts (counted; Lean `ringSix_third` checks one such cycle, the 30 of 64 checked by decide in the second read); the share is set by the start (six ticks bring every start back), w/6 where w counts breaks of 101010; its shares are k/6, products 0, 5/36, 2/9, 1/4. Even rings of N NOTs have
  shares k/N (rings 4, 8, 10: quarters, eighths, tenths); odd rings only 1/2 (stage 1). So stage 1's "a ring
  of three gives a half" stands, but a ring of six gives thirds with no two-input gate at all.

### Part B (the tower's memories)
- Triangle with a latch, unjoined (BOT-157, "3 x 2 = 6 states"): with the triangle as a one-way ring (W1):
  no still state (24 starts tick with period 6, 8 blink). With the triangle as the mutual three: exactly
  6 still states, but only 6 of 32 starts reach them (26 blink). The 6 comes from the mutual three, not
  from the tower's ring wiring.
- The generation latch (BOT-159), 4 : 2 : 1. Reading 1: wheel plus its mirror = the one-way triangle plus
  the same triangle the other way round = the mutual three (each gate reads the other two). Every one of
  the 4095 ways of wiring a latch (l0, l1) to it (any subset of the 12 wires latch <-> triangle): 114 give
  phase counts exactly 4 : 2 : 1, e.g. a0 -> l0 with l0 -> a1, counts 4, 2, 1 of 32 starts (7 of 32 reach a
  phase; 25 blink). Many other patterns are as common (2:1:0 in 168, 4:4:2 in 135, 6:2:1 in 108, 5:2:1 in
  96). Reading 2: a NOR wheel and a NOR mirror ring face to face both ways (6 gates, 3 still states, 9
  starts each, 37 blink) plus a latch on any subset of 8 wires to a0 and m0: 2 of 255 give 36 : 18 : 9 of
  256 starts. So 4 : 2 : 1 is reachable, in a few percent of the wirings, as counts of a small minority of
  starts; nothing in the records picks those wirings. Not reproduced as a property of a stated wiring.
- The two squares (hexagon with the chord straight across) in the rim reading (below): two still states
  with basins 49 and 1 of 64 starts (14 blink): the tower's 49 : 1 exactly (Lean `squares_still`,
  `squares_basins`); with the chord the other way the two swap. Under NAND they are the complements (A1).
  So the 49 : 1 is the two squares' own still states; "one wire into the latch" only copies it (with a wire
  from one square gate into l0 the latch's ends are 225 : 1, 210 : 2, 182 : 6, 169 : 9 or 143 : 15, never
  49 : 1).
- B2: NAND still states are the complements of the NOR ones, for every net (Lean). That is all it is.
- B3, the E8 shape. Three readings of "a hexagon with a chord skipping one node" were built:
  theta (two one-way loops through one one-way chord), rim (second read: among all 2187 ways of pointing the seven wires, only this and its mirror give the E8 numbers) (a one-way hexagon of NOT gates i <- i-1 plus one
  one-way chord), both ways. The RIM reading reproduces every number of the tower's runs 692-693 and
  707-708 that could be checked, exactly:
  | shape | tower | rim reading (two chord directions) |
  |---|---|---|
  | 3+3 | 75%, period 4 | 3/4, period 4 |
  | 3+4 | 59-69%, periods 8, 4 | 19/32 = 59.4% (period 8), 11/16 = 68.8% (period 4) |
  | 3+5 | ticks 89-94%, colour 72-89% | 57/64 = 89.1% and 15/16 = 93.8%; period 6: 57/64 = 89.1% and 23/32 = 71.9% |
  | 3+5 | largest basin 55% / 42%, every gate a third or two thirds (read as the all-third cycles together; forward the largest single basin is 25/64, in sixths) | 35/64 = 54.7% / 27/64 = 42.2% on cycles with every gate on 1/3 or 2/3 (Lean `hexE8_thirds_basins`) |
  | 3+5 | classes 1/4, 2/9, 5/36 plus one held state | exactly these, plus the one still state 010101 (Lean `hexE8_still`) |
  | 4+4 | no clock, 78% hold, 49 : 1 | 25/32 = 78.1% hold, basins 49 and 1 |
  | 3+6 | colour, 75% one way | period 6 in 3/4 of starts (one direction) |
  | 4+5 | fours or holds | one direction: periods 1, 2, 4; the other has periods 3 and 12 (102 of 128 starts), not in the tower's words: a fit only if the tower ran one direction |
  | 3+7, 5+5 | eights and fours, no colour | periods 4 and 8 |
  | 4+6 | one way only latches, 88% | 113/128 = 88.3% still (one direction) |
  Theta and both-ways readings fail (3+5 theta: period 8 only; both ways: periods 1, 2 only).
  So the tower's chorded shapes were, almost surely, a one-way ring of a + b - 2 NOT gates with one one-way
  chord (inferred from the match; the tower's code is not on disk).
- Where the third comes from in the E8 shape: from its rim. The rim is a ring of six NOT gates; a plain ring
  of six already has the classes 1/4, 2/9, 5/36 (shares k/6) and 30 of 64 starts on all-third cycles. The
  chord (one gate reading two) removes most still states (one left), changes the basins (to 35/64 or 27/64)
  and makes the 89-94% tick. In the other E8 drawing (NandLoop's listening pentagon, runs 665-669, 679-680)
  the thirds come from the two-input entry `b0 <- NOR(b4, a2)` fed the triangle's 6-tick stream: the
  pentagon gates are on 1/3, 2/3, 1/3, 2/3, 1/3, the triangle 1/2 (192 of 256 starts).

### Part C (drawing rules and E8's fair test)
- C1, not determined. The records hold TWO drawing families, both reading only the rank: R1 (runs
  665-669): the colour triangle plus a ring of n - 3 gates joined at the triangle (listen: one wire from
  the triangle; talk back: a wire back, entry guessed); R2 (runs 692-693): a ring of r gates, or two loops
  a + b = r sharing a chord (rim reading above), with the split chosen (E8: octagon, 3+5 or 4+4). Under R2
  "nodes less the colour pair" is the chord arithmetic: two loops of a and b gates sharing a chord have
  a + b - 2 gates (by hand), so the node count is the rank minus 2 by construction.
  R1 against the tower's column (listen / talk back): E3 halves (6) yes; E4 halves (6) / clock dies yes;
  E5 halves both ways: listen yes, talk back NO (my guessed back wire gives periods 1, 2); E6 halves / fifths
  2/5, 3/5: listen yes, talk back NO (halves, period 6); E7 quarters both ways yes; E8 thirds / no colour
  clock yes (talk back gives period 8, 3/8 and 5/8). The talk-back entry is not in the records.
  Second read: a rule that reads the diagram IS in the records. The storey list (E4 a triangle with node 2 hanging on node 4, E5 two latches, E6 a second triangle, E7 a square, E8 a pentagon, the closing hexagon) is each arm of node 4 closed through node 4 into a loop of arm + 1, and BOT-165 names T(2,3,5); R1 is that rule restricted to the E series. Tried as candidates: R3 (arm loops with full talk back: each arm of a
  branch node closed back to it; E8 becomes loops of 2, 3, 5 through one hub, the shape of runs 650-652)
  and R4 (the diagram wired directly: both ways, or one way in any orientation).
- C2: R1 and R2 give the SAME net for every diagram of rank 8 (A8, D8, E8, all 23 trees): they never look
  at the diagram. Under R3, the eight E8 storeys tick nowhere (periods 1, 2 only, shares 0, 1/2, 1); BOT-155's
  75, 75, 94, 94, 98, 98% are single rings of 3..8 (stage 1), not R3. Under R3 the 23 trees on 8 nodes: no
  tree has a gate on a third; A8 (one ring of 8) ticks in eighths; two other trees tick (periods 4 and 6, in
  halves and quarters); E8's net (periods 1, 2; 1 still state; 234 of 256 starts still) is shared by no
  other tree in full, but E8's still count is shared by 8 trees and its tick share (0) by 19. Under R4 both
  ways: periods 1, 2 for every tree (A1 / Goles); E8 has 8 still states (maximal independent sets of the
  diagram), shared by three other trees; its full signature is shared by one other tree. Under R4 one way:
  every tree settles (Lean `settles`).
- C3, the verdict (withdrawn by the second read: with the arm rule and the tower's listen wiring, E8 is the only eight-node tree with a triangle whose net has thirds, by a count gcd(M, 6) = 1 on the fed loop; E8 selects loop lengths): E8 names counts here. No property of the gate nets tried holds for E8's diagram and for
  no other eight-node diagram except trivial fingerprints (R3's full table of counts differs from tree to
  tree as any count would). The thirds, the 2/9 and the classes 1/4, 2/9, 5/36 come from the drawing's loop
  lengths: a rim of six gates (rank 8 drawn as 3 + 5) or a pentagon fed a 6-tick stream, both put in.
  Under the chorded rim rule, thirds appear first at rank 8 and only for the split 3 + 5 (4 + 4 has none),
  and again at ranks 9 and 11 (3+6, 4+5, 5+6 one way); so "thirds only at E8" among E3..E8 is true of
  the rule, and is a fact about ring lengths 3..8, not about E8's diagram.
- What E8 fixes if taken as given: the rank 8, and so ROOF_RING 8 (single ring), the rim of 6 under the
  chorded rule, BOX_SLOTS 8 if read as one slot per simple root; the 240 roots and the slabs as counts
  (MAT-046). It does not fix: the split 3 + 5 (E8_CHORD_SKIP), the chord direction (which moves 55% to
  42%), the ring wiring, the day, FLOOR_RING, the talk-back wire, the hub, the generation latch's wires.
  The runs agree with the second reader's list.

### Part D (which machine)
- The tower's own latch (two NOTs reading each other) is one-to-one: it holds a bit and loses nothing, and
  it cannot be written. A latch that can be written needs a gate with a second input (the SR latch
  Q <- NOR(R, Qb), Qb <- NOR(S, Q)). Made lossless with a keep (WAL-143: the keep must tell apart the three
  inputs that hand on a tick; its value on two ticks in is free):
  with GateHeat's keep3 ("nothing" only on two ticks in): holding costs 1 kept value a tick (the off gate
  hands on a tick every tick); writing costs 2 in the first tick and 1 a tick after.
  With the other admissible keep, "keep the partner's bit when the line is on, nothing when it is off":
  holding costs 0; a write (a pulse of two ticks) costs 2 kept bits, then 0. So "heat only when written"
  holds for that keep and fails for keep3; which keep is the model's is not settled. Information lost by
  an overwrite of an unknown bit is at most 1 bit (Landauer, textbook); the line keep keeps 2.
  A one-tick pulse does not write the synchronous latch: it throws it into the blink 00 <-> 11 for good.
- Our frame (26 Nov: bits flow round floor, box, roof, latch, floor; loss only at the horizon, the
  seam after the eighth storey). In the closed loop as wired in `NandLoop` (no box in that wiring):
  NAND valve: 1024 starts shrink to 10 states on cycles within 22 ticks, 6.68 bits lost in all (0.68 a tick
  at first, falling); ON the surviving cycles nothing is lost (true of any map on a finite set, so not a finding). Every merge of
  two states needs the difference to sit at a gate read only by two-input gates: a2 (read by a0 and b0),
  b4 (read by b0 and l0), l1 (read by a0 and l0). The rings lose nothing. Of the 760 merges: 260 differ
  only at b4 (absorbed by b0 and l0), 246 only at a2 (absorbed by a0 and b0), 254 at b4 and l1 (all
  three). So loss sits at three gates: the valve l0 and the triangle's entry a0 (the seam, roof to floor)
  AND the pentagon's entry b0 (the floor's wire into the roof), and b0 takes part in every merge. NOR valve:
  1024 to 34 states, 4.91 bits, the same three gates (but 2 lost states differ only at l1 and pass a0 and l0 alone: under NOR, b0 is not in every merge). So for this wiring our sentence is exact for
  the rings (they lose nothing), and loss happens only in the lead-in, but it is NOT only at the seam: the
  floor-to-roof entry loses too. A wiring in which the floor's wire into the roof is a flip entry (one-to-one,
  stage 2) would put all loss at the seam; not built.

## Slips
- By hand before the run I had the mutual three's blink basin wrong (wrote 2 : 2 : 2 : 2); the run gives
  1, 1, 1 for the still states and 5 for the blink.
- A first Lean statement of the ring of six used the wrong states (corrected before the check passed).
- The run reads FLOOR_RING, ROOF_RING, E8_CHORD_SKIP and others through `params.py`, but the shapes are
  written out by hand in `run.py`; a tweak of the register does not change them.

## Limits
- The wirings are inferred: the rim reading from an exact match of every checkable number (strong), the
  generation latch and the talk-back wire not at all (the records are silent). The tower's code for runs
  665-669, 692-693, 696, 701-709 is not on disk.
- Trees on 8 nodes only (23); rank-8 diagrams A8, D8, E8 among them. Rules R3, R4 are candidates of mine.
- Several-input gates fire in one tick (delay of the 2k - 3 two-input NORs ignored).
- The "tilt class" of a cycle was read as the set of p(1 - p) over its gates; on every cycle of the E8
  shape all gates share one value, so no other reading matters there.

## What it is and is not
- Textbook, now on the map: still states of a NOR net are kernels; NAND's are their complements; a net with
  no directed loop settles to one state; symmetric nets have periods 1 and 2; Perrin counts.
- Computed, exact, new to the map: the rim wiring reproduces the tower's chorded shapes exactly; thirds
  come from even rings of six (or a NOR fed a six-tick stream); 49 : 1 is the two squares' still states;
  4 : 2 : 1 is reachable but not forced; under the drawing rules in the records nothing singles out E8.
- Not shown: any rule that reads a diagram and gives the tower's drawings; why 3 + 5 and not 4 + 4.
