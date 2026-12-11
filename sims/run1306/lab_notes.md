# Run 1306: gate loops and memory, the rest of the gray circles (BOT-154 to BOT-162)

## Searched first
- `registry.py find` (odd loops tick even remember; NOR five nodes complement fixed states; return wire shift register
  clock) and `seen.py` (antimatter NAND complement; return wire hub clock rows; NAND valve basin 600).
- Already redone on the map (cited, not redone):
  - BOT-154 (storey drawings): stage 3, 3b, BOT-206 to BOT-209, run 1268 (TopDown/Floor/ArmLoops).
  - BOT-155 (shares of starts that tick or hold): BOT-198 (single rings, exact), BOT-207 (chorded shapes, run 1267).
  - BOT-156 (diagram never ticks in thirds): NOT covered by BOT-206: run 743 closes the diagram roof to floor (an extra arrow 8 to 1 or 1 to 8), which makes a directed loop, so the grading theorem does not apply. Second read recounted run 743's code: 2 one-way nets with no source (periods 2 and 14), 1013 with both-way arrows (periods 1, 2, 14), none with a cycle in thirds.
  - BOT-157 (held states of each shape): BOT-206, BOT-207, Lean squares_basins; four is not special (n = 3, 4, 5). Partly: second read counted the rest: only the mutual four holds the four one-ons among 2^16 four-node nets (for any n by hand), the most still states on four nodes is 4, on five nodes 6, reached by exactly 10 nets (triangle beside latch).
  - BOT-159 (wheel and mirror, 4:2:1): BOT-208 (114 of 4095 wirings; not forced).
  - BOT-160 (odd ticks, even remembers; nine boxes): BOT-190 to BOT-192 (proven), BOT-211, BOT-214, BOT-224, BOT-225
    (nine boxes, hub of run 794 rebuilt). NOT redone: runs 791 (no code on disk), 792 and 793 (colours locking phases).
  - BOT-161 (return wire): BOT-203 (proven for every length, one erase entry), BOT-204 (guessed hub), BOT-211.
    NOT redone: run 799's own net (hub of five, delay nodes in the return) and run 800's scan 3 to 18 (no code on disk).
  - BOT-162 (NAND valve): BOT-066 (Lean, 1024 starts), BOT-201, BOT-202, BOT-215, NandLoop goal 5 (four NORs
    within a tick, and clocked netStep13). The 600 of 1024 and "one wiring" are already settled. A recount only.
  - BOT-158 (antimatter): De Morgan for any net is Lean (NorNets.nandNet_still_iff). NOT redone: run 698 (no
    code on disk; a search over five-node NOR graphs), runs 699 (code), 700 (no code), 702 (code): the joins.
- Old code on disk: run679, run680 (= NandLoop, redone), run699, run702, run792, run793, run797 to run799. Matches
  the index lines (high confidence for 679, 680, 799; the others by message order). run698, run700, run791,
  run800 have no code.

## Tested
A (BOT-158): every directed graph on 5 nodes (loops allowed, 2^25) read as a NOR net: does any hold both the four
  one-ons e_i and their complements (4 ones out of 4 nodes, the fifth node free) as still states? Also the
  mutual n for n = 3..5 under NOR and NAND, the hexagon with a chord (run 699), NOR half and NAND half joined four
  ways (run 702, and run 700 rebuilt from its words for the mutual four).
B (BOT-160): runs 792 and 793 exhaustively over the free nodes (2^14 per memory state) instead of 20 000 random starts.
C (BOT-161): run 799's net with the return wire taken from each hub node through d delay nodes, every loop length
  read off the wiring, 3 to 24; fixed seeds for the sampled starts.
D (BOT-162): recount of 600/1024, NAND from four NORs, one tick per NOR (13 nodes, 8192 starts).

## Predicted before (saved before the first real run)
1. A: no 5-node NOR net holds all eight; the reason is a kernel one: complements need three ones with no arrow
   between them while each one-hot needs the other three covered. NAND four holds the complements: De Morgan.
2. Joins: one way keeps matched pairs, both ways falls to the empty joint state (the tower's words).
3. B: the lepton (no entry) lands on all six hub cycles, each colour has its own phase; exhaustive counts agree with
   the sampled ones in kind, perhaps not in the exact share.
4. C: even lengths not a multiple of 6 freeze (BOT-203 is the one-entry version); odd keep; 6, 12, 18 keep from some
   starts. Run 799's wiring has several two-input gates in the loop, so the list may differ at 6 and 12.
5. D: 600 exact; the four-NOR clocked reading keeps colour and pinning, with a changed set of cycles.
Lead's: the odd/even rule is the parity fact already proven; the rest are exact counts on wirings put in; NOR
against NAND is De Morgan, a swap of labels.

## Results (exact counts unless marked; all computed by run.py, nothing proven in Lean here)
A. BOT-158 (run 698, no code; rebuilt from the words: a guide, not a redo of the tower's code).
- Every directed graph on five nodes, self-loops allowed (2^25 = 33,554,432), read as a NOR net, the fifth node
  free: 327 hold the four one-ons e_i as still states; 0 hold the four complements (even alone); 0 hold both sets
  (also 0 with the fifth node fixed to 0 in all eight, or to 1 in all eight). So the tower's "no five-node NOR graph
  holds both" is exact, and stronger: the complements alone are out of reach at five nodes.
- By hand (one outside node): two complements still means no arrow among nodes 0 to 3 (every pair is two ones of
  some complement; no loops), so the zero of the complement 0111 needs the outside node on and pointing at 0; in
  1011 that node is on or off, on kills the one at node 0, off leaves the zero at node 1 uncovered. Hence the
  tower's "an on node needs all its inputs off" is the kernel rule (NorNets) and five nodes are too few. Not tried:
  six or more nodes (the by-hand step does not carry over: four outside nodes u_i pointing at i is not excluded).
- Mutual n = 3, 4, 5: NOR holds the n one-ons, NAND exactly the n complements (run 699; De Morgan, Lean
  NorNets.nandNet_still_iff for every net).
- Run 699's hexagon with a chord (both directions): NOR holds 49 starts at one alternating state and 1 at the other,
  NAND the same with the two swapped; period 2 from the other 14 starts. Reproduced exactly (the 49:1 is the
  two squares' basins, Lean squares_basins).
- Run 702 (code) and the mutual four (run 700, no code, rebuilt from its words: a guide only), NOR half joined to NAND half
  (8 nodes, 256 starts): apart 16 held states; one wire NAND to NOR 13; matched NAND to NOR (4 wires) 4 held states
  of 16 starts each, each a colour with its complement on the other side (10000111, 01001011, 00101101, 00011110);
  matched NOR to NAND the same four; matched both ways 5 held states, 166 of 256 starts end in 00001111 (NOR
  half off, NAND half on), the matched pairs keep 1 start each. So "face to face both ways mostly falls into one
  joint state, one way keeps the matched pairs" is reproduced. For rings and mutual threes (run 702's shapes)
  the numbers are in results.json.
B. BOT-160, runs 792 and 793 exhaustively (2^14 free starts for each memory state held one-on, instead of
  20,000 random ones). Run 793's wiring (colours enter the hub of three at 0, 1, 2; lepton none): 12 joint cycles
  in all, 2 of period 2 (blinks), 10 of period 6; six of them have both clock and hub ticking: three each hit by
  one colour (and by the lepton) and three the lepton alone. So "each colour locks its own phase, the lepton lands
  in all six" is reproduced in kind (the lepton reaches the six ticking cycles; the exact shares differ from a
  sample). In the squeezed wiring (0, 0, 1, 2) red and green share one cycle, blue and lepton one each:
  4 cycles. Run 791 has no code and is not redone. The nine boxes of run 794: BOT-214, BOT-224, BOT-225 (cited).
  What "nine boxes" is: nine = 3 taps x 3 entries (pairs of memory states), each giving its own settled hub
  cycle, counted against the clock; it is a count of pairs, nothing continuous.
C. BOT-161, run 799's net (clock 3, two mutual threes, taps, bus, enables, hub 5 entered at 0, 1, 3) with the
  return wire from hub node pos through d delay NOTs into the bus: 95 nets (pos 0..4, d 0..18), 9 memory rows each,
  300 fixed-seed starts a row; loop length L read off the wiring (hub path from entry to the return node, plus d,
  plus bus and enable gate). Share of starts whose hub loop ends still or blinking (at most two states):
  odd L (3 to 25): 0.21 to 0.33 each, mean 0.25, no matter how long; even L not a multiple of 6 (4, 8, 10, 14, 16,
  20, 22): 0.70 to 0.96; L = 6: 0.35 to 0.57; L = 12, 18, 24: 0.0 to 0.10. Hub of 7 instead of 5 (seed 76, d 0..14,
  lengths 3 to 23): the same sorting. So the tower's rule "odd, or whole days of 6, keeps; other evens freeze its
  row" is reproduced as a sorting of lengths 3 to 25 for hub 5 and 3 to 23 for hub 7, but not as an all-or-none:
  a quarter of starts blink at every length (the baseline of this wiring, unexplained), the evens freeze 70 to 96
  percent, not all. The exact version is BOT-203 (one erase entry, every length, proven). Run 800's scan has no
  code; the lengths here replace it.
D. BOT-162 recount: NAND valve, full loop: 600 of 1024 starts end with the triangle on its 6-cycle and the latch
  pinned (the other 424 on period 2): reproduced (it is already Lean). NOR valve full loop: 0, attractors of
  period 10 (928) and 2. Four NORs within the tick: the same map (Lean norBuilt_valve_same_map). Four NORs one tick
  each (13 nodes, 8192 starts): periods 2 (2916 starts), 4 (832, the new period-4 attractor, unpinned) and
  6 (4444 starts, all with the colour period 6 and the latch pinned): colour and pinning survive, a period 4
  appears; reproduced. Pentagon replaced by 7, 11, 13: BOT-215 (cited).

## Slips
- My first "own cycles" count for run 793 counted a cycle as a colour's own only when no other memory reaches it,
  so every colour came out 0 own; the tower's words mean the colour's live cycle (shared with the lepton, who
  reaches all). Read from the table, not from that column.
- The first edit of run.py with sed failed (macOS), redone by hand; no result was affected.
- Prediction 1 gave only half the reason (a kernel argument); the complements-alone result (0 of 2^25) was not
  predicted.

## Limits
- Run 698, 700, 791, 800 have no code: rebuilt from words, so "reproduced" means the words, not the code.
- Part C is sampled (fixed seed, 300 or 200 starts a row), not exhaustive; the quarter of blinking starts is not
  explained. Part A5-node is exhaustive for five nodes only.
- No Lean file: the odd/even fact is proven (TopDown/Floor/RingClocks, BOT-190 to BOT-192, Twist) and the rest are counts on
  wirings put in, so no short new exact statement came out.

## What it is and is not
Counts of starts and cycles on wirings put in. Nothing here is an angle, a share formed by gates, or a phase: where
a fraction appears (0.25, 600/1024) it is the reader's ratio of counts over starts. The gates form only ones and
zeros.
