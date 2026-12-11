# Run 1337: the tower's own loops, counted (BOT-217, BOT-205)

Box of 28 Nov. One round, exhaustive stepping, no random numbers in M1; M2 is a cycle count only.

## Searched first
- registry.py find: "twist horizon", "tower cycle roof floor", "odd loop", "latch"; seen.py: "twist", "roof latch".
- Read: BOT-217, BOT-205, BOT-160, BOT-161, BOT-164, BOT-218 to BOT-240, BOT-066, BOT-162, BOT-210; TopDown/Bridge/LoopSign
  header; TopDown/Floor/NandLoop header (the only exact wiring of the closed tower, given 12 Nov); notes/tower-code runs
  680, 717, 719-721, 752, 794, 797, 799, 800 (code), runs-index for 735 and 895; sims/run1272 notes; registry/variables.json.
- Closed machines on disk: M1 = NandLoop (10 gates: triangle floor, pentagon roof, 2-latch, NAND/NOR valve, return l1 -> a0).
  M2 = the hub net of runs 794/797/800 (clock ring 3, two mutual threes, taps, bus, entries, hub ring H, return wire).
  Tower runs 717-721 (octagon roof, bridges) are open nets without a return wire.

## Predicted before (saved before the first real run)
1. M1 simple loops: exactly four (triangle 3, pentagon 5, latch 2, big cycle through all ten gates = 10); every wire of
   NOR/NAND has sign one, so loop signs = lengths mod 2: odd, odd, even, EVEN. (Brief's prediction: hub ring odd, latch
   even, big cycle not fixed by sources. Mine: in the one exact wiring it IS fixed, even (10); what is open is the
   roof ring length, the tap and entry places on the rings and the latch length.)
2. Big-cycle length = (floor arc from return entry to tap) + (roof arc from entry to tap) + latch length, so its parity
   depends on where the taps sit and on ring lengths: open in the sources, not a gauge matter (BOT-218/219 say the loop sign is kept).
3. Alone, with side inputs set to not mask, odd rings never stand still (period 2N for most), even rings have exactly 2
   still states. The closed machine as a whole: no still state (I expect) because the odd floor ring cannot stand still
   unless a0 is masked (l1 = 1), and that needs a pentagon contradiction. So the closed tower ticks although its big loop
   is even: the parity of the big loop does not decide, since a gate with a side input can mask the loop (a two-input gate
   is not a NOT).
4. The clock of the closed tower (period 6) is the floor triangle's; with a roof of 8 the day 24 = lcm(6, 8) appears only
   if both rings run free; in the closed machine I expect fewer starts to give it.
5. M2 return wires: loop lengths (i+1)+3+(H-e_j) for the return into the clock, 2+(H-e_j) for the return into the bus.

## Tested
run.py (about 1 second): (0) a ring of N NOT gates alone, N = 2 to 12, every start; (1) NandLoop's exact wiring (F=3, R=5, K=2,
tap a2 to b0, tap b4 to valve l0, return l1 to a0), NAND and NOR valve, full and one-way return: simple loops by
enumeration, loop signs (every NOR/NAND wire has sign one, so sign = length mod 2), every one of the 1024 starts; (2) 558
variants of the open choices, exhaustive, valve NAND and NOR, F in {3,4}, R in {3,4,5,6,8}, K in {2,3}, floor tap place
pF and roof tap place tR (all places while the net has at most 13 gates; only the ring-end taps at 14 to 17 gates);
(3) M2 (hub net of runs 794/797/800, hub ring 3, 5, 7, return into the clock or into the bus): simple cycles by
enumeration, parities, no stepping. results.json, results_octagon.json (the F=3, R=8 closed tower alone).
My own code; tower code was read, not run.

## Results
Rings alone (computed, every start): odd N (3, 5, 7, 9, 11): no still state, all starts tick (period 2N for most; 2
starts, the complement pairs, at period 2); even N (2, 4, ..., 12): exactly 2 still states. (Proven for every N in
TopDown/Floor/Twist and TopDown/Floor/RingClocks, BOT-218, BOT-190; this is a re-count.)

NandLoop's closed tower (the only exact wiring on disk), as a directed graph: 10 gates, 13 links; exactly 4 simple loops
(cycle space dimension 13 - 10 + 1 = 4): the floor triangle a0 a1 a2 (3, odd); the roof pentagon b0..b4 (5, odd);
the latch l0 l1 (2, even); the one big cycle a0 a1 a2 b0 b1 b2 b3 b4 l0 l1 back to a0, through the seam l1 -> a0
(10 gates, EVEN). Every gate is NOR or NAND, every wire out of it has sign one, so the big cycle's sign is 3 + 5 + 2 =
10 = 0 mod 2. The closed machine has no hub and no box (NandLoop has neither); the hub ring of 3 of the tower's story is
M2's (below) or the triangle.
Stepping, 1024 starts: NAND valve: 0 still states, attractors of period 2, 2, 6; 600 starts on the 6-cycle (floor 6, roof 6
in thirds, latch pinned), 424 on the two 2-cycles (floor 000/111); this is BOT-066's 600/412/12 in other words.
NOR valve: 0 still states, periods 2, 2 and three of 10: 928 starts at 10, floor frozen (a masked, l1 = 1), the roof's
pentagon ticks alone. One-way (no return): NAND 768 at 6; NOR 768 at 6. So the closed tower as built has NO memory state at
all, although its big loop is even: both odd rings are never both masked.
Clock of the closed tower: NAND valve, the floor triangle's 6 (lcm(2,3)), roof riding on it; NOR valve, the roof's 10
(lcm(2,5)); in both the clock is that of an odd ring and the valve decides which; the big cycle (10) never appears as a period.

The open choices (558 variants, computed): the loop sign of the big cycle = (floor arc) + (roof arc) + K, with arcs from
the entry to the tap; with taps at the ring ends it is F + R + K. It is odd for R = 4, 6, 8 with F = 3, K = 2 (9, 11, 13) and
even for R = 3, 5 (8, 10). So whether the seam is a twist depends on the roof ring (5 in NandLoop, 8 in the variables list,
ROOF_RING), on the latch length (2) and on where the taps sit: none of these is forced by the sources.
Does the parity of the loops decide ticking against holding? NO. Still states exist in 118 of 140 even-big NAND variants and in 74 of
139 odd-big ones (NOR: 93 of 140 and 89 of 139): the big loop's parity alone does not predict them. Even with the three ring
parities and the big loop's parity together, 11 of 32 classes are inconsistent (same parities, some with a still state,
some without). In the F = 3, K = 2 family with ring-end taps (NAND): a still state exists exactly when the roof ring is
even (R = 4, 6, 8), where the big cycle is ODD; so the textbook rule (odd ticks, even remembers) holds for a ring of NOT
gates and for every ring on its own, and fails for the big cycle, because a gate with a side input can mask the loop
(a two-input gate is not a NOT; BOT-219's sign is per wire and says nothing about masking).
The day 24: with a roof of 8 (F=3, K=2, taps at the ring ends) the closed machine's periods are 1, 2, 4, 6, 8 (NAND) and 1, 2, 4, 8
(NOR): no 24; in none of the 50 variants with F = 3, R = 8 does a 24-cycle occur. The day needs both rings free side by side
(BOT-169 / run 1265), not closed through a latch.
New periods appear (26 of 558 variants) only with an odd latch K = 3, all periods then not dividing lcm(2F, 2R, 2K), e.g.
5, 7, 13: no law found, not chased.

M2, the hub net of runs 794/797/800, cycles by enumeration (computed): return wire into the clock: the simple loops through the
return are the clock arc (i + 1 gates, i the tapped clock gate), tap, bus, entry, the hub arc from its entry to its last
gate: length (i+1) + 3 + (H - e_j); at H = 5 (entries 0, 1, 3 by (j*H)//3 or 0, 1, 3 in run 800): lengths 6 to 11, 4 odd and
5 even; H = 3: 5 to 9; H = 7: 7 to 13. Return into the bus: 2 + (H - e_j): H = 5: 4, 6, 7 (one odd); H = 7: 5, 7, 9 (all odd);
H = 3: 3, 4, 5. All simple cycles of the net: 21 (return into the clock) or 15 (into the bus), both parities. So in M2 the
return loop's parity depends on which row and which generation (tap and entry), not on a single count.

## Predicted vs found
1 held. 2 held. 3 held (rings alone; no still state at all in NandLoop, both valves). 4 held in the weak form (no 24 at all).
5 held. Brief's prediction: hub ring of three odd (held: H = 3, 5, 7 are NOT rings of NOTs but ring plus entries; the plain ring
of 3 or 5 is odd), latch even (held), big cycle's parity not fixed by the sources (held with one refinement: fixed, even, in the
one exact wiring, and free in every other draft).

## Slips
My first guess that the big loop's parity would order the still states ("even holds, odd ticks") was wrong; the data run the
other way in the F=3 family (still states exist at odd big cycles). First printout said "558 variants in 1 s": n is at most 15
(variants of 14 and 17 gates are only the ring-end taps; none was run at 16 or 17 since F+R+K <= 17 with R=8, F=4, K=3 is 15).

## Limits
Plain NOR/NAND gates on one common tick (put in, BOT-223); NandLoop's wiring is our given wiring (12 Nov), the
generalisation (ring lengths, tap places, latch length, one valve gate) is mine; the roof ring as a ring of NOTs with one NOR
entry (a2 into b0) is NandLoop's; no hub, no box, no E8 and no amounts: M1 is the bit net only. M2 is not stepped (27 gates). Fixed
points are counted over all 2^n starts; periods are of the attractors. The one-wire-gate twist is proven (BOT-218); nothing here
is proven in Lean. The tower's own full closed machine (floor, hub, box wave, roof, latch) was never one wired net on disk
(BOT-131: the box is a wave over eight slots, wired only in a second form): the one big cycle of the prose is only drawn as M1 and only partly as M2.

## What it is and is not
A count of loops and a stepping of every start of one drawn closed tower and 558 variants. It does not show that the
horizon is the flip nor that it is not: it shows that in the drawn net the seam loop is even, that this depends on lengths
and places the sources leave open, and that the tower as built holds nothing still while its parity count would let it.
