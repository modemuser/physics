# Run 1288: a ring of the lossless gate with one wall (BOT-265)

## Searched first
registry find: ring wall tape erasure (BOT-265 and 49 more); noise flip correct (BOT-265 only); syndrome redundancy code (none);
majority three copies repetition (seen.py: none); tape rebuilds backward (WAL-122, WAL-142, WAL-177, WAL-178, BOT-265). Records read:
BOT-265 (the lead), BOT-189 (ring returns), BOT-183 (gate of three, TopDown/Floor/GateOfThree: stepEquiv, ring_returns), BOT-190/191 (ring of NOT, tower wiring),
BOT-223 (floor machine put in), WAL-142/143 (mark is heat), WAL-177/178 (tape and the wall, TopDown/Horizon/TapeAndMirror.withWall_back), STA-068.
No record has a ring of the gate of three with a wall, an error-correcting wall made of NORs, or a count of flips borne. Old tower code
(run441, run446) read as data: real vectors in 78 dimensions, noise by hand, the wall a projection onto a code (sign of a pseudo-inverse read). Not copied.

## Tested
Ring of L places, three wires (p, q, r) a place, the gate of GateOfThree (r <- r xor NOR(p,q)), turn finRotate 3, shifts (-1, 1, -1): one tick
= the same step as TopDown/Floor/GateOfThree.step. Implemented in run.py and checked against the Lean inverse `back` and bijectivity.
Wall: the majority function of three COPIES of the ring (put in: the three copies; it can be made of 6 plain NORs, found in (a), but the circuit is not run inside the ring), written back to all three; the tape holds the
syndrome (a xor b, b xor c) per bit, which makes the wall one-to-one (lossless version); plain version drops the tape.
See run.py for what was run.

## Predicted before (ours, mine agree)
P1 no wall: a flip stays for ever (exact for any bijective step).
P2 with a wall, correction needs copies put in; flips borne set by that redundancy, not by L.
P3 tape plus state rebuilds the past exactly.
P4 bits a lap = flips corrected, nothing more.
Mine additionally (written before the first run):
M1 a global wall (all places) corrects every single flip for any W, since one copy is damaged and majority is right; 
M2 the weak point is TWO flips in different copies: damage spreads through the gate (nonlinear), so the chance that two supports overlap grows with the ticks W
   between walls and falls with L at fixed W; so "flips borne" does depend on L and W, against the second half of P2.
M3 a wall at ONE place only (fires every tick on that place's wires) heals a single damaged copy only if the damage does not outrun the wall;
   I expect it fails for larger L (healing time grows, maybe never).
M4 tape weight (nonzero syndrome bits) = size of the damage, which exceeds the number of flips (P4 fails as worded).
(Part B, run_b.py, written after part A showed M3 failing: the one-place wall firing once every P ticks; predicted before running it: heals less and less as P grows.)

## Results (all computed unless marked; Lean = proven)
Checks: step bijective, back o step = id, every start returns for L = 3, 4 (all 2^9, 2^12 starts; max period 339, 84); the wall (majority, syndrome) is a bijection of 8 states
with image the two codewords and undo exact. NOR-only majority: smallest circuit 6 NOR gates (search over truth tables, verified); xor 5 gates.
(b1) no wall: single flip, L=4 all 4096 starts x 12 places-bits x 12 flip ticks, 60 ticks after: min Hamming distance to the clean run ever 1, never 0 (589,824 runs);
  L = 8, 16, 32, 64: seeded starts (40, 40, 16, 16), flips at 12 or 4 ticks of a lap, every bit, 15L ticks (L<=16) or 6L ticks (32, 64): never undone. Proven for any L: RingWithWall.lossless_never_merges, gate_ring_never_merges.
  The flip does not stay ONE flip: mean damage (bits differing from the clean run) after 3L ticks: L4 2.5, L8 4.4, L16 9.4, L32 19.1, L64 38.8 (of 12..192 bits); one flip is never wiped, and it spreads slowly.
(b2) global wall (three copies, majority of all 3L bits, every W ticks). Single flip in one copy: restored in all 8640 (L=4) and 34560 (L=8) tried flips (every copy, tick, bit; W = 3L); by argument for any L.
  Two flips in DIFFERENT copies in one wall interval, fraction restored (L4 exhaustive over all 4096 starts; L8, 16, 32 exhaustive over pairs, seeded starts 12, 12, 4; L=32 W=96 and L=64 sampled pairs, 1.6M, 4 starts):
   W=1: L4 .847, L16 .959, L32 .981, L64 .990;  W=3: L4 .756, L16 .932, L32 .969, L64 .984;  W=L: L4 .667(W=12), L8 .742, L16 .829, L32 .812, L64 .844;  W=3L: L4 .667, L8 .641(W=24), L16 .666, L32 .649, L64 .632.
  So flips borne a wall interval is NOT set by redundancy alone: with three copies one flip is always borne; two in different copies are borne with a chance that falls with the ticks W between walls (more spread, more overlap) and, at fixed small W, rises with L (more room).
  By W = 3L (a lap of a wire) it has settled near 0.63-0.67 for every L (4 to 64). Second read: exactly half of the pairs have their two flips in the two different halves of the net and are always restored, so 0.5 is a floor set by parity (even L, odd shifts); the rest is overlap within one half. The textbook part: this is a repetition code of three; restored exactly where the two damages do not overlap. Same-copy flips (any number) are always borne (by argument).
  Mean damage of one flip at the wall: W=3L: L4 2.4 bits, L8 4.2, L16 6.4, L32 11.6, L64 22.9; the max seen 66.
(b3) wall at ONE place (three wires at place 0, majority of three copies), one damaged copy: when it fires EVERY tick (P=1): healed every flip tried at L=4 (96), 8 (192), 16 (384), 32 (768), 64 (1536) in seed 1288 (median heal ticks 7, 24, 65, 171, 481),
  but with a second seed (run_b.py, other starts) 71 of 72 at L=4 and 131 of 144 at L=8 within 720 and 1440 ticks (second read: the rest never heal; by exact cycle detection on the same seed, the joint state of the damaged and the clean copy repeats unhealed for the 1 flip at L=4 and the 13 at L=8), 288/288 L16, 576/576 L32. Heal time grows faster than L.
  Fires once every P = L, 3L (a lap of a wire), 6L ticks: L=4: 36, 25, 24 of 72; L=8: 65, 6, 5 of 144; L=16: 4, 2, 0 of 288; L=32: 4, 1, 0 of 576 healed within 30 to 60 laps (horizon in results_b.json). So a wall at one place that fires once a lap does NOT clean a flip for L >= 8 in these runs; what heals is the few flips that sit at the wall's own wires. Second read: all these L and P are even; with odd shifts on an even ring the net is two halves that never meet (GateOfThree.halves_never_meet, on the ring by hand), and a wall at place 0 firing only at even ticks touches only one half: at L=4, P=4 exactly the 36 flips of the other half never heal (exact). With odd P=13 at L=4 all 72 heal; at L=16 and 32 odd P (17, 47, 49, 97) heals almost none within 2880 or 5760 ticks too, so for L >= 16 it is not only parity, but only within the horizon.
(c) tape (global wall, W = 1, 3, 12 at L=4 and 24 at L=8; every copy, tick and bit, 6 starts; 216 to 10368 runs each): from the final state and the two tapes alone, every pre-wall state was rebuilt EXACTLY in all runs (and the machine's own forward run needs nothing else).
  With no flip the tape is all zeros (tested). Raw tape written a wall: 2 bits for each of 3L bit places = 6L bits (24 at L=4, 48 at L=8): fixed by the wall (R2 in Lean: 4 states to one forces at least 2 bits) and by the number of places; W and the three copies are put in.
  Nonzero tape bits at the next wall for one flip: mean 1.9 (W=1), 2.6 (W=3), 3.3 (W=12) at L=4; 5.4 at L=8 W=24: that is the damage's size, not the number of flips. The flip's own tick is always a tick where the rebuilt damage has weight 1, but it is the ONLY such tick in only 87/216, 138/648, 225/2592, 732/10368 runs: the tape locates the flip's tick only up to such ties (not recovered uniquely).
(d) Lean, TopDown/Floor/RingWithWall (checked, `lake env lean -DautoImplicit=false`, two harmless warnings, no sorry): lossless_never_merges, gate_ring_never_merges (any group of places), tape_bound, tape_bound_bits (any finite state set), maj_corrects_one_flip, maj_fiber (4 of 8), maj_syndrome_injective, correcting_wall_needs_redundancy (any n: |C| (n+1) <= 2^n).

## Slips
- First check of "every start returns" at L=5 stopped at 3000 ticks and said False: only my tick limit (periods can be longer); ring_returns is proven in Lean.
- My code of the tape block had left-over lines that computed nothing; replaced before the run; the version in run.py is what ran.
- run.py's L=4 local-wall fraction (96/96) and run_b.py's (71/72) differ because the starts differ (seeds); both reported.

## Predictions failed
- M3 (the one-place wall fails for larger L when it fires every tick): failed, it heals (nearly) every single flip even at L=64. It does fail when it fires once a lap.
- P4 (bits a lap = flips corrected): failed as worded: the tape's nonzero weight is the damage's size (1.9 to 5.4 bits per flip), and the raw budget is fixed 6L bits a wall.
- P2's second half (flips borne set by redundancy, not L): half right: one flip always borne, set by the copies; but two flips borne with a chance that depends on W and L, through spreading.
Held: P1, P3, M1, M2 (rise/fall as said; the fall with W is clear, the rise with L at fixed W holds for W <= L), M4.

## Limits
Three copies and majority are put in. The wall acts on all places (global) in b2, the strongest wall; the one-place wall only in b3. Flips are an experimenter's, written by hand; two-flip tests are different copies, one interval.
Sampled starts for L >= 8 (fixed seeds); only L=4 is exhaustive over starts. Not tested: more than two flips, flips in two consecutive intervals, other turns or shifts, the wall's NOR circuit run as gates inside the ring (only the function is used), growth of the ring.
The tower's "every 16 to 32 hops holds, 64 loses" was on real numbers with noise; here: no chance, no real numbers; the loss with W is the overlap of damage, not noise level.

## What it is and is not
A bit-only test of BOT-265's shape on the map's own gate. It shows what a wall must be given (copies, a syndrome tape) and what a lossless ring does (never forgets a flip). It does not derive the wall, the copies, the budget of bits or any horizon of the one cycle; the wall's place on the cycle is put in.
