# Run 1289: the roof's latch as a detector of a lap with no news (BOT-264)

## Searched first
registry.py find (latch no news; ring NOR parity; hub box wiring) and seen.py (latch; rest fixed point ring), twice.
On the map: BOT-264 (the lead, "no experiments run"); BOT-218/219 (TopDown/Floor/Twist: ring of one-wire gates, one lap adds the
parity, odd ring never stands still, even ring has exactly two still states; NOR/NAND: BOT-221, one flip apart, no
relabelling); BOT-183/189 (ring returns); BOT-066 (NOR valve vs NAND valve, 10-node loop); TopDown/Floor/HubAndBox +
TopDown/Floor/ArmLoops.hubStep (hub = triangle of NOTs feeding a ring of H gates, entry gate NOR(own predecessor, triangle gate)).
Nothing on the map tests a latch on "this frame equals the last frame". Name run1289 and TopDown/Floor/LatchNoNews were free.

## Tested
Machine state (x, prev, m): frame x (n bits), the last frame prev, one latch bit m. One lap: x' = U_m^L(x) (L = 1 tick,
or L = n ticks, "a lap" proper); m' = m xor NOR over i of XOR(x_i, prev_i) i.e. flips exactly when frame == last frame.
Families (all gates NOR/NOT/NAND, XOR only inside the latch):
 A  x'_i = NOR(x_i, x_{i-1})            mode (i) NAND instead; mode (ii) neighbour x_{i+1} instead of x_{i-1}.
 B  x'_i = NOR(x_{i-1}, x_{i+1})        mode (i) NAND; mode (ii) is the same map (symmetric): no effect, reported.
 C  x'_i = NOT x_{i-1}  (map's ring)    mode (i) NAND of one wire twice = NOT: no effect; mode (ii) direction reversed.
 H  hub: triangle (3 NOTs) + ring of H gates, entry gate NOR(x_{e-1}, tri_0); ring gates NOT. Frame = all 3+H bits.
    mode (i) entry NAND (ring NOTs unchanged); mode (ii) both rings run the other way.
All (x, prev, m) starts, n = 2..10 (hub: H = 1..7), plus the honest starts prev = 0, m = 0.
Variant "fed": the latch bit is a third input of place 0's NOR/NAND (first NOR fed from the latch).

## Predicted before (ours; mine the same)
Odd n never rests, latch never fires; even n rests and the latch fires once per settling; nothing singles out 8 or 3.
Mine added: for the NOT ring with L = n, even n every frame is a rest (U^n = id), so the latch fires every lap and
m flips every lap (period 2 in m); odd n has U^n = complement, never no news, latch never fires.

(run.py: all (x, prev, m) starts, results.json; run_b.py: honest starts prev=0, m=0, fed latch, results_b.json.
Seeds: none, nothing random. Sizes run: n = 2..10 for A, B, C (all 2^(2n+1) states); hub H = 1..7 (3+H bits). All computed.)

## Results (computed unless said)
1. The latched machine on a lap (L = n ticks) ends on cycles of 2 laps for A, B, C at every n run and for the hub except mode (ii) at H = 3, which has a (4,2) cycle (see 2),
   (2..10; hub H 1..7). Cycle types (period, mode flips per period) are only (2,0) and (2,2): either the latch never
   fires and the mode stays, or it fires every lap and the mode alternates. Period 2 laps for every n: nothing in it
   depends on n, nothing is put in. (A tick, L = 1: the plain cycles of the ring remain, lengths n, 2n and divisors;
   the latch alternates only on the few frames that rest.)
2. NOT ring (C), lap: n even gives only (2,2) from every one of the 2^n honest starts (every frame rests after a lap:
   U^n = id); n odd gives only (2,0) (U^n = complement, never rests). This is the parity of BOT-218 and is PROVEN for
   every n in TopDown/Floor/LatchNoNews (even_rests, odd_never_fires). Hub (lap): the latch fires for H = 1, 3, 5, 7 and not for
   H = 2, 4, 6 (even H silent) in the honest and in the all-state runs; mode (ii) at H = 3 adds a (4,2) cycle.
3. Fixed points per tick, forward mode (counts of frames x with U(x) = x): NOT ring 2 for even n, 0 for odd n (as
   Twist). Ring A (x_i = NOR(x_i, x_{i-1})): 0 for every n 2..10 (a place that is 1 forces itself to 0; all 0 forces 1):
   never rests, in both parities. Ring B (NOR of the two neighbours): 2,3,2,5,5,7,10,12,17 for n = 2..10: rests for
   EVERY n; it is not a parity matter (my prediction "odd never rests" is wrong for B; right for the NOT ring only).
4. Lap fixed counts: A lap 2,3,2,5,5,7,10,12,17 (n=2..10, same numbers as B per tick: the Perrin numbers; B's still frames are the maximal independent sets of the n-cycle, a known count (Furedi 1987), and on an even ring B splits into two half-size one-sided rings, which gives the squares below; second read);
   B lap 4,3,4,5,25,7,100,12,289 for n=2..10 (at n = 6,8,10: 25, 100, 289 = 5^2, 10^2, 17^2, and the odd n give the
   per-tick count 3,5,7,12). Noted, not explained.
5. Modes. (i) NOR/NAND: for the NOT ring no effect (one wire twice); for A and B the NAND mode makes the odd n alone
   rest-silent in lap runs (B i lap: (2,0) for odd n, (2,2) for even n, parity-sorted like the NOT ring), but not for
   A. (ii) direction: no effect on the NOT ring (all counts equal to mode (i), no change to the numbers); for A and B
   it makes the latch fire at every n (the other direction's frame differs, so the frames rest more often).
6. Loses bits? NOT ring: no, with or without the latch all 2^n frames recur (lossless). Rings A, B (NOR): the
   recurrent frames with the latch exceed the plain NOR ring's recurrent set in several cases (A lap n=10: 277 against
   plain 2^8.1; B ii lap n=10: 289 against 2^8.2), because the other mode adds states: the latch visits more states,
   it does not lose more. The tick-level sizes with the latch are in results.json.
7. Fed latch (the latch bit an extra input of place 0, output & NOT m; tick level, started at all zeros, prev 0, m 0):
   the frame does NOT grow from a single place: NOR of zeros is one everywhere, so the first frame is all ones; the
   latch fires once at the start (zero frame rests against zero prev), then pins place 0 at nought in NOR mode, and the
   frame settles on a pattern with place 0 clear. A seeded single-place start was not run.

## Predictions: right and wrong
Right: nothing singles out 8 or 3; for the NOT ring the parity decides (even n fires, odd n never fires), period two laps.
Wrong: "odd n never rests" is only the NOT ring (and the hub); NOR ring B rests for all n, ring A for none.
Wrong in detail: the period is not set by n at all (always 2 laps in lap runs); at tick level the cycle lengths are the
rings' own.

## Slips
My first run wrote results.json at the repo root (relative path); another agent's results.json then sat there; I
moved it into my folder by mistake while sorting, found its contents were not mine, and moved it back unchanged.
If that agent wrote in those minutes it could have been disturbed: tell it to check. Fixed the path in run.py.
Fed-branch first draft was garbled and was rewritten before the real run.

## Limits
Sizes 2..10 only (computed); the proof covers the NOT/one-wire ring at the lap level for every size. Frame = whole ring
(or triangle + ring for the hub); the hub was rebuilt in bits from ArmLoops.hubStep (entry at ring place 0, tap triangle
gate 0), not run through Lean. Modes (ii) for B symmetric at tick level is a null. The latch compared frames with
equality of all bits; no other detector tried. Starts: all (x, prev, m) and the honest start prev = 0, m = 0.

## What it is and is not
A test of BOT-264 on bits alone: the latch makes the cycle alternate between two modes (period 2 laps in the latch) when
the ring's lap rests, with no number put in and the rest/no-rest split given by the parity of the flips (NOT ring, hub);
it is not a derivation of the holon latch, nor of sleep/rest, and the two-input rings show no parity law of their own.
