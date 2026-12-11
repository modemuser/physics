# Run 1270: the horizon as a twist (BOT-217), counted

Companion Lean file: `TopDown/Floor/Twist.lean`.

## Searched first

- `registry.py find twist parity relabel`: only BOT-217 itself and MAT-075 (the three mirrors).
- `registry.py find complement swap ones noughts`: BOT-200 (NAND and OR entries are the erase entry
  with ones and zeros swapped, TopDown/Floor/RingLinks), BOT-206 (NAND still states are complements,
  TopDown/Floor/NorNets), BOT-202, BOT-158, BOT-066, WAL-142.
- `seen.py twist parity relabel`: BOT-217 in MAP.md, BOXES.md and lab_notes.md only.
  `seen.py Johnson Moebius complement`: nothing.
- Read: BOT-190 to BOT-198 (TopDown/Floor/RingClocks: the ring of NOT gates, every N), BOT-206
  (TopDown/Floor/NorNets), BOT-184 (TopDown/Floor/GateOfThree), WAL-088 and WAL-089
  (TopDown/Horizon/MirrorBehindHorizon), TopDown/Horizon/Membrane.inside_is_mirror (already has the shares under
  u to 1/u), BOT-091, MAT-075.
- So: the all-flip ring is done for every N; a ring where each gate passes or flips, and the
  relabelling of it, is not on the map; neither is a per-wire invariant for two-input nets.

## Tested

1. (G5) The map's lossless gate machine (GateOfThree: slots p, q, r; r takes r xor g(p, q);
   turn p from q, q from r, r from p; shifts (-1, 1, -1)) on rings of N = 1 to 6 places, for the
   four gates g = NOR, AND, NAND, OR. Cycle type (how many states on cycles of each length) of
   each, exhaustively over all 2^(3N) states. Machines with different cycle types are not the
   same machine under ANY relabelling (or any one-to-one renaming of states at all).
   For N = 1 to 3: search over all 2^(3N) fixed relabelling patterns for one that turns the NOR
   machine into the NAND machine.
2. Small NOR nets with one loop: a ring of N NOT gates (gate i reads gate i - 1), N = 3 to 9,
   bare and with one chord (gate 0 also reads gate a, a = 0 .. N - 2). Exhaustively over 2^N
   starts: states on cycles, states with no forerunner, longest lead-in, cycle type, and for every
   pair of starts that one tick merges, the set of gates where the two differ.
3. (G1, G2 check) Rings of one-wire gates with every pattern of flips, N = 1 to 8: one lap is the
   complement exactly for odd flip count, back for even; still states 0 or 2.

## Predicted before

- P1 (G1, G2): one lap adds the flip parity at every gate; still states: none for odd, exactly two
  for even. Expected to hold for every pattern (Lean proves it for every N).
- P2 (G5): NOR and AND machines have the same cycle type for every N (complementing everything
  turns one into the other, a relabelling). NAND and OR the same as each other. Whether NOR and
  NAND differ: guess they differ for some N, so the NAND form is NOT a relabelling of the map's
  gate: the output polarity of the written wire is a twist, a flip carried along by the xor wire.
  The relabelling search for N = 1 to 3 finds none from NOR to NAND (guess).
- P3 (one-loop nets): a bare ring loses nothing (every start on a cycle). With a chord, starts are
  lost only in the lead-in, and every merged pair differs exactly at one gate: the ring
  predecessor of the gate that has two inputs (gate N - 1), whose bit is masked when the chord's
  bit is one. The place of loss is fixed by the wiring, not by where a flip is drawn: relabelling
  keeps the set of gates where two states differ (x xor s and y xor s differ where x and y do).
  The lead's guess: "nothing; the loss is in the lead-in whichever labelling".

## Results

All computed exhaustively (`run.py`, `results.json`, under a second in all).

1. Part A (P1 held). For every flip pattern on rings of N = 1 to 8 one-wire gates: one lap adds
   the flip parity at every gate; even parity has exactly 2 still states, odd parity none. Proven
   for every N in `TopDown/Floor/Twist` (`one_lap`, `odd_no_still`, `even_still_two`).
2. G5 (P2 held). Cycle types, rings of N = 1 to 6 places, all 2^(3N) states each:
   - NOR and AND machines: identical for every N. NAND and OR: identical for every N.
   - NOR and NAND: different for every N. N = 1: NOR has cycles 1, 3, 4; NAND 1, 2, 5. N = 3: NOR
     has 1, 3, 4, 8 cycles of 9, 15, 3 of 26, 339; NAND has 1, 2, 5 and one cycle of 504.
     So no renaming of states fixed in time turns the map's gate machine into its NAND form (a second reader: none changing from tick to tick either, 1 to 3 places). The two classes, NOR with AND and NAND with OR, differ by one flip on the written wire that no relabelling removes.
   - Relabelling search, every fixed pattern on rings of 1 to 3 places: NOR to AND exactly one
     pattern (complement everything); NOR to NAND none; NOR to OR none; NOR to NOR only the
     empty pattern. So among the four forms searched, the full complement is the only relabelling that lands anywhere, and it lands
     on the AND form.
   Reading: the complement partner is the same machine (no twist). The NAND form is r xor AND(p, q)
   with a flip of the written wire each tick: a different machine.
3. One-loop NOR nets (P3 held). Bare rings 3 to 9: every start on a cycle, nothing lost. With one
   chord into gate 0 (from gate a, a = 0 .. N - 2), for every N and a: 2^(N-2) of the 2^N starts
   have no forerunner, every merged pair of starts differs at exactly one gate, gate N - 1 (the ring
   predecessor of the two-input gate, masked when the chord's bit is one), and the longest lead-in
   is 3 to 20 ticks (corrected by the second reader; results.json says 3 to 11, see Slips). On the cycles nothing is lost (a finite map is one-to-one on its cycles).
   The place of loss is the two-input gate's masked input: fixed by the wiring. Relabelling does
   not change where two states differ (x xor s and y xor s differ where x and y do, by hand), so it
   has nothing to do with where a flip is drawn; and in a net with a two-input gate no flip can be
   moved: each wire keeps its sign (`Twist.wireSign_kept`); gates of the other kind can be moved, with mixed gates on the seam (`Twist.seam_gate`).

## Slips

- First draft of the lead-in loop had a dead line (`lead[...] += 0`); harmless, left in, results
  checked by the cycle-type sums (every state counted once).
- (Second reader) In the loss part the set on cycles is taken after N + 2 ticks and closed up under the map; when the lead-in is longer, lead-in states are kept as if on cycles. So on_cycles, cycle_type and longest_lead_in in results.json are wrong in 15 of 42 chord cases (N = 8, chord from 5: 4 states on cycles, not 49; lead-in 20, not 8). The counts of starts with no forerunner and the place where merged pairs differ are computed apart and are right. To be rerun before those numbers are used.

## Limits

- Only fixed relabellings (the same at every tick). G5's relabelling search only up to 3 places;
  the cycle-type comparison up to 6 places.
- Chords only into gate 0 of the ring (all chords up to turning the ring), one chord only.
- The machine of G5 only with the turn p from q, q from r, r from p and shifts (-1, 1, -1).

## What it is and is not

It is a count of what relabelling leaves. It does not show that a horizon of the map is a flip on a
loop; that reading of BOT-217 stays a reading. No comparison with measurements.
