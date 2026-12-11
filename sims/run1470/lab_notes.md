# Run 1470: the three mirrors on gates (the directed graph first)


And.

## Searched first
`registry.py find mirror hand antimatter`, `find arrow time reverse`, `find product two involutions tick backwards`;
`seen.py time reversal conjugation`, `seen.py swap two chi reverses time`. Found: MAT-075 (which mirror is which,
open), BOT-158 and BOT-305 (NOR holds the four, NAND the complements), BOT-206 (`NorNets.nandNet_compl`: the
NAND net is the NOR net with every bit flipped), BOT-218 (`Twist.complement_commutes`: on a ring of one-wire
gates flipping every bit is a symmetry), BOT-183/184 (`GateOfThree.gate_gate`, `back_step`: the gate of three is
its own inverse and a tick has an inverse written out), BOT-217 to BOT-222 (two classes of the lossless gate,
NOR with AND and NAND with OR), BOT-164 and BOT-291 (the ring of three NOTs turns the reader's sum a sixth of a
turn a tick), `FixedOrderHand.ring_forward`, `ring_reversed` (the odd one out moves the way the wires point),
COS-053 and COS-057 (the arrow is a count carried in the state). Not found: any statement that reversing the
edges of a gate net is running it backwards, or a table of which relabellings carry a gate machine to its
inverse.

## Tested
Exhaustive counts, nothing random.
A. Rings of N NOTs, N = 3 to 8: is the ring with every wire reversed the inverse; which of the 2N * 2^N
   relabellings (turns and mirrors of the ring, a flip pattern on the wires, fixed in time) are symmetries and
   which carry the tick to its inverse.
B. All NOR nets on 3 nodes (2^9 graphs, loops allowed) and on 4 nodes (2^16): which are one-to-one; for those,
   is the net with every edge reversed the inverse; for which nets is the NAND net the same machine as the NOR.
C. The lossless gate of three (`GateOfThree.step`: gate, turn, shifts) on rings of 3, 4 and 5 places, both
   three-cycle turns, every shift vector in {-1, 0, 1}^3: which relabellings (mirror of the places or not, a
   permutation of the three wires, a flip pattern on the three wires, seen before or after the gate; 192) carry
   the tick to its inverse; whether one with a flip ever does; whether the inverse of the NOR machine is ever a
   relabelling of the NAND-class machine (written wire takes r xor NAND).
D. The rotor (ring of three NOTs, reader's sum z = s0 + s1 w + s2 w^2): the sense of the turn under edge
   reversal, under flipping every bit, under the reader's conjugate w.

## Predicted before (saved before the first run)
A. Reversed wires = inverse, all N, all states. Symmetries: 2N (the N turns, with no flip or all flipped).
   Carried to the inverse: 2N (the N mirrors, with none or all flipped). So "backwards" is "mirrored", and
   flipping every bit is free.
B. One-to-one exactly for the n! nets in which every gate reads exactly one gate and every gate is read once
   (permutation wirings of NOTs); for these reversed edges = inverse; NOR net = NAND net exactly when every gate
   has exactly one input (n^n nets). So where a net can be run backwards, NOR against NAND is no difference.
C. By hand: gate, then back = turn reversed, shifts reversed and permuted. With the gate's two inputs swapped
   and the places mirrored it is the forward machine exactly when two particular shifts are equal. Predicted:
   for the map's shifts (-1, 1, -1) with BOT-184's turn a time-reversing relabelling exists; it never contains a
   flip; for shift vectors with three different values none exists; the NAND-class machine is never reached.
D. Forward: z to e^(-i pi/3) z. Reversed edges: e^(+i pi/3). All bits flipped: same sense. Reader's conjugate:
   the other sense.

## Results (computed, exhaustive; `results.json`, `results_c2.json`)
A. Rings of N NOTs, N = 3 to 8, every state: the ring with every wire reversed IS the inverse tick. Of the
   2N * 2^N relabellings exactly 2N are symmetries (the N turns of the ring, with no wire flipped or all
   flipped) and exactly 2N carry the tick to its inverse (the N mirrors of the ring, with none or all flipped).
   As predicted. So on a ring of NOTs: running backwards = reversing the edges = mirroring the ring, and
   flipping every bit is free (it is `Twist.complement_commutes`).
B. NOR nets on 3 nodes (512 graphs) and 4 nodes (65536 graphs): one-to-one exactly 6 and 24, all of them the
   permutation wirings of NOTs; for every one of these the net with every edge reversed is the inverse. The NAND
   net is the same machine as the NOR net for exactly 27 and 256 graphs, all with exactly one input at every
   gate. As predicted. So among plain NOR nets of these sizes: wherever a net can be run backwards, edge
   reversal does it and NOR against NAND makes no difference; wherever NOR and NAND differ (a gate with two
   inputs or none), the net loses and has no backwards.
C. Gate of three, rings of 3 and 4 places, both three-cycle turns, 27 shift vectors each (54 machines), 192
   relabellings: 22 machines have a relabelling that carries the tick to its inverse; none of these contains a
   flip of bits (0 of 54); the inverse is never a relabelling of the NAND-class machine, nor is the NOR machine
   (0 of 54). C2 (N = 4, relabellings widened by sliding each wire along the ring, 12288 in all): the same 22;
   16 need the mirror of the places, 4 need no mirror, 2 (all shifts nought) have both; again no flip, no NAND;
   no symmetry of any machine contains a flip. For the turn p<-q, q<-r, r<-p the 22 are: with the mirror
   exactly when s1 = s2; without it exactly when s1 = -s2. Every reversing relabelling swaps two wires.
D. Rotor: forward -1 sixth of a turn a tick for all six moving states; edges reversed +1; every bit flipped
   -1; reader's conjugate weight +1. As predicted.

## Failed predictions
- C: "for the map's shifts (-1, 1, -1) with BOT-184's turn a time-reversing relabelling exists": FAILED. None of
  the 12288 does. With the other three-cycle and the same shifts one exists (mirror, p and q swapped, seen
  after the gate).
- C: "for shift vectors with three different values none exists": FAILED: 4 of the 12 have one, without the
  mirror (s1 = -s2).
- My by-hand condition named the wrong pair of shifts for the first turn; the count gives s1 = s2.

## Slips
- `run_c2.py` imports `run.py`, which ran again and rewrote `results.json` (same numbers, the run has no chance in it).
- The key `reversed_one_to_one_lossy` in B was never filled; ignore it.

## Limits
- A is counted for N = 3 to 8; for any N it is one line by hand (x'_i = not x_(i-1) solved for x), and for
  N = 3 in Lean (`ThreeMirrors.ring_reversed_is_inverse`, `ring_mirror_is_inverse`).
- B: 3 and 4 nodes only; by hand for any size (a NOR of two or more different wires is on a quarter of the
  time or less, so no such net is one-to-one).
- C: rings of 3 and 4 places, shifts in {-1, 0, 1}; the relabellings searched are fixed in time and are those
  listed; a cleverer relabelling is not excluded.
- Nothing here is the directed acyclic graph that grows: these are finite rings run for ever. On a graph with
  a first gate there is no inverse at all (COS-057: layer 0 is not reached).

## What it is and is not
It is a count of which mirrors exist on small gate machines. It is not a derivation of the walk's mirrors
from gates: which gate mirror a walk mirror is the view of is a reading (see the note).
