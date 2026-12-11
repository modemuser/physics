# Run 1272: where bits are lost in NandLoop's closed loop (BOT-210), exact, every start

Box of BOT-210 (and a comparison with BOT-222). Probe, one round, no Lean, no random numbers.

## Searched first
- registry.py find: "nand loop lead-in" (24 records, BOT-201, BOT-210 among them), "one-to-one entry loss".
- seen.py: "valve nand", "pentagon triangle latch": nothing beyond the records and run 1267 (NorNets) already known.
- Read: BOT-210, BOT-222, NandLoop/NandValve/NorValve (the wiring), run 1267.

## Tested
The wiring of NandLoop (full loop), nodes a0 a1 a2 b0 b1 b2 b3 b4 l0 l1:
a0=NOR(a2,l1), a1=NOT a0, a2=NOT a1, b0=NOR(b4,a2), b1..b4 = NOT of the one before, l0=valve(l1,b4), l1=NOT l0.
Valve NAND (the record's main case) and NOR. Per tick t: the set S_t of states reachable after t ticks from all 1024;
merges = |S_{t-1}| - |S_t|; for each image state with several forerunners in S_{t-1}, the set of nodes where those
forerunners differ. States on cycles, cycle lengths. Then the same with the entry b0 made one-to-one (put in by me: the
record only says "a one-to-one entry at b0"; I read it as b0 = XNOR(b4,a2), and also XOR; both are lossless in b4 for
fixed a2 and in a2 for fixed b4). Also checked: whether every differing node is read only by two-input gates, and
whether in every merged pair every reader of the differing nodes masks it (BOT-222's mechanism).
Extra: one-way loop (a0=NOT a2) for comparison.

## Predicted before
1. The record's counts hold: 10 states after 22 ticks (NAND), 34 (NOR), 6.68 and 4.91 bits.
2. Differing nodes of merged states are only among a2, b4, l1 (and for the one-to-one entry b0: a2 and b4 no longer
   lost at b0, but still lost at a0 and l0).
3. NOT gates lose nothing.
4. BOT-222's statement (a wire read by ONE two-input gate) does not carry over word for word: here each of a2, b4, l1 is
   read by two two-input gates, so loss needs both to mask in one tick. I expect it to carry over as "masked by all readers".
5. With the one-to-one entry loss does not all sit at the seam (a0, l0 still lose); I expect fewer starts lost, not zero.

## Results (computed exhaustively over all 1024 starts; run.py, results.json, 1 second)
Full loop, wiring as in NandLoop. "States" = size of the image set after t ticks.
- NAND valve, entry as is (NOR): 1024, 640, 400, 280, 208, 160, 114, 80, 60, 47, 37, 33, 29, 26, 23, 20, 17, 15, 14, 13, 12, 11, 10 at tick 22, then constant. 10 states on cycles, cycles of length 2, 2, 6 (matches NandValve 412/12/600 classes). 6.678 bits lost. Last merge at tick 22. Record's counts hold.
  Where merged states differ (groups of forerunners of one image state, all ticks): b4 alone 260 groups, b4 with l1 254, a2 alone 246. Never at any other node. Tick 1: 384 merged, 128 groups differing at b4 and l1, 128 at a2 (groups of 3 and 2). From tick 11 on only b4. Never at a NOT-read node: a0, a1, b0..b3, l0 are never the differing wire alone.
- NOR valve, entry NOR: 1024, 640, 400, 260, 194, 143, 111, 88, 75, 65, 56, 49, 43, 39, 36, 35, 34, constant. 34 states on cycles (2, 2, 10, 10, 10), 4.9125 bits, last merge at tick 16. Differing nodes only a2, b4, l1 (sets: a2+b4+l1 243, a2+b4 98, b4 42, a2 17, b4+l1 12, a2+l1 2, l1 2).
- Entry made one-to-one, reading 1 (b0 = XNOR(b4, a2), put in by me): NAND: 256 states on cycles (4, 12, 20, 20, 20, 60, 60, 60), exactly 2.000 bits, last merge tick 20; differing: l1 alone 406 groups, a2+b4+l1 362. NOR: 32 states (2, 10, 10, 10), 5 bits, last merge 21, differing a2+b4 489, a2+b4+l1 247, l1 11. XOR instead of XNOR: 257 / 32 states (a fixed point appears), same pattern.
  A 2-input, 1-output XOR is not one-to-one: states that differ at both a2 and b4 still merge at b0. So reading 1 is not a lossless entry; it moves loss from b0-alone to the pair.
- Entry reading 2 (b0 = NOT b4, a2 no longer read by the roof; the floor no longer feeds the box): NAND: 258 states (2,2,2,6,6,10x6,30x6), 1.989 bits, last merge tick 10; differing wire only a2 (252 groups), l1 (5), a2+l1 (256). NOR: 34 states, same as before, differing a2, l1 only.
  Here a2 is read by a0 only (and the NOT-less NOR a0), l1 by a0 and l0: all loss sits at the two seam gates a0 and l0 (a0 = NOR(a2,l1) masks a2 when l1 = 1; l0 masks l1 when b4 = 0 for NAND). So with the roof's entry one-to-one in this sense all loss is at the seam, yes. But the 1024 starts still go to 258 states: the loss at the seam is larger than the records suggested.
- One-way loop (a0 = NOT a2) NAND: 10 states; differing wires b4 and l1; no a2 (a2 is then read by b0 only, which masks it when b4 = 1).

## Compared with BOT-222
BOT-222: loss at a wire read only by a two-input gate that masks it. Held here with a change: every differing wire (a2, b4, l1) is read by TWO two-input gates, and a pair merges only when all readers mask in the same tick (checked: differing nodes are never one read by a NOT; the 7 other nodes never differ alone). Also the merged groups often differ at two or three wires at once (b4+l1, a2+b4+l1), which BOT-222's one-chord case never has: a merge can be two flips cancelling in one gate (b0 = XNOR keeps loss for a2 and b4 flipped together). So the statement carries over as "loss sits at wires whose every reader is a two-input gate and masks" and not as "a wire with one reader".

## Predicted vs. found
1 held. 2 held for the NOR entry (a2, b4, l1 only); for one-to-one reading 2 loss at b4 vanishes. 3 held. 4 held. 5 failed in an informative way: with b0 = NOT b4 all loss sits at the seam gates a0 and l0 and not at b0, but the count is not small (258 states, 1.99 bits kept).
The record's "every lost state passes b0, the others also l0 and a0" was NOT tested here (it is about paths, not wires). 

## Slips
None known. First pass cycle check uses the reachable set after convergence; counted twice (states and cycles) consistently.

## Limits
Reading of "one-to-one entry" is mine (XNOR/XOR/NOT); a true lossless two-in-two-out entry has no one-output form in this net and is not built. Groups' differing sets are unions over the forerunners of one image state. Only the full and one-way loops of this wiring; no Lean.

## What it is and is not
A count of where the machine's first ticks merge states, from all 1024 starts. Computed, not proven. Not a statement about the box or the amounts on links.
