# Run 1480: predicted before (saved before the first run, 28 Nov)

Tested: are the map's quantities kept when a net of plain NORs is redrawn (a NOR opened into OR then NOT; into NOTs then AND), on all 729 NOR nets of three gates (each gate reads an ordered pair of the three wires), every start.

P1. OR then NOT, one link a tick at the fine level: two fine ticks are the old NOR tick on the NOT wires AND, beside it, the NAND tick on the OR wires. So the fine drawing is the machine twice, the second copy in NAND names. All 729 nets, all 64 states. (By hand; expect to hold.)
P2. NOTs then AND (De Morgan): two fine ticks are the old tick on the AND wires; the six NOT wires run a NAND machine with doubled wires. The fine one-tick map is not one-to-one on all 512 states even where the old map is one-to-one.
P3. States that come back (recurrent) in the fine net number (old recurrent)^2 in both drawings, all 729 nets.
P4. Every fine cycle length divides 2 lcm(L1, L2) for two old cycle lengths; the longest fine cycle is twice the longest old one.
P5. Loop sign: NOTs round a loop are kept by both drawings (by hand). A redundant drawing NOR(a,b) = OR(NOR(a,b), a AND NOT a) has a drawn route from a with an even number of NOTs and the same function: the drawn route's parity is not kept, the function's sign is.
P6. Keeping the thrown wires (textbook, Bennett): for each of the 16 gates of two inputs the least number of kept values that makes (answer, keep) one-to-one is the largest fibre: NOR 3, XOR 2, a bare wire 2, a constant 4.
P7. The lossless gate of three opened into plain NORs with copies: 6 NORs do it; 5 do not (low confidence on 5). Inside, the NORs each lose (sum of H(in|out) above nothing for uniform inputs) while the box loses nothing.
P8. The difference c AND NOT d = NOR(d, NOR(c, d)) opened into OR then NOT: all lags become even in fine ticks, the function is the same: "odd lag" is not kept, "rising in c, falling in d" is.

(The part above was saved before the first run.)

## Searched first
`registry.py find box unopened invariant`, `find self-similar holon perspective`, `find retiming coarse box delay`; `seen.py redraw box gate`, `seen.py refine De Morgan rename`, `seen.py self-similar`. Found: relabelling is done (TopDown/Floor/Twist: each wire's sign kept, NOR all-swapped is NAND; TopDown/Floor/LoopSigns; TopDown/Bridge/LoopSign for signs on amounts; BOT-367, BOT-370). The keep that makes a NOR lossless (WAL-143, TopDown/Horizon/GateHeat). Layer parity (BOT-327, BOT-344). notes/part-is-the-whole-2026-11-27.md (the future of a gate as a copy of the whole; the XOR ring halves, the NOR row does not). Not found: opening a gate into smaller gates with ticks counted, lags (retiming), or a search for gates that are their own box.

## Tested
All 729 nets of three plain NORs (gate v reads an ordered pair of the three wires, repeats allowed), every start. Two openings with one link a tick at the fine level: OR then NOT (3 + 3 wires), and NOT on every read then AND (6 + 3 wires). Plus single-gate counts (P5 to P8).

## Results (computed, exact)
- P1 held, 729 of 729: two fine ticks of OR-then-NOT are the old NOR tick on the NOT wires beside the NAND tick on the OR wires. Proven for any net in `TopDown/Bridge/BoxInvariants.fine_two_ticks`.
- P2 held, 729 of 729: De Morgan, two fine ticks are the old tick on the AND wires. The fine tick is one-to-one on its 512 states in 0 of 729 nets; the old tick is one-to-one in 6 (the rings and swaps of NOTs); OR-then-NOT is one-to-one in exactly those 6.
- P3 held, 729 of 729 for both openings: the states that come back number the old count squared.
- P4, first half held (729 of 729, both): each fine cycle length divides 2 lcm(L1, L2). Second half FAILED in 16 nets: the longest fine cycle is not always twice the longest old one (two phases on old cycles of different lengths give 2 lcm). Ring of three NOTs: old cycles 2 and 6, fine 4 and five of 12.
- P5 held: the redundant drawing is the same function (also in Lean, `redundant_drawing`).
- P6 held: least kept values = largest fibre: NOR 3, XOR 2, bare wire 2, constant 4 (all 16 in results.json).
- P7 held: 6 plain NORs with copies make r xor NOR(p, q), 5 or fewer do not (exhaustive over circuits whose last gate is the answer). Inside that box the six NORs lose 4.645 bits in all for uniform inputs (sum of H(inputs | answer) per gate); the box (p, q, write) loses nothing.
- P8 held (by hand, the function checked): c AND NOT d = NOR(d, NOR(c, d)); old lags c: 2, d: 1 and 2; fine lags 4 and 2, 4, all even; NOTs on the routes unchanged (c: 2; d: 1 and 2).

## Slips
- `fgraph` in run.py carries a few dead lines from a first draft (harmless).
- P4's second half was a careless prediction: I had only the case of both phases on one cycle in mind.

## Limits
Three gates only for the net counts; two openings only; the fine level is given one tick a gate (if the two gates of an opening share one tick there is no second copy, and then the fine gates have no tick of their own). P7's "least" is for two-input NORs with copies and no constants.

## What it is and is not
A count showing what opening a gate does to a machine: it is the same machine twice over, interleaved, the second copy in the other names. It is not a statement that the model's machine is a NOR net.
