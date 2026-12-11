# Run 1328: the map's tick on wire bundles, parity of a source bit's flips per link (BOT-336 box)

## Searched first
`registry.py find NOTs pairs rounds parity`, `find coefficient wires flip odd round`; `seen.py rounds parity coefficient`.
Found: BOT-336 (open), BOT-333/334 (place rule in E8's group), BOT-059 (tick in thirds), BOT-218 (ring: relabelling keeps
the parity of flips), runs 1431-1433 (the explorers). Nothing answers the test. Read: notes/nuts/nots-in-pairs-2026-11-28.md,
Mixed/Bridge/NotsInPairs, SignedCounts, EightWires, TopDown/Rule/TickAsRounds.

## Tested
Eight links, each a bundle of wires (1 or 2 source bits a link, each with a unique id). Each round: for the pair of links that
differ in one sign, new bundle of the plus link = A ++ B, of the minus link = A ++ NOT B (SignedCounts.event_sum/diff, the
pairing and signs of TickAsRounds.round1/2/3, checked: the bundle coefficient matrices equal the round products entry by entry).
Per link and source bit: occurrences (= number of wires a flip of that bit flips) and signed coefficient. Then the full tick:
rounds 1,2,3, a row of NOTs on whole links (NAND: link TTT; NOR: the seven other links), rounds 1,2,3 again. All 256 sets of NOT
rows between the two thirds checked for parity. Q4: one-wire sources, all 256 assignments, the count vector scatter8 s / 8.

## Predicted before (saved in predicted.md before the first run)
Mine and the explorer's: odd after one round, even after two and three because each round doubles the wires.
(My own note in predicted.md contains a half-corrected version; it was still the doubling guess.)

## Results (computed; Lean for the matrix facts)
1. WRONG. After rounds 1, 2, 3 a bit flips exactly ONE wire in each link it reaches (2, 4, 8 links), never an even number
   (coefficients +-1, support 2, 4, 8). Wires per link double (2, 4, 8 per source bit) but they carry different bits: a bit meets
   itself only when two paths from it meet. In the fixed order 1,2,3 the path from link j to link i is unique, so no bit is met twice.
2. Matrices: round1 (entries +-1 on 16 places), round1*round2 (+-1 on 32), round1*round2*round3 (all 64 +-1: the Hadamard
   pattern, all odd). Written in run output. Rounds 4, 5, 6 (a second pass, axis 1,2,3): occurrences 2, 4, 8 per (bit, link), coefficients 0/+-2,
   0/+-4, 0 or 8 (without a NOT between: 8 times the identity). Even from round 4 on: the first even case is when the same bit
   arrives by two routes (the second event on an axis already used).
3. Full tick (m = 1 and m = 2 source bits a link): 64 (128) wires a link; every one of the 64 (bit, link) pairs has 8 occurrences
   (even), coefficient matrix = scatter8 (entries 2 and -6) for NOR, mirror8 (6, +-2) for NAND. Every one of the 256 possible NOT rows
   between the thirds (not only NOR and NAND) gives all-even coefficients (Lean: any_nots_between_even for any +-1 d). The one NOT
   of the NAND (on link TTT) changes all 64 coefficients by +-2 (= -2 p p^T, p the TTT column of the three rounds; Lean
   nand_changes_by_pp) and no parity. A NOT on a whole link changes signs of coefficients, never the number of occurrences.
4. So "NOTs in pairs on a link" (even flips per source bit) holds after the six rounds and says nothing about a single NOT in the
   middle: the single NOT of EightWires is a sign on one coordinate of the count vector, a different object from a parity of flips.
   The two are NOT the same statement; the explorer's tie (A, flip parity <-> E8's NOT parity) fails at the coordinate level.
5. Q4 (eight link counts, one-wire bundles, 256 assignments, vector scatter8 s / 8): 128 assignments with an even number of ones
   give: 72 even sign patterns, 56 pairs, all roots of E8 (stays in E8, as scatter_keeps). 128 with an odd number: all off whole
   numbers. A single flipped source bit turns an even assignment to an odd one (input crosses to the odd copy), so the output
   leaves whole numbers: it does not land on an even or odd number of "link signs" of E8. Sign of count changes: 0 (16+16
   cases), 1 (560+560), 6 (448+448) of the eight, counted over (assignment, bit); mixed parity, zero counts ambiguous. As a
   statement about flipped wires: every link flips an even number (8) of wires, so 0 links odd.

## Slips
- Prediction wrong (see 1). The predicted.md has an in-line second thought: the file is kept as written.
- The first run script had only the first part; the rounds 4 to 6 and NOT-set loop were added after the first output, same run,
  to explain why the full tick is even.
- Lean: first check ran past two minutes, see hand-back for the final state.

## Limits
Bundles: sources one or two bits a link (the result does not depend on the bits: checked alike). Order of rounds 1,2,3 only in
the bundle build; the matrix products commute (TickAsRounds). Q4's "link sign" is the sign of the count, undefined at 0.

## What it is and is not
A computed answer for the map's own tick on bundles. Not a derivation of why links come in pairs; it shows the flip parity is
odd in rounds 1-3 and even from the second pass, and that the E8's single NOT is not that parity.
