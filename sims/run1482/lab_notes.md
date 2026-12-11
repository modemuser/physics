# Run 1482: predicted before (saved before the first run, 28 Nov)

Tested: the 256 gates of two wires in and two out (right-mover R, left-mover L). (A) in series, k copies with or without a swap between: is the box G again. (B) four copies in a diamond (gates at (u,v), u,v in {0,1}; R runs u to u+1, L runs v to v+1; the box takes two R wires and two L wires in and gives two of each out): is the box G again on bundles, either as a part (a code: one bit written as a pair, the box maps code words to code words as G does) or as a coarse view (a projection: a pair read as one bit, the box read coarsely acts as G). Codes: all 12 one-to-one maps bit to pair, own code for R and for L, the same in and out. Projections: all 14 non-constant maps pair to bit. (C) nine copies in a 3x3 diamond with all 56 codes bit to triple. (D) the map's gate of three: order of one place's tick for each turn.

P1. Series: a one-to-one gate of order n is itself again after n + 1 copies and not before; the 24 one-to-one gates have orders 1, 2, 3, 4.
P2. Diamond of four, as a part: (OR, OR) and (AND, AND) are themselves again with the repetition code (a, a). Gates whose outputs are bare wires or constants trivially. The lossless (a, a xor b) is itself again with some code.
P3. Diamond of four: (NOR, NOR) and (NAND, NAND) are not themselves again by any code or projection (routes of 1, 2 and 3 gates mix the signs). Low confidence.
P4. Diamond of nine: (NOR, NOR) not itself again by any code. Low confidence.
P5. A guess at the count: fewer than half of the 256 are themselves again as a part in the diamond of four; most of those have an output that ignores an input.
P6. Gate of three: one place's tick is a permutation of 8 states; G^k = G exactly when the order divides k - 1.

(The part above was saved before the first run.)

## Searched first
As run 1480. notes/part-is-the-whole-2026-11-27.md already has: two ticks of the XOR ring are the same rule at twice the spacing; the NOR row is not.

## Tested
The 256 gates (g1, g2) of two wires in (r, l) and two out. (A) series of k = 2 to 5 copies, with or without swaps between. (B) diamond of four, all 12 x 12 codes and all 14 x 14 projections, the same in and out. (C) diamond of nine, all 56 x 56 codes (no projections). (D) the gate of three, one place, six turns.

## Results (computed, exact)
- P1 held: the 24 one-to-one gates have orders 1 (1 gate), 2 (9), 3 (8), 4 (6); in plain series each is itself again first at order + 1 copies (24 of 24).
- P2 held: (OR, OR) and (AND, AND) with the code (a, a) and the projections OR, AND; (r, XOR) and (XOR, l) with a code.
- P3 held: (NOR, NOR), (NAND, NAND): no code, no projection in the diamond of four. Stronger: NO gate with a NOR or a NAND on either wire is its own box in the diamond of four by any code.
- P4 held: (NOR, NOR) not in the diamond of nine. There, 12 gates with a NOR or NAND on one wire are their own box, each with a bare wire, a constant or an and-not on the other: (r, NOR), (NOR, l), (r AND NOT l, NOR) and the like. By hand for (r, NOR): three NORs against the same passing wire are one NOR, two are not.
- P5 held: 91 of 256 are their own box as a part in the diamond of four (87 as a coarse view, all among the 91); 124 in the diamond of nine; 79 in both. Of the 100 gates whose two outputs both read both inputs: 20 at four, 24 at nine, 16 at both; those 16 are AND, OR and and-not pairs. Gates with XOR on both wires: at four, not at nine. Gates with an XOR-kind on one wire and a NOR-kind on the other: at neither.
- One-to-one gates: 15 of 24 at four, 12 of 24 at nine.
- P6 (D): one place of the gate of three: orders 2, 6, 2, 12, 12, 6 for the six turns; the two three-cycle turns give cycles 1, 3, 4 (order 12).

## Slips
- Part (E) of the first version (any wiring of 2 or 3 copies) was void: the last gate could read the box inputs directly, so all 256 "were themselves again" at k = 2. Removed and not redone. Tables (F) were added from the same searches (B) and (C), no new search.

## Limits
Diamonds of four and nine only; a bit written as a pair or a triple, the same code in and out; projections only at four; boxes of other shapes, codes of more wires, and blocks in space for the gate of three were not tried. "Not its own box" is said for these searches only.

## What it is and is not
The exact form of "the part is the whole" for a gate, in one shape of box. What it gives: gates with only AND, OR and bare wires are their own box at two and at three; XOR-kind at two, not three; NOR-kind at three (one wire only), not two; NOR on both wires at neither. Two against three here is a count; the reasons by hand: XOR doubles (characteristic two, textbook), a NOT returns after an odd count. Whether this is the map's "where two meets three" is an open lead, not shown.
