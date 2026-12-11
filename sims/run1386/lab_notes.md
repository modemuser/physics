# Run 1386: two alike things (CRY-238, our hunch)

On 28 Nov we primary source (CRY-238): Not chased by name. This run lays out, as plain computed facts, what the scaffolding says about two alike things. Reading any of it as an exclusion rule is our hunch being looked at; nothing here claims it.

## Searched first
`registry.py find exclusion pauli` found QUA-102 (old map, open: two like bodies, what the exclusion rule would be), MAT-007 (why only unlike things meet; we: the second chi "smells like" Pauli), CRY-162 (summit, not reached). `registry.py find two like same particle twice` found 178 loose hits, nothing exact. Read CRY-237, 233, 235, 236, 195, 215, 187, 193, 062, 034, 035, 192, 227. Run 1385 does composites of different things; this one is the same thing twice.

## Tested (exact Python, integers and fractions; tower/ calculator; no Lean)
1. Ways 2r is a sum of 2, 3, 4 roots; web roots with E8 part 2r; level times frame against the pairing.
2. Multiplicity at n times the straight (Peterson recursion on the nine-node form), roots against wires, by kind.
3. Exchange mirror and its effect; the four's turning round N on the 240; sign under a full turn of a wire.
4. Pairs inside one copy; same member in two copies.
5. One table.

## Predicted before (written before the first run)
- 2r is a sum of two roots only as r + r (pairing must be 2). Several ways with three and four roots.
- The web needs level times frame = 1 + pairing(r,s) for the sum r+s as a root of the web: 3 for the same root, 1 for right angles, 2 for pairing 1, 0 for pairing minus 1, minus 1 for opposites.
- Multiplicity 8 at the straight and at twice the straight by Peterson from the Cartan form; 1 for real roots. stack.py itself counts none of it.
- N sends every root to a root (it is in the Weyl group of D8); fixed 24, negated 24, elsewhere 192; half kind never fixed, never negated.
- A full turn of one wire: sign minus on the half kind (128 = all matter), plus on the whole kind (112).
- Inside a copy pairings are 0 or 1 only. Mass partner pairing 0, weak partner pairing 1.
- Same member in two copies: pairings in {0, 1, -1}; unsure which.

## Results (all computed unless marked; run.py, results.json)
1. 2r (square 8) is a sum of two roots only as r + r (a sum of two roots has square 4 + 2 pairing; 8 needs pairing 2, which is r itself). Three roots: 28 ways, all r + a + b with a + b = r (the 28 lines through the χ). Four roots: 1912 ways, 120 of them contain an opposite pair (reduce to fewer roots), 1792 do not. A norm-8 vector that is not twice a root has no way as two roots, 28 as three, 1841 as four: only the two-root way tells 2r apart. Web: the cost level times frame of the root carrying r + s is exactly 1 + pairing (9600 pairs checked): same root 3, pairing one 2, right angles 1, meeting 0, opposite minus 1. Every pairing has a place in the web; none is excluded, only costed. 2r sits at (level, frame) = (1,3), (3,1), (-1,-3), (-3,-1), one root each; never at level 0 (never in the stack).
2. Peterson recursion on the nine-node form (not in stack.py): 8 at the straight, c = 12 at twice the straight so 8 there too, 1 for each of the 480 real roots of height up to 60. Rank of the 240 roots is 8; the form of the nine nodes has nullity 1. By kind: all 240 roots single (matter 128, carriers 8, leptoquark 12, slab5 20, weakpair 24, coltrip 36, nocharge 12); the 8 wire directions are 4 in the carriers group and 4 in nocharge. The 8 charged carriers are all charged under colour or weak: single side, with matter.
3. Exchange of two roots by the mirror in their difference needs pairing 1 (determinant minus one; fixes 126, negates 2, swaps 112 in 56 pairs; also done with determinant plus one by adding a mirror at right angles to both). The sum of the two is fixed, the difference negated. Same member in two copies: the mirror in the copy-to-copy carrier moves all 16 of one copy onto the other and back (none fixed). Same name, different colour: fixes 8, moves 8 inside the copy. N (turning round of the first four) sends all 240 to roots: 24 fixed, 24 negated, 192 elsewhere; the 128 copy roots all go to a root of the same copy at right angles to them (red quark with lepton, colours 2 and 3 across u and d). Sign: in the one combination of frames (odd with odd) where every copy is half on all eight wires, 2 times a wire value mod 2 is 1 for exactly the 128 copy roots and 0 for the other 112, on every one of the 8 wires; a sum of two wires gives no sign. Tits-lift probe of N: no sign.
4. Inside a copy: 120 pairs, pairing 0 (40, sum square 4) or 1 (80, sum square 6); never minus one. Each member has five at right angles (the mass partner is one). Same name pairs: always pairing 1 inside a copy; across copies same name same colour always pairing 1 (96 of 96), same name other colour 0 or 1 (144 and 96).
5. The table is in notes/storeys/two-alike.md.

## Slips
- First Peterson run left out the multiples k times a root (their c is 1/k, by hand) and gave 14/15 for real roots at height 31; fixed, rerun once; the table is from the fixed run.
- First sign run used the roof's wires: there the half kind (128) is not the matter (64 of it). The frame of CRY-187 is one specific combination of frames of both fours (odd, odd), found by search; used from then on.
- Predicted half kind = matter on the roof's wires: failed as stated, true in the odd|odd frames.

## Limits
Peterson to height 60 only (the straight and twice it). Not computed: multiplicities in the web (E10); the Tits lift beyond one family of decompositions; swaps for pairing 0 by a Weyl element; other norm vectors than 2 and 4 for places; mirror copies for the same-particle table; three alike things.

## What it is and is not
Computed facts about E8 and the stack with the atlas's names. Not an exclusion rule and not claimed as one. Reading it so is our hunch (CRY-238) being looked at.
