# run 1377: the neutrino's conjugate and the charge's direction as connectors (exact Python, no Lean)

## Searched first
`registry.py find neutrino`, `find photon charge direction`, `find "room root" "lepton"`, `seen.py neutrino photon connector`, `seen.py chargeless frames`.
Found: CRY-224 (our picture, open lead), CRY-221 (conjugate neutrino of copy k = room's root from place 0 to k), CRY-213, CRY-212, CRY-216 (the twenty, the twelve carriers), CRY-220, CRY-034, CRY-049 (shifts), CRY-056 (day beta, length 30), CRY-057 (46 roots of no charge). No record yet studies the neutrino or the charge direction as connectors. The old map has BOT-071/MAT-036 (neutrino-like, photon as one passing chi): other kind, not this.

## Tested
A: lines through each neutrino and conjugate (names); conjugate + each member of its copy; graphs on the 240 (and 120 chi) joined by differences in a connector set; the 46 chargeless roots by name.
B: the charge's direction q (3 x charge as a lattice vector), hypercharge, weak, colour directions, Z-like partner, orthogonal wires, frame moves, the day beta against q, what returns.
Reading a shape as "communication" is our picture being tried, not a result.

## Predicted before (saved before the first run)
1. Every root lies on exactly 28 lines (56 roots at pairing -1), so each neutrino and each conjugate is on 28.
2. A neutrino: one line is electron with the weak carrier; the rest are mostly outside the copy.
3. The conjugate neutrino of copy k joins the 16 members of copy k to roots outside copy k: for the ten slab-5 leftovers (CRY-221) member minus conjugate is a root; for the other six it is not.
4. With the 20 room roots as connectors the 240 break into several pieces, not one; storey 5 and carriers are not all reached. The 8 conjugates alone give more pieces; the 20 chargeless colourless weak-half roots (8 neutrinos + 12 neutral Higgs-shaped) give many pieces.
5. The 46 chargeless roots = the room's 20 + colour's 6 carriers + the twenty (8 neutrinos + 12 neutral Higgs-shaped).
6. q (3 x charge) is a lattice vector, not a root, long (norm above 2); the charge itself (a third of it) is not in the lattice. Roots stay exactly when charge is 0: 46; q is at right angles to exactly those 46 roots, whose span has rank 7.
7. The day's beta has a nonzero pairing with q (guess, no reason either way).
8. The division "neutrino conjugates are meetings, q is a shift" is by role only: any lattice vector shifts frames, so a room root as a shift also moves frames; what is exact is that q is no line and q moves none of the 46.

## Results (exact; run `.venv/bin/python sims/run1377/run.py`, writes results.json)
Reading a shape as "communication" is our picture being tried, not a result. Names are the labels put in (tower/standard_model.py).
1. Every root is on 28 lines (checked). Neutrino of copy k: 28 lines, 10 inside copy k (weak carrier with the anti-electron: neutrino to electron, 1; leptoquark with an anti-d^c, 3; slab 5 with an anti-u or anti-u^c, 6) and 18 to the other three copies (coltrip with d: 9; Higgs-shaped with nu^c or e^c: 6; copy-to-copy carrier with an anti-nu: 3). Addresses (forces, room): nu of copy k is ({0,1,2,3}, {0,k}); its conjugate is (0, k-0), the room's root from place 0 to place k.
2. Conjugate of copy k: 28 lines, 10 inside copy k (all slab 5 with an anti-d, anti-e^c, anti-u, anti-u^c) and 18 to other copies (coltrip with d^c: 9; Higgs-shaped with nu or e: 6; carrier with an anti-nu^c: 3). Member minus conjugate is a root for exactly 10 of the 16 members of every copy (8 of 8 copies), always a slab-5 root; member plus conjugate: none. So the conjugate carries slab 5's leftover ten onto copy k, one to one (prediction 3 holds). The six it does not reach: nu^c itself, nu, e, and the three d^c.
3. The 12 copy-to-copy carriers are exactly the differences of conjugates: carrier(a to b) = nu^c_b - nu^c_a, 12 of 12.
4. Graph on the 240 joined by differences in a connector set: the 20 room roots: 51 pieces (20, ten of 10, twenty of 5, twenty single); the 8 conjugates alone: the same partition (they generate the room; 4 pairs suffice); the 8 neutrinos alone: also 51 pieces of the same sizes. The unreached singletons: the 8 carriers of colour and weak and the 12 leptoquarks; slab 5 IS reached. Conjugates plus neutrinos (16), or the twenty chargeless colourless weak-half: 27 pieces of sizes 40, 16 x 8, 10 x 6, 1 x 12: the same sizes as the census by nodes 6, 7, 8 (CRY-215), and each piece is exactly the fibre of the projection off a rank-5 span holding 40 roots. The 46 chargeless: 10 pieces; they are exactly the charge levels (3 x charge from -4 to 4: 3, 16, 30, 48, then 40+6, 48, 30, 16, 3). Fewest connectors: 4 conjugate pairs give 51; 8 chargeless pairs give 10; 240 pieces to 1 needs charged roots.
5. The 46: room 20 + colour's 6 carriers + the twenty (8 neutrinos, 12 neutral Higgs-shaped); the mirror keeps all five charges (q3, weak, hyper, two colours) for exactly the 20 of the room. The neutrinos are the 8 matter roots that are chargeless, colourless and weak-half; so are the 12 neutral Higgs-shaped roots: no property found that the neutrino roots have and no other roots have.
6. q = 3 x charge: lattice vector (-1,0,-2,-3,0,0,0,0), length squared 12, not a root, not a difference or a sum of two roots (three roots needed); the charge itself would be a third of it, length squared 4/3, not in the lattice. As a shift it moves a root by 3 x its charge (stack.shift_by checked on all 240): 46 stay; frames -4 to 4 hold 3, 16, 30, 48, 46, 48, 30, 16, 3. q is at right angles to exactly the 46 and these span rank 7. No one of the eight roof wires is at right angles to q (pairings 3/2, 3/2, -5/2, 1/2, 1/2, 1/2, 1/2, -1/2 for 3Q).
7. Other directions: weak 2 x T3 is the root of node 2; colour's two are the roots of nodes 1 and 3; 6 x hypercharge has length squared 30, not a root. T3 and hypercharge directions are at right angles (1/2 and 5/6 squares); charge = T3 + Y; the part of the charge's direction along T3 is 3/8 and along Y is 5/8 (exact ratios). The Z-like direction in that plane at right angles to q: primitive vector (1,4,2,3,0,0,0,0), length squared 20, not a root.
8. The day beta (length squared 30) is not parallel to q: pairing with q3 is 3, its part along q is 1/4 of q3 (length squared 3/4); the rest has 117/4. No pair (n days, m q-shifts) other than none returns all roots; one day alone returns 28, a day and one backward q shift 24. A root and its negative move opposite ways under q, so a pair closes where a single one does not.
9. Division: not exact as roles of lattice vectors. A room root or a conjugate, as a shift, moves 114 roots and leaves 126, like any root; q moves 194 and leaves the 46, which hold every connector of A. What is exact: q is no line; q moves none of the 46 chargeless roots, so every neutral connector joins within one charge level and never between levels; and the shifts commute and add.

## Predictions: how they did
1 held. 2 held. 3 held (ten of sixteen). 4 partly failed: storey 5 (slab 5) is reached; what is not reached is the eight carriers and the twelve leptoquarks; and the eight conjugates alone are not more pieces than the twenty (same 51). 5 held. 6 held (also the length: 12). 7 held (pairing 3). 8 held. Unforeseen: the 27 pieces repeat the census sizes; the 46's pieces are the charge levels; neutrinos alone give the same pieces as conjugates alone.

## Slips
None found; one exact check, that shift composition is addition, was done on 60 roots only (it follows from the definition).

## Limits
Labels put in (copies, members, charge reading A, room numbering). The photon is not shown to be any vector; the charge's direction is used as the Cartan direction of the charge. Nothing about mass. No comparison with measurements. Not read hostile.

## What it is and is not
Shapes in the scaffolding, computed. Our picture (neutrinos as communication within a frame, photon connecting frames) is tried against them; it is not a result.
