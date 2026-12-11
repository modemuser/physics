# run1369: the 240 roots (and 8 wires) sorted by the standard model's labels

## Searched first
registry find: "room commutant SU(5)", "decomposition standard model E8", "Higgs doublet" (no hit on the new map), "multiplet" (CRY-012, CRY-125 only); seen.py "Higgs" (old map MAT-085 outline only), "5bar 10 SU(5) x SU(5)" (nothing). So no complete table of E8's roots under the labels exists on the clean crystal. Read: CRY-009 to 014, 019, 026 to 028, 038, 042, 054, 061, 120, 122, 125, 193; tower/e8.py, charges.py, sixteen.py, wires.py.

## Tested
Every root's colour pair (pairings with node 1 and node 3), weak (pairing with node 2, half of it is T3), hypercharge (reading A, CRY-012/125), electric charge (T3 + hypercharge), then the decomposition of the 248 into pieces of colour x weak x hypercharge x (the room's own group) by exact peeling of weights (Gelfand-Tsetlin patterns). Storey, slab, block (first four, second four, three blocks of 64), copy of the sixteen and its kind (five-sign product), hub level.

## Predicted before (saved before the first run; textbook E8 > SU(5) x SU(5) as the guide, said as a guide)
1. Eight copies of the sixteen, four of each kind (CRY-054, CRY-193).
2. The room is an A4 (20 roots, rank 4); the 248 split as (24,1)+(1,24)+(5,10bar)+(5bar,10)+(10,5)+(10bar,5bar) under the standard model's SU(5) and the room's SU(5).
3. Roots carrying no charge at all (colour, weak, hypercharge all nought): exactly the 20 room roots; the 8 wires: 4 are the forces' (2 colour, 1 weak, 1 hypercharge) and 4 are the room's.
4. Things with a Higgs doublet's charges (colour singlet, weak doublet, hypercharge plus or minus 1/2): yes, many, more than the sixteens hold (the sixteens hold only the lepton doublet kind, one per copy).
5. Leptoquark carriers (3,2) at hypercharge -5/6 and its conjugate: 12 roots, in one piece (24,1) with the forces' own carriers.
6. Each copy of the sixteen is 6 multiplets (quark doublet, two antiquark singlets, lepton doublet, positron, neutrino-conjugate singlet), the neutrino-conjugate being a room root.
7. The multiplicities add to 248, the charges add to nought over every complete multiplet and over all 248.
8. The room's 20 roots carry no sixteen to its mirror within one piece but do move the copies of the sixteen among themselves (families); to be checked by action on copies.

## Results (computed, exact, one round; `.venv/bin/python sims/run1369/run.py`, then `md.py`)
- Hypercharge reading A is exactly minus a third of the pairing with the storey-4 direction blind to nodes 1, 2, 3, on all 240 roots (computed).
- The 248 split exactly into 16 pieces under colour x weak x hypercharge x the room's A4 (textbook E8 > SU(5) x SU(5)), and into 99 multiplets of colour x weak x hypercharge (each of 240 roots in exactly one; 8 wires: 2 colour, 1 weak, 1 hypercharge, 4 room).
- Each of the 8 copies of the sixteen is exactly one generation (6 multiplets); no multiplet straddles a copy's edge; 4 copies are the sixteen, 4 the conjugate content.
- 48 matter multiplets (128 roots, blocks 1 and 2), 3 carriers (8 roots + 4 wires), 48 others (104 roots + 4 wires).
- Slab 4 (12 roots) is exactly the leptoquark carriers; slab 5 (20 roots) is exactly the six matter-shaped multiplets with no copy; slab 6's 32 are two complete copies.
- Neutral roots: 20 (the room), 8 of them in copies (one per copy), 12 outside, at storeys 7 and 8, all in the second four.
- Room: A4 (Cartan matrix computed); adding a room root moves roots of a copy to another copy of the same kind (192 times for the sixteen, 192 for the mirrors), out of the copies (112 each), never to the other kind.
- Charges: T3, Y, Q add to nought over 240, over each copy; per multiplet the electric charge is dim x Y.

## Slips
- Kind through the roof's wires failed (the roof wires are not +-1/2 on half a copy; CRY-193's product uses Lean's frames F_v0, S_v0): kind now by the tower's four, mirrors checked as negatives. The five-sign product is not recomputed here.
- First peeling failed: the room's simple roots were not in chain order; fixed.

## Failed predictions
None. Prediction 4 holds with numbers: 12 weak doublets with a Higgs doublet's charges outside the sixteens (6 of each sign), at storeys 7 and 8, all in block 0.

## Limits
Hypercharge reading A and the node reading are put in; 'Higgs', 'lepton', 'quark' are names of charge shapes. Which of the multiplets with equal charges is which cannot be told from charges. Room positive roots are a convention. Nothing here says the machine uses any of it.

## What it is and is not
A table of E8 under the standard model's group on our node order. Textbook breaking, now exact in one place. Not a derivation, not a match with measurement.
