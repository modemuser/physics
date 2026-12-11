# Run 1348: are the put-in choices one choice?

## Searched first
registry find / seen.py (orbit, stabiliser, Weyl, alike, frame, choices): nothing counts the choices' orbits under the mirrors together.
Records read: CRY-012, -016, -022, -024, -028, -031, -036, -037 (CRY-036: all 240 roots one family; CRY-024: 135 frames, 3 aligned).
Tower calculator (tower/e8.py, wires.py, sixteen.py, charges.py, days.py) used as is; its numbers were asserted again here (135 frames, 3 aligned, UP has 16, wire sets have 16 roots, w4 and w5 give the ceilings).

## Tested
W = all products of the eight node mirrors, order 696,729,600 (confirmed by an exact permutation count on the 240 roots; never enumerated).
Each choice as a concrete object, orbit by breadth-first search (all under 500,000), stabiliser order = |W| / orbit. The chain of storeys
E1 < ... < E8 as the flag of sets of roots S1..S7 (sign-blind, so minus one keeps it): its stabiliser by a Schreier chain, orders checked exactly with sympy.
Then the orbit of each choice under the chain's stabiliser, then fixings in pairs (stabiliser of one object, orbit of another).
Objects: (a) the A2 of nodes 1,3 (6 roots) with the A1 of node 2; (b) the five wires of storey 5 (each as the 16 roots that touch it) cut into
colour three | one | one, and the D5 alone; (c) Bourbaki's frame (8 lines); (d) the 16 roots of slab 6 at ceiling +1; (e) hypercharge A and B as vectors u
(f(v) = pair(u, v)), A = ceiling 4 less 5/6 ceiling 3, B = -5/6 ceiling 3 (the ceiling of node 4 as the pairing with the fourth fundamental weight);
(f) the top root; (g) the root of node 1 (and its line).

## Predicted before
predicted.md (saved before the first run). In short: orbits (c) 135, (g) 240, (f) 240; after the chain (a),(b),(e) fixed, (c) 3, (d) 2, (f) 240, (g) 2;
mine: the chain's stabiliser small, (e) reading B not fixed by the chain; no single further choice fixes c, d, f; verdict in part.

## Results (all computed; exact integer arithmetic; no Lean)
Orbits under W (alike choices): (g) 240 roots, 120 lines; (f) 240; (c) 135 (one orbit); (a) 40,320; (b) 151,200 (the D5 alone 7,560); (d) 60,480;
(e) 483,840 each for A and B (as vectors). The ordered base: |W| (W acts faithfully). The chain of storeys: stabiliser of order 16, so orbit 43,545,600.
Steps of the chain (images of S7, S6, ... under what is kept): 120, 28, 27, 16, 10, 3, 1; stabiliser orders 5,806,080; 207,360; 7,680; 480; 48; 16; 16.
The 16 is (Z/2)^4: all 16 elements square to one; it holds minus one.
Node orders whose prefixes have the tower's component sizes: 304 of 40,320 (an upper count of alike orders of one base; conjugacy of each not tested).
After the chain (orbit of the tower's choice under the 16): (a) 1 (fixed outright); the D5 of storey 5 1 (fixed); (b) the colour three | one | one: 2 (the colour three is fixed; only
the lepton wire against the fifth wire can swap); (c) 2; (d) 2 (the sixteen and its mirror); (e) A: 2 (itself and minus itself), B: 4 (A different functional is among them: B is NOT read off the chain);
(f) 2 (the top root and minus it); (g) 2 (the root and its opposite; as a line 1).
Of the 240 candidate day shifts, the chain's 16 sort them into 53 classes (sizes 16 x1, 8 x12, 4 x24, 2 x16), the 135 frames into 54 classes (8 x3, 4 x12, 2 x24, 1 x15); the three aligned frames are not one class (the tower's frame is
joined to a non-aligned frame): "aligned with the four of nodes 2 to 5" is not something the chain defines.
Pairs: fixing the frame (c) under all of W leaves (b) 6,720 alikes (not fixed); fixing the sixteen (d) leaves (e) A 160, B 240 (not fixed). With the chain also fixed: fixing (d) fixes (e) A outright and leaves B 2;
fixing (c) leaves (b) 2. One further fixing after the chain never leaves a group below order 4 (eB: 4; every other: 8, or 16 for (a)); no single further choice fixes c, d, f together (after the chain and eB: b, c, g still 2).
Two further fixings: at best order 2 (eB with b, c or g). Three: trivial (everything fixed, no sign left) only for (b, c, eB) and (b, eB, g) of the 56 triples tried.

## Slips and failed predictions
Our predictions that failed: (c) after the chain is 2, not 3 (the three aligned frames are not related by the chain); (f) is 2 as an orbit (240 stay candidates, in 53 classes: a different thing, both reported);
(b) is not wholly fixed (lepton wire vs fifth: 2); (e) B is not fixed (4). Mine held: B not fixed by the chain; no single further choice fixes c, d, f.
Slip in the plan: I first read "left" as the orbit under the chain's stabiliser (the alike alternatives); a count of candidates and their classes is reported beside it.

## Limits
Orbit under a group says which choices are alike (a relabelling of the machine); it does not say which is right. A choice with one image left is read off the chain; two or four images are labels the chain does not carry.
The chain is the flag of sets (sign-blind, base not remembered); with the ordered base remembered every stabiliser is trivial, which is the same as saying the base is the one choice and the whole machine's labelling comes with it.
(e) was tested as vectors (a hypercharge functional), (b) as the cut of the 16-root sets of the wires. Other ways to write the same choice could shift the counts. Not tested: hostile read; the three-fixing search beyond the triples above;
the conjugacy of the 304 alike node orders. Candidates for (d) inside slab 6 are only 2 (UP, DOWN).

## What it is and is not
A computation on E8's mirrors. It is not a derivation of any choice and not a proof in Lean. Which of the alikes the machine takes is still not given by this.
