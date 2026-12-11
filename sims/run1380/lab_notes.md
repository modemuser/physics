# run 1380: copies and hand (atlas hunt 4, 5, 7, 8)

## Searched first
registry.py find (four word sets: "three copies hub side tell apart", "hand weak half weak nought left right", "ring of eight storey 5 turn copy", "fourth copy carriers hub six"): no record holds half the words. seen.py "copies hand ring" and "mass pairing exchange": CRY-195 (mass pairing exchanges the two half blocks inside every copy), CRY-014 (mass pairing = product of four root mirrors of storey 5), CRY-215/216 (copy = weak x half block x a four; hub levels), CRY-217/219/220 (turns, two fives, day). Atlas section 2.4 (exchange) and CRY-221 read. Nothing on the registry answers 4, 5, 7, 8 as asked.

## Predicted before (written before the first real run)
- 4: nothing but the slab (and what follows from it: room place, triple on nodes 6,7,8, node coefficients, day sum) tells the three copies apart as labelled sets; every member-by-member label of the models (name, colour, weak, hypercharge, charge, block, cell, hub level) equal across the three. Lines through a copy complete at storeys 6,7,8 with the same counts shifted by the slab. The hub-keeping symmetries (parabolic A2xA1xA4) that keep storey 5 and the fourth copy: image on the three is the 3-cycle group Z3 only (no transposition).
- 5: the six carriers to the fourth copy sort exactly like the six slab-4 roots using slot 3, by the isometry of an exchange taking place 4 to slot 3 and places 1,2,3 to colours (exists: 28800 exchanges, places go to slots by any bijection).
- 7: only the mirror of node 2 (the weak pair's own mirror) and the chain's mirror of node 2 split W (weak a half) from N (weak nought) root by root; no turn power or shift exchanges them; the mass pairing is a product of four orthogonal root mirrors of storey 5, a power of no storey turn.
- 8: T5 inside a copy: two rings of 8, one each for W and N? or mixed (I expect mixed, rings by half block). Neutrino and its conjugate sit on different rings.

## Tested
Exact (integers, fractions; tower/standard_model for every label, sympy only to solve the linear map E). run.py (with base.py, exch.py): all 2240 lines of E8 (28 through each root); lines through each copy by named group and completing storey; labels of the three aligned by the carrier translation; the hub-keeping group (mirrors of nodes other than 4: 1440) and its subgroups keeping storey 5 and the fourth copy, acting on the three; storey 5's turn rings per copy; 138 maps (node mirrors, storey turns and their powers, P24, A78, the four's turn, arm turns, place rule, top mirror, minus one, the chain's 15 non-trivial symmetries, the mass pairing) plus the 1440 hub-keeping elements against the weak-a-half eight (W) and weak-nought eight (N) of all eight copies; arrows (beta, rho, w1..w8, and every root) on W and N; the exchange E rebuilt as an isometry to the atlas's table and the lines through the six carriers and the six slab-4 roots.

## Results
See notes/storeys/copies-and-hand.md (hand-back) and sims/run1380/results.json.

## Slips
- First line count assertion said 56 lines through a root; it is 28 unordered triples (56 ordered pairs). Fixed.
- A first version of the label comparison flagged integer labels with zero difference as differing; fixed (zero now counts as same).
- Run 1371's stored example has slot i -> place i, so the atlas's table (places 0..4 to slots 4,2,1,0,3) is not that example plus one mirror in any way I could recover; I built E directly to the atlas's table from the images of the wires (sign pattern plus on place wires, minus on slot wires; the other two sign patterns do not carry roots to roots). Any exchange is E composed with permutations of the colour slots and of the places, all isometries.
- My first test for "same copy" on lines forgot that the third root of a line is the negative of a sum (a mirror copy root); redone with places and mirror marks.

## Failed predictions
Z3 only (it is S3); no turn power exchanges W and N (T5^4 does); only node 2's mirror splits W and N (node 5's mirror keeps W and moves N); nu and nu^c on different rings (both on ring A).

## Limits
Computed once; no Lean; no hostile read. Names assumed as the atlas gives them (W, N are only called weak a half and weak nought; left and right are not used). Not tried: full W(E8) stabiliser without the hub condition, products of two candidate maps, conjugacy of T5^4 and the mass pairing, arms' shifts as separate maps, other exchanges than E.

## What it is and is not
It is a set of exact facts about E8 and the stack answering atlas hunt 4, 5, 7, 8. It is not a derivation of a hand, of generations, or of the fourth copy's role; shapes marked new in the hand-back are leads, not results; no mass, no measurement, no bridge to the old map.
