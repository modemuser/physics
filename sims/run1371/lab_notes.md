# run1371: the room's five drawn like the forces' five, the chain of storeys on it, the exchange of the two fives

## Searched first
registry find (twice, different words) and seen.py: see the results.json "searched" key. Read: CRY-213, 212, 032, 013, 054, 019, 194, 117, 061, 042, 063; run1369 (lab_notes, run.py: code COPIED and shortened here: the root list, the forces' slots, the colour and weak pairings, the copies of the sixteen by triple of ceilings 6 to 8, the room as roots orthogonal to nodes 1 to 4), run1370.
Put in (labels, said once): E8 and the tower's node order; the forces' A4 is storey 4 (nodes 1, 3, 4, 2 as a chain; its five slots are e_i - e_j with node 1 = slot 0 minus slot 1, node 3 = 1 minus 2, node 4 = 2 minus 3, node 2 = 3 minus 4: tower/wires.slots, Hub.slot); colour = slots 0 to 2, weak = slots 3, 4; the room is the roots orthogonal to nodes 1 to 4 (= what colour, weak and hypercharge leave alone, CRY-019); the room's five wires are the traceless weights (sum nought) of its simple-root chain; the sign of the room's five (5 or 5bar) is chosen so that the 248 reads (10,5)+(5bar,10)+(10bar,5bar)+(5,10bar), the textbook form; the numbering of the room's places is by arrival (storey of first root, then Dynkin pattern), a naming.

## Predicted before (saved before the first run)
1. The room's 20 roots are exactly the differences w_i - w_j of five traceless vectors (A4: certain).
2. The 248 table is the textbook one: 20 roots + 4 wires at (24,1), 20 + 4 at (1,24), 50 roots each at (10,5), (5bar,10), (10bar,5bar), (5,10bar); every root has one forces' label (a subset or pair of the five slots) and one room's label; the Z5 charges satisfy kR = 3 kF (mod 5) once the room's sign is chosen.
3. The chain's sixteen symmetries (mirrors in node 1, node 2 and the top root, and minus one): the mirrors in node 1 and node 2 are in the forces' A4, orthogonal to the room, so they fix every room place; the top root is orthogonal to nodes 1 to 4 (it is a room root), so its mirror is one transposition of two room places; minus one sends the five to its conjugate. So the room's five is split by the chain as 1 + 1 + 1 + 2 (not by order of arrival alone), and the two exchanged places arrive together at the roof (slab 8).
4. What tells the two apart: the sign of their labels in the copies (1,1,1) and (-3,-2,-1) (the odd one has the other sign): I expect the two exchanged places to be the copies (1,1,1) and (-3,-2,-1), or the copy (1,1,0)... not predicted.
5. The four copies of the sixteen of the tower's kind are exactly four of the room's five places (10 of the forces' ten with the place, 5bar with the pair place+fifth, one singlet root); the fifth place is the one whose ten arrive at slab 5.
6. An exchange of the two fives exists as a product of node mirrors (Weyl group): found by search; the number of mirrors in roots needed is 8 minus the dimension of its fixed space. Exchanges are a coset of a big group, so every 3 + 2 split of the room's places is the image of colour and weak under some exchange: the images are not forced by exchange alone. Whether the chain's 1+1+1+2 split matches a 3+2 image: a 3+2 is not a 1+1+1+2, so no direct match; I expect that no exchange keeps the hub's levels.
7. Storey 5's turn (order 8) acts on D5's five wires as a signed permutation with cycles of signed length 4 and 1; it does not keep the forces' slots as a set (it moves the A4 out of itself). The roof's turn (order 30) does not keep either five; it has eight rings of 30 on the roots; each ring meets every (kF,kR) cell the same number of times.
8. The arms' turns (hub, orders 2, 3, 5): the arm of 1 swaps the weak's two slots, the arm of 2 cycles colour's three, the arm of 4 (nodes 5 to 8) is a five-cycle of the A4 on nodes 5 to 8, which is not the room's A4.

## Tested
Exact Fractions, `.venv/bin/python sims/run1371/run.py` (about 4 minutes), results.json, out.txt. Room wires; both fives' labels on all 240 roots; the 248 table; copies of the sixteen as places; chain symmetries on both fives; all 28,800 exchanges (search over every ordered chain of 4 roots in each A4: 240 x 240, kept where all eight nodes go to roots); hub levels (exact linear identity checked on the 240); turns of storeys 4, 5, the roof, and the hub's arms.

## Results
See notes/storeys/the-two-fives.md and .json. All computed, exact; the labels are put in (above). Predictions 1, 2, 3, 5, 6, 7 (first half), 8 held; 4 held in a form I had not named (the hub separates places 3 and 4).

## Failed predictions
The roof's turn does not meet every cell equally along a ring (prediction 7, second half).

## Slips
First search of exchanges was too slow (Fraction products without early exit, a chain-normaliser test by matrix conjugation): rewritten with early exit and the exact reflection argument. First root-mirror product came out in the wrong order and failed its check: order corrected, verified equal as a matrix. The first numbering of places by "any root touching it" gave all five the same storey; changed to the storey of the ten.

## Limits
One E8, one frame. The hub-keeping and chain-normalising tests are over exchanges that send the forces' A4 to the room's; other things that might be kept (a frame, a hand) were not tested. The sample of orders is 200 exchanges, fixed seed 7. Numbering of places 3 and 4 is a naming (they are exchanged by the chain).

## What it is and is not
A table of E8 under two commuting A4s on our node order with their wires, and what storeys, hub, the chain's symmetries and turns do to them. Not a derivation of the labels, not a match with anything measured, no count of generations claimed.
