# run 1378: the neutral directions as shapes; what tells slot 4 from slot 3 (28 Nov 2026)

## Searched first
`registry.py find` ("blind wire direction pairing"; "photon slot weak day nought") and `seen.py` ("blind forty"; "weak slots tell apart"). Found: CRY-212/219/220 (the two fives, the day on the ten wires), CRY-011 (charge on storey 4 and the hub), CRY-031 (the five slots are alike; nothing kept by the four mirrors tells two apart), CRY-226/227 (atlas, connectors). No record has the blind sets of the named wire directions, the list of directions with a six-and-forty blind set, or a test of every distinction between slot 3 and slot 4. Read in full: notes/ATLAS.md, notes/atlas.json (hunt), notes/storeys/connectors.md; code: tower/e8.py, wires.py, days.py, charges.py, standard_model.py, sims/run1371 (chain symmetries), sims/run1374 (beta).

## Tested
Exact integers and fractions. A direction d is a vector in node coefficients; its pairing with a root is e8.pair. Its reading on five slots a_0..a_4 (sum nought) is read off the pairings with nodes 1, 3, 4, 2 (a_0-a_1, a_1-a_2, a_2-a_3, a_3-a_4). Blind set = roots with pairing 0. Namings used (atlas, assumed): slots 0,1,2 colour, 3,4 weak; hypercharge reading A; charge = weak + hypercharge, blind to slot 4; room places by arrival (standard_model labels FL, RL).

## Predicted before (saved before the first real run)
1. Charge: blind set 46 = colour's six + forty; the forty is D5-shaped (rank 5, 40 roots) like storey 5. Hypercharge: blind set 28 = colour six + weak pair + the room's 20. Weak (node 2's root as a direction) and a colour direction equal to a root: 126 each (a root's orthogonal roots). The other colour direction (1,1,-2) and the Z-like direction: fewer, below 46.
2. Directions on the forces' side with a six-and-forty blind set: exactly the 20 images of the charge under permuting the five slots (5 left-out slots times 4 choices of the odd slot), up to scale and sign; no other pattern gives 6 + 40.
3. Slot 3 against slot 4: the diagram tells them apart (the hub's root uses slot 3, slot 4 is reached only by node 2), node 2's positive root raises slot 3; the hub, the top root, the place rule's root and the fours/blocks do NOT (equal readings); the day reads 0 and 3. The day is the one product of mirrors with class A first; I predict the other order (B first) swaps the readings, so the day does not single one out without that choice. Hence: the put-in charge (blind to slot 4, which the day reads as 3) is NOT what the day reads as nought (slot 3). The charge-like direction blind to slot 3 is the other one.
4. Room's side: node 6's direction (0,1,1,1,-3) leaves place 0 out, odd place 4; the 20 images by permuting places have the 6 + 40 shape; the chain tells places 3 and 4 only together (not apart), the hub singles out place 4, the day is a ladder (all five apart).

## Results (raw: sims/run1378/results.json; hand-back notes/storeys/neutral-wires.json and .md)
All computed, exact. Sizes are counts of roots (not of χ).
- Blind sets of the named directions (natural scale; counts of the 240 per level at the minimal integer scale are in results.json): charge 3Q (square 12): 46 = A2 + D5 = colour's six + the second forty (room 20 + the twenty), exactly, no remainder; levels 3,16,30,48,46,48,30,16,3. Hypercharge 6Y (square 30): 28 = colour six + weak pair + room 20 exactly (A1 + A2 + A4); levels 5,6,15,20,30,30,28,30,30,20,15,6,5. Z-like (at right angles to the charge in the weak-hypercharge plane, square 20, reading -1,-1,-1,-1,4): 32 = A3 + A4 = colour six + the six of slab 4 joining a colour slot to slot 3 + room 20. Weak (node 2's root as a direction, a root vector): 126 (E7). Colour T3c (a root vector): 126 (E7); colour T8c (1,1,-2): 74 = A1 + E6; both colour wires together: 72 (E6). The room's four: h1 126, h2 74, h3 (1,1,1,-3,0) 46 = A2 + D5, h4 (1,1,1,1,-4) 32 = A3 + A4, node 6's direction 46 = A2 + D5 (the forty is storey 5 itself, the six the triangle of nodes 7 and 8), the day's ladder 60 = D6.
- Survey (exhaustive over every direction whose blind set has rank 7): on the forces' side 140 such directions; exactly 20 have a blind set A2 + D5 (46), no other pattern: they are the 20 images of the charge under permuting the slots (5 slots left out x 4 odd slots). The forty depends only on the slot left out (it is the room 20 plus the twenty for that slot); the odd slot only decides the six. Same on the room's side (the forty is the forces' A4 20 plus the room's twenty for the place left out; for place 0 it is storey 5).
- Slot 3 against slot 4: see the md.

## Failed predictions
1. The colour direction (1,1,-2) was predicted below 46: it is 74. 3. "The other order of mirrors swaps the day's readings": no, the reverse order gives minus the day (nought stays on slot 3); the swap comes from putting node 2 and node 5 on opposite sides of node 4. The place rule's root was predicted not to tell 3 from 4: it does (reads slot 3 like colours 1 and 2, slot 4 like colour 0). Held: charge 46, hypercharge 28, root directions 126, survey 20, hub / top root / sets / fours / blocks do not tell them apart, the put-in charge is not what the day reads in the tower's order.

## Slips
The first version of run.py had a quote slip in a dict key (fixed). The "five" of the brief is ambiguous (see the md): there are 20 directions, 5 forties.

## Limits
One round. No Lean. Directions with both a forces and a room part not surveyed. Orders of mirrors: all 2^8 orientations of the nine-node diagram (7 E8 edges and the closing edge); "the day" is the shift of 30 steps of one product of nine mirrors. Names put in as the atlas gives them.

## What it is and is not
A table of what each named direction is blind to and a list of every means the scaffolding has that could tell slot 3 from slot 4, with which it singles out. It is not a derivation of the charge. Nothing about mass; no measurements.
