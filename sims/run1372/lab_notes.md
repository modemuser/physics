# run 1372: the turn of 24 and the roof's turn of 30, by kind (28 Nov 2026)

## Searched first
`registry.py find` ("turn of 24 copies cycle"; "storey 5 turn nodes 7 8 cycle"; "frames moved by kind copy shift") and `seen.py` ("two days frames moved by kind"; "closing mirror turn of 24 frames"; "period 24 storey 5 nodes 7 8"). Found: CRY-117 (the orders; P24 = A78 * T5; the closing mirror: "never 3 or 24 for diagram words"), CRY-053/056/063 (the day of thirty), CRY-190, CRY-213/214 (the labels; the drawing), CRY-120 (the order-three turn of the blocks, triality: a different element). No record sorts what the turn of 24 or 30 does to the kinds, and none gives frames moved by kind. Lean: Physics/Tick/StoreyTurns (P24, T5, A78, order 24 = 8 * 3, commute), Physics/Stack/Turn (Mt, M9, beta). Old tower: variables DAY 24 = lcm(FLOOR_CLOCK 6, ROOF_CLOCK 8), GEN_SPACING 8 = DAY / GENERATIONS (status "tower", sandbox, gates parked).

## Tested
Exact, integers and fractions only (tower/e8.py, tower/stack.py; labels copied from notes/storeys/the-240-sorted.json, which run 1369 wrote). Words (apply node 1 first): P24 = nodes 1,2,3,4,5,7,8; T5 = nodes 1..5; A78 = nodes 7,8; roof turn = nodes 1..8; T6, T7. With the closing mirror: the nine-vector words in tower/stack.mirror(C9, i, v).

## Predicted before (saved before the first run)
1. g = P24 acts on the 240 as a permutation; g^8 = A78^2 (the order-3 factor), g^3 = T5^3 (a generator of the order-8 factor), g^9 = T5, g^16 = A78.
2. g^8: fixes every root of storey 5, cycles the three copies of the tower's kind 1 -> 2 -> 3 (or the reverse), fixes the fourth copy pointwise, keeps every name (colour, weak, hypercharge, electric charge, state); acts on the mirror copies the same way.
3. g^3: keeps every copy; does NOT keep names inside a copy; some quark goes to a lepton (D5's Coxeter element mixes the colour triangle with the rest); a single step does not keep the electric charge.
4. Roof turn of 30: no power below 30 keeps every copy except through minus the identity (15th power maps each copy to its mirror copy); no power below 30 keeps all charges; 8 cycles of 30.
5. With the closing mirror, the nodes 7, 8, 9 are a chain A3 (Coxeter number 4) and nodes 1 to 5 a D5 (8): the stack word of the turn of 24 has FINITE order 8, so one "period" is the identity, not a shift: my guess is the 24 does not survive the closing mirror (the brief hopes for a pure shift: expected to fail).
6. Roof's nine-turn: pure shift after 30; the frames moved are the pairing with beta; sorted by copy the three copies do not move alike, and no copy moves all one way (ArrowSplits.day_splits_no_copy).
7. The old tower's 24: no mechanism will show up beyond the number match (open lead).

## Results
All computed (exact, 240 roots, labels put in from run 1369); full tables in `notes/storeys/two-days-by-kind.md`, raw in `sims/run1372/results.json`, hand-back in `notes/storeys/two-days-by-kind.json`.
- P24 = A78 * T5; checked as permutations: g^8 = A78^2, g^16 = A78, g^3 = T5^3, g^9 = T5. Cycles on the 240: six of 24 (three copies of the tower's kind; three mirror copies; tens), two of 6 (tens), four of 3 (ones), two of 8 in each of the fourth copy and its mirror, five of 8 in storey 5.
- 8 steps: storey 5, the fourth copy and its mirror fixed root by root; (1,0,0)->(1,1,0)->(1,1,1)->(1,0,0) and the mirrors the same by slab; every name and charge kept; carriers, twenty, room, fours, blocks, hub level kept as classes; tens and ones in 3-cycles.
- 3 steps: every copy kept, no root of the tower's four copies keeps its name; 8 coloured to colourless (d -> nu, e -> u, nu^c -> d^c, u^c -> e^c, four each) and 8 back; Q kept for 24 of 240. T5 fixes the 12 ones at every power.
- Roof 30: no power below 30 keeps a copy or a charge; the 15th is minus one; hub level along each 30-cycle sums to nought, steps of at most 1 except one step of 2 in one cycle.
- T6 (12), T7 (18): keep no copy/kind/charge below their period; T7's 9th power is an involution with two fixed roots that keeps kind/carriers/room/blocks/storey as classes.
- Closing mirror: roof word has pure shift at 30 (frames = pairing with beta; copy sums -24, -8, 8, 24 for (1,0,0), (1,1,0), (1,1,1), (-3,-2,-1); no copy split). The plain 24-word with the closing mirror has order 8 (nodes 7,8,9 are an A3): the period is the zero shift; along the way a one-frame bump walks through the three copies one a step (frames have period 4), the fourth carried down. The sign-turned 24-word is a pure shift after 8: frames -4, +4, -4, +4 over the four copies (-4 c6 + 8 c7 - 8 c8; shift vector of length squared 64, not a root).
- Other shifts: rho: three tower copies alike (sum +4 each), fourth -12; arms: all copies alike, ones still; top root moves (1,1,1) up, (-3,-2,-1) down, the rest of the copies not; a root's own copy only up.

## Slips
First run crashed writing JSON (tuple keys); fixed with a key cleaner. The hand-written statements in my first draft of the .md about the fixed roots of g^3 (I said none) and the 126 maximum for Q were wrong: corrected from the computed tables (g^3 fixes the 12 ones; max Q kept below 30 is 74).

## Limits
One round, own scripts, no second read. The tens and ones are read from coefficients on nodes 6, 7, 8 (a naming). Closing mirror at other places in the word not rerun (conjugate by textbook rule). The 255 subset words of CRY-117 not recomputed. Pure shift checked on the whole 9 by 9 table (columns multiples of delta), scan to 400 powers. No Lean, nothing on the map; gates parked.

## What it is and is not
A sorting of what two proven turns do to the labelled 240. It is not a derivation of the tower's day of 24 (open lead: the shape of 8 steps landing on three phases of 24 is there, with the order-8 and order-3 parts as mechanism; the closing mirror breaks the 24 to 8, and the diagram's 3 is nodes 7, 8, not the colour triangle). Neither a coincidence nor a derivation.
