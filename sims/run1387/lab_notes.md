# run 1387: the 256 days laid out (28 Nov 2026)

## Searched first
`registry.py find "256 orders"`, `find day order mirrors`, `seen.py nine mirrors orientation`, `seen.py day order mirror`; records read: CRY-234 (run 1378: the 256 orders, the one bit of nodes 2 and 5 about node 4), CRY-242 (the day = the roof's turn 20 times on the hub's direction h, tower order), CRY-056 (computed: over 256 orders every 30th power is a shift by a mirror image of h, all different, none h or -h), CRY-063, CRY-220 (the day's readings on the two fives, tower order), CRY-232 (hand = nodes 2 and 5), CRY-028 (charge a put-in). Nothing yet lays out all 256 days side by side, nor tests the obvious orders for charge and ladder together. Code for the 256 orders is copied from sims/run1378/run.py (topo, translation, reflect, read_forces, read_room), read first.

## Tested
All 256 orientations of the nine-node diagram (the E8's seven joins and the closing node's join, bit = 1 when the first-named node of the join comes first); per order: shift T, square, hub level, readings on both fives, frames moved per copy, whether T = (that order's own 8-mirror turn)^k h; dependence of each varying quantity on the joins; the named orders (a)-(g); the flip of the (4,2) join against the mirror of node 2.

## Predicted before
1. Square 30 in all 256; T always in the roof's turn's orbit of h.
2. Weak nought slot depends on the single bit (4,2)xor(4,5) only (run 1378).
3. The ladder on places is arranged by joins on the room side only (4-5, 5-6, 6-7, 7-8, 8-closing); the forces' reading by the joins on the forces' side.
4. Tower order and its reverse do NOT give both charge and ladder in arrival order; some order such as the chain order or out-from-hub may.
5. Flipping the (4,2) join gives s2(T) exactly, in all 256.
6. T_o = (that order's own 8-turn)^20 h for every order (sign possibly +/-).

## Results (all computed exactly; sims/run1387/results.json has every row; run: `.venv/bin/python sims/run1387/run.py`)
See notes/storeys/the-256-days.md for the laid-out results. Headline: the day's shift T has square 30, 256 distinct vectors; the forces' reading is a function of four joins (1-3, 3-4, 4-2, 4-5), the room's of the other four (5-6, 6-7, 7-8, 8-closing), the hub level of five (the arm of 5); the nought weak slot of (4-2,4-5) only; flipping join 4-2 is exactly the image under the mirror of node 2 (256 of 256), flipping 4-5 is not. The tower's order (a) does not give the put-in charge; out-from-hub (c), in-to-hub (d) and the chain order (g) give both the put-in charge and the room's places in arrival order; 16 of 256 do both.

## Slips and failed predictions
- Prediction 1 second half failed: T lies in the orbit of h under the one roof turn (class A then B) for only 4 of the 256; it lies in the orbit under EACH order's own turn, always.
- Prediction 6 failed: T is not that order's turn^20 h in general; it is turn^(10-m) h (m = number of the five joins of the arm of 5 that run outward from the hub, 0 to 5); minus T is turn^(25-m) h. The 20 form holds (for minus T, i.e. the run-1374 sign) in the 8 orders with m = 5, among them the tower's.
- Prediction 4: out-from-hub and in-to-hub also do both (I had guessed only one); fine.
- My first reading of "fourth copy sits at an end" on the frames: the four copies' mean frame moves are ALWAYS the even ladder -3/2,-1/2,1/2,3/2, but the fourth copy's ROOM reading is at an end in only 32 of 256.
- One bookkeeping slip: two placeholder lines I wrote in the run were removed before the final run (they asserted things not computed).

## Limits
One round. Counts are over the 256 orientations of the nine-node diagram; 300 random permutations of the nine mirrors checked to depend on orientation only (not all 9! orders). "Copies in order of arrival" read as: room readings of places 1,2,3 monotone. No proof, no Lean; not read hostile.

## What it is and is not
A table of all 256 days and which joins decide what. It does not say which order the machine uses; it says what does not depend on the order and what is one yes-or-no each.
