# run 1389: what the day is (28 Nov 2026)

## Searched first
`registry.py find "day closed form join marks"`, `find "defect null vector orientation shift"`, `seen.py "marks join shift formula"`, `seen.py "thirty forced order nine-turn"`, `seen.py "leave one node out turn"`: nothing. Records read: CRY-020, 053, 056, 063, 117, 217, 218, 220, 223, 225, 230, 234, 239, 242, 244; notes `the-256-days.md`, `second-read-atlas-day.md`, `ATLAS.md`. No record has a formula for the day's vector from the orientation, nor says thirty is the nine-turn's own round over all 256. (A sub-agent's run: we are told through the hand-back note, not before the run.)

Code: the setup, the two fives' wires, `read_forces`, `read_room`, `reflect`, `topo`, `translation`, `bits_of`, the named orders are COPIED from `sims/run1387/run.py` (which copied the 256 orders from `sims/run1378/run.py`); both read first.

## Tested, and why
Whether the day has a closed form, so that what run 1387 found by listing 256 cases follows from one line. The formula was worked out by hand first (in `notes/nuts/what-the-day-is.md`, section 2); the run checks it on all 256 and does the tables.

## Predicted before the first run
P1. For all 256 orientations the nine-turn's E8 part (its linear part) has order exactly 30, no lower power of the nine-turn is a pure shift, and its fixed vectors are the multiples of the shift T. So thirty is the nine-turn's own round.
P2. With marks m = 1 (closing), 2, 3, 4, 6, 5, 4, 3, 2 (nodes 1 to 8): pairing of T with node k's root = half of (marks of k's neighbours taken after k, minus marks of those taken before), all 256.
P3. T's coefficient on node k = half of mark(k) times (walking from the closing node to k: joins whose far node is taken first, minus joins whose near node is taken first), all 256.
P4. The eight join vectors (the marks' vector cut at the join, one side) are at right angles to one another, with squares the product of the two marks at the join; T is half their signed sum; so T.T = (sum over joins of products of marks)/4 = 120/4 = 30.
P5. Forces' five: a = e5(1,1,1,-3/2,-3/2) + e4(0,0,0,-3/2,3/2) + e2(1,1,-2,0,0) + e1(1,-1,0,0,0), e = +1 or -1 by join (4-5: 4 first; 4-2: 4 first; 3-4: 3 first; 1-3: 1 first). Room's five: b = (1/2)[g6(4,-1,-1,-1,-1) + g7(0,3,-1,-1,-1) + g8(0,0,2,-1,-1) + g0(0,0,0,1,-1)] with signs by joins 5-6, 6-7, 7-8, 0-8 (sign convention to be read off the run).
P6. Out from the hub: the forces' part is minus the put-in charge's direction (3Q) plus a colour ladder; the member's own number is linear: -3Q + a colour rung + 2x, x = 0 for the ten two-slot members, 1 for the five four-slot, -1 for nu^c.
P7. The arms' turn of CRY-063 is storey 3's own turn (order 6) beside the turn of nodes 5 to 8 (order 5). Leaving one node k out of the eight (tower order), the turn has orders: k=4: 30, 5: 20, 6: 24, 7: 12, 8: 18. Guess: no exact tie of the day's vector to the turn of 24 or to storey 7's 18.
P8. Under the out-from-the-hub day neither a copy nor a colour is a set that moves together.

## Results (all computed exactly; `sims/run1389/results.json`; run: `.venv/bin/python sims/run1389/run.py`)
The laid-out version is `notes/nuts/what-the-day-is.md`.
- P1 held: the nine-turn's E8 part has order exactly 30 in all 256 orientations; the first power of the nine-turn that is a pure shift is the thirtieth, in all 256; the fixed vectors of the E8 part are exactly the multiples of T, in all 256.
- P2, P3, P4 held, 256 of 256 each. The eight join vectors are at right angles; their squares are 8, 24, 18, 30, 20, 12, 6, 2 (the products of the two marks at the join); a quarter of their sum is 30. Sum of the squares of the nine marks: 120.
- P5 held, 256 of 256, forces and room (room sign: g0 = +1 when the closing node is taken before node 8 goes with (0,0,0,-1,1)).
- The joins are named directions: join 4-5's vector is the hypercharge direction (2,2,2,-3,-3) itself; join 4-2's is minus three times the weak root; join 1-3's is twice node 1's root; join 3-4's is twice colour's second direction (1,1,-2,0,0); the four room-side joins are blind to all of storey 4 and peel the room's five one place at a time.
- P6 held: out from the hub, T = (3,6,8,15,10,6,3,1) = half of mark times (5 less the distance from the hub), node by node; its forces' part is minus the 3Q direction plus a colour part reading (-2,0,2,0,0); the frames of every one of the 240 roots are -3Q plus the colour rung plus the room rung; the member's own number is -3Q + colour rung + 2x for all sixteen (x = 0, 1, -1 for two-slot, four-slot, no-slot members); x is NOT a combination of charge, hypercharge and the weak label (rank test).
- P7 held: the tower-order turn with the hub's mirror left out equals the arms' turn, equals storey 3's turn beside the turn of nodes 5 to 8, order 30, fixes h and only its line. Leave-one-out orders for nodes 1 to 8: 12, 8, 14, 30, 20, 24, 12, 18; lcm over nodes 4 to 8: 360; over all eight: 2520. Eight of the nine mirrors (one left out): orders 30, 14, 9, 8, 6, 5, 8, 12, 18 for the closing node, then nodes 1 to 8; lcm 2520. No tie found between the day's vector and the turn of 24 or storey 7's turn: the day's vector (tower order and out from the hub) lies on full rings of 24 and of 18 under them. Two orientations of 256 have the eight-node turn equal to storey 8's own turn (the tower's seven joins; the closing join free); 128 distinct eight-node turns.
- P8 held: a copy spreads over ten neighbouring frame counts; the three colours of one quark are two frames apart. New, not predicted: every set of roots with one frame count other than nought is one piece when roots are joined whose difference is a root at rest; the 28 roots at rest fall into pieces of 2, 6 and 20 roots (ranks 1, 2, 4).
- T = (own turn)^(10-m) h and hub level 6m - 15 rechecked, 256 of 256. h, turn^10 h, turn^20 h add to nought for every orientation's own turn; T or minus T is one of the corners for 16 of the 256.

## Slips and failed predictions
- The script was executed three times. First: it stopped at a formatting line near the end (a list of tuples passed to the fraction printer); that line was removed. Second: it ran through, but the line coding the hand formula of P5 for the forces' five had the signs of two terms mistyped (it gave 0 of 256); the general check beside it (the half signed sum of the join vectors' own readings) gave 256 of 256 and its printed join readings are exactly P5 as written above; the line was corrected to P5 as written and gives 256 of 256. Third: the pieces of the 28 roots at rest and the classes that travel together were added after seeing the first tables. No number in the note comes from an earlier execution that the last one does not reproduce.
- No prediction failed. P7's guess (no tie to 24 or 18) is a statement about what was tried: ring lengths of the day's vector under the turn of 24, storey 5's, 6's, 7's turns, and the list of pairings along the turn of 24. Not tried: other words in the mirrors, the web one level up.
- "Leave node 1 out" is flagged as "storey below beside the rest" only because there is no storey below node 1; nodes 2 and 3 left out do not split that way.

## Limits
One round. The closed form's shape for the pairing (P2) was taken from textbook memory and an argument by hand (in the note); its overall factor (one) is computed, not derived. T = turn^(10-m) h is computed, not derived. The 256 are the orientations of the nine-node diagram; that an order of the nine mirrors matters only through its orientation was checked on 300 random orders in run 1387, not here. No Lean. Not read hostile.

## What it is and is not
A closed form for the day's vector, checked on all 256, with what it makes plain; the day in named directions; the clocks set side by side; the frame table for the out-from-the-hub day. It does not say that the machine's step is the nine-turn, nor which order the machine uses.
