# run1347: the hub as the place where E8's three arms meet (exact counts)

## Searched first
`scripts/registry.py find hub arms`, `find projector`, `scripts/seen.py projector hub three arms`.
Found: BOT-209, BOT-212, BOT-214 (the tower's arm loops; gate nets, parked), BOT-156 (node 4 the only
node with three neighbours), BOT-160/165/173 (hub readings in gates). Physics/E8/Hub (node 4 the only
three-neighbour node, hypercharge), Physics/E8/Roof (marks of theta, `coxeter_fifteen`), Mixed/Stack/Time
(lead: rings with periods 2, 6, 10, joint 30). Nothing on the grading of E8's roots by the hub.

## Tested
Exact counts by closure of the simple roots under the eight mirrors (run.py, own code, integers
only); orders of mirror products on the eight coordinates (numpy integer matrices, run.py);
BFS for a conjugating product of mirrors between two Coxeter elements (conj.py); the part lists
per level (lists.py). Lean in Physics/Tick/HubArms.lean.

## Predicted before (predicted.md, saved before the first run)
Levels -6..6, level 0 = 28 = 2 + 6 + 20, level 1 = 30 = 2 x 3 x 5, arm turns 2, 3, 5 alone and
3, 4, 6 with the hub, arms' product order 30.

## Results (computed)
Level counts -6..6: 5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5 (240). Levels 1..6 are full
products: part sizes (2,3,5), (1,3,10), (2,1,10), (1,3,5), (2,3,1), (1,1,5). Level 0 is not.
Orders: arms alone 2, 3, 5; with hub 3, 4, 6; hub + two arms 5, 7, 8; arms' product 30; hub on
top 30; all eight mirrors in order 30. The conjugating product is s7 s6 s3 (nodes 8, 7, 4).

## Slips / failed predictions
Predicted "level 6 holds 1 root (theta)" as a guess: it holds 5 (theta and four more). The brief's
guess for the top level was an open question; answered.

## Limits
Counts and orders are of this one diagram. E6/E7 comparison (arm numbers against Coxeter numbers)
is by hand only. The exactness (Lean) is in HubArms.lean, see hand-back notes/storeys/hub-arms.json.

## What it is and is not
Exact structure of E8's diagram around node 4. It is not a derivation of any physics and not a
choice of where the projector aims.
