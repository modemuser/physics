# Run 1412: the tenth mirror, the two sides, and where an observer stands (atlas sheet)

28 Nov 2026. Part of the atlas of the stack and the web. Exact whole-number counts, one round.
From the clean crystal only: `tower/e8.py`, the ten-node table of `Physics/Billiard/Ten` (typed in, as run 1403).

## Searched first

`scripts/registry.py find` (tenth mirror swap level frame; light direction tilt observer) and
`scripts/seen.py` (tenth mirror second stack; light direction focus tilt). Found on the new map:
CRY-235 (the tilted line: a tilt lives in the web; the focus: roots at right angles to the differences
of the places; one χ for a seven-dimensional sheet), CRY-241 (a place is a root one level up, at right
angles to its moved frame; the tenth mirror exchanges level and frame), CRY-264 (the web standing still:
240 light lines through each place), CRY-265 (the tenth mirror as a hinge). CRY-041 is an old bridge
record (not used). This run redraws the swap and the focus with counts and adds: the nine-node
sub-diagrams, the light directions near the stack's, what is at right angles to each, the pairings
between light directions, where the light lines through a place cross the stack.

## What is put in

- E8, the tower's order of its eight nodes; the closing node ninth (on node 8), the tenth on the ninth.
- Coordinates (x, level, frame) of `Physics/Billiard/Ten`: level = number on the tenth node; frame = number on
  the ninth less the level; x = first eight numbers less (number on the ninth) times the top root.
  Form: x squared less twice level times frame.
- A "light direction": a whole vector of square nought, not a multiple of another, on the stack's side
  (level and frame nought or more). The stack's is d = (0, 0, 1). "Tilt" of two light directions:
  minus their pairing. "Height": level plus frame (minus the pairing with the middle line (0, 1, 1)).
- A "place": a root at level one (CRY-241). Its "light lines": the 240 of CRY-264.

## Predictions (written before the first run)

- P1. Of the ten ways to leave out one node, only leaving out the tenth gives a diagram of the stack's
  kind (determinant nought). The other nine are finite diagrams (determinants 2, 6, 12, 20, 30, 42,
  18, 10, 4 for leaving out nodes 9, 8, 7, 6, 5, 4, 3, 2, 1): no frames. So the brief's "other sets
  of nine that make a stack" are not got by leaving out a node; the second stack's nine are nodes 1 to 8
  with the SUM of the ninth and tenth in the ninth's seat.
- P2. Light directions are of ONE family, not two (textbook for this lattice: what is at right angles
  to a light direction, counted modulo it, is an even lattice of eight directions and determinant one,
  and there is only E8). Every one of height up to 5 is carried to d by the ten mirrors. Counts at
  (level, frame) = (m, g): sum over k dividing both of mu(k) r(m g / k squared).
- P3. For every light direction tried: 240 things at right angles at every step, pairing 1, 56, 126,
  56, 1: a full E8. The "other lattice" of the brief shows only for lines that are not light lines
  (inside lines), where the things at right angles are finite in number.
- P4. Tilt between d and d' is the level of d'. Least tilt not nought is 1, and then the difference is
  a root (a place, when one of the two is d). Among the 240 of height 2: tilts 0, 1, 2, 3, 4 in
  numbers 1, 56, 126, 56, 1.
- P5. The light line through the place of x in direction r crosses the stack at root r (sign to be
  fixed by the run), frame (r paired with x) less 2.
- P6. Things shared by the stack and the stack of a light direction of tilt m: 240 at tilt 1; 112 at
  tilt 2; at tilt 3 my guess is 72 or 78.
- P7. Focus: the nought place with the places of nodes 1 to 7 has exactly one χ as focus; the nought
  place with all 240 nearest has none; two nearest places share 126 roots.

## Tested

One file, `run.py`, ten seconds, whole numbers only. (1) the tenth mirror on 500 random vectors; the
ninth and tenth nodes in coordinates. (2) the ten ways to leave out a node: pieces, determinant, the
number of things the nine mirrors make from the nine nodes, and the corner vector at right angles to
the nine. (3) light directions by (level, frame) up to height 7 (listed up to half-square 6, formula
beyond); all 191,281 of height up to 5 reduced by the ten mirrors; the things at right angles to ten
sample light directions, counted modulo the direction; what the first stack shares with each stack of
height up to 5; ten inside lines. (4) tilts from six light directions to all 35,042 of height up to 4.
(5) the 240 light lines through five places and where they cross the stack; foci of sets of places.

## Results against the predictions

- P1 held. Only leaving out the tenth gives a stack. The others: 242, 132, 84, 60, 50, 50, 74, 90, 144
  things, determinants as predicted.
- P2 held. One family: all 191,281 carried to d (at most 138 mirrors). Counts by height 2, 240, 4320,
  30720, 156000, 518400, 1646400.
- P3 held. Ten of ten sample light directions: 240 at right angles a step, 56 neighbours each, eight
  directions. The brief's second family ("a different lattice") is not there among light directions.
  Inside lines give finite sets (242, 240, 132 seen).
- P4 held. Among the 240 of height 2: tilts 0, 1, 2, 3, 4 in numbers 1, 56, 126, 56, 1.
- P5 held, with the sign: the line through the place of x with step (x + a, 1, ...) crosses the stack at
  root minus a; said by the root r it crosses at: frame (r paired with x) less 2.
- P6 held: 240 at tilt 1, 112 at tilt 2, 78 at tilt 3 (one of my two guesses). Not predicted: tilt 4
  has two kinds, 56 (17280 directions) and 128 (the 240 whose E8 part is twice a root).
- P7 held: the chain gives 240, 126, 60, 30, 20, 12, 6, 2, 0; all 241 nearest places: no focus.
  Not predicted: the one χ of the first seven nodes' places is the top root with its opposite, the
  closing node's own χ.

## Slips

- The first draft of the inside-line count searches levels from minus 6 to 6 and E8 parts up to
  half-square 6 only. The ten lines tabled are small enough (their things sit at levels within 2); a
  far inside line would need a wider search. Not rerun.
- "One focus" in the brief: a focus is never one thing alone; a root and its opposite always come
  together (at frames c less 2 and minus c less 2). Said so in the note.
- One run only; nothing was rerun.

## Limits

One round, no second read. Textbook used as a guide for: the names of the nine-node diagrams; that all
light directions are one family (checked to height 5 only); the count 240 times the sum of cubes of
divisors (checked to half-square 6). Heights 6 and 7 are by formula. No moves in time here: the step
is run 1404's.
