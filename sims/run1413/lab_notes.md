# Run 1413: the diagram with eleven nodes (atlas sheet, one node on from the web)

28 Nov 2026. Part of the atlas of the stack and the web. Exact whole numbers and fractions, one round.
From the clean crystal only: `tower/e8.py`, the ten-node table of `Physics/Billiard/Ten` (typed in as in run 1403).

## Searched first

`scripts/registry.py find` and `scripts/seen.py`, twice with different words (eleven nodes, determinant
nine minus n; one more node class of two dual lattice). See the note for what was found. Nothing on
eleven nodes exists on the new map before this run (expected; the brief says so).

## What is put in

- E8, the tower's order of its eight nodes; ninth node on node 8; tenth on the ninth; ELEVENTH ON THE
  TENTH ONLY (a chain). Textbook: this is the diagram called E11.
- Coordinates of the web as in run 1403 (level = number on the tenth node, frame = number on the ninth
  less level, E8 part = first eight less (ninth) times the top root).
- "Real roots" = the vectors the eleven mirrors make from the eleven node roots (walking, or the exact
  height reduction below). "Thing" = a vector of square two.

## Predictions (written before the first run)

- P1. Determinants of the first n nodes: 1, 0, -1, -2 for n = 8, 9, 10, 11 (9 minus n). The form of
  eleven nodes has ten plus signs and one minus.
- P2. The web vector omega that pairs to 1 with the tenth node's root and 0 with the other nine is
  (0, 0, -1): the pure frame step backwards (level nought, frame minus one). Its square is 0, so
  v = (eleventh root) + omega has square 2 and is at right angles to all ten web nodes. The eleventh
  node's own root is then (y, k) = ((0, 0, 1), 1): the pure frame step beside v. The lattice is the web
  plus Z v exactly, square = (square of y) + 2 k squared.
- P3. Square-two vectors: at k the web part has square 2 - 2k^2; m = k^2 - 1; counts r(1 + L f - k^2)
  at (level, frame) = (L, f), r = E8's count of whole vectors of a given half-square.
- P4. The eleventh mirror acts as k -> L - k and frame -> frame + L - 2k (E8 part and level kept).
  The eleventh fundamental weight is v/2, square 1/2.
- P5 (the risky one). NOT every square-two vector is a real root. In particular v itself (y = 0, k = 1)
  is NOT reached: omega has only non-positive numbers on the nodes and the eleventh node's root has a
  plus, so v has mixed signs. Guess: k = 0 all reached (as run 1403); at k = +-1 only some of the
  light-line vectors (those the mixed-sign test lets through); k = +-2 some, not all. Reflection in v
  (k to -k with y kept) is then NOT a move the mirrors make.
- P6. Leaving out node 11 gives the web; leaving out node 10 gives the stack plus a lone node (determinant
  0); leaving out any of nodes 1 to 9 gives a finite diagram or a finite diagram plus the chain of nodes
  after it (finite or with the tail): E8 plus A2 for node 9.

## Tested

(see run.py; results.json). Reduction test: a vector of square two is a real root iff its numbers on the
eleven nodes all have one sign and repeatedly mirroring in a node where it pairs above nought ends at a
node root without a mixed sign on the way (textbook Kac-Moody fact; exact, no box needed).

## Searched (done)

`registry.py find` (eleven nodes determinant; dual lattice class of two) and `seen.py` (E11 eleventh node;
discriminant half spinor). Found: CRY-273 (a lead, same evening: determinant 9 less n; says this sheet tests
"light and bodies single, each with its double"), MAT-131 (storeys' determinants, textbook), CRY-035 (the
ten-node form, proven). Nothing on eleven nodes drawn before.

## Results (run.py, results.json; full run about 8 minutes, the box and E8 walk dominate)

- P1 held: determinants 1, 0, -1, -2; signature of the eleven-node form: ten plus, one minus.
- P2 held: omega = (0, 0, -1) with numbers -2,-3,-4,-6,-5,-4,-3,-2,-1,0 on the ten nodes; v has square 2 and
  pairs to nought with the ten web nodes; the eleventh node's root is ((0,0,1), 1). The form is
  square(y) + 2 k^2 (3000 random pairs).
- P3 held: direct count equals r(1 + L f - k^2) in every cell of the box (level, frame, k in -3..3).
- P4 held: k -> level - k, frame -> frame + level - 2k (2000 random vectors); eleventh weight = v/2, square 1/2.
- P5 held, sharper: reached exactly half at k = +-1, +-2, +-3 in the box (337,682; 74,160; 240 each sign), all
  at k = 0 (1,039,442). v not reached. k=+1: forward primitive light-line vectors + the two pure steps; the
  other side (opposites), multiples and v not. k=+-2: only the level-two kind; the level-one kind (orbit of
  (0,1,3)) never reached (cells (1,f), (f,1), and 240 at (3,4), 240 at (4,3)). Walk of the mirrors in the
  box agrees with the exact reduction test.
- The short rule (level and frame at least k, not a multiple) fits 4,234,854 vectors up to half-square 8,
  FAILS at half-square 9 (480 vectors, k=2): a summary only, not a rule.
- Reflection k -> -k in v is not made by the mirrors: image of the eleventh root has mixed signs.
- P6 held: leaving out node 11 gives the web, node 10 the stack plus a lone node, node 9 E8 plus a pair,
  all others finite (D10, A10, A1+A9, A2+A1+A7, A4+A6, D5+A5, E6+A4, E7+A3 by counts).

## Slips and limits

- My first rule test stopped at half-square 8 and looked exact; the kind argument (shifts change the frame
  but keep reached-ness) predicted the failure, and h = 9 confirmed it.
- run.py has a few dead loops left from drafting (harmless).
- The two kinds at k = 2 are named by the atlas's counts and shift classes, not recomputed here.
- Not read by a hostile reader. No Lean.
