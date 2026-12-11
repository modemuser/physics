# Run 1403: the web (E10) standing still, by shape

28 Nov. Part of the atlas of the stack and the web (wave rules: clean crystal only, one round, no Lean).
Note: `notes/atlas-stack-web/the-web.md`; data: `notes/atlas-stack-web/the-web.json`.

## Searched first
`scripts/registry.py find web level` and `scripts/seen.py "level two" "light line" bowl`. On the clean
crystal: CRY-241 (`Physics/Stack/PlaceIsARoot.lean`: one root at level one for each whole vector of E8,
frame = half the square less one; two places pair to 2 - d/2) and `Physics/Billiard/Ten` (the ten-node form).
Nothing on the clean crystal counts level two or beyond, kinds of vectors, or light lines.
Names `sims/run1403` and `notes/atlas-stack-web/the-web.*` were free.

## What is tested, and why
Nothing is tested as a theory: this run counts what is in the ten-node lattice, on the tower's nodes
(`tower/e8.py` for E8's table; the ten-node table of `Physics/Billiard/Ten`, typed in and checked against it).

## Predictions (written before the first run)
- P1. A vector (x, level L, frame n) has square (x,x) - 2 L n. So the roots at level L are the x with
  half-square = 1 mod L, at frame (half-square - 1)/L. Level 2: exactly the x of odd half-square;
  counts by frame 240, 6720, 30240. Level 3: half-square 1, 4, 7: 240, 17520, 82560.
- P2. Under the shifts, level L falls into families, one for each class of E8 modulo L with half-square
  1 mod L: 1 at level 1, 120 at level 2, 2160 at level 3.
- P3. The ten mirrors, walked from the ten nodes, reach every vector of square two in the box
  |level|, |frame| <= 2 (93842 of them).
- P4. A level-two root at frame nought is the sum of two places in 28 ways.
- P5. Every small vector is a sum of two roots; an inside vector in finitely many ways
  (240 pairs for (0, 1, 1)); a beside or nought vector in endlessly many.
- P6. Seen from the tenth node's root, the roots at level m that pair with it to p number
  r(1 + m(m - p)) (r = E8's count by half-square); so a pairing of 3 shows first at level 3,
  and pairings below -2 at level 1 already.
- P7. E8's counts by half-square 0..7 are 1, 240, 2160, 6720, 17520, 30240, 60480, 82560 (textbook).

## Results (one round, ten seconds; `results.json`)
- P1 held: level L holds the E8 parts of half-square 1 mod L at frame (half-square - 1)/L. Level 2: 240, 6720, 30240.
- P2 held: families under the shifts 1, 120, 2160 (and 15360, 78000 at levels 4, 5). Not predicted: level 3 is
  240 families holding a root of E8 plus 1920 holding none.
- P3 held: the ten mirrors reach all 93842 square-two vectors with |level|, |frame| <= 2, cell by cell
  (walk allowed out to |level|, |frame| <= 3 and level x frame <= 4; 164882 vectors walked).
- P4 held: a level-two root is the sum of two places in 28 ways (frames 0, 1, 2).
- P5 held: every vector tried (E8 part of half-square 0..3, level and frame -2..2) is a sum of two roots;
  (0,1,1) in 240 pairs (480 ordered); (0,1,n) in 240 pairs for n = 1..4; (0,2,2) 1320; (0,3,3) 6960.
- P6 held (checked by listing where the E8 part has half-square <= 7): pairing 3 first at level 3 (240).
- P7 held (listed to half-square 7).
- A level-three root is a place plus a level-two root in 56 ways (240-kind) or 36 ways (1920-kind).
- The form in the coordinates, (x,y) - (L n' + L' n), checked on 2000 random pairs; ten-node table equals Lean's.

## What is computed, by hand, textbook
Computed: all counts above. By hand (not run): the sum and difference squares 4 +- 2p; straight lines of
roots are light lines; frame/level = half-square of the tilt - 1/level^2; the "how far from a root" number.
Textbook, used beyond the computed range: 240 sigma_3; every square-two vector is a root; one kind for
each square and divisor.

## Slips
- The first table of inside vectors printed ordered pairs; the note gives unordered pairs.
- run.py carries a dead loop (`prim`) and a None field in `light_steps_through_tenth_root`; harmless, left.
- The frame-across-neighbours row for half-square 4 used a vector that is twice a root; left out of the note.

## Limits
One round. E8 parts listed to half-square 7 only; beyond that the textbook count is used. The 28 at frames
1 and 2 was searched in that range. Growth limit not reached. No Lean. Nothing here is a record on the map.
