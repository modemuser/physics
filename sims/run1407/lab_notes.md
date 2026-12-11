# Run 1407: the inside vectors, by name (atlas of the stack and the web)

28 Nov. Wave rules: clean crystal only (`tower/`, `Physics/Storeys/` to read, `notes/ATLAS.md`, the new
map's records), one round, exact whole numbers, no Lean. Note: `notes/atlas-stack-web/inside-vectors.md`;
data: `notes/atlas-stack-web/inside-vectors.json`.

## Searched first
`scripts/registry.py find inside vector`, `find negative square level frame`; `scripts/seen.py inside
vector`, `seen.py light line composite proton`. On the clean crystal: CRY-264 (the web standing still:
three kinds of vector; inside vectors counted by level times frame, not sorted into kinds; a few counts
of pairs of roots), CRY-265 (the day on a level), CRY-243 (composites as whole vectors of E8 with a root
wherever level times frame is half the square less one), CRY-240 (what a pair costs), CRY-233, CRY-237
(our picture: "Charge 2 lives in the web means that atoms must live in the web"). Nothing sorts the
inside vectors by kind or by name, and nothing places the named composites as beside, light or inside.
The other hits are the old map's and are not used. Names `sims/run1407` and
`notes/atlas-stack-web/inside-vectors.*` were free (`ls`).

## What is drawn, and why
The web has vectors of square below nought ("inside"); the stack has none. This run lists the small ones,
says what sums of roots they are, puts the atlas's names on the roots they are made of, and follows them
under the nine mirrors and a day. Nothing is tested as a theory and nothing is argued to be a body.

## Put in
E8 and the tower's node order; the closing node ninth, the tenth node on it; coordinates of `Physics/Billiard/Ten`
(E8 part x, level, frame; square = x.x less twice level times frame); a place = a root at level one; the
names and labels of `notes/ATLAS.md` as coded in `tower/standard_model.py` and `tower/charges.py`
(colour, weak, hypercharge in its first reading, the charge, the copy's triple on nodes 6, 7, 8), read
ON THE E8 PART of a web vector, so that they add; the uncut half-steps F then G and the day's vector
T = (1,0,0,3,0,2,0,1) of run 1404.

## Predictions (written before the first run)
- P1. Level one: every inside vector is (x, 1, half-square of x + m), m = 1, 2, ...: the place of x
  lifted m + 1 frames; square -2m. It is a stack root plus a place in exactly 240 ways (one for each
  root of E8), and in no other way a sum of two roots.
- P2. (Stack root alpha at frame k) + (place of y) has square 4 + 2 (alpha.y) - 2k: the square does not
  see the name. Over the 240 places of roots every name sees alpha.y = 2, 1, 0, -1, -2 in numbers
  1, 56, 126, 56, 1.
- P3. Level two: under the shifts the inside vectors of square -2m are 120 kinds for odd m (one for each
  root-with-its-opposite) and 1 + 135 kinds for even m. (0, 2, 2) is two places in 2160 ordered ways.
- P4. As a sum of three roots every inside vector is made in endlessly many ways; the count is finite
  only if all three levels are above nought (three places, at level three).
- P5. Inside vectors of square -2m at (level L, frame n) number r(L n - m), r = E8's count by half-square.
- P6. Under each of the nine mirrors an inside vector keeps its square and level; under a day it moves
  by level times T; none stays put under a day. A level-one inside vector rides a fixed number of frames
  above its place. The smallest, (0, 1, 1), is kept by nine of the ten mirrors (all but the closing node's).
- P7. The roots at right angles to an inside vector are finitely many: 242 for (0, 1, 1), 240 for
  (0, 1, m) with m above 1.
- P8. The proton-shaped triple of one copy (half-square 4) is beside as three stack things, and inside
  only where level times frame is 5 or more.
- P9 (guess). The ten vectors each seen by one node alone: the tenth node's is on the light line (the
  frame step), the other nine are inside; the hub's has the square furthest below nought.
- P10 (guess). The only light-line vectors with no label of any kind are the pure frame steps (0, 0, n)
  and the pure level steps (0, L, 0).
- P11 (guess). Half-step F, which keeps no place, does keep some inside vector at level one.
- P12 (guess). Labels read on the E8 part are not kept by a day off the stack: they drift by level times
  the labels of T.

## Results (one round, fifteen seconds; `results.json`)
- P1 held. 42 level-one inside vectors (m 1 to 3, half-square 0 to 4): each is a stack root plus a place
  in exactly 240 ways and no other pair of roots.
- P2 held. Square = 4 + 2 (alpha.y) - 2k on the ten-node table; every one of the 240 names sees the same
  pairings with the places (1, 56, 126, 56, 1 with the 240; 126, 576, 756, 576, 126 with the 2160). All
  eleven kinds give the same line of squares. The square does not see the name.
- P3 held. Classes modulo 2: 1 + 135 of even half-square, 120 of odd. (0, 2, 2): 1080 pairs of places.
- P4 held as far as drawn: an endless family for (0, 1, 2); three places finite (97200 ordered for (0, 3, 1)).
- P5 held (lists agree with r to half-square 7).
- P6 held. Square and level kept by the nine; the day is x + level T; a level-one inside vector stays a
  fixed number of frames above its place; (0, 1, 1) is `Ten.negVec`, moved by the closing mirror alone.
  No inside vector stays under a day or a double half-step.
- P7 held: 242 for (0, 1, 1), 240 for (0, 1, 2) and (0, 1, 3).
- P8 held: the proton-shaped triple (half-square 4) is beside as stack things, a root at (1, 3) and (3, 1),
  light at (1, 4) and (2, 2), inside from level times frame 5.
- P9 held: node-alone vectors at level = frame = 2, 3, 4, 6, 5, 4, 3, 2, 1, squares -4, -10, -18, -42,
  -30, -20, -12, -6, -2; the tenth's is the frame step.
- P10: held by hand only (the eight labels are independent); the run's count is a tautology.
- P11 FAILED: half-step F keeps no vector of level one at all (parity); it keeps inside vectors at even
  levels, for example (minus the top root, 2, 1).
- P12 held: T reads charge -4, colour (2, -4), weak -3/2, hypercharge -5/2; the vector that read as an
  electron reads charge -5 a day later.
- Not predicted: one square holds several kinds, told apart by pairs of roots and roots at right angles
  ((240, 240) and (336, 144) at -4; (456, 132) at -6; (624, 112) and twice the smallest at -8; (869, 128)
  at -10); every square -2 vector tried is (240, 242) at every level; (0, 1, 6) and (0, 2, 3) agree on both
  counts and differ in the roots pairing to plus one (240 against 1); the proton-shaped triple with its
  electron has no colour, charge, weak or hypercharge.

## Slips
- The first run stopped at an assertion: my bound on the levels (a box, not the true region) asked for E8
  vectors beyond half-square 7. Added the cut "no y pairs with x beyond what the lengths allow" and, for
  splits, counting the partner root where the first is too long. No overflow left.
- After the first tables I added: roots pairing to plus one, an explicit vector kept by F, a check on the
  closing mirror, and the writing of the note's json. Reruns of the same round; no earlier number changed.
- I first wrote that the closing mirror keeps (0, 2, 1). It does not (checked); it keeps (x, L, n) with
  x paired with the top root equal to minus L.
- The box search for explicit kept vectors found none; the examples are from direct checks.
- Roots pairing to plus one: blank for four rows (the list of E8 is too short there).

## Limits
One round, not read hostile. Names and labels are the atlas's, read on the E8 part (a put-in). Only the
uncut step with F first. Kinds under all ten mirrors are not sorted beyond the counts above. Nothing here
says an inside vector is a body or is there in the machine. `run.py` also writes
`notes/atlas-stack-web/inside-vectors.json`.
