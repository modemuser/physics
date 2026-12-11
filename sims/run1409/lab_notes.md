# Run 1409: round a place (a read-off of the atlas of the stack and the web)

28 Nov 2026. Part of the atlas wave. One round, exact whole numbers and fractions, seconds.
From the clean crystal only: `tower/e8.py`, the coordinates of `Physics/Billiard/Ten.lean` as typed in
run 1403, and the atlas's three sheets (`notes/atlas-stack-web/the-stack.md`, `the-web.md`,
`what-moves.md`; CRY-263, CRY-264, CRY-265, CRY-241). Nothing of the old map's gravity is used.

## Searched first

- `scripts/registry.py find bowl place pairing` and `find clock slowed inside vector`; `scripts/seen.py
  bowl place clock` and `seen.py inside vector body field distance`.
- Found on the new map: CRY-241 (a place is a root one level up; two places pair to 2 less half the square
  of their difference), CRY-264 (the bowl; pairings fall in a straight line with squared distance; "nothing
  like one over the distance was seen"), CRY-265 (a thing seen from a place: the pairing is an E8 part less
  a frame part; the day moves every place by T), CRY-263 (the form on the stack cannot see a frame gap).
- Found and NOT used (old map, archived; the brief forbids them): CRY-208, CRY-211 (fields on day sums,
  now in `registry/results/rebase.jsonl`), the old ropes' records on clocks and pulls.
- New here: the meeting frame of a thing with a place as a function of the place; the pair of places as a
  thing of the stack and of level two; one inside vector and its pairings by distance; level one beside
  level two for one pair; what the tenth mirror does to a tilt. Names free: `sims/run1409`,
  `notes/atlas-stack-web/round-a-place.*` (checked with ls).

## What is tested, and why

A read-off for the names of gravity (Newton's law, the slowed clock, Schwarzschild, Einstein's equations):
what a place does to the things round it, on the atlas's own numbers. Five drawings (the brief's).

## Predictions (written before the first run; P1 to P5 are two lines of algebra from the form, P6 to P8 guesses)

- P1. A thing (root a, frame m) pairs with the place of x to (a paired with x) less m. It meets the place
  exactly at frame 1 + (a paired with x): a straight line in x, not a half-square. Not "later the further
  out": later on one side of the centre, earlier on the other.
- P2. The difference of two places is a stack vector whose square is the squared distance d alone; the
  gap of frames does not enter. No two different places are light-like apart by their difference. Their
  sum has square 8 less d (light-like at d = 8).
- P3. Every place ticks alike: under a day the E8 part of the pairing of a thing with any place grows by
  the thing's frames a day, the same at every place.
- P4. One inside vector at the centre, (0, 1, q − 1) with q = 2, 3, ...: its pairing with the place at
  squared distance d is 2 − d/2 − q. A straight line in d with a constant taken off. No one over distance.
- P5. A pair of places at squared distance d, taken together, sits (d − 6)/4 frames above the level-two
  bowl: level two differs from level one by constants and by which E8 parts are allowed, with no term of
  higher degree in x.
- P6 (guess). A thing of the stack cannot tell an inside vector from the place it sits at.
- P7 (guess). The one move that is not of second degree is the tenth mirror: on the tilt (E8 part over
  level) of a place it gives a size falling like two over the distance.
- P8 (guess). Round a place the 240 nearest span eight directions, and no three is singled out by counts.

## Results (one round; `run.py`, ten seconds; `results.json`)

- P1 held. Pairing = (a paired with x) less m on 3000 cases; the thing meets the place at frame
  1 + (a paired with x) and the sum is the place of x + a. Each place is met by 240 things; the spread
  of meeting frames by square of x: 0: all at frame 1; 2: 1, 56, 126, 56, 1 (frames −1 to 3);
  4: 14, 64, 84, 64, 14; 6: 2, 27, 54, 74, 54, 27, 2; 8: two kinds; 10: frames −3 to 5.
- P2 held. Difference of two places: level nought, square d, on 4000 pairs; pairing 2 − d/2; sum at
  level two of square 8 − d. A shift changes a pair's frame gap and not d.
- P3 held. Under the day the E8 part of a thing-place pairing grows by the thing's frames a day at every
  place (3000 cases, places to square 14). Added in the second pass: a place's own frame grows by
  15 + (x along T) a day, so two places draw apart by (x − y along T) a day (2000 pairs).
- P4 held. Body (0, 1, q − 1): pairing with a place at squared distance d is 2 − d/2 − q, q = 0 to 4,
  d to 14. Meets 6720, 2160, 240, 1, 0 places for q = 0 to 4.
- P5 held. Two places together sit (d − 6)/4 above the level-two bowl. Bowls in the tilt: remainders
  −1, −1/4, −1/9, −1/16 at levels 1 to 4; third differences along a row nought.
- P6 held. A stack thing pairs alike with a body and with its place; with a root of level L the
  difference is −q L (3000 cases).
- P7 held. The tenth mirror sends the place of x (half-square h) to (x, h − 1, 1): tilt x / (h − 1);
  square of tilt times square of x: 16, 9, 64/9, 25/4, 144/25, 49/9, tending to 4.
- P8 held. 240 nearest, rank 8; ten directions 9 plus 1 minus; the stack's nine 8 plus and one nought.

## Slips

- The first pass lacked the check of a place's own frame under the day and the page's data; added, run
  once more; no other change.
- The column `frame_gaps_seen_in_random_pairs` in `results.json` mixes shells and shows nothing; not used.
- The brief's "a stack root plus the centre place" is a body at the root's place, not at the centre.
- In the note's first draft I wrote that the mirror in a place lifts a thing to "frames past its
  meeting, less one"; it is plus one. Set right before sending.

## Limits

- One round, not read hostile. "By hand" lines are checked on samples, not proven.
- The day is taken from `what-moves.md` (its formula, checked here to keep every pairing); the mirrors of
  the day were not rerun.
- "A body" (an inside vector at level one), "distance" (E8's form between E8 parts) and "tilt" are
  readings put in. Bodies at level two and up, and anything under all ten mirrors, were not drawn.
- Places sampled (up to 3000 a shell) for the spread tables; shells to half-square 7.

## What it says for the names

Newton's law, the slowed clock, Schwarzschild, Einstein's equations: none is on the atlas of the web
standing still or under the nine. What is there: the exact half-square at every level; flat fronts; a
body as a place lifted q frames that takes q off every pairing at every distance; and one move not of
second degree, the tenth mirror, giving a tilt of x over (half-square less one). Note:
`notes/atlas-stack-web/round-a-place.md`.
