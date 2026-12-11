# run 1405: the first read-off: motion (28 Nov)

A read-off of the atlas of the stack and the web (`notes/atlas-stack-web/`), not a hunt. Exact Python with
`tower/` (whole numbers and fractions). One round. No Lean. From the clean crystal only.


## Searched first
`scripts/registry.py find` with "special relativity top speed", "light-front mass energy momentum",
"boost rapidity interval", "inside vector mass": no record of the new map (ids CRY) comes up for any of them.
`scripts/seen.py light cone boost` and `seen.py rest mass level frame`: the hits are on the old map (EIN-127,
EIN-131, EIN-125, BOT-068 and others: boosts and the two light parts of a count; not read, not used, by the
wave's rule) and, on the new map, CRY-240, CRY-243 (composites as web vectors), CRY-053 (the day is a shift),
CRY-241, CRY-263, CRY-264, CRY-265 (read in full, with the three atlas notes). Nothing on the new map reads
motion off the web. `ls sims/run1405`: free. The two output names in `notes/atlas-stack-web/`: free.

## Put in
- The atlas's coordinates: a web vector is (x, level, frame), x a whole vector of E8; the form is x squared
  less twice level times frame; the ninth node is the closing node, the tenth hangs on it.
- A shift by a whole vector u of E8 (CRY-241's T): (x, L, n) to (x + L u, L, n + x.u + L u.u/2).
- For "speed" a reading is needed and is put in: an observer is an inside vector t; the time part of a
  vector P for t is minus (P paired with t) over the root of minus t squared; the rest of P is its space
  part; speed is space part over time part. First observer: (0, 1, 1), the smallest inside vector.
- Names tried, not adopted: frame as light-front energy, level as the light-front "mass-like" momentum,
  x as momentum across, minus the form as mass squared.
- Textbook as a guide only: the light-front form of the energy law; the three kinds of pair of mirrors
  (turn, shift, boost); orbits of vectors under the mirrors found by walking a vector into the corner
  where it pairs to nought or less with all ten nodes.

## Tested, and why
Whether the shapes the atlas already has are special relativity's pieces, exactly, on its own numbers.

## Predictions (written before the first run)
P1. With M2 = minus the form: frame = (x.x + M2) / (2 level) for every vector with level not nought, and
    (level + frame) squared = 2 x.x + (level - frame) squared + 2 M2. Identities; they hold. A root has
    M2 = -2, a light-line vector 0, an inside vector 2, 4, 6, ...
P2. The shift formula keeps the form, T_u T_w = T_(u+w), and for u a root the shift is two mirrors in stack
    roots a frame apart (pairing 2). The day of what-moves is the shift by T exactly.
P3. For the observer (0, 1, 1) the speed squared of P is 1 + 2 form / (level + frame) squared: above one for
    every root, one on the light line, below one inside. Every mirror keeps it (pairings are kept), and no
    mirror takes an inside vector with level + frame above nought to one below.
P4. Of the ten node mirrors exactly one moves the observer (0, 1, 1): the closing node's. The roots at right
    angles to it are 242 (the 240 of frame nought, the tenth node's root and its opposite).
P5. All inside vectors of form -2 are one family under the ten mirrors; form -4 gives two families (a guess
    from textbook counts of nine-dimensional lattices); every primitive light-line vector is in one family.
P6. From rest (0, 1, 1), a shift by u gives time part stretched by exactly 1 + u.u/4: 3/2 for a root. No
    speed that is a fraction comes out of a shift. The least stretch between two bodies of M2 = 2k is
    1 + 1/(2k): there is no slow motion for the smallest body (least speed root 5 over 3).
P7. Two mirrors in roots pairing to p: a turn for |p| < 2, a shift for |p| = 2, a pure boost for |p| > 2 with
    stretch (p.p - 2)/2 (7/2 at 3, 7 at 4). The boost's powers add speeds Einstein's way exactly; the shifts
    add tilts Galileo's way but the speeds they give do not add either way. The stack alone (pairings -2..2)
    has no boost.
P8. The tilt x / level has no largest value; the speed has: tilt is not speed.
P9. Seen from one root, the roots light-like apart (pairing 2, not the same root) exist in the web and in the
    stack (the same root at another frame); time-like apart (pairing above 2) only in the web. Two places are
    never time-like or light-like apart.

## Results (run 24 seconds; `results.json`; the note is `notes/atlas-stack-web/motion-read-off.md`)
- P1 held: both identities on 3000 random vectors. P2 held: the shift keeps the form, shifts add, a root's
  shift is the mirrors in that root at frame nought then frame minus one (shift by its opposite; pairing of
  the two mirror roots 2); the day is the shift by T (T squared 30).
- P3 held: speed squared for (0,1,1) is 1 + 2 form / (level + frame)^2; kept under words of twelve mirrors
  on 400 pairs; the forward half of the cone is kept. Roots: 5, 2, 13/9, 5/4, 29/25, 10/9 at level + frame 1..6.
- P4 held: only the closing node's mirror moves (0,1,1), to (minus the top root, 1, 2); 242 roots at right angles.
- P5 held: light line, one family (191282 walked); form -2 one family (301921); form -4 two (114242 and
  36720); also form -6 two (53282, 13680) and form -8 two (18242, 4320) besides (0,2,2). Corner vectors:
  (0,1,k), and (x of square 4, 2, 2), (a root, 2, 2), (x of square 4, 2, 3).
- P6 held: stretch from rest 1 + u.u/4 (3/2, 2, 5/2, 3); least stretch 1 + 1/M2 (3/2, 5/4, 7/6, 9/8; at
  480, 241, 240, 240 bodies). For M2 = 4 the least speed is 3/5 exactly (not predicted).
- P7 held: pairing 0 and -1 turns (order 2, 3); pairing 2 a shift ((move - 1)^3 = 0); pairing -3 a boost,
  stretch 7/2, 47/2, 161, 2207/2, body (0,1,1) to (level, frame) (2,5), (13,34), (89,233), (610,1597);
  pairing -4 a boost, stretch 7, 97, 1351, 18817. Einstein's adding exact for the boosts, not for two shifts.
- P8 held (by hand, with the table of places: tilt squared 2(frame+1) grows, speed squared falls to 1).
- P9 held. From a stack root, time-like roots: 56 at (1,2), 577 at (1,3), 1638 at (2,2), 7672 at (2,3).
- Bodies as sums of two roots: 240 pairs for each (0,1,k); 336, 456, 624 for the second families; roots at
  right angles 242, 240, 144, 240, 132, 240, 112.
- The day on the smallest body: (T, 1, 16), stretch 17/2, speed squared 285/289.

## What is computed, by hand, textbook
Computed: all of the above. By hand: speed 1 exactly on the cone for every observer; the stretch
(M2 + h)/M2 for (0,1,k) and the right triangles; no fraction speed from a two-mirror boost; M2 of a sum.
Textbook, as a guide: the light-front form; turn, shift, boost by the pairing; walking to the corner.

## Slips
- The first run stopped at an assert of mine that looked up E8 parts beyond half-square 7; mended, rerun;
  nothing computed changed.
- Section I (roots at right angles to each body; node mirrors that move it) and the writing of the note's
  data file were added after the first full pass; third and last run.
- `kind_of_gap` carries a dead branch; harmless, left.
- P6's wording covered only the smallest body; for heavier bodies shifts do give fraction speeds.

## Limits
One round, not read hostile. Families were looked for in the box level, frame >= 0, level x frame <= 7,
forms 0 to -8 only; a family with no member in the box is missed. "No vector with E8 part nought" for the
second families is within that box. Boosts from two mirrors only. No Lean. Nothing here is a record on the
map, and nothing was written outside the two note files and this folder.
