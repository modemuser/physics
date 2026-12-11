# run 1411: a read-off: the quantum side on the three parts (the frame, the stack, the web) (28 Nov)

An atlas run of the wave "the atlas of the stack and the web". A read-off, not a hunt. Exact Python with
`tower/` (whole numbers and fractions; sympy for the three turning parts). One round. No Lean.
From the clean crystal only: `tower/e8.py`, `tower/stack.py`, the three atlas sheets
(`notes/atlas-stack-web/the-stack.md`, `the-web.md`, `what-moves.md`), CRY-241, 257 to 260, 262 to 265.
Nothing of the old map's work on Born, Heisenberg, Schrödinger, Dirac, Bell, Pauli or spin is used.

## Searched first
`scripts/registry.py find` with "Heisenberg shifts commute", "phase wave pairing", "spin two turns opposite",
"share square Born"; `scripts/seen.py shifts commute level`, `seen.py two turns opposite ring`.
On the new map (crystal records): nothing on whether the shifts commute, nothing on the pairing as a
count of a wave, nothing on a thing coming back as its opposite beyond CRY-257's one line ("it stands as
its own opposite at one odd half-step"), nothing on shares as squares. Near: CRY-049 (two mirrors a frame
apart are a shift), CRY-241 (the shift by x; two places pair to 2 less half the squared distance),
CRY-260 ("one thing a place" is built in; a sign has nothing to be written on), CRY-262 (a member spends
half its half-steps as a mirror member), CRY-265 (the three kept radii). `ls sims/run1411`: free;
`notes/atlas-stack-web/quantum-read-off.*`: free.

## Put in
- E8 and the tower's node order; the closing node as the ninth, the tenth hanging on it.
- Coordinates as `Ten.lean` / `tower/stack.py`: (E8 part x, level, frame); the form is x squared less twice
  level times frame. A place is a root at level one.
- The shift by a whole vector u of E8 (CRY-241): (x, L, n) goes to (x + L u, L, n + x.u + L u.u/2).
- For what moves: the step is the nine mirrors as two half-steps, F (closing node, 7, 5, 2, 3) first, then
  G (8, 6, 4, 1); the day's vector T = (1,0,0,3,0,2,0,1). For one table: the tower's numbering as the turn.
- Readings laid beside the tables (momentum, position, phase, spin, share): the names are humanity's and
  are only laid beside; none is put into a computation.

## Tested, and why
Seven read-offs asked for in the brief: whole counts against ratios; the pairing as the count of a wave;
what fails to commute; a thing and its opposite under the turn; the shares the atlas has; the same place
twice; the split in three columns.

## Predictions (written before the first run)
P1. The smallest change of tilt (E8 part over level) between two roots of level L has square 2 / L squared
    (one lattice step over the level); frame over level changes by at least 1 / L, and that is reached.
    Above level one no root has a whole tilt. Tilts of square at most 2: 241, 6960, 100320, 739680 at
    levels 1 to 4.
P2. A stack thing (a, frame m) pairs with any web vector (x, L, n) to a.x less L m: straight in x.
    A root of level L' with E8 part y pairs with the place x to L' + 1/L' less (L'/2) times the squared
    distance from x to the tilt y / L': not straight, a bowl.
P3. The shifts commute exactly: shift by u then v is the shift by u + v, in either order; the difference of
    the two orders is nought, not a frame step. A shift commutes with adding a pure frame step. A shift and
    the mirror in a stack root a do not commute: the difference is a shift by (a.u) times a. The double
    half-step carries the shift by u to the shift by W u. The tenth mirror and a shift do not commute, and
    not by a shift.
P4. Under double half-steps no moving thing ever stands as its own opposite; under half-steps each moving
    thing does at exactly one odd half-step of its round of 2n. A guess: that half-step is n (the middle
    of the round) when n is odd, so that for those the root-with-its-opposite is back after n and the thing
    after 2n; for even n there is no such doubling.
P5. For every thing, (frames a day) squared over 60 and the three squared radii over 2 are four shares
    that add to one. Over the 120 root-with-opposite pairs, (pairing) squared over 60 adds to one:
    1/15 for its own, 1/60 for each of 56, nought for 63. No count share of the 240 (1, 56, 126) is a square.
P6. Twice a place is a vector of square 8 at level two: beside, not a root, not on the light line, not
    inside. The sum of two places at squared distance d is (d/2 less 3) away from a root in the web's own
    whole number: minus 3 for the same place twice, nought (a root) at d = 6. Twice a place is a sum of two
    places in one way only.

## Results (three runs, 28 seconds each; `results.json`; tables for a page in `notes/atlas-stack-web/quantum-read-off.json`)
Computed exactly unless said "by hand" or "textbook". Nothing is proven here; nothing is adopted.
- P1 held. Least change of tilt at level L: one step of E8's net over L (squared 2 / L^2), by hand, with the
  240 (root, L, 0) checked to be roots at levels 1 to 3. Frame over level in steps of 1 / L. No root with a
  whole tilt above level one (by hand; none among 26641 vectors at levels 2, 3). Tilts of square at most 2:
  241, 6960, 100320, 739680, 3815520 at levels 1 to 5 (formula beyond what was listed).
- P2 held. Stack thing (a, m) against (x, L, n): a.x - L m, all samples. Level-L' root against a place:
  L' + 1/L' - (L'/2)|x - tilt|^2 (levels 1 to 3). In time (both carried by days of the nine): E8 part
  a.x + d f, frame part m + d f, pairing kept, f = a.T.
- P3 held. Shifts commute and add; cross term level * (u.w) in both orders; a shift keeps the frame step and
  commutes with adding it; shift then mirror in (a, m) against the other order: a shift by (a.u) a; the
  shift by a root is the mirror at frame 0 then at frame 1 (not the other order); F, G and the double carry
  the shift by u to the shift by their E8 part of u; the day is the shift by T on all samples. Tenth mirror
  against a shift: levels change; their commutator sends the frame step to a vector at level 1, frame 1.
- P4: held in part, FAILED in the guess. All 212 moving things stand as their own opposite exactly once in a
  round of 2n half-steps, at an odd half-step; never at a whole double half-step. The guess "at the middle
  when n is odd" failed: 8 of 212; the half-step is spread evenly over a ring's things. Not predicted:
  fifteen double half-steps are the mirror in the root of the one pair that W turns over (126 kept, 112
  moved, 2 turned over). Tower numbering: at whole turns only the ring of 2; at single mirrors 56 things.
  All ten, 60 half-steps: 68 of 240 and 16 of 241 places once, at an odd half-step.
- P5 held. Four shares (f^2/60, r2^2/2, r3^2/2, r5^2/2) add to one for all 240; over the 120 pairs
  (pairing)^2/60 adds to one. No count share of the 240 is a square. Not predicted: the sum over a day of
  the squared frame steps is 2 s_day + 30 s_2 + 20 s_3 + 12 s_5 for all 240.
- P6 held. Twice a place: square 8, level two, how-far number -3; sum of two places at squared distance d:
  number d/2 - 3; ways (pairs) 1, 1, 8, 28, 64 at d = 0, 2, 4, 6, 8 (one example each).

## Slips
- Run 1: the example row used a root at right angles to the top root (all noughts). Changed; run 2 also
  added the half-day check and the table of which half-step. Run 3 added the squared frame steps.
- The plain count of frame-changing half-steps (16 at one frame a day) is not the mix of shares; the sum of
  squares (19) is. Said so in the note.

## Limits
One round, not read hostile. The uncut run, F first; one table on the tower's numbering. Sample-based checks
(108 vectors, levels -2 to 3; seven shift vectors) for the statements that also follow by hand. Names of
physics are laid beside the tables only. Nothing from the old map. No registry record written (the brief
gives this explorer the note, the json and this folder only).
