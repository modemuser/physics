# Run 1406: levels two and three of the web, by shape

28 Nov. Part of the atlas of the stack and the web (wave rules: clean crystal only, one round, no Lean).
Note: `notes/atlas-stack-web/levels-two-and-three.md`; data: `notes/atlas-stack-web/levels-two-and-three.json`.

## Searched first
`scripts/registry.py find level two nets`, `find 2160 1920`; `scripts/seen.py level two`,
`seen.py theta half-square modulo`. On the clean crystal: CRY-241 (a place for each whole vector of E8),
CRY-264 (run 1403: level two is 120 nets, level three 2160 = 240 + 1920; a level-two root is two places in
28 ways; 56 against 36 at level three), CRY-265 (run 1404: the nine slide level l by l T a day). Nothing
on the clean crystal draws a net from inside, says how the nets sit to each other, what the second kind
at level three hangs on, or what the count of nets is as a sequence. The other hits are old-map records,
not used. Names `sims/run1406` and `notes/atlas-stack-web/levels-two-and-three.*` were free (`ls`).

## What is tested, and why
Nothing is tested as a theory. The run counts what is at levels two and three of the ten-node lattice, on
the tower's nodes, so that the sheet can draw them. Coordinates as run 1403: (E8 part x, level, frame),
square = (x, x) less twice level times frame. Tilt = x over level.

## Predictions (written before the first run)
- P1. A level-two net holds 2, 56, 252, 688 roots at frames 0, 1, 2, 3 (the level's counts over 120).
- P2. Inside one net no two roots meet: the pairings are 2, -2, -6, -10 only (2 less four times a
  half-square); net neighbours (pairing -2) differ by twice a stack root.
- P3. Two nets are joined by stack roots exactly when their two chi pair to plus or minus one: each net
  to 56 others, 63 at right angles; each level-two root has 112 stack roots leading to another level-two
  root, two into each of the 56 nets. Triangles of three nets: 1120.
- P4. A level-two vector that is q away from a root (q = level x frame - half-square + 1) is a sum of
  two places in as many ordered ways as its class modulo 2 has vectors of half-square q + 3; the two
  places are at squared distance 2q + 6. Roots: 56 ordered (28 pairs). Light vectors: 128 (64 pairs)
  when not twice something, 240 (120 pairs) for twice a light vector of level one.
- P5. For two roots at levels L and M with tilts s and t: pairing = L/M + M/L - L M x half-square of (s - t).
- P6. The count of nets at level L is L^7 times the product over primes p dividing L of (1 - 1/p^4):
  1, 120, 2160, 15360, 78000, 259200, 823200 for L = 1..7.
- P7. A level-three net of the second kind: its nine least vectors add to nought, pair to -1 with each
  other, and their 72 differences are three times a root (textbook guide: an A8). The 1920 nets are 960
  such nines, each with its opposite. The 240 roots split 72 + 84 + 84 by their pairing with the net
  modulo 3.
- P8. The 56 is the 56 ordered ways a root is a sum of two roots. The 36: a guess, 27 + 9.
- P9. Modulo 2: the 120 root classes split the 240 roots 128 even + 112 odd; the 135 other classes split
  them 112 even + 128 odd; and one of the 135 has "the eight copies" (matter, 128) as its odd half. A guess.
- P10. The classes modulo 3 of half-square 2 hold exactly one vector of half-square 2 each (so 2160 nets
  = E8's 2160 vectors of square four is a counting with a reason). A guess.

## Results (one round, thirteen seconds; `results.json`)
- P1 held: a net holds 2, 56, 252, 688 at frames 0 to 3.
- P2 held: inside a net the pairings are 2, -2, -6, -10, ... (998 roots of one net); the 240 net
  neighbours of a lowest root differ from it by twice a root of E8. At level three: 2, -7, -16, -25.
- P3 held: from one net 56 nets joined, 63 at right angles; 112 stack roots from each level-two root,
  two into each of 56 nets, none into its own; 1120 triangles.
- P4 held on fourteen vectors: ordered ways = members of the class of half-square q + 3. Roots 28 pairs,
  light 64 or 120 pairs, inside 126, 224, 1080.
- P5 held on 3000 random pairs of roots at levels 1 to 5; the two-body form of the frame of a sum too.
- P6 held: nets 1, 120, 2160, 15360, 78000, 259200, 823200 for levels 1 to 7, by listing the classes.
- P7 held: 1920 nets of the second kind, each with nine least vectors adding to nought, pairing -1;
  differences three times a root; 960 different sets of 72 roots; roots split 72 + 84 + 84 (first kind
  126 + 57 + 57).
- P8: the 56 held. The 36 is 28 + 8, not 27 + 9: FAILED guess.
- P9 held: root classes 112 odd, the 135 others 128 odd; exactly one class cuts whole kinds and its odd
  half is the eight copies. Its sixteen least are eight axes at right angles.
- P10 held: 2160 classes modulo 3 with one vector of half-square 2 each.
- Not predicted: the places seen from a lowest level-two root number 2, 56, 252, 688 at pairings 2, 1,
  0, -1 (its net's own counts); the 2240 light classes of level three sit on the 1120 triangles; no class
  modulo 3 cuts whole kinds.

## Slips
- Run three times. Second: three small counts added (marked in `run.py`). Third: a label that said a
  table was "complete for the first 5" corrected; that table (pairings from the lowest things to roots of
  other levels) is whole only for level one, since E8 parts are held to half-square 7. No number changed.
- The level-four columns of that table are not whole and are not used in the note.

## Limits
- E8 parts to half-square 7: level two to frame 3, level three to frame 2.
- One net of each kind looked at from inside; the rest by E8's mirrors (not rechecked net by net, except
  the class counts, which were taken over all classes).
- The kinds are `tower/standard_model.py`'s; not rechecked. One round, no hostile read. Nothing written
  to the registry, the map or the diary (wave rule: the named files only).
