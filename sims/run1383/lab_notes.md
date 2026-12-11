# run1383: the tilted line (exact Python, no Lean)

Exploring our picture CRY-230 (with CRY-223) in the stack and the web. Whole numbers and fractions only. One round.

## Searched first
`registry.py find tilt angle stack line` (95 hits; the ones that bear: CRY-228, CRY-230, BOT-119, BOT-247, EIN-108, CRY-041, CRY-185, CRY-223, BOT-126, BOT-252, BOT-171);
`registry.py find focus parallel hyperbolic rapidity` (BOT-247, BOT-125, BOT-133, BOT-241, CRY-230);
`seen.py tilted line focus`; `seen.py "2/9" radians web`.
Found: no record puts an observer's line, a tilt or a focus into the stack or the web. BOT-252 (proven algebra): the share
product is (1 - u^2)/4, 2/9 exactly at u = 1/3. BOT-171: the tower found no frame angle at a speed of a third equal to 2/9
(run 726). CRY-041: the old 1+1 interval is the web's form on the plane of the straight and its tenth-mirror image.
CRY-228 said what it had not tried: the stack and the frame numbers. That is this run.

## What is put in (named)
The stack and the web as tower/stack.py has them (CRY-034, CRY-035); the names of roots (tower/standard_model.py; CRY-027,
CRY-028, CRY-205); the day's shift beta = (-7,-9,-12,-15,-10,-6,-3,-1) (run 1374, CRY-056); the hub's direction h (the
vector whose pairing is the coefficient on node 4). My own put-ins, each a guess at our picture and not our words:
(i) an observer is a line of negative length in the web, direction (v, level l, frame a); (ii) a place is a lattice point x
of E8, its frame the moved frame of CRY-185; (iii) a root is "sharp" for a set of places when it sits at one and the same
frame number in all their moved frames; (iv) a tick as a step tau + (a root), tau = straight + its tenth-mirror image.

## Tested
A. Coordinates: every ten-vector as (E8 part x, level l, frame a); pairing <x,x'> - l a' - l' a; the straight delta = (0,0,1);
   its tenth-mirror image lam = (0,1,0); tau = delta + lam; the tenth node = lam - delta.
B. Lines joining frames in the stack: lengths of all differences of stack roots; what a shift moves, at level nought and above.
C. What lies between two neighbouring frames: roots at level one (one for each lattice point?), the tenth mirror's image of
   a frame, slices of l + a, whether any of these is a copy of E8 (same table of pairings; closed under its own mirrors).
D. Tilts: for directions (v, l, a) with v among nought, a root, the top root, the place rule's root, beta, h, the charge's
   direction: length, speed against tau, share product (1 - speed^2)/4, cosh^2 of the hyperbolic angle; a scan for 2/9.
   Ticks as steps tau + root: runs of E1's root and its opposite.
E. Where a third and two thirds, or 2/9, sit in numbers the clean crystal has (the triangle's weights; counts in the web;
   30 over 135; pairings of the natural directions).
F. Focus: sharp roots for a line of places along v; for a place at v/m; names; against run 1376's 68.
G. Clocks: each storey's turn applied to the aim h and to beta; the sharp set over a round. The nine-turn's E8 part on beta.
H. The turn of all ten mirrors: its characteristic polynomial.

## Predicted before the first run (by hand)
1. A holds as written; delta and lam have length nought and pair to -1; tau has length -2 and is stack.NEGVEC; the tenth
   mirror swaps delta and lam.
2. B: a difference of two stack roots has length 0, 2, 4, 6 or 8 and nought only when the E8 parts agree: the only lines of
   length nought in the stack are along delta. Every shift moves every vector of level nought along delta only; at level l it
   moves it sideways by l times the shift's vector (positive length). So inside the stack there is no tilt to measure.
3. C: the roots at level one are exactly one for each lattice point x, at frame x.x/2 - 1 (1, 240, 2160, 6720 at frames
   -1, 0, 1, 2), each the tenth node shifted by x, and each at right angles to exactly the moved frame of x among stack roots.
   No vector of the web lies half way between two frames. The tenth mirror carries frame n to the E8 at level n, frame nought;
   the one at level one has E8's table of pairings, is joined to frame one root for root by the tenth node, and is NOT closed
   under its own mirrors. Slices of l + a: 242 roots at nought, 480 at one.
4. D: 2/9 as share product comes at (v = 0, l = 2a) and at (v a root, a = l = 3), and for no smallest whole line built on
   beta, h or the charge's direction. A run of p steps tau + alpha and q steps tau - alpha has length -8pq and speed
   (p - q)/(p + q); 2/9 at two to one, shortest run three ticks.
5. E: the triangle's weights have square 2/3 and pair to 1/3 (exact). 480/2160 = 2/9 (seen by hand before the run).
   30/135 if the roof has 135 frames of eight wires. No pairing angle among the natural directions has cos^2, sin^2 or tan^2
   equal to 2/9.
6. F: for a place at h/m, m = 1..7: 240, 128, 78, 58, 40, 38, 28 sharp roots, and the same for beta/m. For a line of
   places along a root: 126. h's 28 are the weak pair, colour's six and the long arm's twenty, and at least 24 of them are
   among run 1376's 68. beta's 28 hold no colour root and no weak pair; few of them are among the 68.
7. G: the turns of storeys 1 to 3 do not move h at all; the hub's own mirror tilts h by the angle with cosine 29/30; under the
   roof's turn h takes 30 directions. Over a round of the roof's turn every one of the 240 is sharp at some tick, not all
   equally often. The nine-turn's E8 part keeps beta, so it keeps beta's 28 as a set.
8. H: the turn of all ten mirrors has Lehmer's polynomial as its characteristic polynomial; it has no fixed line of negative
   length.

## Results (computed, exact; results.json, results_extra.json)
A. Holds. delta = (0, 0, 1), its tenth-mirror image lam = (0, 1, 0), both of length nought, pairing -1; tau = delta + lam =
   stack.NEGVEC, length -2; the tenth node = lam - delta, length 2, at right angles to tau.
B. Differences of two roots have length 0 (240 ordered pairs), 2, 4, 6, 8; nought only when the E8 parts agree. A shift on the
   whole web is (x, l, a) -> (x + l b, l, a + <x,b> + l b.b/2); it keeps the form, is two mirrors a frame apart, agrees with
   stack.shift_by; at level nought it moves along delta only.
C. Level-one roots: 1, 240, 2160, 6720 at frames -1, 0, 1, 2, one for each lattice point x at frame x.x/2 - 1, each the tenth
   node shifted by x, each at right angles to exactly the moved frame of x. Slices of level + frame: 242, 480, 2640, 13920.
   The tenth mirror carries frame n to the E8 at level n, frame nought. The one at level one: all roots, E8's table of
   pairings, frame one minus it is minus the tenth node, NOT closed under its own mirrors (21/40 of images stay).
   (alpha, level 1, frame n) has length 2 - 2n. Frame nought moved one step along tau: 240 vectors of length nought.
D. Share product 2/9 (speed a third): v = 0 with (l, a) = (1, 2); a root with (3, 3); a point of length 4 with (4, 5);
   beta or h first at (11, 13), level + frame = 24; the charge's direction at (7, 8). Speed squared 2/9: a point of length 4
   at (3, 3). p steps tau + alpha and q steps tau - alpha: length -8pq, speed (p - q)/(p + q). Runs of three ticks, any
   roots: speed squared is k/9 for k = 0..7 and 9 (never 8/9); share at speed a third 1751/19200.
   Sky of tau: a place x sits at tan^2(half angle from the straight) = 2/x.x: 1, 1/2, 1/3 for lengths 2, 4, 6.
E. The triangle's weights: squares 2/3, pairing 1/3; the three slots' directions: squares 2/3, pairings -1/3, sum nought.
   480/2160 = 2/9 and 30/135 = 2/9 (135 frames of eight wires; the same ratio, since 2160 = 16 x 135 and 480 = 16 x 30).
   Angles: tan^2 = 2/3 between a root and h; cos^2 = 2/3 between the charge's direction and node 4. No 2/9.
   No share of roots at a pairing with beta, h, the charge or a root is a third, two thirds or 2/9.
F. Sharp for a line of places along v: h 28 (colour's six, the weak pair, slab 5's two colourless charged, e^c and nu^c of
   the three copies and mirrors, the six carriers among the three copies), all 28 in run 1376's 68; beta 28 (quarks,
   conjugates, two electrons, four Higgs-shaped, six triplet roots, two of slab 5; no carrier), 6 in the 68; a root 126;
   the charge 46. A place at h/m or beta/m: 240, 128, 78, 58, 40, 38, 28, 28. h/6 adds, at frames +-1, the ten roots of
   hub level +-6: the six carriers to and from the fourth copy and the fourth copy's e^c and nu^c with mirrors.
   A sheet of places at right angles to a root (rank 7): exactly that root and its opposite at one frame in all of them.
G. Storeys 1 to 3 do not move h; storeys 4 to 8 tilt it by cos 29/30 a tick, through 5, 8, 12, 18, 30 directions.
   Over a round of the roof's turn 210 roots are sharp at some tick (2, 4, 6 or 8 ticks each), 30 never: one ring of the
   roof's turn, the one with no root at hub level nought, holding all ten roots of hub level +-6.
   Extra (after seeing the table): beta is h after 20 ticks of the roof's turn and minus beta is h after 5; the thirty
   nine-turns (nodes 1 to 8, then closing) shift by exactly h after 5 ticks; h + h after 10 + h after 20 = 0; the pairing
   of h with itself t ticks on falls 30, 29, 27, 24, 20, 15, 9, 3, -3, ... in steps 1, 2, 3, 4, 5, 6, 6, 6, 6, 6, 5, 4, 3, 2, 1.
   Roots sharp at tick 0 and at tick t: 28, 14, 6, 2, 0.
H. The turn of all ten mirrors has Lehmer's polynomial; no fixed vector. Largest root 1.17628 (float, for the eye).

## Predictions: held and failed
Held: 1, 2, 3, 5 (no pairing angle at 2/9), 6 (h's 28 all in the 68, I said at least 24; beta's 28 with no colour root and no
weak pair, 6 in the 68), 8.
4: held as worded (no smallest line on beta, h or the charge gives 2/9), but 2/9 does come on beta and h at level + frame = 24,
which I did not foresee.
FAILED, 7a: "every one of the 240 is sharp at some tick of the roof's round": 210 are, one ring of 30 never.
FAILED as run, 7b: "the nine-turn's E8 part keeps beta": run.py asked tower/days.nine, which is another order of the nine
mirrors with another shift (1,0,0,3,0,2,0,1). My slip. With the order nodes 1 to 8 then closing it holds (run_extra.py).

## Slips
7b above. run.py has a dead line in the nine-turn block (a lambda inside `if False`), harmless. run_extra.py was written
after seeing run.py's output: its content (beta on h's round) was not predicted.

## Limits
One round, no second read, no Lean. Names are put in. "Sharp" is my guess at the "lining up", not our word. The window for
roots at right angles to a line in the web is small (levels -4 to 4, frames -6 to 6, E8 parts up to length 6). The shift on
the whole web is checked on random vectors, not proven. Nothing is compared with a measurement.

## What it is and is not
Exploring. Nothing adopted, nothing proven. Leads: a level-one root is a place; beta is h a sixth of the roof's round on;
ninths come from three ticks; the fourth copy sits one frame away at a sixth of the hub's direction.
- A third check, after the note was drafted: the nine-turn's E8 part (right order) moves beta's 28 sharp roots in rings of
  2, 3 and 5 (2, 6 and 20 roots). The ring sizes 3, 5, 10, 15, 30 printed by run.py came from the wrong order and are void.
