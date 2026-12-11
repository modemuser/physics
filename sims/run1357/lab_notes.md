# Run 1357: places inside one frame (28 Nov; for the nut notes/nuts/places-in-a-frame)

## Searched first
`registry.py find`: "rule at rest" (11 records: BOT-033, STA-014 to STA-019, WAL-021, CRY-051 and others), "Poisson net", "places joined net",
"regular net four alike", "24-cell", "hub four arms stacked", "shift two mirrors frames", "tangent neighbours cube", "day of 24 ticks clock of 6 ring of 3":
nothing for the last eight. `seen.py`: "places in a frame", "net of rho", "24-cell" (one line, WireSteps.lean, as a textbook label), "vertex figure",
"binary tetrahedral", "affine D4": nothing. Read: notes/storeys/rebase-rule-at-rest.md, sims/run1355/lab_notes.md and its JSON, the headers of
Mixed/Bridge/FourAlikeNet, Mixed/Bridge/RoofIsThePlace, Mixed/Bridge/FourIsAChi, Mixed/Bridge/RuleOnARun, Mixed/Bridge/WebIsTheInterval, Storeys/Meetings, Physics/E8/MeetByForm,
Physics/Tick/ThreeSixtyFours, Physics/Stack/Nine (shiftBy, shift_in_group); the old TopDown/Statics/Rule/PairBridgeFromWalkers (MeanSteady, total_uniform,
potential_harmonic) and TopDown/Statics/Bodies/NewtonPotential (BCCSteady, schwarzschild_far_field); records CRY-024, 034, 035, 036, 050, 052, 053, 059, 060.
Found: run 1355 measured nets of SHIFTS (step sets) and found that the rank decides; Meetings.lean counts meetings in one ρ. No record or run looks
at the roots of one frame, or of one four, as places joined by hops, or at a hub with four arms. So this is new.

## Tested
A hop: a χ at root h meets a root a (pairing -1), the sum h + a is a root, the place moves to h + a. The hop net joins roots that pair to +1.
(1) the whole frame's hop net (240 places); (2) the hop net inside one four (24 places), and how its links look seen at right angles to the place;
(3) the three eights of a four; (4) the place rule's root ρ-of-the-rule (`RoofIsThePlace.rho`) and the rule's 3 + 3 + 1; (5) a two-point field
(source at h, sink at -h, the mean rule elsewhere) on both closed nets; (6) the same eight links unrolled as shifts in E8's lattice;
(7) the hub with four arms in the stack E9. Exact whole numbers and fractions, `tower/` only, no random numbers. `run.py` (results.json), then
`check_boxes.py` (check_boxes.json): the second script only checks the exact statements proposed for Lean boxes, no new question. One round.

## Predicted before
`predicted.md`, saved before the first run.

## Results (all computed, exact, unless marked)
* Whole frame. Every root has 56 hop links, in 28 opposite pairs as seen at right angles to it (the partner of w is h - w). Balls 1, 57, 239, 240.
  Seen at right angles to h the 56 pair with each other as 3/2 (self), 1/2, -1/2, -3/2. For every root v the sum of its 56 hop neighbours is 28 v
  (so the mean of any linear function over the neighbours is HALF its own value: the net is round, not flat; over meeting neighbours minus half).
* One four (both fours give the same numbers). 24 places, 8 hop links each, the same at every place. Balls 1, 9, 23, 24 (the old net's 1, 9, 35 wrapped up).
  Profile by pairing with a place: 1, 8, 6, 8, 1.
  The eight roots that meet a place h fall into two sets of four roots at right angles to each other, and for each set
  2h + a_1 + a_2 + a_3 + a_4 = 0: a hub with four arms. Seen at right angles to h the four arms have length 3/2 and pair to -1/2: four alike adding to nought
  (the old steps' table 3 and -1, halved). The four hop targets h + a_i are the same four seen from h; the other four links are the places across (h - target).
  The whole vectors 2a_i + h: length 6, pairing -2, sum nought, at right angles to h (run 1355's "smallest lattice vectors that can be four alike").
* With the names of Mixed/Bridge/FourIsAChi (place `rOne`, and `rI`, `rJ`, `rK`, four roots at right angles): for each of the old eight steps s = (±1, ±1, ±1),
  rOne + s_1 rI + s_2 rJ + s_3 rK is twice a root, and these eight roots are exactly the eight hop neighbours of rOne. Each whole step
  s_1 rI + s_2 rJ + s_3 rK is the sum of two roots r and r - rOne that pair to +1 (two root shifts; CRY-059 found three for the vectors `aA`).
  The steps with an even number of minus signs give four hop neighbours at right angles to each other.
* Three eights. The 24 fall into three sets of eight (two roots in one set are at right angles, the same or opposite). Every hop leaves its eight.
  At every place four links go to the next eight and four to the one before, and the four going one way are always four alike (at right angles as roots).
* Straight on: h, h + a, a, -h, -h - a, -a closes after six hops (a hexagon of Meetings.lean).
* CRY-052's own picture is the same shape one size up: the four's lattice has 24 vectors of length 4; `dA` and the four wires are among them;
  `dA` has 8 neighbours there (pairing 2): the four wires and `dA` minus each wire. 12 roots of the four are at right angles to `dA`, 6 pair to 2.
* The rule's root (not in either four): 56 hop neighbours; 6 lie in each four; seen at right angles to it, 32 have parts in both threes and none along
  dA - dB, 12 in the first three and along dA - dB, 12 in the second three and along dA - dB. None lies in one three alone.
* Two-point field. On a four: values 1, 1/6, 0, -1/6, -1 by pairing 2, 1, 0, -1, -2 with the source; the mean rule holds at all 22 other places.
  On the whole frame: 1, 1/30, 0, -1/30, -1; holds at all 238 other places. (6 and 30 are the orders of the turn of a four and of E8, CRY-053 for 30:
  a match of numbers, mechanism not looked for; an open lead.)
* Unrolled: the eight steps ±(2a_i + h) as shifts in E8's lattice give balls 1, 9, 35, 91, ..., 3925 = (n+1)^3 + n^3 for n = 0..12: the old net.
  Lengths of the points: 0, 6, 8, 16, 22, 24, ... = twice the old squared distance.
* The stack: h, a_1, a_2, a_3 at frame nought and a_4 one frame up are five roots of E9 with the table of a hub with four arms (2 on the diagonal, -1 from
  the hub to each arm, 0 between arms), and 2h + the four arms = δ exactly.
* By hand (not computed): a point of the unrolled net at old squared distance d has length 2d, so as the E8 part of a root of the web it needs
  level times frame = d - 1 (from Ten's length formula: E8 length less twice level times frame is 2).

## Failed predictions and slips
* P1 balls: I predicted 1, 57, 183, 239, 240. Wrong: 1, 57, 239, 240. Roots at right angles and roots pairing to -1 are both two hops away.
* P7: I predicted about 1/2 for the field one hop from the source on a four. Wrong: 1/6 (and 1/30 on the frame). The field of a closed round net sits almost
  wholly at the source and the sink.
* P6 held as a guess (no neighbour of the rule's root lies in one three alone); the split 32, 12, 12 was not predicted.
* P2, P3, P4, P5, P8, P9 held.
* Slip: the class numbering of the three eights is by order found; "one way round" was checked as a statement that does not depend on it
  (the four going to one eight are four alike, at every place).

## Limits
One frame of the 135 for the wires (as in RoofIsThePlace) where wires are used; the hop net of a four does not use the wires at all.
The two-point field's source and sink are put in by hand. Nothing is Lean. The unrolled net was counted to 12 steps only.
The match with the turn orders 6 and 30 is two numbers.

## What it is and is not
It shows that inside one four the hops made by meetings give, at every place, the old map's eight links (four alike adding to nought, with their opposites),
with nothing chosen but the four; that this net is closed (24 places) and round; that the whole frame's net is closed and round with 56 links a place;
and that the same eight links unrolled as shifts are the old net. It does not show that a count sits on a shift, that the field of the rule at rest lives
on any of these, or that three is forced: the three here is a four less the place's own direction, and the four is chosen.

## Added in the same round (check_boxes.py, second half; statements for the boxes, exact)
* The hop with a day: for the place rOne and each of its four arms a, the mirror of E9 in a taken one frame up (a + δ) sends rOne at frame n to
  rOne + a at frame n + 1 (n = 0, 1, 5 checked; by hand it holds for any roots h, a that meet, since δ pairs to nought with everything).
* Four hops along the four alike arms carry h to -h, not back to h; in the stack, to -h four frames on. A χ is a root with its opposite, so the χ comes back.
* Two mirrors in one root, taken at frames 0 and 1, are the shift by that root on every root of E9 tried (240 roots, frames 0 and 3).
* The net of χ of a four: 12 places, each joined to 8 and not to 3: three sets of four, every χ joined to all eight outside its own set.
