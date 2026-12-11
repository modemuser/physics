# Run 1346: what is E10? (28 Nov)

**Searched first** (`registry.py find`, `seen.py`, twice with different words): CRY-035 (our question), tower runs 692, 693
(E10 as rank 10, "hyperbolic": data, not redone), BOT-118 (hit only on a word). No count of E10's roots anywhere.
**Predicted** (`predicted.md`, saved before the first run). **Run:** `nice -n 15 python run.py 150 100 100` (two earlier calls
with smaller bounds crashed on a slip in my own code, see Slips; the numbers below are from the last call only).

## What was tested
The ten-node form (E8 in the tower's order, closing node on node 8, tenth node on the closing node): determinant, the
basis change to E8 plus [[0,1],[1,0]], vectors by (length, level, frame) by direct enumeration of E8's vectors, a mirror
closure from the ten simple roots, and the number of roots reachable in k mirror steps in E8, E9, E10.

Coordinates: C10 coordinates c (nodes 1-8, closing, tenth); lattice coordinates (x, a, b) with basis alpha_1..alpha_8,
delta, g = -(delta + alpha_-1); level l = c9, frame a = c8 - c9, length = N(x) - 2 l a with N E8's form. Computed.

## Results (computed unless said; Lean items are in Physics/Billiard/Ten.lean)
* det: E8 = 1, nine-node form = 0, ten-node form = -1. Basis change gives E8 + [[0,1],[1,0]], det of the basis -1. (Lean: proven.)
* delta (2,3,4,6,5,4,3,2,1,0): length 0; delta + tenth: length 0; 2 delta + tenth: length -2. (Lean: proven.)
* E8's vectors by length 0, 2, ..., 14: 1, 240, 2160, 6720, 17520, 30240, 60480, 82560 = 1 and 240 sigma_3(m): confirmed to length 14.
* Mirror closure: positive roots with level <= 3 and height <= 150: 397416. For every cell (level 0..3, frame -2..2) the
  roots of length 2 found by mirrors from the simple roots (height <= 150) are exactly the length-2 vectors found by direct
  enumeration with all coordinates >= 0 and height <= 150 (set equality, 20 cells). No vector of mixed sign appeared among
  the enumerated length-2 vectors, so each is positive or negative. Cells whose roots exceed height 150 (level 2 frame 2, level 3
  frames 1 and 2) are compared on the part below 150 only.
* Counts (window: levels 0 to 3, frames -2 to 2; frame a, level l). Length 2 (roots):
  level 0: 240 in every frame (-2..2). Level 1: frames -1, 0, 1, 2 = 1, 240, 2160, 6720. Level 2: frames 0, 1, 2 = 240, 6720, 30240.
  Level 3: frames 0, 1, 2 = 240, 17520, 82560. Formula 240 sigma_3(1 + l a) (1 if 1 + l a = 0): matches every cell.
* Length 0 (not the zero vector): level 0: one per frame except frame 0 (the multiples of delta); level 1: frames 0, 1, 2 = 1, 240, 2160;
  level 2: 1, 2160, 17520; level 3: 1, 6720, 60480. Formula: 240 sigma_3(l a) for l a >= 1, 1 for a = 0 at level >= 1.
* Length -2: none at level 0; level 1: frame 1 = 1 (that is 2 delta + tenth), frame 2 = 240; level 2: frames 1, 2 = 240, 6720;
  level 3: frames 1, 2 = 2160, 30240. Length -4: first at level 1 frame 2 (1), level 2 frames 1, 2 = 1, 2160; level 3 = 240, 17520.
* Smallest height of a vector with all coordinates >= 0 and negative length, in the window: 61 (2 delta + tenth).
* Balls of k mirror steps. From the 240 roots of frame 0:
  E8 (8 mirrors): 240 for every k. E9 (9 mirrors): 240, 354, 414, 452, 480, 502, 520, 550, 578, 600, 618, ... 1474 at k = 60,
  2136 at k = 100: new roots per step 16 to 18 from k = 60 on: LINEAR (power 1; the log-log slope reads 0.57 to 0.66 only because
  240 roots are there from the start).
  E10 (10 mirrors): 240, 354, 528, 626, 752, 840, 946, 1044, 1170, 1290, 1428, 1568, ... 6793220 at k = 86 (stopped at 6 million).
  From one simple root: E9 grows by 16-17 per step (slope 1.00); E10 1, 3, 6, 11, 19, 31, 49, 71, 96, 125, ... 1156891 at k = 100.
  Ratio of consecutive E10 sizes at the end: 1.1335 (frame 0 start, k = 86) and 1.130 (single root, k = 100), still rising by about
  0.0002 a step. Extrapolation r = L + c/k over k >= 40: L = 1.150 (frame 0) and 1.166 (single root; 1.178 with a 1/k^2 term).
  So: exponential, constant factor not yet reached by k = 100; the late ratios are consistent with 1.1763, the textbook growth
  rate of E10's reflection group (Lehmer's number; that is the growth of the group by words, and one root's orbit grows at most that fast, equality not shown), a prediction not confirmed. For k = 1 to 6 the ratios are 1.475, 1.492, 1.186,
  1.201, 1.117, 1.126 (frame 0 start): noisy, as predicted.

## Failed predictions and slips
* Predicted the late E10 ratio "near 1.176"; the measured ratio at k = 86 is 1.1335 and still rising: not confirmed, not refuted.
* Predicted a fitted E9 power between 1 and 2; the answer is 1 (linear), with new roots per step constant at 16 to 18.
* Slip: my first version of the E8 enumerator cut out a line (NameError) and the first smallest-negative search (by height,
  to 14) found nothing because the smallest has height 61; replaced by a search inside the enumerated window.
* Slip (header): I first wrote that the sigma_3 formula was checked for l a up to 6; the direct E8 check is to length 14, i.e. 1 + l a <= 7.

## Limits
Counts are for the stated window (levels 0 to 3, frames -2 to 2) and for balls of k steps; the table of 240 sigma_3 beyond
length 14 is the formula, not enumerated. Real roots = all length-2 vectors is checked inside the window only. The factor of E10's
growth is not settled by this run.

## Lean (Physics/Billiard/Ten.lean)
Compiles: `nice -n 15 lake env lean -DautoImplicit=false Physics/Billiard/Ten.lean`, lean's own exit code 0 (warnings only: two
deprecated names, unused simp arguments). First check failed on five `Decidable` syntheses for nested finite statements and
two `ring` slips (see the file's history); fixed by `fin_cases` and an explicit expansion of the mirror step. No sorry, axiom,
native_decide. Not registered in Physics.lean or premises.py (the brief gave this file only); the lead integrates.
