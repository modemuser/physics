# run2159: how many nucleons m of the eight places hold, and the oscillator numbers as a count on places (9 Dec 2026)

One exploratory run to a brief (a subagent's run). `predictions.md` (closed before `run.py` was written), `run.py`
(8 s; `PYTHONPATH=. .venv/bin/python sims/run2159/run.py > sims/run2159/out.txt`), `out.txt`, `results.json`, `err.txt`
(exit code), `draft_record.json` (a list of two drafts). Nothing outside `sims/run2159/` touched; nothing filed; no git.
Labels: none of core's particle labels. Words as run 2157: place, mover, fills k; grade = (1/3) sum_k <a, h_k>;
sigma = <a, u2>; f = day sum. "Kind" below is the GRADE (three-filler or six-filler) unless sigma is said.

## Searched first
`registry.py find` / `seen.py`: 'closed four capacity', 'eight places closure', 'oscillator tetrahedral',
'closed four capacity' (seen), 'magic oscillator movers'. On file: CRY-1834, CRY-1867 (eight places, sorting, brackets),
CRY-1868 (the series = roots named by up to three of n places; readings A and B), CRY-1874 (capacity on five: 10 fours
at most twice a root, 15 at most thrice; "fourteen" is one beam pile's), CRY-1871 (184 open). Not on file: closed fours
or capacity on six to eight places; every-root-once on five; the oscillator numbers as any count (no hit).

## Tested
1. Subsets of m = 2..8 of one set of eight: classes; roots by grade and sigma; closed fours; the most fours with every
   root in at most 1, 2, 3 of them (integer programme, scipy HiGHS; all "optimal"). 2. The oscillator numbers on places.

## Results: STRUCTURE (exact integers, every case enumerated and asserted)

**Classes.** Under the stabiliser of the eight in E8's Weyl group (S8 on the places) each m has one class. Under what
keeps f and sigma (S5 x S3): (from the five, from the three) = 3, 4, 4, 4, 3, 2, 1 classes for m = 2..8 (21 in all, each
done, on both sets of eight for the roots). Under the tick alone (two ticks, order 15 on the eight): 4, 6, 6, 6, 4, 2, 1
orbits. Grades, names, closed fours and capacities are the same on every class of an m (asserted); only sigma differs.

**Roots on m places.** Named within the m: C(m,1) places, C(m,2) six-fillers, C(m,3) three-fillers; with opposites
2 [C(m,1)+C(m,2)+C(m,3)] (CRY-1868's series, reproduced on all 21 classes). sigma of a three-filler = +-(1 - number of
added places in its name), of a six-filler = +-(added places among its two empty ones - 1): on the five alone the
sign of sigma is the grade (run 2157); with an added place in a name sigma = 0 occurs (30 of the 56 three-fillers on
eight), so **the sign of sigma names a kind only on the tick's five; the grade does on every subset**.
Run 2156's definition on a subset (fills exactly three of the m, none against): 0, 16, 20, 20, 20, 35, 56 for
m = 2..8 (m = 3: 1 + 10 six-fillers + 5 outside places; m = 4: 4 + 16; m = 5: 10 + 10; from 6 only three-fillers).

**Closed fours.** Four roots of grades 1, 2 with sum twice a place: the grade forces two three-fillers and two
six-fillers (1+1+2+2 = 6). Orthogonal two by two (run 2156's fours):

    6 m C(m-1, 4) = 0, 0, 0, 30, 180, 630, 1680   (m = 2..8),   fours a place 6, 30, 90, 210.

No closed four exists below five places (forced: a four needs its place and four more). Not predicted: fours that
are NOT orthogonal two by two exist (onto a place: 12, 105, 450, 1365, 3360 in all for m = 4..8), and from six places
orthogonal fours of four three-fillers add to twice a six-filler (30, 210, 840). Among run 2156's roots taken on a
subset the fours onto a place exist only at m = 5.

**Capacity** (of a kind = of each grade; 2 of each a four). Six-fillers are the scarce grade from six places on.

     m | plain: 3-fillers x1, x2 | 6-fillers x1, x2 | fours, a root once | twice | thrice     | series n=m | (A) 2[C(m,3)+m-1]
     2 |   0,   0 |  1,  2 |  none            |                  |                   |   6 |   2
     3 |   1,   2 |  3,  6 |  none            |                  |                   |  14 |   6
     4 |   4,   8 |  6, 12 |  none            |                  |                   |  28 |  14
     5 |  10,  20 | 10, 20 |  4 fours:  8     | 10 fours: 20     | 15 fours: 30      |  50 |  28
     6 |  20,  40 | 15, 30 |  7 fours: 14     | 15 fours: 30     | 22 fours: 44      |  82 |  50
     7 |  35,  70 | 21, 42 | 10 fours: 20     | 21 fours: 42     | 31 fours: 62      | 126 |  82
     8 |  56, 112 | 28, 56 | 14 fours: 28     | 28 fours: 56     | 42 fours: 84      | 184 | 126

    fours <= floor(cap C(m,2) / 2), attained everywhere EXCEPT five places with every root once: 4, not 5

(4 by exhaustion over the 30 fours as well as by the solver; the other values equal their counting bound, so they are
certified by the bound; distinct fours give the same numbers). Closed-four capacity grows like m^2, the series like m^3.

**The oscillator numbers.** n(n+1)(n+2)/3 - n(n^2+5)/3 = n(n-1), and n(n-1) is the number of movers h_i - h_j within
n places. Asserted on every class: the roots named by up to three of n places TOGETHER WITH the movers within them
number

    2 [C(n,1) + C(n,2) + C(n,3)] + n(n-1) = n(n+1)(n+2)/3 = 2, 8, 20, 40, 70, 112, 168, 240   (n = 1..8).

They are every root that can be written with the n places and s/3 alone (in the A8 picture: the roots on n + 1 of
the nine indices). The eighth number is all 240 roots. For n = 1..4 the set is closed under brackets, a whole root
system: A1 (2), A2 + A1 (8), A4 (20), D5 (40); from n = 5 it is not: closures 72 (E6), 126 (E7), 240. Second form:
movers and three-fillers within n places (with opposites) number osc(n-1), and with the 2n places and opposites give
series(n) = osc(n-1) + 2n (six-fillers named in n places are as many as the movers: 2 C(n,2) = n(n-1)).
Also 2 C(m,3) = osc(m-2): reading (A)'s formula is osc(m-2) + 2(m-1).

## READING (kept apart)
- "Twice a root = two spin states", "a closed four = an alpha", "a kind = proton or neutron": readings. The names
  proton/neutron for the grades hold only through the tick's five (sigma); on other subsets the grade is all there is.
- **(A)** (closures at m places 2[C(m,3)+m-1]; 28 at five, 126 at eight, none at 184). Supported in part by plain
  counting: 2 C(m,3) is the three-fillers of m places taken twice, and it is the oscillator number; the m - 1 pairs
  are still no count (run 2157) though they are, in the textbook, the lowered orbital. NOT supported by closed fours:
  five places hold 8, 20, 30 of a kind (once, twice, thrice), never 28; 28 on five was the beam pile's 14 of 15.
- **(B)** (series at n places; 184 at eight, the last). As a number of nucleons held it is not supported: it counts
  places, both grades and all opposites together; nucleon-like roots of a kind on four places are 4 and 6, and four
  places hold no closed four at all. It stands only as the definition count it was (CRY-1868). Not refuted as that.
- Neither reading comes out of closed-four capacity: 50, 82, 126 appear in no capacity column. Still open: both.
- Count matches with no mechanism shown, kept as leads, not results: five places hold 4 fours with every root once
  (8 of a kind, 16 nucleons) and 10 with every root twice (20 of a kind, 40 nucleons) = the measured 8 and 20 as
  alpha piles (oxygen-16, calcium-40 in the discussion's reading); eight places hold 14 fours with every root once
  (28 of a kind, 56 nucleons; all 28 six-fillers used). 14 on six and 20 on seven (once) fall on the series' 14 and
  the measured 20 too, so the "once" column 8, 14, 20, 28 hits something at every m: weigh accordingly.
- The oscillator reading: "oscillator closure n = every root written with n places; the spin-orbit series = the same
  without the movers; the textbook's lowered orbital of 2n states = the n places and their opposites". Exact as
  counts; that a closure IS such a set is not derived. Measured 8 and 20 are then the roots of A2 + A1 and A4.

## What depends on a choice
The kind beyond the five (grade taken; sigma fails). Cap 1, 2 or 3 (2 is a reading; 3 = places a root fills).
Orthogonal fours (run 2156's) rather than all fours summing to twice a place. Which eight: none (mirror). Which
m-subset: nothing but sigma. Nucleon-like = grades 1 and 2 without opposites and without the places.

## Predictions: held and FAILED
P1 held (orbits under two ticks not predicted). P2, P3 held. P4 held for orthogonal fours; I did not know and did not
foresee non-orthogonal fours (they exist) nor fours of four three-fillers onto a six-filler. **P5 FAILED in part**:
"5 fours on five places once a root" is wrong, it is 4; so the once column is 8, 14, 20, 28, not 10, 14, 20, 28; the
rest held (bounds attained; twice 20, 30, 42, 56). P6 held; "E2?" was loose: n = 1 gives A1. P7 held.
Slips: a first assertion that non-orthogonal or other fours do not exist stopped the run; a guessed formula
15 C(m,6) for the fours onto six-fillers was wrong (30, 210, 840) and was removed, not chased.

## Limits
Computed, not proven. Integer programmes by HiGHS; every value but one equals a counting bound; the one is exhausted.
No raster, no pile, no energy: nothing here is a gap or a binding. Capacity uses orthogonal fours onto a place only.
Fours using opposites, places or movers as members were not counted. No measured value used beyond the magic numbers
named in the brief. Not read by a hostile referee.

## New relative to which record
CRY-1868: the series' count reproduced on all classes; new: with the movers within n it is the oscillator series
ending at 240, closed root systems to n = 4; (A)'s main term is the oscillator number. CRY-1874: capacity beyond
five places and every-root-once on five (4, not 5); non-orthogonal fours. CRY-1867: sigma against grade on subsets.

Next computation: the 4-of-5 obstruction on five places (which root pairs are left over, and whether the tick's
three rounds of ten explain it), since 8 and 20 on five places is the one place a capacity meets the measured numbers.
