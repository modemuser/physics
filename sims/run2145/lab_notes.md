# run2145: resting pairs to pure tones by reflections that keep the sum; the ladder of "passing the bit" (7 Dec)

Questions 4 and 2 of `notes/PLATE-PLAN.md` ("The question marks"): CRY-1821 (annihilation to light without a hidden
root) and CRY-1819 (is the ladder a spectrum). Words: chronon (a root with its opposite; here one root), pixel, the
plate, the hop (run 2139), line (a root and its opposite), resting (sigma = 0), pure-tone root (one wave only).

    u2 = (1,2,2,3,2,2,1,1),  W u2 = -u2,  sigma(a) = <a, u2> in {0, +-1, +-2}  (126, 56 + 56, 1 + 1 roots)
    f(a) = <a, b> the day sum,  g_t(a) = <W^t a, theta> the thirty bits,  (E, Q) the counts

## Searched first
`registry.py find` and `seen.py` for: annihilation, ladder of kinds, passing the bit, pair to light, pure tone roots.
- annihilation: 7 records. MAT-077 (open: a body going over into light, nothing checked), CRY-150 (16 / -16 pairing,
  dynamical annihilation open), CRY-666 (run 1684: annihilation into the light pair NOT found on the walk),
  CRY-945 (the bracket: e and its positron make a wire, 3/8 photon), CRY-1817 (E8's addition as a rule of Life),
  CRY-527 (unrelated use of the word), CRY-1821 (this question; "run 2145 is the first probe").
- ladder of kinds: CRY-1819 only (this question). passing the bit: no record; three lines in `notes/DECK-PLAN.md`.
- pair to light: CRY-1821 only. pure tone roots: nothing under these words; the content is CRY-1556 (A2) and
  CRY-973 / CRY-975 (the tick's turning part is three commuting turns of period 2, 3, 5 on an A1, an A2, an A4).
- Read: CRY-1812 (the hop), CRY-1814, CRY-1815 (the one-way reflection), CRY-1635 (u2), DECK-PLAN (the rules).
Nothing on file counts which pure roots a pair reaches, follows the ladder, or tables a meeting against drift.

## Rules used and where they come from
- From the records: the roots, W, theta, bits, counts, day sum (`src/python/physics/`); the hop of run 2139 / CRY-1812, layout (ii):
  one tick: place x -> x + g(a) d_j, g(a) = <W a, theta>, j = t mod 4, then a -> W a, t -> t + 1. Checked here against
  `sims/run2139/hop_paths.npz` (240 roots, 240 ticks) [exact].
- PUT IN (the discussion's holodeck, no record): "passing the bit". Convention TAKEN from `src/python/physics/engine.py`
  (`Plate.step`, `meet = 'pass'`; re-coded on `src/python/physics/`, the engine is not imported): after the hop and the tick, two
  chronons on one pixel whose current roots have <a, theta> = -<b, theta> = +-1 (the bit they have just hopped on) are
  both reflected in theta, (a, b) -> (s_theta a, s_theta b). Read in the frame of tick 0 (a0 = W^(-t) a, how DECK-PLAN
  names kinds) that is the reflection in c = W^(-t) theta, t the tick count after the hop. Bits +-2 (the roots
  +-theta themselves) do not fire, as in the engine.
- Kinds: core's old labels (`labels.old_label`), read in the frame of tick 0; +-u2 are called light (old label
  Higgs_10_6). A naming, put in.
- "Held on one pixel" is an idealisation; it is shown below to be exactly a uniform sheet (the pair on every pixel).

## Tested
Part 0: the pure-tone roots from the bits. Part 1: one and two reflections of a resting opposite pair; one fixed
reflection on the 120 lines; the elements commuting with W. Part 2: the ladder held on a pixel (all 120 opposite
pairs, all 57,600 ordered pairs), the same with the hop for an isolated pair, a uniform sheet; one meeting for
every ordered pair of roots and every phase (60), by drift class.

## Predicted (before the run; full text in `predictions.md`, written before `run.py`)
Coordinator's, verbatim: "The ladder is closed. The reflections come from a finite group, so the 'runaway' returns to
the starting pair after a whole number of days. No resting pair reaches the light pair +-u2 in one reflection that
keeps the sum. Some reach a period-3 or period-5 pure root. A reversible assignment of all 63 resting pairs to
pure-tone pairs is impossible with one root a chronon, because there are only 14 pure lines. The rung reached does
depend on the drift classes. I do not predict a clean threshold."
Mine, P1 to P8: see `predictions.md`.

## Runtime
`run.py` 10.5 s; `analysis2.py` 2.7 s (full tallies of what `run.py` only sampled; same round, no new question).
`dashboard.html` (rewritten at each stage from the same data as `progress.json`), `run.out`, `analysis2.out`.

## Results
Marks: [exact] every case enumerated in integers; [by hand]; [reading].

### Part 0: the pure tones [exact]
Every root: g_t = f/30 + (period 2) + (period 3) + (period 5), remainder zero (Fractions, all 240).
Pure roots: period 2: 2 (+-u2, counts (0,30), sigma +-2); period 3: 6 (counts (10,20), f = 0); period 5: 20
(counts (18,12), f = 0); steady only: 0. Confirms CRY-1556 (A2).
All 26 of period 3 and 5 have sigma = 0. So of the 63 resting lines, 13 ARE pure lines (3 + 10); 50 are not.
The 14 pure lines are those 13 and the light line.

### Part 1 (question 4) [exact unless marked]
For an opposite pair every c keeps the sum: (a, -a) -> (s_c a, -s_c a).

**(a) Light.** One reflection never takes a resting root to +-u2:

    s_c a = u2  =>  a = s_c u2,   sigma(s_c u2) = 2 - <u2, c>^2  in {2, 1, -2},  never 0      [by hand; checked on all c]

Two reflections do, for every one of the 126 resting roots (distance to the light line: 2 for all 126; 1 for the 112
with sigma = +-1) [exact; by hand: the stabiliser of u2 is transitive on the 126].

**(a) Period 3 and 5.** s_c a = p iff <a, p> = +-1. Of the 100 resting non-pure roots: all 100 reach a period-5 root
in one reflection; 90 reach a period-3 root; the 10 that do not are the class (E,Q) = (24,6), |f| = 6 (e, u,
leptoquark, other; they need two). Number of lines c (of 120) that take a to a pure root, by the class of a:

| counts of a | \|f\| | resting roots | lines c to light | to period 3 | to period 5 |
|---|---|---|---|---|---|
| (16,14) | 2 | 60 | 0 | 2 | 6 |
| (18,12) | 4 | 30 | 0 | 2 | 4 |
| (24,6) | 6 | 10 | 0 | 0 | 4 |
| (18,12), pure 5 | 0 | 20 | 0 | 0 | 6 |
| (10,20), pure 3 | 0 | 6 | 0 | 2 | 0 |

The numbers depend on the counts class only, not on the kind (37 rows by kind in `results.json`, `part1a.table`;
kinds present: e, e^c, nu, nu^c, u, u^c, d, d^c, gluon, room_carrier, Higgs_10_6, leptoquark_3_2, other).
**With the bit's own root (c on theta's ring, the only c "passing the bit" uses): none.** sigma(W^(-t) theta) =
(-1)^t, so a resting root goes to sigma = +-1, which no pure root has [by hand; 0 of 100 computed].

**(b) One fixed reflection on the 120 lines.** s_c is an involution of the lines. Number of the 50 non-pure resting
lines it sends onto pure lines:

| class of c | lines c | sent onto pure lines |
|---|---|---|
| resting, (16,14) | 30 | 8 (2 of period 3, 6 of period 5) |
| resting, (18,12), not pure | 15 | 6 (2 + 4) |
| resting, (24,6) | 5 | 4 (0 + 4) |
| pure (13 lines), sigma = +-1 (56), light (1) | 70 | 0 |

Maximum 8, reached by 30 reflections; each swaps 8 non-pure resting lines with 8 pure ones and keeps all 63 resting.
None reaches the light line.
**Elements that commute with W.** W's eigen-blocks have ranks 1, 1, 2, 4 (steady, period 2, 3, 5). The centraliser of
W in E8's Weyl group has order 60 (W's powers and -1); its involutions are 1, -1, s_(u2) = W^15 and -s_(u2). Every
one of the 60 keeps each root's period (pure stays pure, non-pure stays non-pure) and |sigma|: 0 roots moved from
non-pure to pure [exact]. By hand, also for anything that sends W to a power of W: the pure roots are the roots lying
in one eigen-block, and such an element keeps the blocks.
**Plainly.** With one root a chronon: a resting pair cannot become the light pair in one sum-keeping reflection; it
can in two. A map of all 63 (or of the 50) resting lines onto pure lines that can be undone does not exist: there
are 14 pure lines, 13 of them already among the 63; the best single reflection exchanges 8 with 8; nothing that
respects the tick exchanges any. (c) skipped.

### Part 2 (question 2): the ladder
**Held on one pixel, opposite pair [by hand, then exact].** s_theta fixes every root with <., theta> = 0, so "reflect
on bit ticks" is the same map on every tick:

    a -> s_theta W a   (except the one tick where W a = +-theta, bit +-2, left alone)
    s_theta W = s_8 s_7 s_6 s_1 s_5 s_3 s_2 s_4 = C, E8's own Coxeter element: order 30, C^15 = -1

Checked: C is the product of the eight simple reflections, order 30, C^15 = -1; the tick of the held pair differs
from C at exactly two roots, W^(-1)(+-theta). So the ladder is E8's Coxeter element seen from the turning frame:
a0(t) = W^(-t) C^t a. (the working rules's remark that E8's own Coxeter element "is a different element" from the tick: here
the two meet; the meeting rule turns one into the other.)
- Closed: all 120 opposite pairs (63 resting) return to the same pair at the same phase after exactly 30 ticks,
  one day.
- Reflections a day: 8, 12, 16 or 20 (30 lines each; of the 63 resting: 14, 15, 18, 16). Distinct pairs visited:
  8 to 20.
- Each reflection moves both structure-given numbers by exactly one step [by hand, checked on every firing]:

      sigma_1' = sigma_1 - g (-1)^t,  sigma_2' = sigma_2 + g (-1)^t      (<theta, u2> = 1)
      f_1' = f_1 - g,  f_2' = f_2 + g                                      (f(theta) = 1, W-invariant)

  So the partners have opposite drifts (+-1, -+1) after the FIRST reflection (tick 1 to 7), every time; on the
  held ladder sigma runs 0, +-1, 0, +-1, ... (4 of 63 pass through +-2).
- Pure rungs on the ladders of the 63 resting pairs: light on 4, period 3 on 20, period 5 on 30, none on 9. From
  the 50 non-pure ones: light after 2 reflections (starts -d 3 at tick 4, -u 2 at tick 3) or 4 (-nu 2 at tick 11,
  one Higgs_10_6 at tick 12), all four of counts (16,14), |f| = 2; never for 46. Period 3: after 2, 4 or 6
  reflections for 17, never for 33. Period 5: after 2 to 8 for 20, never for 30. Always an even number (sigma's
  parity).
- Check against DECK-PLAN: e 1 + -e 1 -> u^c 1 + -u^c 1 -> leptoquark pair -> -e^c 2 + e^c 2 -> triplet pair ->
  u^c pair -> triplet -> room_carrier -> Higgs_10_6 -> -e^c 4 + e^c 4 -> e 1 + -e 1 -> -u 3 + u 3 -> ...; day sums
  6, 5, 4, 3, 2, 1, 2, 3, 4, 5, 6, ...; reproduced. 20 reflections a day (ticks 3 to 7, 9 to 13, 18 to 22, 24 to 28),
  15 distinct pairs, no pure rung, no light. DECK-PLAN's "six rungs a day" is the electron's own six bit ticks; on
  the ladder the root changes and with it the bits: 20, not 6.
**Held, every ordered pair [exact].** The held tick is a permutation of the 57,600 ordered pairs, so every ladder is
closed. Period (same pair, same phase of the day), in days: 1: 18,476 pairs; 2: 8,712; 3: 4,680; 4: 8,320; 5: 3,300;
6: 2,880; 7: 4,144; 8: 960; 10: 2,600; 12: 2,880; 18: 648. Longest: 540 ticks. For the 21,910 ordered pairs with
sigma(a) = -sigma(b) that are not opposite: 5,870 never fire; the rest close in 1 to 7 days (30 to 210 ticks) with
4 to 48 reflections; pure rungs: period 5 on 11,440, period 3 on 6,282; relative drift on the ladder never above 2.
**A uniform sheet is the held ladder [exact on an 8 x 8 torus, 60 ticks; by hand].** The pair (a, b) on every pixel:
all a's hop together and all b's hop together, so every pixel again holds exactly one of each and they meet on
every tick: the sheet's roots are the held ladder's, for the 63 resting pairs and 60 random pairs. The holodeck's
disc is this, away from its edge.
**With the hop, one isolated pair [exact; layout (ii), 1,200 ticks, all four link phases].** Every one of the 63
resting opposite pairs is reflected exactly ONCE. The two hop apart on their first bit (+g and -g), come back to one
pixel, and fire at the first such return on a bit (tick 2 to 60; 1 to 12 ticks together before it); then they hold
sigma = +-1 and -+1 and part for good, one pixel a tick between them (final separation 1,140 to 1,194 after 1,200
ticks). No second rung. All pairs with sigma(a) = -sigma(b): resting ones 0 or 1 reflection (1 for 5,106 or 5,218
of 15,876 by link phase), |sigma| = 1 and 2: none; none recurs.

### The drift question: one meeting, all 57,600 ordered pairs x 60 phases [exact]
Fires iff the two bits are opposite and +-1. Outcome always (sigma_1 -+ 1, sigma_2 +- 1): the relative drift changes
by exactly 2; the day sums by 1 each.

| \|sigma_1 - sigma_2\| in | cases | fires | share | relative drift out | reflections in the chain, isolated with the hop |
|---|---|---|---|---|---|
| 0 | 1,329,000 | 93,960 | 783/11075 = 7.1% | 2 | 1 |
| 1 | 1,706,880 | 181,680 | 757/7112 = 10.6% | 1 (175,200) or 3 (6,480) | 1 (180,480) or 2 (1,200) |
| 2 | 406,560 | 94,080 | 28/121 = 23.1% | 0 (93,960) or 4 (120) | 2 (93,960) or 1 (120) |
| 3 | 13,440 | 6,480 | 27/56 = 48.2% | 1 | 1 |
| 4 | 120 | 120 | 1 | 2 | 1 |

By drift classes (share that fires -> outcomes): (0,0) 9/98 -> (+-1, -+1); (+-1, 0) 3/28 -> (0, +-1) mostly,
(+-2, -+1) rarely; (1,-1) 365/1568 -> (0,0), and (2,-2) in 60 cases; (1,1) 27/1568 -> (2,0) or (0,2);
(+-2, 0) 3/14 -> (+-1, +-1); (2,-1) 27/56 -> (1,0); (2,1) 1/56 -> (1,2); (2,-2) always -> (1,-1). Full table in
`results.json`, `drift.by_sigma_pair`.
- The share that fires rises with the relative drift, 7% to 100%.
- Selection rule, exact: a chronon's drift class moves one step a meeting. So a resting chronon never comes out as
  light or as any pure root; light (+-u2) comes out only of a chronon that came in with |sigma| = 1; the light PAIR
  comes out only of an opposite pair with sigma = (+-1, -+1) (relative drift 2), namely a = u2 - W^(-t) theta with
  its opposite, at that one phase t of the day (30 lines, one phase each). Period-3 and period-5 roots come out only
  of a chronon with |sigma| = 1; two pure roots at once only from relative drift 2 (or two same-way drifters).
- Two that meet head on with drifts (1,-1) mostly stop: (0,0) in 43,740 of 43,800 firings; isolated, they then fire
  once more and part again (2 reflections).
- Height. Three structure-given choices: (i) the day sum |f|: one step a reflection whatever the drifts, bounded by 6;
  (ii) the drift class: one step a reflection; (iii) the number of reflections before the two part: 1 or 2 with the
  hop, 2 exactly when the first leaves them with equal drift. The answer "does the rung depend on the relative
  drift" depends on the choice: no for (i), yes for (ii) and (iii). Count-class pairs coming out are disjoint
  between relative drift 0, 1 and 2 (7, 10, 11 new ones; 3 and 4 add none) because the counts classes sort by
  |sigma|; kind pairs first seen above relative drift 0: gluon with anything and W_boson + light (at 1), gluon +
  gluon and light + light (at 2).

## Predictions: held or failed
Coordinator's:
1. "The ladder is closed ... a whole number of days": HELD. One day for every opposite pair; 1 to 18 days over all
   pairs (held on a pixel, equivalently a uniform sheet). For one isolated pair with the hop there is no ladder:
   one reflection, then the two part.
2. "No resting pair reaches the light pair in one reflection": HELD, exact (two are needed and enough).
3. "Some reach a period-3 or period-5 pure root": HELD for a general c (100 of 100 period 5, 90 of 100 period 3);
   with the bit's own root, as passing the bit has it: none in one meeting.
4. "A reversible assignment of all 63 ... impossible": HELD (14 pure lines, 13 of them among the 63; at most 8
   exchanged by one reflection; none by anything commuting with the tick).
5. "The rung reached does depend on the drift classes": HELD for drift class and chain length; NOT for the day
   sum, which moves one step whatever the drifts.
6. HELD as to height; but there is an exact selection rule that acts like a
   threshold of one step: light and the pure roots come out only of chronons that drift, the light pair only of
   relative drift 2.
Mine: P1, P2, P3, P5, P6 held. P4 held (guess "at most about 10"; it is 8). P7 held in the number (one reflection)
but my reason was wrong: I wrote that after the first hop they are apart for good or meet without firing; they come
back and fire once, then part. P8: the selection rule held; "not a dependence on sigma_1 - sigma_2" FAILED: the share
that fires rises from 7% to 100% with the relative drift.

## Slips
- P7's mechanism (above).
- `run.py` sampled the kinds coming out of a meeting (every n-th firing, 30 phases); the full tallies are in
  `analysis2.py` / `results2.json`. The kind lists in `results.json` (`top_kinds_sampled`) are samples.
- "None via theta's ring" was computed before I saw it is one line by hand.
- `hop_run` has an unused `first_meeting` argument.
- `held_ladder` reports the period of (pair, phase of the day); the sequence of names alone can repeat earlier
  (the electron pair is back at e 1 + -e 1 after 10 reflections, at another phase).

## Limits
- The meeting rule is a put-in; so is the reading of kinds at tick 0 by core's old labels (reading B). Nothing here
  says the rule is forced. Layout (ii) only for the hop; the held ladder and the single-meeting table do not use a
  layout.
- "All phases" tables every ordered pair on one pixel at every phase; it does not ask whether two chronons with
  those drifts can arrive on one pixel at that phase (an approach geometry was not built). Shares are over pairs
  and phases with equal weight.
- Exactly two on a pixel. Three or more, and the edge of a sheet, not studied.
- Not Lean. No hostile read. No comparison with measurements.

## What is new relative to which record
- CRY-1821 (open question): answered as counting. New: one sum-keeping reflection never reaches light, two always
  do; the table of pure roots reached by counts class; at most 8 lines exchanged by one reflection; the centraliser
  of W (order 60) keeps pure and non-pure apart; passing the bit reaches no pure root in one meeting from rest.
- CRY-1819 (open question): answered for the put-in rule. New: the held ladder is E8's Coxeter element in the turning
  frame, closed in one day; each reflection is one step of sigma and one step of f; the isolated pair has one rung;
  the table of a meeting against drift classes with the selection rule.
- CRY-1556 (A2): the 2, 6, 20 reproduced; new beside it: all 26 of period 3 and 5 rest (sigma = 0), which run 2139's
  look had as "26 do not drift at all".
- CRY-973 / CRY-975: used (the three turns); new: the centraliser's order and its four involutions.
- CRY-1812 (the hop): reproduced from its saved paths, used unchanged. CRY-1815: a different rule (one-way); not rerun.
- CRY-945: its bracket statement (e and its positron make a wire) is untouched; here the pair stays two roots.
- DECK-PLAN (no record): its chain reproduced; corrected: 20 reflections a day for the electron pair, not six;
  its light pair after two meetings confirmed as the minimum; its uniform disc explained as the held ladder.

## Files
`predictions.md`, `run.py`, `run.out`, `results.json`, `analysis2.py`, `analysis2.out`, `results2.json`,
`progress.json`, `dashboard.html`, `lab_notes.md`.
