# run2152: both inputs on the plate: the fixed theta and the root two chronons make (7 Dec)

Run 2151 took our input alone (the ninth reflection only at a meeting, in the root the two make): bound pairs at rest,
lonely chronons frozen, nothing travels, no light, a pair can never form. Runs 2139/2146 took theta alone: travel, light
(+-u2), counts kept, no pair bound by meetings. Here both together, in every way of combining them that the brief names.
Words: chronon (here one root), pixel, the plate, the hop, tick, day. c = s8 s7 s6 s1 s5 s3 s2 s4 (the eight reflections,
E8's own Coxeter element), W = s_theta c (asserted in `common.py`), u2 = (1,2,2,3,2,2,1,1), sigma = <a, u2> the drift
class, f the day sum, (E, Q) the counts. x = (x_1..x_4) the four link coordinates, T = x_1 + x_2 + x_3 + x_4 the
lattice's own time, twice the space part = x . ((1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)).
Kinds: [exact] integers, every case enumerated; [computed] a seeded sample (seed 2152); [by hand]; [reading].

## Searched first
`registry.py find` and `seen.py`, before any script:
- "bound pair capture theta meeting root": 0 records, 0 lines. "pair forms capture arrow bijection plate": 0 and 0.
- "both inputs": 12 records, none on the plate (BOT-060, BOT-147 ..., the old map's gates; not used).
  "light absorbed bound pair": 0. "capture": 4 (CRY-1309, a ray's capture threshold; CRY-1831).
- Read: run 2151 (CRY-1832) with its `common.py`, `pairs.py`; run 2146 (CRY-1831: R3 keeps a - b; periodic or parted);
  run 2142 (CRY-1815: the full hop); `notes/plate-hostile-read-2026-12-07.md` (periods 4, 12, 20, 60; the link order is a
  put-in; "starts", not "pairs"; under run 2151's rule a pair can never form and nothing travels).
Nothing found on file that runs the two inputs together.

## The rules tested
    free hop (theta):  (x, a) -> (x + g n_j, W a),   g = <W a, theta> = -<c a, theta>,   j = 1 + (t mod 4)
    meeting root:      two on one pixel:  r = a + b if <a,b> = -1,   r = a - b if <a,b> = +1,   none for 0, +-2
    meeting (dots):    a -> s_r a = a - <a,r> r,   hop e <a, r> on link j
        product -1:           (a, b) -> (-b, -a),  both hop +e
        product +1, `own`:    each uses own minus other:  (a, b) -> (b, a),  both hop +e
        product +1, `one`:    one mirror r = a - b (a the one listed first):  (a, b) -> (b, a),  a hops +e, b hops -e

- **A**: every chronon does the free hop; then, where two share a pixel with product +-1, both are reflected in r.
- **A'**: the meeting first (roots and pixels as at the start of the tick), then the free hop of all.
- **B**: decided at the start of the tick: a chronon that meets gets c and the reflection in r = c a +- c b (run 2151's
  tick: (a, b) -> (-c b, -c a) for -1, (c b, c a) for +1, hop +e) INSTEAD of the free hop; all others hop freely.
- **F**: A and B with both reflections as full E12 reflections (run 2142's form) on the four link coordinates:
  p = S_j(x) - <a1, theta>, a <- a1 + p theta, x_j <- x_j + p, S_j(x) = sum_(i != j) x_i; at a meeting the reflection in
  -n_j - s r, p = S_j(x) - <a, s r> (s = +1 run 2142's form, s = -1 the brief's sign; both run).
- More than two on a pixel: **V0** nobody meets (main line); **V4** a pair meets if each is the other's only partner
  (product +-1) on the pixel (the check).

### Every put-in
1. The free hop with the fixed theta (CRY-1812), with what the hostile read named: the link order j = 1 + (t mod 4), the
   bit read after the tick, the standard order of the nine.
2. Our input (CRY-1832): at a meeting the ninth reflection is in the root the two make.
3. **How the two are combined**: A, A', B, F. Each is a put-in. In B also: "meets" is decided at the START of the tick.
4. The sign e of the meeting's hop. e = +1 is the brief's hop +<a, r> (run 2151's e = -1); theta's own form would be
   e = -1. Main line e = +1; e = -1 run for A and B on one pixel (300 ticks): the same outcome counts.
5. Product +1: `own` or `one`. 6. Three or more on a pixel: V0 or V4.
7. **What a pixel is**: a point of the link lattice Z^4 ("link", as run 2151; needed for F) or a pixel of the plate in
   layout (ii) of run 2139 ("plate", as run 2146). Both run; several counts differ (said at each).
8. For the small plate: a torus of 12 x 12 pixels (plate) or 4^4 points (link), 36 chronons, 6 seeds.

## Predicted
`predictions.md`, written before any script: the coordinator's C1 to C6 (verbatim) and mine M1 to M11.

## Files and runtime
`engine.py` (one tick, all variants), `pairs.py` (643 s), `sets.py` (38 s, run twice), `full.py` (35 s), `bij.py` (4 s),
`check.py` (slow check on root vectors: 480 systems x 40 ticks, 5,288 chronon-meetings, 0 mismatching ticks),
`make_dashboard.py` -> `dashboard.html` (static), `results.json`, `*.out`. About 13 minutes of compute: over the ten
asked for (see Slips).

## Results

### 0. By hand, checked in every run
- Linearity of the free hop: x_a - x_b hops by <W(a - b), theta>, x_a + x_b by <W(a + b), theta>, on the same link.
- A meeting of product -1 keeps a - b and reverses a + b; with `own` a +1 meeting exchanges the two roots; both give the
  two the SAME hop +e. So in A and A' with `own`:

      x_a - x_b  is the free pair's at every tick (up to which of the two is called a),

  and only the centre changes: by 2e n_j per meeting, and, after a -1 meeting, by a + b -> -(a + b) in every later hop.
- In the link lattice the four link phases are one case (a cyclic relabelling of the links; checked on A, 240 ticks:
  the positions are the cyclic shift). On the plate phases 2, 3 are 0, 1 with the two axes exchanged (checked on B).

### 1. Pairs on one pixel: all 57,600 ordered pairs, 600 ticks (undecided ones to 2,400) [exact]
Link lattice (one phase = all four); starts by outcome:

| variant | product -1 (13,440) | product +1 (13,440) | product 0 (30,240) |
|---|---|---|---|
| A, `own` | returned 492, parted 12,948 | returned 1,456, parted 11,984 | returned 2,100, parted 28,140 |
| A', `own` | the same | the same | the same |
| A, `one` | the same | **1,456 stay near and never return**, parted 11,984 | the same |
| B, `own` | **bound from the start 13,440** | **bound from the start 13,440** | the same (no meeting) |
| B, `one` | bound from the start 13,440 | 1,456 stay near, parted 11,984 | the same |

Plate, layout (ii), phase 0 and phase 1 alike in these counts: A `own`: -1: returned 4,144, parted 9,296; +1: returned
7,056, parted 6,384; 0: returned 10,584, parted 19,656. B `own`: all 26,880 of product +-1 bound from the start.
- **A binds nothing.** Separation = the free pair's at every tick: 57,600 of 57,600 (`own`; link and plate), so "returned"
  is exactly the free pair's "returned". On the plate these are the pairs of equal drift class ((0,0): 4,032, (1,1) and
  (-1,-1): 56 each for product -1; all unequal classes part); the totals 22,150 a phase are run 2146's 88,600 / 4 and the
  4,144 are its 16,576 / 4. In the link lattice equal classes are not enough (the two must also keep step in T):
  only 4,314 of 57,600 starts stay together, and for product -1 only classes (0,0) (492).
- **A with `one`:** a +1 meeting sends the two 2 links apart; of the 8,624 +1 starts with a meeting none keeps the free
  separation. The pairs that would return stay near (within a few links) and never come back to their start, because
  the start state has no past (section 3).
- **A' is A with the meeting's hop on the next link**: same outcomes, periods and speeds; the centre's displacement is
  turned by one link (e.g. (4,0,0,0) for (0,0,0,4)).
- **B:** every pair of product -1 on one pixel is bound for all 600 ticks (and +1 with `own`), whatever the classes:
  (a, b) -> (-c b, -c a), hop +e on each link in turn. After 600 ticks x = (150,150,150,150) for all 26,880: T + 1 a tick
  for each, no motion in space per four ticks; on the plate a loop of four pixels. This is run 2151's pair, unchanged.

**Does anything bound travel?** B: no. A: the pairs that return WITH meetings (not bound by them) do:

| | starts | periods | centre travels in space | fastest (light is 0.5) |
|---|---|---|---|---|
| link, -1 (classes (0,0)) | 492 | 20, 24, 40, 60, 120 | 444 | 0.0722 |
| link, +1 `own` | 1,456 | 12, 20, 60 | 1,136 | 0.2976 |
| plate, -1, phase 0 | 4,144 | 12, 20, 40, 60, 120 | 3,820 | 0.2693 |
| plate, +1 `own`, phase 0 | 7,056 | 12, 20, 60 | 5,712 | 0.3 |

Speed = |space part of the centre's displacement| / period, light 1/2 a tick for E12's form. The class (0,0) pairs of
product -1 travel although a free chronon of class 0 does not drift (run 2146's gliders, here with the common hop
added); [reading] the fast ones (0.2 to 0.3) are two streams of class +-1 drifting together. Nothing reaches 1/2.

### 2. Formation: two free chronons one link apart [exact, 57,600 ordered pairs each]
A: no capture ever (a bijection on two chronons, section 3); the same outcome counts as on one pixel.
B, `own`:

| start | captured | of product -1 / +1 | capture tick (first, median, last) |
|---|---|---|---|
| link, b at n_1 | 7,486 (13.0%) | 3,398 / 4,088 | 2, 2, 56 |
| link, b at n_2 | 3,878 (6.7%) | 1,358 / 2,520 | 3, 3, 58 |
| link, b at n_3 | 2,986 (5.2%) | 802 / 2,184 | 4, 8-9, 59 |
| link, b at n_4 | 2,488 (4.3%) | 640 / 1,848 | 5, 10-13, 60 |
| plate, b at +e1, phase 0 / 1 | 12,786 / 12,194 (22%, 21%) | 5,898 / 6,888; 5,586 / 6,608 | 2 .. 60 |
| plate, b at +e2, phase 0 / 1 | 8,792 / 9,660 (15%, 17%) | 3,640 / 5,152; 4,004 / 5,656 | 3 .. 60 |

- **Pairs form.** Every start in which the two land on one pixel with product +-1 at the start of a tick is captured and,
  alone, stays bound to tick 600 (0 exceptions; captured = met at every tick from the capture on). Every capture
  happens within the first 60 ticks: the free relative motion repeats after 60, so two that have not met by then never do.
- Captured pairs come from every pair of drift classes (e.g. link, n_1, product -1: (0,0) 1,160, (-1,0) and (0,1) 758
  each, (-1,1) 600, ...). With `one` the +1 landings part again (b at n_1: 3,398 captured, all of product -1).
- **Can it break up again?** Alone: never. With a third chronon: yes (sections 4, 5, 6).

### 3. Is one tick a bijection? [exact; two chronons on the line of the tick's link, targets up to 4 links apart]
Labelled states (a, b, k), 518,400 targets (unordered: 259,320):

| variant | no past | two pasts | where the two-past states are |
|---|---|---|---|
| A `own`, A' `own` | 0 | 0 | a bijection on two chronons |
| A `one` | 13,440 | 13,440 | no past: +1 on one pixel; two pasts: +1 two links apart |
| A' `one` | 13,440 | 13,440 | |
| B `own` | **15,680** (unordered 7,840) | **15,680** (7,840) | all on one pixel: 9,296 of product -1, 6,384 of +1 |
| B `one` | 22,680 | 22,680 | 9,296 of -1 on one pixel; 13,384 of +1 two links apart |

- B: the states with two pasts are bound pairs: "was bound a tick ago" and "has just landed". The states with no past
  are two chronons of product +-1, 1 to 3 links apart on the link of the tick, that would have had to hop freely off
  one pixel. Of the 13,440 bound states of product -1, 9,296 have two pasts and 4,144 one. [by hand] 9,296 is the number
  of ordered -1 pairs with <a - b, theta> != 0; it equals the number with <a - b, u2> != 0 (the pairs that part on the
  plate) because theta and u2 are both roots.
- **The arrow in B is put in**: it is the clause "decided at the start of the tick". Read at the end of the tick the same
  rule would only release. Nothing computed here chooses between the two.
- **A with three chronons is not a bijection under V0** [by hand; 2,000 of 2,000 sampled constructions]: a pair hopped
  by its meeting onto the pixel of a third lands in a state that is also the image of the three sitting there.

### 4. Light (+-u2) [exact unless said]
- Free light is unchanged: +-u2 alternate, one link a tick, (0,4,0) in twice the space part per four ticks: 1/2 a tick.
- **On one chronon** (2 x 240 roots; one pixel and the eight neighbours along links; link lattice, `own`):
  B: one pixel: captured for all 112 of product -1 and all 112 of product +1; never for product 0 (252) or +-2;
  neighbours: captured 56 (-1) and 110 (+1) of 1,792. A: 222 starts meet and part (56 on one pixel, 166 from a
  neighbour), none stays. Light has product 0 with every period-3 and period-5 root: they never meet it.
- **On a bound pair** (B; all 6,720 pairs of product -1 x +-u2 on the pair's pixel; 300 ticks; link lattice):

| | pair never disturbed | pair skips its meeting, together again, light goes on | light bound to one of the two, the other free | all three free |
|---|---|---|---|---|
| `own`, V0 | 0 | 4,690 | **3,112** | 5,638 |
| `own`, V4 | 2,736 | 2,959 | 3,616 | 4,129 |
| `one`, V0 | 0 | 4,690 | 146 | 8,604 |
| plate, `own`, V0 | 0 | 7,546 | 2,674 | 3,220 |

  So light can pass, break the pair, or take a partner (an exchange). Free +-u2 at the end (link, `own`, V0): none in
  3,058 systems (absorbed), one in 10,214, **two in 168** (one of the pair's chronons leaves as +-u2: c carries a root
  through +-u2, and it is set free while there: emitted).
- Under V0 light whose products with both members are 0 still breaks the pair in 2,036 of 4,032 such systems (three on a
  pixel: nobody meets, all three hop freely, the two part if their bits differ). Under V4 these 4,032 split 2,736
  undisturbed, 265 together again, 504 exchange, 527 all free (the later ones after the pair's roots have turned under c).
  **The fate of a bound pair under passing light depends on the V0 / V4 choice.**

### 5. Threes and fours [threes of products -1: exact; the rest computed]
Chronons in a pair bound for the last 60 ticks, at tick 600 (systems):

| start on one pixel | A (V0 = V4 unless said) | B, V0 | B, V4 |
|---|---|---|---|
| all 2,240 threes of products -1, link | none bound; 22 return, none with meetings | 307 end with a bound pair, 1,933 with none | the same |
| the same, plate, phase 0 / 1 | none bound; 156 / 197 return (70 / 77 with meetings) | 1,106 / 860 with a bound pair | 1,109 / 864 |
| 2,000 random threes, link | none | 998 with a pair | 1,469 |
| 2,000 random fours, link | none | 1,223 one pair, 166 two pairs | 1,360 and 267 |
| 2,000 random fours, plate | none; 16 return (V0) | 1,092 and 290 | 1,256 and 385 |

- No three is bound as a three under any variant: at most a pair with the third free. In B pairs form AND break inside
  these small sets (threes of -1, link, V0: 329 runs of meetings begun, 22 ended; plate: 1,894 begun, 774 ended).
- A: pairs meet often (random fours on the plate: 66,686 runs of meetings in 2,000 systems) and nothing is held.

### 6. A small plate: 36 random chronons, 6 seeds, 2,000 ticks [computed]
Share of chronons meeting at a tick (under B: in a bound pair), every 100 ticks, mean of 6 seeds:

| | share, ticks 100 .. 2,000 | runs of meetings ended (all seeds) | 60 ticks or longer | longest |
|---|---|---|---|---|
| plate 12 x 12, B `own` V0 | 0.46, 0.49, 0.52, 0.47, 0.56, 0.40, 0.57, 0.35, ... 0.31, 0.35, 0.36 | 4,815 | 314 | 378 |
| plate, B `own` V4 | 0.67 ... 0.44, 0.48, 0.47 | 3,053 | 512 | 853 |
| plate, B `one` V0 | 0.28 ... 0.19 | 6,234 | 93 | 240 |
| plate, A `own` V0 | 0.04 to 0.14 | 10,393 | 0 | 11 |
| link 4^4, B `own` V0 | 0.40, 0.44, 0.46 ... 0.27, 0.28, 0.22 | 3,944 | 141 | 153 |
| link, B `own` V4 | 0.52, 0.62 ... 0.33, 0.34 | 3,073 | 452 | 366 |

- **B: pairs form and break all the time** (700 to 900 formed and as many broken per seed, plate V0). The share in bound
  pairs goes up and down and, in these runs, falls slowly; it does not "only grow". A bound pair lives until something
  lands on it. At tick 2,000 the plate holds free streams and a few pairs (0 to 16 chronons per seed in a pair that has
  lasted 60 ticks). No larger set: never four meeting on one pixel at the end (0 in all runs).
- **Light is made and lost under B**: the number of +-u2 per seed is 0.5 at the start and wanders between 0 and 0.5
  (plate); under A it stays exactly as at the start, and so does the sum of all E (561.2 at every reading); under B the
  sum of E wanders (561 to 582).
- Under B the number of different roots in use falls (about 34 to 28 by tick 2,000); under A and free it stays near 33.

### 7. What is kept [exact, from the pair runs]
| | A, A' (`own`) | B, bound pair |
|---|---|---|
| a - b | as the free pair's, every tick: all 13,440 (-1); up to sign for +1 | up to c: a - b -> c (a - b) (run 2151) |
| a + b | up to sign (reversed at each -1 meeting) | up to -c |
| abs(sigma_a - sigma_b), abs(sigma_a + sigma_b) | 57,600 of 57,600 | 0 of 26,880 |
| E_a + E_b (so Q too) | **57,600 of 57,600** | **0 of 26,880** |
| f_a + f_b (signed) | +1: all; -1 with a meeting: 596 of 4,772 (the sign turns) | 0 |
| T_a + T_b = the free pair's + 2e (meetings) | +1: 8,624 of 8,624; -1: 1,684 of 4,772 | T + 2e a tick for the pair |
| E12 norm n(a) + q(x) | not kept (dots only: the root stays a root while x moves) | not kept; F keeps it and binds nothing |

A keeps the counts and the classes of every pair because (a, b) -> (-b, -a) or (b, a) only hands the two roots over
(-b has b's counts). B's bound pair turns under c, which keeps nothing that is read with W.
The pair's lattice time against its sum's: in A the -1 meeting reverses a + b, so T_a + T_b is not the free sum's; in
B the pair's T grows by 2e a tick whatever f(a + b) is.

### 8. The full forms F [exact; from x = 0, 50 ticks, all 57,600 pairs, both signs s (identical tables)]
- Full hop alone: the E8 part leaves the roots at tick 2 (60 roots) to 16 (2); none is a root after 16 (run 2142).
- **A-F**: product -1: 8,876 never meet, 4,564 meet once (4,144 at tick 1; 420 first at ticks 5 to 10), none twice.
  Product +1 `own`: up to 5 meetings, the last at tick 13 at the latest; `one`: at most 1. Product 0: none.
- **B-F**: product -1: exactly 2 meetings (ticks 1, 2), as run 2151's F; +1 `own`: 2; `one`: 1. Then the full hop.
- Everything stretches by 1.2612 a tick (1.2609, 1.2612, 1.2612 read at ticks 30, 36, 42 over four ticks); no E8 part is a root at tick 50; nothing
  is on one pixel at tick 50. Box {-2..2}^4 x 4 phases x 40 pairs of product -1: A-F at most 2 meetings (last at tick 5),
  B-F at most 7 (last at tick 7), as in run 2151's larger box.
Nothing is bound by F in any combination.

### 9. Thirds and fifths [exact]
- W keeps the six period-3 roots and the twenty period-5 roots; c keeps neither. W^10 fixes 72 roots, c^10 none.
- **A shows W's periods**: pairs inside the six return with periods 12 and 24 (30 of 30; plate 12), inside the twenty
  with 20 and 40 (380 of 380); a chronon with its own W^10 image (168 pairs, products +1: 162, -1: 6) returns in all 168
  with meetings, periods 12, 24, 60, in the link lattice too. All periods of returning pairs with meetings are 12, 20,
  24, 40, 60, 120.
- **B's binding sees only the product**: every +-1 pair inside the six (24) and the twenty (240) is bound and leaves
  its set (c); a chronon with its c^10 image (240 pairs, all of product -1) is bound in B, and under A parts in 234 of
  240 (link). What is bound runs on c: (a, b) -> (c^2 a, c^2 b) per two ticks, swapped after 15, back after 30, c^10 a
  third (run 2151). Which pairs GET bound is decided by the free streams, which run on W: both show, in different places.

### 10. Order [computed: 6 chronons on 2 pixels, 6 ticks, list shuffled, 300 trials]
Pixels: everything is computed from the values at the start of each half step, so their order cannot matter.
Chronons: `own`: 0 of 300 differ in A, A', B, with V0 and V4. `one`: 101 to 126 of 300 differ in every variant.

## The predictions
- **C1 held for product -1 and for +1 with `own`; failed for `one`.** Separations are the free pair's (57,600 of 57,600);
  nothing is bound by meetings. "Equal drift class stay near" holds on the plate; in the link lattice equal classes are
  not enough (4,314 of 57,600 stay). One clause is too narrow: the -1 meeting also reverses a + b, so the centre and its
  lattice time are not the free ones plus the common hops (1,684 of 4,772).
- **C2 held for a pair alone, failed in "never break".** Bound for ever alone; captured on landing; 15,680 labelled states
  with two pasts; light captured by all 224 partners of product +-1 on its pixel. But a third chronon landing on the
  pixel breaks the pair (V0 always interrupts it).
- **C3 held.** B: T only. A: pairs that return with meetings travel, up to 0.07 for class 0 in the link lattice and up to 0.3 overall.
- **C4 failed.** The share goes up and down and falls slowly; pairs break as often as they form.
- **C5 held.** At most 5 meetings, none after tick 13; stretch 1.2612.
- **C6 held as worded** (the only bound pairs are B's: 0 of 26,880 keep E_a + E_b); but A keeps E_a + E_b for every pair.
- M1 held. M2 held. M3 held (15,680 = 15,680). M4: first half held; second half FAILED for product -1 (a + b is
  reversed). M5 held (V4: longer lives, higher share). M6 held (exchange in 3,112 of 13,440; 168 emissions; light not
  kept on the plate). M7: B-F held; A-F FAILED in "no further meetings": 420 starts first meet at ticks 5 to 10 and +1
  pairs meet up to 5 times. M8: held for a - b and classes; FAILED in "not the counts": A keeps E_a + E_b always.
  M9 held. M10 held on the plate and for b at n_1 (13 to 22%), FAILED for b at n_2, n_3, n_4 (4.3 to 6.7%). M11 held.
- Not predicted: capture only within the first 60 ticks; the fate of a pair under light it does not even meet (V0);
  the fall in the number of different roots under B.

## Odd things, kept
- Under B with V0 a bound pair is broken by anything that lands on its pixel, also by a chronon of product 0 with both.
- A pair's chronon can leave as light: bound, its root turns under c through +-u2; freed there, it is a free +-u2.
- A with `one`: 1,456 (link) and 7,056 (plate) starts stay near for 2,400 ticks without ever returning to the start.
- Every chronon with its own W^10 image comes back under A (168 of 168), in the link lattice as well.
- 9,296 appears twice: bound -1 states with two pasts (B) and -1 pairs that part on the plate (A); one count, <a - b, root> != 0.
- Under B the roots in use thin out (34 -> 28 different roots among 36 chronons in 2,000 ticks).

## What depends on a choice
- A or B: whether anything is bound at all, whether a tick is a bijection, whether the counts are kept, whether light is kept.
- `own` or `one`: in A whether separations are free and whether a tick is a bijection; in B whether +1 pairs bind.
- V0 or V4: whether light and other passers-by break a pair; how long pairs live (longest 378 against 853 ticks).
- Link lattice or plate: how many free pairs stay together (4,314 against 22,150 of 57,600), capture rates (4 to 13%
  against 15 to 22%).
- The sign e: only the direction of the common hop (T of a bound pair +1 or -1 a tick). The sign s in F: nothing.
- "Decided at the start of the tick" in B: the direction of the arrow.

## Slips
- Compute about 13 minutes, over the ten asked for: `pairs.py` ran every neighbour start and both plate phases at 600
  ticks with a rerun of undecided starts to 2,400.
- `full.py` first stopped at tick 69 on its own size assertion (int64); rerun with 50 ticks. No numbers from the first start.
- `sets.py` was run twice: the first run tested "the two are on one pixel" in link coordinates also for the plate
  (a label "other" for 3,147 plate systems); corrected, the tables above are from the second run. Same seed, same numbers otherwise.
- `pairs.py` wrote an interim key `pairs_link_same` (a subset of `pairs`); removed by `make_dashboard.py`.
- The label "pair skips its meeting, together again" was first worded "broken and together again" in `results.json`.
- For starts rerun to 2,400 ticks, meetings and T gain are counted over 2,400 ticks (the relation tested does not depend on it).

## Limits
- Random threes and fours, the small plate, the order test and the three-chronon collisions of A are seeded samples.
- Neighbour starts are one link apart only; e = -1 was run for 300 ticks on one pixel only; V4 is the only check of V0.
- The small plate is one size and one density a geometry, on a torus; "falls slowly" is what 2,000 ticks show, no more.
- "Speed in space" is read in E12's space part of the link coordinates, also in the plate runs.
- Counts, classes and day sums are read with W and theta; under B's bound state (c) "not kept" says only that.
- Light against a bound pair starts with the light on the pair's pixel (every pair, both signs); arrivals from afar were not run separately.
- No Lean. Nothing here is a record. No comparison with measured values.

## What is new relative to the earlier records
- **CRY-1832 (run 2151)**: there the pair's root was the only ninth reflection: nothing travels, lonely chronons are
  frozen, no pair can form. With theta kept for whoever does not meet (B) the same bound pair (T + e a tick, no space,
  c's periods 15 and 30) now sits among streams that travel, light included; **pairs form** (4 to 22% of starts one
  link apart, always within 60 ticks), a tick is **not a bijection** (7,840 unordered two-chronon states with two pasts,
  as many with none), pairs are **broken** by a third chronon, light is absorbed, exchanged and emitted. Run 2151's
  "caught by any resting chronon" becomes "broken or re-formed by any passer-by".
- **CRY-1831 (run 2146)**: A on the roots is R3 after the hop plus a common hop; its pair counts on the plate come out
  again exactly (22,150 = 88,600 / 4; 4,144 = 16,576 / 4), so again nothing is bound by meetings. New: with `own` the +1
  meeting is an exchange with a common hop (there +1 passed); with `one` separations are no longer free; in the link
  lattice only 4,314 starts stay together; A is not a bijection with three chronons under V0.
- **CRY-1812 (run 2139)**: the free hop and light at 1/2 a tick stand. New: A keeps every pair's counts and classes;
  B does not keep the number of +-u2 nor the sum of E.
- **CRY-1815 (run 2142)**: the full hop's stretch 1.2612 a tick is unchanged by either way of adding the meeting; the
  meeting adds at most 5 meetings in the first 13 ticks (A-F) or run 2151's two (B-F), and binds nothing.
