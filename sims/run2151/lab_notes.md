# run2151: the ninth reflection only where two chronons share a pixel, in the root the two make (7 Dec)

The root of the ninth reflection is not "passed down from the roof" (the fixed theta); it is "an input
lower down where two chronons combine into a new projection into E8".
Words: chronon (one root with its opposite; here one root), pixel, the plate, the hop, tick, day, lonely (alone on its
pixel). c = s8 s7 s6 s1 s5 s3 s2 s4, the eight reflections = E8's own Coxeter element, W = s_theta c (run 2145; asserted).
x = (x_1..x_4) the four link coordinates (Gram 1 - J), T = x_1 + x_2 + x_3 + x_4 the lattice's own time, twice the space
part = x . ((1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)), q(x) = sum x_i^2 - (sum x_i)^2. Plate layouts (i), (ii) of run 2139.
Kinds: [exact] integers, every case enumerated; [computed] a seeded sample (seed 2151); [by hand]; [reading].

## Searched first
`registry.py find` and `seen.py`:
- before the predictions: "ninth reflection root two chronons meet" (360 records at "half the words", none on a ninth
  reflection whose root is made by two chronons), "pair bound pixel sum root reflection", `seen.py` "ninth reflection
  meeting root", "bound pair pixel Coxeter element lonely".
- after the scripts had run (a slip in order, said plainly): "ninth reflection" (CRY-1202, CRY-1204, CRY-1247: the ninth
  reflection's couplings at E12, theta fixed; HL-43 "the ninth reflection moves a root along a link by its bit"),
  "coxeter element" (85 records; CRY-080, CRY-063, CRY-015 (c^15 = -1 used there for E6/E8 mirrors)), "bound pair"
  (14: QUA-104, QUA-105, QUA-108, none on the plate), "lonely", "lonely chronon", "pair makes root", "root the two
  make": 0 records, 0 lines outside this folder.
- Read: run 2146 (CRY-1831: R3 = (a,b) -> (-b,-a) with the FIXED-theta hop; no pair bound by meetings), run 2142
  (CRY-1815: the full hop, form and order taken from there), run 2145 (CRY-1824), run 2150 (CRY-1830).
Nothing on file lets the meeting supply the ninth root.

## The rule tested, and every put-in
One tick t -> t + 1, link j = 1 + (t mod 4). Order and form are run 2142's (`arm_a.py`: first the eight reflections,
then the reflection in beta_j = -n_j - theta), with theta replaced by the pair's root:

    every chronon:            a1 = c a
    two on one pixel x:       r = a1 + b1 if <a1,b1> = -1,   r = a1 - b1 if <a1,b1> = +1,   none for 0, +-2
                              reflection in  -n_j - e r:   p = k S_j(x) - <a1, e r>,   a <- a1 + p e r,   x_j <- x_j + p,
                              S_j(x) = sum_(i != j) x_i = -<x, n_j>
    k = 0: version D (dots only).  k = 1: version F (the position term).

Put in:
1. **Our proposal** (the one counted put-in): c always; the ninth reflection only at a meeting, in the root the two make.
2. Choices that could not be avoided; every one was run both or all ways:
   - the sign e of r. e = +1 is run 2142's form (hop -<a1, r>); e = -1 is the brief's g = <a', r>.
   - product +1: `one` (one r = a1 - b1 for both: needs an order of the two; every ordered pair is run, so both signs),
     or `own` (each uses own minus other: two different mirrors).
   - three or more on a pixel: V0 nobody meets; V1 all reflected in the sum of all if it is a root; V2 each adds the
     terms of all its pairs; V3 pair after pair in an order, roots updated; V4 a pair meets if each is the other's only
     partner on the pixel.
   - the link: j = 1 + (t mod 4) (as run 2139), and for comparison j fixed.
   - c before the meeting or after: [by hand] the same histories with the start shifted by one c (ticks alternate c,
     meeting, c, meeting); not run separately.
   - version F when the E8 parts are no longer roots: "a root is made if n(a1 +- b1) = 2" (loose) or "only between
     roots" (strict); both run, identical (shown below why).
3. The plate layouts (run 2139's put-in), used only for the picture.

## Predicted
`predictions.md`, written before any script: the coordinator's P1 to P6 (verbatim) and mine M1 to M10.

## Runtime
`pairs.py` 147 s, `sets.py` 161 s, `bij.py` 0.4 s, one start each (sets.py after one syntax error before anything ran).
Files: `results.json`, `pairs.out`, `sets.out`, `dashboard.html` (static, from `make_dashboard.py`).

## Results

### 0. A lemma [by hand; checked on 3,000 pairs x 600 ticks in F]
If at some tick no meeting happens anywhere, nothing ever moves again: c keeps every product and every norm, and
without a meeting no position changes. Everything that moves is being met at every tick.

### 1. Lonely chronons [exact, 240 roots x 600 ticks]
A lonely chronon never moves; its root turns under c with period 30 (all 240). Its pixel and all four link coordinates
stay. It keeps neither its drift class nor its counts nor its day sum (0 of 240 keep any of them through a day):

    c u2 = theta - u2 = (1,1,2,3,3,2,2,1)    (W u2 = -u2, but c is not W),

so sigma = <a, u2>, the counts (E, Q) and the day sum, all read with W and theta, are not quantities of this rule. The 8
orbits of c (30 each) mix all classes: e.g. +-u2 lie in one orbit with 10 roots of class +1, 10 of -1, 8 of 0.
c^10 fixes no root (W^10 fixes 72): c^10 turns EVERY plane by a third, so

    a + c^10 a + c^20 a = 0,   <a, c^10 a> = -1   for all 240 roots:

every chronon makes a root with its own image ten ticks on (80 such threes among the 2,240).

### 2. Version D, all 57,600 ordered pairs on one pixel x 4 phases x 600 ticks [exact]
The outcome depends on the product only: one outcome per product, the same for every drift class, day sum and phase.

**Product -1 (13,440 ordered pairs): bound for ever, with nothing else put in.** <a1, r> = <b1, r> = 1, so

    (a, b) -> (-c b, -c a),    both hop p = -e on link j:  the two stay on one pixel and meet at every tick (600 of 600).
    a - b -> c (a - b),    a + b -> -c (a + b)             (0 failures in 13,440 x 600 x 4)
    two ticks: (a, b) -> (c^2 a, c^2 b);   -c = c^16 has order 15 (c^15 = -1):
    after 15 ticks (a, b) -> (b, a) (13,440 of 13,440), after 30 the ordered pair is back, with the link's phase after 60.

Position: x_j <- x_j - e on each link in turn. Per tick T changes by -e; per four ticks x changes by -e (1,1,1,1):
T by -4e, space by 0; per 60 ticks T by -60e, space 0; on the plate a closed loop of four pixels in both layouts
(back on its pixel every 4 ticks). After 600 ticks T = -600 e for all. The pair never "closes": it always advances.
With e = -1 (the brief's sign) T grows by one a tick; with e = +1 (run 2142's form) it falls by one a tick.
With the link FIXED (j = 1 always) the same pair runs along one null link, x_1 = -60 after 60 ticks (T and all three
space parts change together: at light's speed for E12's form), ordered period 30. So "at rest in space" rests on the
links taking turns.
[reading] A lonely chronon has T fixed and a bound pair has T advancing one a tick: T is the proper time of the notes
of run 1679, and here only a pair has one.

**Product +1 (13,440).** r = a1 - b1, <a1, r> = 1, <b1, r> = -1; the roots are exchanged, (a, b) -> (c b, c a).
- `one` mirror: the two hop opposite ways (p_a = -e, p_b = +e), are two links apart after one tick (one meeting, parted
  at tick 1), and never move again (lonely). Which of the two goes which way is the sign of r = a - b against b - a;
  nothing in an unordered pair fixes it. The result of a tick then depends on the order of the two chronons.
- `own` mirrors: both hop -e: the +1 pair is bound exactly like the -1 pair (600 meetings, T = -600 e, space 0, roots
  back as a set after 30 ticks, ordered state after 60), exchanging roots each tick.
**Products 0, +-2 (30,240 + 240 + 240):** no meeting, nothing moves, for ever.

### 3. What is kept; is a tick a bijection [exact]
- Bound pair: a - b up to c, a + b up to -c (above). The pair's sums of counts, of drift classes and of day sums are
  not kept (0 of 13,440 through 30 ticks); nor are the counts of the root a + b. E12 norms: in D the E8 part stays a
  root while the pixel moves, so n(a) + q(x) = 2 + q(x) is NOT kept (q(k,k,k,k) = -12 k^2 after 4k ticks): version D
  is not an isometry of E12. Version F is one (n(a) + q(x) = 2 at every tick, checked), and there the pair dies.
- One tick on two chronons 0, 1 or 2 apart along the link (144,120 states, unordered, up to translation), D, e = +1:
  - `one` mirror (either fixed sign): 137,400 distinct images; **6,720 states have no past** (two with product +1 on
    one pixel) and **6,720 have two pasts** (two with product +1 two links apart: two lonely ones, or a +1 pair that has
    just split). Not a bijection, not reversible.
  - `own` mirrors: 144,120 distinct images, every state one past: a bijection on these states.
  - On -1 pairs alone the tick is the bijection (a, b) -> (-c b, -c a).

### 4. Version F [exact]
F is the E12 reflection, so it keeps n(a) + q(x) and <a,b> + q(x) for two on one pixel. Starting from roots at x_0:

    n(a) = 2 + q_0 - q,   <a,b> = -1 + q_0 - q,   n(a + b) = 2 + 4 (q_0 - q),   n(a - b) = 6       (product -1)

so the pair makes a root again iff q(x) = q(x_0) iff the E8 parts are still roots (strict = loose: identical in all
runs), and a hop p changes q by -2 p S_j. The pair goes on only on S_j = 0 (hop -e) or S_j = e (p = 0, no hop).
- From x = 0, all 13,440 pairs, 4 phases, both signs: **two meetings, then stopped for good**: tick 1 as in D, tick 2
  with p = -2e; final x = -e (1, 2, 0, 0) (phase 0; turned for the others), T = -3e, E8 parts of norm 6 with
  <a,b> = 3: no longer roots. No slide, no stretch 1.2612.
- From every pixel of the box {-3..3}^4, 4 phases, 30 pairs (9,604 starts each sign): the history is the same for all
  30 pairs (it depends on the pixel and the phase only); ticks with a meeting: 1: 7,560; 2: 1,524; 3: 408; 4: 88;
  5: 16; 6: 4; 7: 4. None lives past 7. [by hand] None can live for ever: each hop lowers S_i of the other three links
  by one and nothing raises them; without hops all S_j = e would need 3 T = 4e.
- Product +1: one meeting, part, stop, from every pixel (9,604 of 9,604). Products 0, +-2: nothing.
- F depends on where the pixel is (S_j(x) is counted from x = 0), as in run 2142.
So under F nothing at all keeps moving: every history stops within a few ticks. The bound pair is a fact of D only.

### 5. Three and more on a pixel
**Three with all products -1 (all 2,240, a + b + d = 0) x 4 phases [exact]:**

| variant | D and F, both signs |
|---|---|
| V0 nobody meets | stay on one pixel, never meet, never move (8,960 of 8,960) |
| V1 the sum | the sum is 0, no root: the same |
| V2 terms added | one tick: a -> 2a (no E8 part a root), then stopped on one pixel |
| V4 only partner | each has two partners: nobody meets |
| V3 pair after pair | the order of the three pairs decides (8,960 of 8,960 starts differ between orders): two of the three exchange c-images and hop 2 links, the third stays; D: the two go on as a bound pair for ever; F: stopped after 2 ticks |

So no three with all products -1 stays on one pixel with all three meeting, under any variant.
**Random threes on one pixel (1,500) [computed]:** no three is still together and meeting at tick 120 under any
variant, D or F (0 in all ten runs). V0: all stay unmet. Others: a -1 pair inside the three leaves as a bound pair
(D; V2, V4: 292 of 1,500, exactly the threes with products (-1, 0, 0)), or the three scatter and stop.
**Random fours on one pixel (1,000) [computed]:** four still on ONE pixel and meeting at tick 120: V4 19, V2 19,
V3 27 (D only); these are two bound pairs at right angles to each other ((-1, -1, 0, 0, 0, 0)), hopping in step:
two pairs, not a four. Two pairs on one pixel (400 drawn): V0 everything stops (400); pairs at right angles go on together
under V2, V3, V4 (44 of 44, 44 of 44, 28 of 28 drawn; each variant drew its own 400) and stop under V1 (51 of 51).

### 6. A bound pair meets a resting chronon (D, e = +1; 40 pairs x 240 resting roots d on the pair's next pixel) [computed]
Key: (<a,d>, <b,d>) at the meeting, unordered. p = a member of the pair.

| at the meeting | cases | V0 | V4 | V1 | V2 | V3 (one fixed order) |
|---|---|---|---|---|---|---|
| (0, 0) | 2,880 | caught: all three stop | pair passes, d stays | caught | pair passes | pair passes |
| (-1, 0) | 2,160 | caught | caught | one p left behind; the other p and d go one link on and stop together (product 0) | the same | half: pair goes on; half: three scatter |
| (-1, 1) | 2,160 | caught | caught | caught | pair one link on, d behind, no roots left, stopped | pair goes on |
| (0, 1) | 2,160 | caught | caught | caught | three scatter | half and half |
| (-1,-1), (1,1) | 40 + 40 | caught | caught | caught | stopped, no roots | pair goes on |
| (-2, 1), (-1, 2) | 80 + 80 | caught | caught | scatter / caught | scatter, a non-root | half and half |

Under V0 (the rule of run 2146: three on a pixel, nobody meets) **every bound pair that runs into a resting chronon is
caught and everything on that pixel stops for good** (9,600 of 9,600). No variant gives an exchange in which the
resting one goes on with one of the pair as a new bound pair (0 cases): no creation, no annihilation, no exchange
of partner seen; only catching, passing, or scattering into lonely ones.

### 7. A pair against a pair [computed; D by hand as well]
In D every bound pair hops by the same -e on the same link at the same tick, so bound pairs never approach each other:
150 x 8 offsets, 120 ticks: both pairs meet 120 times, offset kept (1,200 of 1,200, both signs). They only ever run
into things that rest. In F both pairs stop within 2 to 5 ticks.

### 8. Period-3, period-5 roots and +-u2 [exact]
Products: two period-3 roots: -1 for 12 ordered pairs (bound), +1 for 12; two period-5 roots: -1 for 120, +1 for 120;
+-u2: product -2 with each other, 0 with all period-3 and period-5 roots, -1 with 112 others. A bound pair of two
period-3 roots leaves the six at the first tick (12 of 12); of two period-5 roots within three ticks (120 of 120): c
does not keep these sets (they are W's). Under this rule they are not special in any way: the outcome of a pair
depends on its product only. W^10 is not visible; what is there instead is c^10, which turns every plane by a third:
a bound pair after 10 and 20 ticks is (c^10 a, c^10 b), (c^20 a, c^20 b), and the three sums add to zero,
r + c^10 r + c^20 r = 0 (and r, -c r, ..., (-c)^14 r add to zero over the pair's fifteen).

### 9. Order independence [computed: 5 chronons on 2 pixels, 6 ticks, list shuffled, 300 trials each]
Pixels are computed from the old values, so their order cannot matter. The order of the CHRONONS matters in:
`one` mirror for product +1 (every variant: 28 to 231 of 300), and V3 (also with `own`: 140, 173 of 300).
It does not matter (0 of 300) for V0, V1, V2, V4 with `own`, D and F. For -1 pairs alone nothing depends on order.

## The predictions
- **P1 held.** Lonely: never moves, period 30.
- **P2 held.** (a, b) -> (-c b, -c a); a - b up to c; r -> -c r. Added: -c has order 15.
- **P3 held in its main part, one clause failed.** Bound for ever, same hop, T advancing with no motion in space per
  four ticks. FAILED: "or closes ... depending on the sign of -c r against r": it never closes; the hop <a1, r> = 1
  does not see that sign. The direction in T is the sign e of r, one global choice.
- **P4 held only for the `one` mirror**, and there it needs an order of the two. With `own` mirrors it FAILS: the +1
  pair is bound too.
- **P5 held** (no slide, no stretch), for another reason than guessed: after one hop the position term gives p = -2e
  and the pair leaves the roots; it stops at tick 2.
- **P6 held** in everything run (all 2,240 threes exactly; 1,500 random threes as a sample).
- Mine: M1 to M8 held (M6's guess "no start pixel lives for ever": held in the box, and by hand). M9 held.
  M10 held, with the addition that c^10 (not W^10) is what shows.
- Not predicted by either: under V0 a bound pair is caught by any resting chronon; F stops everything.

## Odd things, kept
- All bound pairs move in step and only in T; two pairs can never meet. A world of this rule (D) is pairs ageing at one
  a tick and lonely chronons that do not age, until a pair lands on something.
- With the brief's sign the pair's T grows; with run 2142's own form it falls. One global sign.
- Version D with a made root is not an E12 isometry (the E8 part stays a root while q(x) = -12 k^2 along the line);
  version F is one and kills the pair. The two versions do not agree after the first tick.
- 6,720 states with no past and 6,720 with two pasts (`one`): the same number, the unordered +1 pairs.
- Every root has product -1 with its c^10 image; a chronon and its own tenth-tick image would be a bound pair.
- Two bound pairs at right angles sit on one pixel and go on together (V2, V3, V4).

## Slips
- `sets.py` first counted the two-chronon states of "is a tick a bijection" twice for the two apart and gave both signs
  to pairs of every product; `bij.py` recounts cleanly and its table replaces that entry in `results.json`.
- The narrow searches were run after the scripts (the two broad ones before).
- First draft of `common.py` picked the period-5 roots by counts (18, 12) alone (50 roots); corrected to bits of period
  5 with day sum 0 (20) before anything was run.
- `pairs.py` 600 ticks x 17 variants of D took 141 s: more variants than needed (the four phases are identical).

## Limits
- Threes and fours beyond the all -1 threes, the pair against a resting chronon, pair beside pair and the order test
  are seeded samples. Chronons on NEIGHBOURING pixels were run only as pair beside pair and pair onto a resting one:
  by the lemma, lonely chronons on different pixels never do anything.
- V3 was run with one fixed order except for the all -1 threes (all six orders).
- Counts, drift class and day sum are read with W and theta, which this rule does not contain; "not kept" says only that.
- No Lean. Nothing here is a record; no comparison with measured values.

## What is new relative to the earlier records
- **CRY-1831 (run 2146)**: there R3, (a,b) -> (-b,-a), was a meeting rule beside the fixed-theta hop, kept the
  separation of the free pair and bound nothing ("0 bounded only because of meetings"). Here the same map on the roots
  comes out of the pair's own root AND supplies the hop: every one of the 13,440 product -1 pairs is bound for ever (D).
  The gliders of run 2146 (centres moving in space) are gone: a bound pair moves in T only.
- **CRY-1815 (run 2142)**: the form of the reflection is taken from there with theta -> r. There the full hop grew by
  1.2612 a tick and left the roots within 21 ticks; here (F) the pair leaves the roots at tick 2 and stops: no growth.
- **CRY-1830 (run 2150)**: there the sets that hold lie in the plane W turns by a third (K, the six period-3 roots).
  Here the six are not special and W^10 does not appear; the third that appears is c^10, on every plane.
- **CRY-1824 (run 2145)**: s_theta W = c is used as the lonely tick; the closed ladder of "passing the bit" has no
  counterpart: a meeting here never changes which pair it is beyond (a,b) -> (-c b, -c a), of order 15 on the pair.
