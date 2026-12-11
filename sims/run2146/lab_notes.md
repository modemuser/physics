# run2146: what holds a body together on the plate? (7 Dec; question 1 of the plate plan, CRY-1818)

Words: pixel, the plate, the hop, chronon (here one root index), drift class s = (-1)^t <a, u2> (u2 = (1,2,2,3,2,2,1,1);
in layout (ii) a free chronon drifts -15 s (1, 1) pixels per 60 ticks, run 2139). Separation = L1 distance on the plate.

## Searched first
`registry.py find` and `seen.py`, five word sets:
- "bound pair": 13 records, none on the plate. QUA-104 (open: a body made of parts, the first bound pair, "a composite
  body is not built on the map"), QUA-105, QUA-108 (parked outlines), CRY-693 (computed: binding by a contact meeting of
  two WALKERS at E13, "the pi meeting gives a massive bound level": amplitudes on the walk, not chronons on the plate).
- "two chronons bound", "body holds together", "bounce between neighbours": 0 records, 0 lines.
- "zitterbewegung": CRY-636, CRY-643, CRY-894 (the trembling of the Dirac walk, H-032 'different'), CRY-388/409/414
  (the reviewer trials). All on the walk's amplitudes.
Read: CRY-1812 (the hop), CRY-1814, CRY-1816, CRY-1817, CRY-1818 (the question), CRY-1806 (the walk's own body: links
carry the energy, meetings the stress), CRY-1805 (X2, four that all meet), CRY-1619 (chi that all meet),
`notes/DECK-PLAN.md` (the discussion's rules), `src/python/physics/engine.py` (conventions only; code here is on `src/python/physics/`).
Nothing on file runs the hop with a meeting on an empty plate as a run; the deck's scenes are not records.

## Tested
An empty unbounded plate Z^2 (positions are plain integers, nothing wraps). One tick, t -> t + 1:

    hop:      (x, a) -> (x + g(a) pi(n_j), W a),   g(a) = <W a, theta>,   j = 1 + (t mod 4)      (run 2139, CRY-1812)
    meeting:  then, where EXACTLY two chronons share a pixel, they meet, both at once.

Order taken from `src/python/physics/engine.py`: hop first, then the meeting, no meeting at the start; the bit read in R1 is
<a, theta> of the root AFTER the hop (the bit it has just hopped on), theta fixed; three or four on a pixel: nobody meets.
Layouts (i) and (ii) of run 2139 (checked equal to `hop_paths.npz`'s `layouts`, `wperm`, `g_hop`). Rules, ALL PUT-INS of
the discussion (not derived, no record):
- **R1** passing the bit: if <a,theta> = -<b,theta> = g = +-1 then (a, b) -> (a - g theta, b + g theta) = (s_theta a, s_theta b).
- **R2** both reflected in a root c orthogonal to a + b. Product +1: c = a - b. Product -1: see Results; not one rule.
- **R3** (a, b) -> (-b, -a) for product -1 (reflection of both in a + b). Product +1 passes (the engine's exchange for +1
  is the same plate history as passing).
Every trajectory carries a free copy of the same start (no meetings) stepped beside it.
(a) all 57,600 ordered pairs of roots x 4 phases (t mod 4; the phase of the day is already in the root, so 4 phases are
all 60) x 3 starts (same pixel; b one pixel to +x; to +y; with ordered pairs these are all four neighbours) x 2 layouts
x (R1, R3): 600 ticks, then on until every pair has either returned exactly to its start state (relative place, both
roots, t mod 4) or parted for good (no meeting for 300 ticks, classes unequal, separation above 40 and growing).
(b) clock of the bounded pairs; (c) threes and fours, 1200 ticks; (d) with against without meetings.
`extra.py`, `extra2.py` (written after the first lines of `run.py` came in; said so): how long R1 pairs last; the centre
under R3; random threes and fours with unequal classes under R3. `check.py`, `check3.py`: slow independent checks.

## Predicted (before the run: `predictions.md`, written before `run.py` was run)
Coordinator (verbatim): "With the dots-only hop and a sum-keeping meeting, two chronons of the same drift class that
meet stay within a few pixels for ever, because the sum's drift is kept. So 'bound' pairs exist, but only as two streams
with equal drift, not as something that pulls back. No pair with different drifts stays together."
Mine: M1 every orbit is exactly periodic or parts linearly, nothing else; in layout (i) every pair periodic. M2 under a
sum-keeping rule x_a + x_b is the free stream of a + b. M3 R1 changes the difference of classes by 2g, so (guess) some
pairs that fly apart freely are periodic with R1. M4 R2: +1 is the exchange; -1 has 54 candidates (27 up to sign), none
singled out. M5 R3 keeps the difference of classes: no pair changes kind. M6 periods multiples of 60, mostly 60. M7 no
attraction. M8 no four E8 roots with all products -1; fours stay together only with equal classes; R1 lets a minority of
mixed fours come back.

## Runtime
`run.py` 569 s (pairs 335 s, sets 234 s). `extra.py` about 1 min, `extra2.py` about 6 min, `check.py` 1 min. Over the
ten minutes asked for (see Slips). Dashboard `dashboard.html` (rewritten at each stage), `progress.json`, `run.out`.

## Results
[exact] = exact integers, every case enumerated; [computed] = a sample with a seed; [by hand]; [reading].

### 0. The rules on the roots [exact]
- R1 turns 6,272 ordered pairs (56 x 56 x 2), with products -2: 112, -1: 3,024, 0: 3,024, +1: 112. It keeps a + b and is
  an involution with the same condition. Classes: sigma_a -> sigma_a - g, sigma_b -> sigma_b + g (<theta, u2> = 1), so

      (sigma_a - sigma_b) -> (sigma_a - sigma_b) - 2g:   0 -> +-2 (1,566 ordered pairs), +-2 -> 0 (1,566), +-1 -> -+1 (2,920), +-3 <-> +-1, +-4 <-> +-2.

- R2, product +1 (13,440 ordered pairs): c = a - b is a root orthogonal to a + b and s_c(a) = b, s_c(b) = a: the
  exchange. On the plate this is the same history as no meeting.
- R2, product -1 (13,440): the roots c with <c, a + b> = 0 and <c, a> = +-1 are **54 for every pair, 27 up to sign**, and
  the 27 outcomes are the 27 other ways to write the root a + b as a sum of two roots (a root splits in 28 ways).
  Nothing in the pair singles one out. theta is a candidate for 3,024 of the 13,440 (that is R1). The tick's images of
  theta do not single one out either: 0 to 15 of them are candidates (0 for 152 pairs, 6 for 4,880). Not run as a rule.
  Of the 27 outcomes, those with equal classes: 27 for a pair of classes (+-1, +-1), 15 for (0, 0), 16 for (1, -1),
  0 for classes differing by 1 or 3.
- R3 turns the 13,440 ordered pairs of product -1; keeps a - b, reverses a + b.
- Four roots of E8 with all products -1: **none** (threes: 2,240, each with a + b + c = 0). [by hand: Gram 3I - J on
  four vectors is not positive.] CRY-1619's fours are four PERPENDICULAR roots, one on each link of E12.
- Maximal sets of mutually meetable chronons (classes +-a, every product odd): 8,640 of size 8 (as on file), 34,560 of
  size 7, 1,120 of size 3; none larger.

### 1. Two exact statements [by hand, checked]
- **Periodic or parted.** The hop is a bijection and each rule an involution acting only at x_a = x_b, so one tick is
  a bijection of (x_a - x_b, a, b, t mod 4). A pair either returns exactly to its start or, after a last meeting,
  parts linearly; a pair can never be captured for good. Computed: 0 undecided of 2,764,800 pair runs.
- **R1 keeps the centre, R3 keeps the difference.** The hop is linear in the root:

      x_a + x_b  hops by  <W(a + b), theta>,      x_a - x_b  hops by  <W(a - b), theta>   (same link).

  R1 keeps a + b: the pair's x_a + x_b is the free pair's at every tick (0 differences in 1,382,400 runs), and so is
  T_a + T_b. R3 keeps a - b: the SEPARATION is the free pair's at every tick (0 pairs closer, 0 farther); it sends
  a + b to -(a + b), so only the centre changes (179,616 of 1,382,400 runs differ in the centre).

### 2. Pairs, layout (ii) (where free chronons drift) [exact]
Ordered pairs x 4 phases. Free: a pair is bounded (period dividing 60, separation at most 9) exactly when the two
classes are equal: 88,600 of 230,400 same-pixel starts, 177,200 of 460,800 neighbour starts; all others part.

| start, rule | bounded (periodic) | parting | bounded only because of meetings | bounded freely, parted by meetings |
|---|---|---|---|---|
| same pixel, none | 88,600 | 141,800 | | |
| same pixel, R1 | 65,744 | 164,656 | **0** | 22,856 |
| same pixel, R3 | 88,600 | 141,800 | **0** | 0 |
| neighbours, none | 177,200 | 283,600 | | |
| neighbours, R1 | 148,980 | 311,820 | **0** | 28,220 |
| neighbours, R3 | 177,200 | 283,600 | **0** | 0 |

By class, same pixel (unordered classes; all / bounded with R1 / parted by R1):
(0,0): 63,504 / 42,856 / 20,648;  (1,1) and (-1,-1): 12,544 / 11,440 / 1,104 each;  (2,2), (-2,-2): 4 / 4 / 0 each;
every pair of unequal classes parts under every rule (141,800). With R3 the table by class is the free one.
- **R1 never binds and only breaks.** Under R1 no bounded pair has a turning meeting (0 of 214,724): a turning meeting
  changes the difference of classes by 2g, a bounded pair must have equal classes at every tick (every same-pixel
  state is a start here, so this is exhaustive for pairs that ever share a pixel). The pairs R1 turns: 23,080
  same-pixel starts, all part; 23,056 after ONE turning meeting, 24 after two; the last meeting is at tick 60 at the
  latest. Classes: (0,0) -> (1,-1) (20,648), (+-1,+-1) -> (+-2, 0) (2,208), and 224 already unequal.
- Bounded pairs under R1 are free pairs that never meet R1's condition: periods 4 (8 starts: +-u2 with itself),
  12 (376), 20 (6,280), 60 (59,080).
- **R3** bounded pairs with meetings: 16,576 same-pixel (classes (0,0): 16,128; (1,1): 224; (-1,-1): 224), 23,760
  neighbour starts; periods 12, 20, 24, 40, 60, 120; 2 to 18 meetings a period. Smallest: period 12, two meetings,
  separation at most 3: a = (-1,-2,-2,-4,-3,-2,-1,-1), b = (0,0,0,1,1,0,0,0) (indices 24, 131; product -1, classes
  (-1,-1), day sums -5, +5, a + b a root).
- **The centre under R3** (`extra2.py`, same pixel). Class (0,0): 12,320 pairs come back in place, **3,808 travel**:
  x_a + x_b moves by up to 40 pixels (L1) per 60 ticks, 27 different displacements (the smallest pair below: centre
  1/6 pixel a tick along one axis), in directions a free chronon never takes (free drift is along (1,1) only). Smallest: indices 11, 180, phase 3,
  period 12, two meetings, separation at most 4, x_a + x_b moves (-4, 0) per 12 ticks (slow check: (-20,0), (-40,0),
  (-60,0), (-80,0) at ticks 60..240). Classes (+-1,+-1): 448 pairs, **none** drifts as the free sum (30 per 60 ticks
  on each axis); 64 **stand still** (period 24, two meetings: indices 24, 131 and 108, 215 at phase 1), the others move
  by other amounts. So R3 makes two-chronon patterns that return to themselves displaced (gliders in the plan's sense)
  and pairs of drifting chronons that their own meetings hold in place.

### 3. Pairs, layout (i) (where no free chronon travels) [exact]
Every pair is periodic under every rule (691,200 runs each), as M1 says; nothing parts.
- R1 with meetings: 181,360 runs; periods 32 to 500 (60: 1,208; 120: 103,496; 180: 31,288; 240: 9,024; 300: 7,912;
  420: 1,960; 500: 96; not all multiples of 60: 154,888 are); 2 to 16 meetings a period. Smallest: period 32, two
  meetings, separation at most 6: a = (-1,-2,-3,-5,-4,-3,-2,-1) and b = -a (indices 15, 224; day sums -6, +6).
- **Clock [exact].** Pair's lattice time per period, R1: T_a + T_b = (P/60) 2 f(a + b) for all 181,360 (f the day
  sum): the pair's time is its sum's. Each member's own time equals its start root's, (P/60) 2 f(a), in only 12,328:
  the meetings pass time between the two. The centre moves as one stream of class sigma_a + sigma_b: all 181,360.
  R3: T_a + T_b = (P/60) 2 f(a + b) in 39,216 of 133,424 (i) and 15,888 of 40,336 (ii): R3 does not keep the pair's time.
- R3 in (i): 133,424 runs with meetings, periods 12 to 120; pairs travel here too (same-pixel: e.g. indices 195, 173,
  period 12, x_a + x_b moves (-4, 0) per 12 ticks; slow check to tick 240) although nothing travels freely in (i).

### 4. Is anything attractive? (d) [exact]
Pairs with at least one turning meeting in 600 ticks, mean separation over the 600 ticks, with / without meetings:
- **R1**, layout (i): 2.399 / 2.234 pixels (farther for 110,632 pairs, closer for 61,976 of 181,360). Layout (ii):
  268.1 / 5.5 (farther 51,240, closer 1,044 of 52,284): R1 pushes apart.
- **R3**: equal at every tick, both layouts (difference exactly 0).
Nothing attracts.

### 5. Threes and fours (c) [computed: samples, seed 2146; 2,000 sets x 4 phases; 1,200 ticks]
Four on one pixel: nobody meets until hops part them (exactly-two rule). "Returned" = exact return of all relative places
and roots within 1,200 ticks. Layout (ii), one pixel / 2x2 block:

| set | all classes equal | returned, R1 | returned, R3 | returned though classes differ |
|---|---|---|---|---|
| four of a set of 8 that all meet | 804 of 8,000 | 344 / 334 | 382 / 456 | R1 0 / 0; R3 0 / 5 |
| four perpendicular roots | 364 | 80 / 132 | 364 / 364 (R3 never acts: products 0) | 0 |
| four random roots | 616 | 216 / 254 | 444 / 504 | R1 0 / 0; R3 2 / 0 |
| three with all products -1 (all 2,240) | 2,688 of 8,960 | 1,408 / 626 | 1,272 / 1,823 | 0 |
| three random roots | 1,376 | 712 / 838 | 1,158 / 1,249 | R1 0 / 0; R3 2 / 3 |
| four random roots of class 0 | 8,000 | 2,442 / 2,775 | 5,246 / 6,088 | - |

- **R1 breaks sets too**: of sets with all classes equal fewer than half return; no set with unequal classes returns;
  the median diameter at tick 1,200 is about twice the free one (1,186 against 600). Four class-0 chronons, which sit
  within a few pixels for ever when free, are sent apart by R1 in 5,558 of 8,000.
- **R3 holds a few sets that fly apart freely.** `extra2.py`, 40,000 random threes and fours x 4 phases: threes, one
  pixel: 52 of 160,000 return though their classes differ; block: 20; fours: 12 and 19. Class patterns: (0, 1, 1),
  (0, -1, -1), (0, 0, 1, 1), (0, 0, -1, -1) in all but two: one of section 2's standing pairs beside chronons at rest
  (in the cases looked at only the pair meets). The other two are ONE three at two phases:

      a = (-1,0,-1,-1,0,0,0,0), b = (2,2,3,4,3,3,2,1), c = (1,0,1,1,1,1,1,0)   (indices 75, 229, 167), one pixel, phase 1 or 3,
      products <a,b> = <a,c> = -1, <b,c> = +1; classes 0, -1, +1; a + b + c is not zero;

  under R3 it is back on its pixel, all three roots as at the start, after **120 ticks with 12 meetings**, never more
  than 15 pixels across; T per period (4, -4, 8). Without meetings it is 1,200 pixels across at tick 1,200. Slow check
  on root vectors (`check3.py`): the same. Here the moving class is handed back and forth: (a, b) -> (-b, -a) sends
  classes (0, -1) to (1, 0). This is a set of three different drift classes that stays together because of its meetings.
- Layout (i): R1 keeps every set within 12 pixels (many periods above 1,200); under R3 about half the fours of a
  meetable set are farther than 12 pixels at tick 1,200 (median diameter 18): the travelling pairs carry them off.

## Coordinator's predictions
- C1 "two chronons of the same drift class that meet stay within a few pixels for ever, because the sum's drift is
  kept": **FAILED for R1** (the sum-keeping rule): 22,856 same-pixel and 28,220 neighbour starts of equal class are sent
  apart, every one that R1 turns. The sum's drift IS kept (exact), but that fixes the centre, not the separation; R1
  changes the difference of the classes by 2. Held for pairs R1 never turns, and for R3 (which is not sum-keeping).
- C2 "bound pairs exist, but only as two streams with equal drift, not as something that pulls back": **HELD** for pairs,
  under R1 and R3, both layouts: 0 pairs bounded because of meetings, nothing attracts.
- C3 "No pair with different drifts stays together": **HELD** for pairs (0 of 425,400 same-pixel and neighbour starts
  with unequal classes, per rule). For threes it fails under R3 (one three of classes 0, -1, +1; section 5).

## Failed predictions (mine)
- M3's guess FAILED: no pair that parts freely is periodic with R1 (0). The reverse half held (R1 sends equal classes apart).
- M6 FAILED in part: periods 12, 20, 24, 32, 40, 44, 72, 80, 84, 88, 108, ... occur; in layout (i) with R1 the commonest is 120.
- M8's guess FAILED in part: R1 lets NO mixed three or four come back; R3 does (rarely). The by-hand part held (no four
  with all products -1).
- Held: M1, M2, M4, M5, M7 (R3 "equal within a pixel" is exactly equal).
- Not predicted: R3 keeps a - b, so it cannot change any separation at all; the travelling pairs; the standing pairs.

## Slips
- Compute ran to about 17 minutes in all against the ten asked for: `run.py` alone took 9.5 min, and `extra2.py`'s
  samples of 40,000 were larger than needed.
- The brief's "CRY-1619's fours with all products -1" do not exist among E8's roots; replaced by fours from the
  meetable sets, perpendicular fours, the 2,240 threes and random sets (said in predictions before the run).
- `run.py`'s "smallest bound by meetings" lists are empty by result; its "returned though the free set flies apart"
  for sets was the only sign of section 5's three, found again in `extra2.py` with a new seed (21462).
- First draft of `static_rules` had a garbled line for the tick's images of theta; rewritten before the run.
- Sets (section 5) are classed only as returned / not returned within 1,200 ticks; "not returned" mixes long periods
  with parting. For pairs the classing is complete.

## Limits
- All three rules are put-ins; R2 for product -1 is not a rule (27 candidates) and was not run.
- Meetings only when exactly two share a pixel, after the hop, none at the start; the layouts are run 2139's put-ins.
- Starts: same pixel and the four neighbours. For pairs this covers every orbit in which the two ever share a pixel.
- Threes and fours are samples (the 2,240 threes are all); the count of bound threes like section 5's is not known.
- The pixel does not act back on the root (dots-only hop); the full hop of CRY-1815 was not run.

## What is new relative to which record
- CRY-1812 (the hop: 240 free streams): here with meetings. New: the split "R1 keeps x_a + x_b, R3 keeps x_a - x_b"
  from the hop's linearity; the periodic-or-parted statement.
- CRY-1818 (the question): for pairs the answer is no under R1 and R3, exactly; R1 only breaks. For threes R3 gives
  one example that holds because of its meetings.
- CRY-1816 (the one carrier found needs an ordered plate and a put-in timing): R3's travelling pairs are carriers on an
  EMPTY plate (3,808 same-pixel starts of class (0,0) in layout (ii); also in layout (i)); the put-in is R3.
- CRY-1817 (E8's addition spreads every finite seed): R1 and R3 are reversible and keep the number of chronons.
- CRY-1805 (four roots that all meet cannot keep meeting under X2): under R3 fours of a meetable set keep meeting
  (830,668 turning meetings in 8,000 runs of 1,200 ticks, layout (i)) but mostly drift apart; under R1 a pair meets
  once or twice and parts.
- CRY-1806 (the walk's body: meetings carry the stress that holds it): on the plate a same-pixel meeting cannot do
  that for two chronons: a contact rule acts only at zero separation, and R1 (the one that changes separations) can
  only send apart. DECK-PLAN's remark that R3 fails charge conservation stands; R3 is the rule with the patterns.
- CRY-1619: its fours are perpendicular; R3 never acts on them, R1 does and breaks them.

## What is missing (a reading)
For two chronons to be held by meetings the difference a - b must be turned back while they are APART (a turning point
at a distance), or by a third thing. A rule that acts only when the two share a pixel sees them only at separation
zero; R1 changes a - b there by 2g theta and they leave, R3 does not touch a - b. What the three of section 5 uses is
the third chronon: the drifting class is handed from one to the next. So the candidates are: a meeting between
neighbouring pixels (range one), the plate's own content as the third thing (CRY-1816's ordered plate), or bodies of
three and more under a rule that hands the drift on (R3-like) while keeping the sum (which R3 does not).
