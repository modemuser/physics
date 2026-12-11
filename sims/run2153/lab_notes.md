# run2153: places, movers and the links of the plate: is the way pixels connect itself E8? (9 Dec)

One exploratory run to a brief. The discussion's claim (`notes/NUCLEUS.md`, sections 1 to 4 and 10): a raster link between two units is a mover, what
sits on the raster are the roots that fill three places, and links and contents together are E8 again. Here it is made
exact and tested, and what is forced is separated from what is automatic.

Words: chronon (a root with its opposite; here one root), pixel, the plate, tick, day, holon. "Raster" only where the
discussion is quoted. A **place** is one of a set of roots with product +1 two by two; a **mover** the difference of two
places; a root **fills k** places if its product is +1 with k of them and 0 with the rest, and is **against k** if -1.
f = day sum, sigma = <a, u2> (drift class), (E, Q) = `src/python/physics/tick.counts`. M = the lattice of the four null links.
Kinds: **[exact]** integers or rationals, every case enumerated or an exact identity; **[by hand]**; **[reading]**;
**[from memory]** a textbook statement whose source was not checked.

Nothing outside `sims/run2153/` was edited; no record filed; nothing committed. Everything is built from `src/python/physics/`
(`common.py`); the holodeck engine is not imported. `src/python/physics/engine.py` takes its tick from `physics.tick.tick_matrix()`
and theta from `physics.e8.THETA` (lines 27 to 35, 485), so the engine's tick and theta ARE core's.

## Searched first (before any script)
`registry.py find` and `seen.py`, word sets: "five roots product one"; "places movers eight"; "grading 8 28 56 64";
"five chi day vector"; "null links differences closed threes"; "ninth place frame"; then shorter: "mutual products
five"; "A8 grading"; "movers"; "sl(9)"; "A4 A4 index 5"; "eight places"; "null links A3"; "three-filler"; "A8 order nine";
and `grep` for "8 + 28 + 56" and "56 + 64 + 56" over `notes/`, `registry/`, both maps.
- **The five roots with product +1 are on file**, in Lean: CRY-1676 (the five chi, sum = -b, |b|^2 = 30,
  f(a) = -sum_k <a, chi_k>), CRY-1677 (unique given the sum), CRY-1678 (the tick carries them round; their twenty
  differences are roots of day sum 0 and are exactly the roots with products (+1, -1, 0, 0, 0)), and **CRY-1685** (in
  all 256 orders a set of k roots with mutual products +1 is kept by the tick exactly when k = 5 and it is the five or
  their opposites). Old headline HL-23 (`MAP-old.md` line 366). The number 483,840 of such fives is in CRY-1677's text.
- **The grading 8 + 28 + 56 + 64 + 56 + 28 + 8 is NOT on file**: the only hit is `notes/NUCLEUS.md` itself (and
  `notes/DECK-PLAN.md` lines 3179 to 3191, the discussion's diary). No record on eight places, three-fillers, six-fillers.
- On file near it: CRY-975 / CRY-1017 (the tick's two fives: the turning A4 of 20 roots and the still A4 of
  2 + 6 + 12, with the twelve "differences between one of the three and one of the two", f = +-5); CRY-973 (three
  clocks); CRY-1635 (u2 is a root, W u2 = -u2); CRY-1030 (the half sums (b +- gamma)/2 are lattice vectors);
  BOT-275, CRY-1506 (the A8 of E9's diagram without node 2, a ring of nine); CRY-1010 (W_12: link 1 fixed, links
  2, 3, 4 carried to n_j + n_1 + theta); CRY-1812, CRY-1829, CRY-1830 (the plate, the bits' four parts, the two
  triangles); `notes/plate-hostile-read-2026-12-07.md` (periods 4, 12, 20, 60 on the plate).
- "null links A3", "closed threes" of links, "ninth place": nothing.

## Tested
Parts A to F of the brief. Scripts: `partAB.py` (A, B), `partC.py`, `partD.py`, `partD2.py`, `partE.py`, `partE2.py`,
`partF.py`, `make_dashboard.py`; outputs `*.out`, `results.json`, `dashboard.html`. Compute: about 25 s in all.

## Predicted
`predictions.md`, written before any script: the coordinator's K1 to K9 (verbatim) and mine M1 to M9.

## The picture that explains every count in part A [by hand, checked exactly]
Eight vectors of norm 2 with products +1 are h_i = e_i - e_9 (i = 1..8) of an A8 inside E8 (e_1..e_9 orthonormal,
taken modulo their sum). Then

    movers            h_i - h_j = e_i - e_j                               56      grade  0
    places            e_i - e_9                                            8      grade +3   (opposites: 8, grade -3)
    fill three        e_i + e_j + e_k   = h_i + h_j + h_k - (1/3) sum h   56      grade +1   (against three: 56, grade -1)
    fill six          -(e_i + e_j + e_9)                                  28      grade +2   (against six: 28, grade -2)

    grade(a) = (1/3) sum_k <a, h_k>,      |a|^2 = sum_k p_k^2 - (1/9) (sum_k p_k)^2,   p_k = <a, h_k>.

So the sorting is E8 over A8 (248 = 80 + 84 + 84) with one of the nine indices marked [from memory: the gl(8) grading
8 + 28 + 56 + 64 + 56 + 28 + 8; source not checked here either]. It holds for ANY eight roots with products +1, tick or
no tick: checked as the three-filler formula on all 56 [exact], and the count of sets of eight in the whole of E8 is
17,280 = 960 x 18 (960 A8's, nine indices, two signs) [exact]. The closed threes on k places, 1, 4, 10, 20, 35, 56, 84
for k = 2..8, are C(k+1, 3): the triangles on k + 1 points, the k places and the hidden ninth index. They follow from
the Gram I + J alone.

## Results

### A. Inside one pixel [exact unless marked]
- **The five places are the five chi of CRY-1676 to 1678, the same roots** (not the opposites): rebuilt the side
  chat's way (20 roots that fill three of five; 30 closed fours; their half sums) the five half-sum roots are exactly
  the five roots of day sum -6: (0,0,0,-1,0,0,0,0), (0,-1,-1,-2,-1,0,0,0), (-1,-1,-2,-3,-2,-1,0,0),
  (-1,-2,-2,-4,-3,-2,-1,0), (-1,-2,-3,-5,-4,-3,-2,-1); sum = -b; counts (24, 6); sigma = 0. The only fives of product
  +1 that are one ring of the tick are these and their opposites (CRY-1685 has this in Lean).
- Growth, all as NUCLEUS.md: 6 roots can join the five; 3 can join each of the 6 sixes; of the 9 sevens, 6 take one
  more and 3 none; **2 sets of eight; none takes a ninth**. In all of E8: 483,840 fives, 17,280 eights, 0 nines.
- The six joiners: one ring of six under the tick, product 0 with the neighbour, +1 with the others (also with the
  opposite one); f = -5, counts (15, 15), sigma = -1, +1, -1, +1, -1, +1 round the ring. The two sets of eight are the
  five with every second joiner; the tick sends one set to the other; two ticks keep a set and turn its three.
- **The sorting on eight: 56 movers, 56 + 56, 28 + 28, 8 + 8** on both sets. Two three-fillers with product -1 add to a
  six-filler (280 pairs), three to a place (529 triples). Three-fillers by brackets reach 72, 72, 126, 240 roots on
  5, 6, 7, 8 places; three-fillers number 20, 20, 35, 56 (C(m, 3) from six on). No number differs from NUCLEUS.md.
- The tick on the classes of one set (it does not keep a set, so classes leak): movers -> 26 movers, 15 fill three,
  15 against three; fill three -> 30 fill three, 10 fill six, 15 movers, 1 against three (that one is u2);
  fill six -> 15 fill six, 10 fill three, 3 places; places -> 5 places, 3 fill six.
- Per class, set 0 (set 1: the same with sigma reversed); f : roots, sigma : roots, (E, Q) : roots, ring : roots

      movers 56      f 0: 26, +-1: 15 each     sigma 0: 26, +-1: 15 each          (18,12): 20, (10,20): 6, (14,16): 30   rings 5: 20, 3: 6, 30: 30
      fill three 56  f -1: 15, -2: 30, -3: 10, 0: 1    sigma -1: 15, 0: 30, +1: 10, -2: 1   (14,16): 15, (16,14): 30, (15,15): 10, (0,30): 1   rings 30: 15, 15: 30, 10: 10, 2: 1
      fill six 28    f -3: 10, -4: 15, -5: 3   sigma -1: 10, 0: 15, +1: 3         (15,15): 13, (18,12): 15              rings 10: 10, 15: 15, 6: 3
      places 8       f -6: 5, -5: 3            sigma 0: 5, -1: 3                  (24,6): 5, (15,15): 3                 rings 5: 5, 6: 3
      (against three, against six, opposites of places: the same with f and sigma reversed)

  The ten roots NUCLEUS.md calls neutron roots are the three-fillers with all three places in the five (f = -3); the
  ten proton roots are six-fillers (f = -3); on the other set the kinds are exchanged. As NUCLEUS.md says.

### B. The pure tones against the movers [exact]
For each set of eight = five + three, the 56 movers are 20 within the five, 6 within the three, 30 between.
- **The 20 period-5 roots are exactly the 20 movers within the five** (CRY-1678 has them as the twenty differences
  with day sum 0; new here only the name: they are run 2149's pure tones of period 5). f = 0, sigma = 0, (18, 12).
- **The 6 period-3 roots are exactly the 6 movers within the three added places, and they are the same six roots for
  both sets of eight** (identical, not only up to sign). f = 0, sigma = 0, (10, 20).
- **The 26 roots that do not drift (run 2139) are exactly these 20 + 6**, on both sets.
- **The 30 movers between the five and the three**: ring 30, bit period 30, (14, 16); 15 with f = -1, sigma = +1
  (five minus three) and 15 with f = +1, sigma = -1 on set 0 (sigma reversed on set 1); run 2139's (A, B) = (-8, 7) and
  (8, -7) on set 0, (-7, 8) and (7, -8) on set 1: they drift.
- **+-u2 is not a mover. It is the three-filler of exactly the three added places**: product +1 with each of the
  three and 0 with each of the five on one set (-u2 fills them on set 0, +u2 on set 1), against the three on the other.
  It is also the difference of two opposite joiners, u2 = +-(r_i - r_(i+3)): the step from one set of eight to the
  other. So all three pure tones are named by the eight places: period 5 = movers within the five, period 3 = movers
  within the three, period 2 = the one root that fills the three.
- Why [by hand, checked]: the six joiners and their opposites are CRY-975's twelve roots of the still five that feel
  the clocks of two and three (differences between one of the three objects and one of the two); the three added
  places of one set share one of the two objects. The still A4's 20 roots are the 6 + 2 + 12 = period-3 roots, +-u2,
  joiners and their opposites [exact].
- **New exact identity (part F):** the grade of a root over a set of eight is read off the two things a coarse
  observer reads (CRY-1829):

      (1/3) sum_(k=1..8) <a, h_k> = -(f(a) + sigma(a))/2  on set 0,   -(f(a) - sigma(a))/2  on set 1,
      i.e.  sum_(k=1..8) h_k = -(3/2)(b_day +- u2),   b_day = (3, 6, 8, 15, 10, 6, 3, 1),  |sum|^2 = 72.

  The half sums (b +- gamma)/2 are CRY-1030's lattice vectors; that they are a third of the sum of a set of eight
  places is new. So the seven levels 8 + 28 + 56 + 64 + 56 + 28 + 8 are the seven values -3..3 of (f +- sigma)/2.

### C. The plate's own links as places [exact; by hand where marked]
Sign: M's form is G_M = I - J (run 2139, run 2150: n_i.n_i = 0, n_i.n_j = -1, signature (3, 1)). The brief writes
n_i.n_j = +1; that is -G_M. Places have Gram I + J. With <x, n_k> = x_k - T, T = sum x:
- The twelve n_i - n_j: norm +2 (space-like), Gram that of e_i - e_j: **the root system A3**; they are all the norm-2
  vectors of M with T = 0 (in the box |c_i| <= 2). Closed threes of roots among them: **4** = C(4, 3).
- Counted as NUCLEUS.md counts inside the pixel, k links give 1, 4, 10 = C(k,2) + C(k,3) for k = 2, 3, 4. **This
  agreement is automatic**: for any k vectors v_i the triples (v_i, v_j, v_i - v_j) and (v_i - v_j, v_j - v_l,
  v_l - v_i) number C(k,2) + C(k,3). **What is not automatic and fails**: E8's rule wants three roots of norm 2 with
  products -1. The 4 threes of differences keep it. The 6 threes (n_i, -n_j, n_j - n_i) have norms (0, 0, 2) and
  products (+1, -1, -1): not E8's rule. Inside the pixel all C(k+1, 3) threes are of one kind because a place is itself
  a difference e_i - e_9; a link is not a difference from any ninth point of M.
- A pattern of products fixes the vector [by hand, checked on the box]: T = -(sum p)/3, x_k = p_k + T,

      |x|^2 = sum_k p_k^2 - (1/3)(sum_k p_k)^2        (links, four of them)
      |a|^2 = sum_k p_k^2 - (1/9)(sum_k p_k)^2        (places, eight of them)

  one formula for Gram I + cJ on m vectors, |v|^2 = sum p^2 - c (sum p)^2 / (1 + c m): 1 + 8 = 9 and 1 - 4 = -3, the
  determinants of A8 and of E12. The grade (sum p)/3 of a root over the eight places corresponds on M to -T, the
  lattice's own time.
- **Fills three links** (+1 with three, 0 with one): exactly the four -n_k (norm 0). **Against three**: +n_k. Fills two,
  fills one, fills four: none (3 does not divide the sum). Like a mover (+1, -1, 0, 0): the twelve n_i - n_j.
  Every other vector of norm 0, +2, -2 in the box has a product beyond +-1.
- Full sorting, |c_i| <= 2, sorted products with the four links : vectors
  - norm 0 (56 without nought): (0,1,1,1): 4, (-1,-1,-1,0): 4, (1,1,1,3): 4, (-3,-1,-1,-1): 4, (0,2,2,2): 4,
    (-2,-2,-2,0): 4, (1,1,3,4): 12, (-4,-3,-1,-1): 12, (2,2,2,6): 4, (-6,-2,-2,-2): 4;
  - norm +2 (84): (-1,0,0,1): 12, (0,0,1,2): 12, (-2,-1,0,0): 12, (0,1,2,3): 24, (-3,-2,-1,0): 24;
  - norm -2 (36): (1,1,2,2): 6, (-2,-2,-1,-1): 6, (1,2,2,4): 12, (-4,-2,-2,-1): 12.
  No analogue of 56 / 56 / 28 / 8: M is hyperbolic, the box cuts an endless list, and the classes with products
  in {-1, 0, 1} hold 4 + 4 + 12 vectors only.

### D. Places in E12 = E8 + M, and in E9
- **A full set of eight takes no ninth in E12, with or without a part in M** [exact in the box: 0 candidates for each
  set; by hand for all of E8 + L, any L]: a ninth place (a, x) needs <a, h_k> = 1 for all eight, the eight span E8's
  space, so a = (1/9) sum h_k, of norm 8/9; sum h = (-6,-12,-15,-27,-18,-12,-6,-3) is divisible by 3 and not by 9.
- **Five, six or seven places DO grow in E12, to eleven** [exact in the box <a,a> <= 8, |x_i| <= 2; searches complete]:
  1182, 323, 93 vectors can join the five, a six, a seven; the largest sets have **11** places from each start (157, 5,
  3 sets of eleven in the box; counts of maximal sets depend on the box). Eleven is the most possible [by hand]: a Gram
  I + J is positive and E12 has one time-like direction. One set of eleven: the five; the joiners r_2, r_4 unmoved;
  r_0 at the null pixel offset (-2,-2,-2,2); and three with one E8 part of norm 4, (2,2,3,3,2,2,2,1), at
  (1,1,2,-1), (1,2,1,-1), (2,1,1,-1) (q = -2, T = 3). So the eighth place inside E8 closes the set; leaving the eighth
  out of the pixel lets it run up to eleven through M.
- **E12 over eleven places, no box** (`partD2.py`; all 3^11 patterns, exact): the one direction orthogonal to the eleven
  is w, <w, w> = -4; a norm-2 vector with products p is v = sum c_k s_k + t w, sum p^2 - (sum p)^2/12 - 4 t^2 = 2.
  All norm-2 vectors with every product in {-1, 0, 1}: 34,760, of them

      movers (+1, -1)   110 = 11 x 10        fill 3   165 = C(11,3)       against 3   165
      fill 6            924 = 2 C(11,6)      fill 9    55 = C(11,9)       against 9    55      against 6   924
      fill 1 against 10: 11;  fill 10 against 1: 11;  fill 4 against 1 and fill 1 against 4: 2310 each;
      fill 3 against 6 and fill 6 against 3: 4620 each;  fill 3 against 3: 18,480

  So the three-fillers are again C(m, 3), the six-fillers come twice, a nine-filler appears, and mixed classes
  that E8 does not have; with larger products the list has no end. The same script gives 56, 56, 56, 28, 28 on
  E8's eight (a check of the method). [from memory, not checked: the decomposition of E10 and E11 over A9 and A10 by
  levels, a three-form at level 1 and a six-form at level 2, is published (Damour, Henneaux, Nicolai; West). A target
  to check before calling any of this new.]
- **E9** [by hand; the one count it needs is exact]: every root of E9 is alpha + n delta and <delta, anything> = 0, so
  <alpha + n delta, beta + m delta> = <alpha, beta>: places of E9 are places of E8 at any levels, and a ninth would
  need an E8 root with product +1 with all eight: none. delta has norm 0 and product 0 with all eight: neither a place
  nor a three-filler. **NUCLEUS.md's reading "the frame would be the ninth place" is refuted** as a statement about
  E9's roots (and for E8 + L generally, above).

### E. The dynamic units [exact]
1. **Run 2150's two triangles are the one closed three of movers on the three added places**, in its two senses:
   g_1 = r_0 - r_2, g_2 = r_2 - r_1, g_3 = r_1 - r_0 (r_0, r_1, r_2 the three of set 0),
   (r_i - r_j) + (r_j - r_k) + (r_k - r_i) = 0; W^10 turns the three. All three differences lie in K (re-checked).
   **Their pixel differences are NOT three of the twelve n_i - n_j**: one side is n_2 - n_3 (T = 0); the other two are
   (1, 0, -1, 1) and (1, -1, 0, 1), of the form n_i - n_j + n_k with T = +-1. They close in a three all the same
   (Gram ((2,1),(1,2)): an A2 of space-like offsets, as run 2150 says), which is automatic for three points.
2. **Two chronons on two places.** Both hops are linear in (a, x), so the difference of two chronons moves exactly as
   ONE chronon carrying the mover h_i - h_j from the pixel difference: automatic, true for any two roots (checked on
   all 56 ordered pairs of set 0).
   - Plain hop (run 2139's): within the five the relative path closes after **20 ticks** (all 20), within the three
     after **12 ticks** (all 6), relative displacement nought after 60; between five and three the pair parts,
     +-(8, -7, 8, -7) per 60 ticks. A mover within the five steps a link on 2 ticks in 5 (bits +1, -1, 0, 0, 0), one
     within the three on 2 in 3. The loops run through nought, single links and differences of two links (10 of the 20
     only through those) and through n_i - n_j +- n_k. A lone chronon on a place of the five moves
     (-1,-1,-1,-1) per 20 ticks: pure lattice time, no space.
   - Full hop (run 2150's, 240 ticks, Python integers): **no pair on two places holds**; no difference is in K (a
     mover has norm 2, K's E8 parts have norm >= 6); the link part of the difference grows as 1.2612^t (largest link
     coordinate at tick 60: 871 to 907,743; at tick 240: 1e21 to 1e24) for all 1176 starts (same pixel, one link
     apart, a difference of two links apart). The E8 parts stop being roots within 1 to 12 ticks.
3. **A map from places to links that the tick respects** [by hand, counts exact]. The links turn in a ring of 4; the
   twelve differences in three rings of 4; the six difference-chronons (n_i - n_j with its opposite) in a ring of 2,
   {n_1 - n_3, n_2 - n_4}, and a ring of 4. The tick's rings have lengths 2, 3, 5, 6, 10, 15, 30 (2, 6, 30, 12, 40,
   90, 60 roots). An equivariant map sends a ring onto a ring whose length divides its own, and 4 divides none of
   them: **no map from any set of roots to the links or to the twelve differences is respected; the clocks of three
   and five have no image on the links at all. The clock of two has one**: rings of even length map onto
   {n_1 - n_3, n_2 - n_4}; e.g. the two sets of eight (or the six joiners alternately) to the two pairs of opposite
   links. That is run 2139's even and odd ticks, A on n_1 + n_3 and B on n_2 + n_4.
   What W_12 does: W_12 n_1 = n_4, W_12 n_k = theta + n_(k-1) + n_4 for k = 2, 3, 4 (CRY-1010 has this); it keeps
   <,>; it keeps in M only the six differences among n_2, n_3, n_4 (shifted one link); n_1 - n_k goes to
   -(theta + n_(k-1)). M, M cap W_12 M, ... have dimensions 4, 3, 2, 1, 0: no part of M is kept. Characteristic
   polynomial (x^2 + x + 1)(x^10 - x^8 - x^5 - x^2 + 1); no link and no difference returns within 240 ticks. So W_12 on M
   has no clock of 2 or 5: only the third of a turn and the stretch.

### F. Odd things, kept
- **(f +- sigma)/2 is the grade** (above, B). The level of a root over the eight places is what a coarse observer
  reads. Not looked for; found when asking whether the grade is a number of the tick.
- **One set of eight closes; the same eight E8 parts with one of them displaced by a null pixel offset goes on to
  eleven** (D): the set of eleven found from the five has r_0 at (-2,-2,-2,2), q = 0, T = -4.
- **The A8 of a set of eight is not the A8 of E9's diagram** without node 2 (CRY-1506, BOT-275): 18 of 72 roots
  shared with each set; the two sets' A8's share 36 (20 + 6 movers and the five with their opposites) and the tick
  swaps them.
- Under the plain hop the 12-tick loop of each period-3 mover passes through exactly two of run 2150's six holding
  offsets of K, and all six occur; of the twenty period-5 movers 16 pass through none and 4 through one. A lead:
  the offsets at which the full hop holds a triangle lie on the plain hop's own loops of the same roots. Not followed.
- Two pairs on places of the five, one link apart along n_1, have their full-hop difference equal to its start at
  tick 5 exactly once and then grow like the rest: ((-1,-2,-3,-5,-4,-3,-2,-1) at x with (0,0,0,-1,0,0,0,0) at x + n_1, and the same two exchanged at x - n_1).
- 2 sets of eight, each 5 + 3, exchanged by the tick: the three clocks appear as 5 places, 3 places and 2 sets, and
  the three pure tones as the movers within the five, the movers within the three, and the filler of the three.

## Predictions: held or failed
- **K1 held.** The five places are the five chi themselves (not the opposites).
- **K2 held.**
- **K3 held in its first two parts, and more**: the six are identical for both sets, not only up to sign; the
  triangles are the closed three of these movers. (The brief's E.1 question, whether the triangle's pixel differences
  are three of the twelve n_i - n_j: no, one of three.)
- **K4 held**, sharper: the 30 between all have period 30 (none 15).
- **K5 held in its statement** (u2 is not a mover), **its guess failed**: u2 is neither a six-filler nor place-like; it
  is the three-filler of the three added places.
- **K6 held.** 10 on four is the automatic identity; 4 of the 10 keep E8's rule, 6 do not.
- **K7 held up to the sign of the form**: with M's form the fillers of three are -n_k and +n_k is against three; with
  the brief's sign it is n_k. Norm 0 either way.
- **K8 held.** (But a set of five, six or seven does grow, to eleven.)
- **K9 held for the clocks of three and five, failed for the clock of two** (the two sets of eight map to the two
  pairs of opposite links). W_12 on M: as guessed, the stretch and the third, no clock of 2 or 5.
- Mine: M1 held. M2 held. M3 held. M4 held (11 reached, from five, six and seven). M5 held. M6 held. M7 held.
  M8 held. M9 held. None of mine failed; M3's "sigma = +-1" and M4's "11" were guesses that came out.

## What is trivial (automatic), and what is not
Automatic, for any vectors or any roots with the stated Gram:
- the counts 1, 4, 10, 20 (and C(k+1, 3)) of closed threes on k places, and the "10 on four links";
- the whole sorting 56 / 56 + 56 / 28 + 28 / 8 + 8 on eight places and C(m, 3) three-fillers: E8 over an A8, for any of
  the 17,280 sets of eight; nothing of the tick enters;
- "the difference of two chronons moves as the mover" under either hop: linearity;
- "three pixel differences close in a three": any three points.
Not automatic (these are the content):
- that the tick's own five (CRY-1676) extend to eight in exactly two ways, 5 + 3, exchanged by the tick;
- that the three pure tones of the bits are the movers within the five, the movers within the three, and the
  three-filler of the three; that the 26 roots that do not drift are those movers;
- that the grade is -(f +- sigma)/2;
- that a full eight is closed in E8 + anything while five to seven run to eleven in E12;
- that the links' turn of 4 admits only the clock of two.
**The claim itself, "the links between pixels are movers and close by E8's own rule with the pixel's counts": not
found.** The plate's links are null, their differences are an A3 (12 roots, 4 threes), a link is not a difference, no
vector of M fills two links, and no map from places to links survives the tick except the clock of two. What is found
instead is one level up in the same family: E12 over eleven places repeats the pattern (movers, C(11, 3)
three-fillers, six-fillers) and then goes on without end. Whether that is the self-similarity we mean is our to
say; it is a reading. Not found is not absent: only the four links of M and the hops of runs 2139 and 2150 were tried.

## Slips
- `partE.py`, first start: the 12 x 12 tables held numpy integers and overflowed at tick 240 (warnings; the numbers at
  ticks <= 120 were right). Fixed to Python integers and rerun whole; the notes quote the rerun.
- `partAB.py`: the key `C(k,2)+C(k,3)` beside `C(k+1,3)` is the same number twice; harmless.
- `partD.py`: the sorting over eleven places in the box (80 three-fillers of 165) is cut by the box; superseded by
  `partD2.py`, which has no box. The box table is left in `results.json` under `D` and should not be quoted.
- `partE.py` writes `'W10_cycles_them'` twice (a leftover first line); the second value stands.
- The brief's sign n_i.n_j = +1 is the opposite of the form the runs use; noted in C, both signs stated.

## Limits
- D's growth is searched in a box (E8 part of norm <= 8, |x_i| <= 2): "eleven is reached" and "a full eight takes
  none" are exact (the second also by hand for all of E8 + L); the counts 1182, 323, 93 and the numbers of maximal sets
  are the box's. Whether the eleven places are real roots of E12 is not checked (norm 2 is; above E10 that is weaker).
- The published sources for the grading over eight directions and for the level decomposition over A_(n-1) were not
  opened; both are marked from memory.
- E.2 tried same pixel, one link apart and a difference of two links apart; the full hop with base pixel nought for
  the first chronon only. Meetings (run 2152's rules) were not run.
- Old labels and the tick's frame: nothing here depends on labels.
- No comparison with measured values of any kind.

## Put-ins
None of this run's own. Inherited: the standard order of the nine (the tick W), the link order j = 1 + (t mod 4) and
the plain hop (run 2139), the full hop (run 2142 / 2150), M's form I - J. The names place, mover, filler are the side
chat's; the dictionary (neutron, proton) is not used.

## What is new, against what
- Against **CRY-1676 to 1678 (and 1685)**: those have the five, their uniqueness, the ring and the twenty differences.
  New: the growth to eight (6, 3, 1 joiners; two sets; none takes a ninth; 17,280 sets in E8), the sorting of the 240
  over eight, the tick exchanging the two sets, sum of eight = -(3/2)(b_day +- u2) and the grade -(f +- sigma)/2.
- Against **CRY-975 / CRY-1017**: the six joiners are six of its twelve roots of the still five (f = -5), the six
  period-3 roots its 3-clock's six, u2 its gamma. New: read as places, these twelve complete the five to eight.
- Against **CRY-1829** (the four parts of the bits) and **CRY-1812** (26 roots do not drift): new that the pure tones
  of period 5 and 3 are the movers within the five and within the three, that the 26 are exactly those, that +-u2
  fills the three, and that (f, sigma), the coarse reading, gives the grade.
- Against **CRY-1830**: new that its two triangles are the closed three of movers on the three added places, and that
  only one side of the pixel triangle is a difference of two links. Its statement that nothing else holds is
  confirmed for pairs on places (none holds).
- Against **`notes/NUCLEUS.md`** (no records): section 4's counts are reproduced from `src/python/physics/` with no difference; the
  A8 picture explains them and shows which are automatic; "from memory, the textbook grading" is the gl(8) grading of
  E8 over A8 (still not source-checked); "movers as links on six to eight places" (section 10, item 2): as movers
  between places yes by construction, as links of the plate not found; "the frame would be the ninth place":
  refuted; section 10 item 1 (the self-similarity test): done here on the plate's four links, outcome above.
