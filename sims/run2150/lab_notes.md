# run2150: which sets of chronons hold together under E12's own tick (7 Dec)

The lead of run 2147. Nothing is put in: the dynamics is the full hop of run 2142 arm A / run 2147, s(t) = M_t s(0), M_t = P^t W_12^t,
s = (a, x), a in the E8 root lattice, x in Z^4 on the four null links (Gram 1 - J). Words: chronon, pixel, the plate, the
hop. Kinds: [exact] integers or rationals, every case enumerated or an exact identity; [digits] mpmath, 50 digits;
[computed] floats; [by hand]; [reading]; [textbook]. The three plate layouts are run 2139's (a put-in of that run).
No comparison with measured values. Whether the three copies are colours or generations is NOT decided here; kinds
are given in both labelings (old labels, CRY-213; the tick's frame, CRY-975/978).

## Searched first
`registry.py find` and `seen.py` for: bound set; never part; kernel W^2 + W + 1; plane of the thirds; E6 A2 three
copies; 27 3.
- "bound set": only BOT-289 (the holon's wall and rounding; unrelated). "never part": no record; three lines, all in
  `sims/run2147/lab_notes.md` (the twelve pairs). "kernel W^2 + W + 1", "plane of the thirds", "E6 A2 three copies":
  no record, no line. "27 3": no record (only Lean tables of numbers).
- **CRY-558** (run 1626): A2_E8 = E6-perp; under E6 + A2 the 240 split 72 + 6 + 162, the 162 being six classes of 27
  (a 3 and a 3bar), each 27 = 16 + 10 + 1; "A2_E8 = E6-perp is the family SU(3)" (a reading of that record, in the
  old labels). On file there: the split and the six classes. Not on file: any dynamics of the three copies.
- **CRY-973** (run 1819): W = W_2 W_3 W_5, W_3 = W^10; E8 = b + V_2 + V_3 (2 dim) + V_5; the roots in V_3 are 6 (an A2);
  72 roots do not feel the 3-clock; "feels the 3-clock" is never "is coloured" in the old labels.
- **CRY-975, CRY-978**: in the tick's frame W^10 cycles three of the still five's objects (colour there); the six
  roots of the 3-clock alone are the six differences within the three (gluons there).
- **CRY-1577, CRY-1815, CRY-1820, run 2147**: W_12's spectrum; the third of a turn is an A2 triangle, 3/4 in E8;
  the integer states without growth are one rank-2 lattice (4 x A2) holding no root state; twelve ordered pairs of
  period-3 roots never part. **CRY-1818** asks what holds a body together on the plate; no rule tried held one.
- **CRY-1676**: the five chi (counts (24, 6)); the coordinator's check that they are orthogonal to V_3 was not redone.
What is NEW here is listed at the foot.

## Tested
Tasks 1 to 6 of the brief: K explicitly; every set of states with all pairwise differences in K (for chronons on the
plate, and for norm-2 vectors of E12's lattice); the three copies (a, W^10 a, W^20 a) of the 168 moved roots; near
misses; the picture on the plate; where 3, 10 and 2/9 enter.

## Predicted
`predictions.md`, written before the scripts: the coordinator's (verbatim) and mine, P1 to P8.

## Runtime
`run.py` 47 s, one start (whole at the first run). `extra.py` 2 s, one start, written after the first output (can a
holding set be placed with every member of E12 norm 2; no rule changed). `make_dashboard.py` writes `dashboard.html`
from `progress.json` and `results.json`. Files: `results.json`, `results_extra.json`, `progress.json`, `run.out`.

## Results

### 1. K and the non-growing subspace
- [exact] K = ker(W_12^2 + W_12 + 1) is primitive of rank 2, basis (run 2147's)

      b_1 = (0,0,1,0,-1,0,0,-1 ; 0,-1,1,0),     b_2 = (3,3,5,6,4,3,3,1 ; 1,-1,0,1),

      Gram(K) = ((8,4),(4,8)) = ((6,3),(3,6)) [E8 part] + ((2,1),(1,2)) [link part].

- [exact] **The E8 parts.** They lie in V_3 (the plane W turns by a third) and are exactly the lattice spanned by
  g - W^10 g, g one of the six period-3 roots: K_E8 = (1 - W^10) A2, of index 3 in the A2 of the six (the span of the
  g - W^10 g has index 1 in K_E8). Not the whole A2. Its six shortest vectors (norm 6) are the differences g_i - g_j
  of two of the six with <g_i, g_j> = -1, each in two ways.
- [exact] **The link parts** are an A2 of space-like pixel offsets (q = 2), six shortest:

      +-(0,1,-1,0):  T = 0, (x,y,z) = +-(1,-1,0);     plate (i) +-(1,1),   (ii) -+(1,1),   (iii) +-(0,2)
      +-(1,0,-1,1):  T = +-1, (x,y,z) = +-(1,-1,3)/2;  plate (i) +-(2,-1),  (ii) +-(1,-2),  (iii) +-(0,1)
      +-(1,-1,0,1):  T = +-1, (x,y,z) = +-(-1,1,3)/2;  plate (i) +-(1,-2),  (ii) +-(2,-1),  (iii) -+(0,1)

  All of them have x_1 = T, i.e. are orthogonal to n_1 for M's form: on K the hop is W's own reflection, and the E8
  projection carries W_12 on K to W on V_3 (checked on the basis). K holds no pure pixel offset and no pure E8 vector.
- [exact] **Integer points of the non-growing subspaces.** c_+(s) is proportional to <s, v(1/rho)>, with
  v(lambda) = sum_(m=0..9) lambda^m w_m, w_m = sum_j c_(j+1+m) W_12^j n_1 integer vectors (the cofactor of x - lambda in
  the Salem factor). Since 1, rho, ..., rho^9 are independent over Q, an integer s has c_+(s) = 0 iff <s, w_m> = 0 for
  all ten m; the ten w_m have rank 10 and the solutions are exactly K (computed with sympy). c_- gives the same ten
  conditions. So: the real non-growing subspace (c_+ = 0) has dimension 11, the bounded one (c_+ = c_- = 0) dimension
  10, and both hold exactly the integer points of K, nothing beyond. Run 2147's statement confirmed, now without the
  by-hand Galois step.

### 2. All sets that hold together
Two chronons stay together for ever iff their difference is in the non-growing subspace; for integer states that is K.

**(P) Chronons on the plate: an E8 root at any pixel** (E12 norm 2 + q(x)). [exact, complete]
- A difference of two roots in K_E8 has norm 6 (K_E8's norms are 6(u^2 + uv + v^2); 240 x 239 pairs tested without
  the filter too). **Twelve ordered pairs = six pairs**, all among the six period-3 roots, <a, b> = -1, the second at
  one fixed offset from the first (the six offsets above). Run 2147's twelve reproduced. No other root occurs.
- **Exactly two sets of three, and nothing larger**: {g, W^10 g, W^20 g} and the opposite roots. Example

      g_1 = (-2,-2,-3,-4,-3,-2,-2,-1) at x,   g_2 = (1,1,1,2,2,1,1,1) at x + (1,0,-1,1),   g_3 = (1,1,2,2,1,1,1,0) at x + (1,-1,0,1),

  for ANY base pixel x. Mutual products -1; g_1 + g_2 + g_3 = 0; total day sum 0; sigma = <a, u2> = 0 for each; counts
  (10, 20) each. The pixel layout is an equilateral triangle of space-like sides (q = 2, Gram ((2,1),(1,2))), not at
  one lattice time (one member a unit of T before the other two). On the plate: layout (i) the pixels (0,0), (2,-1),
  (1,-2); (ii) (0,0), (1,-2), (2,-1); (iii) three in a row, (0,1), (0,0), (0,-1).
- Kinds. Tick's frame: all six are 'gluon', colour 8, charge 0. Old labels: the three of one set are 'd^c' (copy 3,
  charge 1/3), 'u^c' (copy 2, charge -2/3) and an 'other_triplet_or_10_6' (charge 1/3); the other set their opposites.
- [exact] **Norm 2 for every member.** A pair can be placed so that both members are norm-2 vectors of E12 (16 to 18
  bases with |x_i| <= 12, e.g. base (-2,1,0,-2)). A set of three cannot: q(x) = q(x + d_2) = q(x + d_3) = 0 has no
  solution mod 3 (and none mod 9; none in the box 12). So the set of three is a set of plate chronons, not of three
  E12 vectors of norm 2.
- (c) Followed 240 ticks, exact, at four base pixels (0; n_1; (1,1,1,1); the x-axis (1,1,-1,-1)):
  - internal motion: every difference returns after 3 ticks in the fixed frame, 12 with the links' turn; the largest
    link-coordinate difference between members over 240 ticks is 1, on the plate 2 pixels, in all three layouts;
  - common motion: the three share c_+ (0.11651, 0.27388, 0.83451, 0.06194 at the four bases for the first set;
    0.06499, 0.22235, 0.78298, 0.01042 for the second) and ride the one growing line, ratio 1.2612309611 a tick late;
  - the E8 parts do NOT stay roots: first tick not a root (2, 3, 2) and (4, 2, 2) at base 0, (2, 2, 2) at n_1,
    (1, 1, 1) at (1,1,1,1), (3, 1, 1) and (2, 1, 1) on the x-axis. They leave within four ticks, not always at the
    same tick, and some come back for single ticks (ticks 5, 6; 10, 11). a.a = <s, s> - q(x(t));
  - the sum of the three E8 parts is 0 at ticks 0 and 1 only (base 0), then grows (norm 18, 54, ..., 3.4e6 at tick 30):
    the 'adds to nought' is a property of the start, not kept.

**(R) Norm-2 vectors of E12's lattice, E8 part any vector with a.a = 2 - q(x).** [exact rule; enumeration with a cap]
- Rule [exact, by hand and checked]: s and s + k are both of norm 2 iff 2<s, k> + <k, k> = 0. With m = (<s, b_1>, <s, b_2>)
  and k = u b_1 + v b_2:

      u m_1 + v m_2 = -4 (u^2 + u v + v^2).

  The set that holds with s is the points of the coset s + K on one circle in K's plane (|k + p| = |p|, p the
  projection of s). **Finite for every s: there is no infinite sheet.** Its size depends on m only.
- Enumerated: all norm-2 (a, x) with |x_i| <= 3 and a.a <= 10 (2,499,300 states; 574 of the 2401 pixels need a larger
  E8 part and are not covered): 991,172 alone, 1,365,964 in a pair, 4,224 in a set of 3, 50,176 in sets of 4, 87,764
  in sets of 6. With |x_i| <= 8 (27.5 million): also 177,960 in sets of **12**. Explicit sets in `results.json`
  (`examples_in_box_3`, `largest_found_in_box_8`); e.g. six states with E8 norms (10, 4, 16, 4, 16, 10) and pixels of
  q = (-8, -2, -14, -2, -14, -8). In these sets the E8 parts are not roots (at most one member's is).
- The size function for pairings |m_i| <= 120 takes the values 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 24. [textbook]
  The number of points of a hexagonal lattice on one circle is unbounded, so the size function is unbounded; that
  every pairing is realised by a norm-2 vector is NOT shown (the pairing map has index 3 in Z^2), so 'unbounded
  sets exist' is by hand, 12 is found.
- Followed 240 ticks (ten example sets): internal period 3 (12 turning), one c_+ for all members.
- Not checked: whether these norm-2 vectors are real roots of E12 (above E10 a norm-2 vector need not be one).

### 3. The three copies of every root
- [exact] W^10 moves 168 roots: 56 triples (a, W^10 a, W^20 a), 2 of the six and 54 of the 162. For the 162,
  <a, W^10 a> = +1 and a - W^10 a is one of the six, each of the six 27 times (162 = 6 x 27; [textbook] the (27, 3)).
- [exact] **The two triples of the six are the two sets of three above. The 54 triples of the 162 do not hold**, at
  any pixel offsets: (g, dx) in K would need an E8 part of norm 6, and g has norm 2.
- [digits] How slowly they part. c_+(difference) = c_+(g) + c_+(0, dx),
  c_+(0, k) = 0.15737 k_1 + 0.17434 k_2 + 0.18780 k_3 + 0.19848 k_4. At one pixel the three differences have
  |c_+| = 0.05153, 0.06499, 0.11651 (all 54 alike). Best offsets in a box |dx_i| <= L (the largest of the three |c_+|):

      L                1        2        3        5        10       20       50       100
      max |c_+|        1.0e-2   5.1e-4   4.7e-4   3.5e-4   2.3e-5   3.4e-6   1.1e-7   3.7e-8
      ticks to 1, 10, 100 links (growing part, 5.858 |c_+| rho^t):
                       12,22,32  25,35,45  25,35,45  27,37,47  38,48,58  47,57,67  62,71,81  66,76,86
      exact paths, 10 and 100 links:  24-29, 32-38 | 38-39, 48 | 39-40, 48-49 | 40-42, 49-51 | 51-52, 59-61 | 59, 71 | 74, 86

  With |dx_i| <= 3 the three copies are ten links apart after about 40 ticks. All 54 triples give the same number
  (4.73e-4): only the triangle of the six matters.
- Control [digits]: 54 random triples of roots with mutual products +1 that are not W^10 copies: none holds exactly;
  at one pixel the largest |c_+| is 0.012 to 0.229 (median 0.114; the 162's: 0.1165); with |dx_i| <= 3 the best is
  1.1e-4 to 1.2e-3 (median 5.0e-4; the 162's: 4.7e-4). The three copies are not better than any three roots.
- [exact] Kinds within a triple of the 162 (reported, not read): counts, day sum and sigma are the same for the
  three in all 54; in the tick's frame kind, generation label and colour label are the same for the three in all
  54; in the old labels kind, copy and colour all differ within the triple in all 54.

### 4. Near misses
- [digits] Same root at two pixels: the smallest |c_+| in a box of half-side L:

      L      1       2       3       4..10    15      20,30   50      70..150   200     300     400
      |c_+|  6.3e-3  2.8e-3  7.3e-4  3.7e-5   1.2e-5  1.6e-6  3.5e-7  4.5e-9    3.5e-9  1.0e-9  2.6e-10

  Run 2147's (-3,-4,2,4): c_+ = 3.705e-5; the growing part reaches 1, 10, 100 links at ticks 36, 46, 56 (formula);
  the exact separation's lattice time has moved by 1, 10, 100 at ticks 38, 50, 57.
- The family exists and is slow to pay: min |c_+| falls as L^-2.9 (one linear form in four integers: L^-3 expected),
  and the lifetime is ln(1/|c_+|)/ln(rho) = 9.92 ticks per factor ten, so about 29 ticks more per factor ten of
  separation (fitted 28.8). A set that lasts 87 ticks needs offsets of 400 links. There is no near miss that is both
  compact and long-lived; never exact (task 1).

### 5. What a set looks like on the plate
- [exact] The set of three is three pixels within a 2 x 2 patch in every layout at every one of 240 ticks; its
  picture relative to its first member takes 12 forms and repeats every 12 ticks (in layout (i) the triangle
  (0,0), (2,-1), (1,-2), then (1,-1), (-1,-2); (1,-2), (-1,-1); ...: the two others go once round the first in 12 ticks).
  So seen relative to itself it is one compact thing that keeps its shape up to that turn.
- Its centre is not at rest and not steady: it rides the growing line like any single chronon. Lattice time of the
  centre, base 0, first set: 0.67, 0.67, 1.67, 2.67, 2.67, 2.67, 2.67, 2.67, 3.67, 5.67, 7.67, 9.67, 11.67 at ticks
  0..12; 720.7 at tick 30; 7.6e5 at tick 60. The single chronon g_1 at x = 0: T = 720 at tick 30, 761,757 at tick 60.
  The set's own time per tick is that of its members: c_+ rho^t, no different from one chronon.
- So: compact and of fixed shape, yes; a thing with its own steady time, no.

### 6. Counting the thirds (report)
- W has order 30 on E8, characteristic polynomial (x - 1)(x + 1)(x^2 + x + 1)(x^4 + x^3 + x^2 + x + 1); W^10 is the turn
  by a third on V_3 and W acts on V_3 as W^10 does. W_12 has (x^2 + x + 1) x (Salem factor of degree 10).
- One fact, said several ways [exact]: the order 3 of W^10; the factor x^2 + x + 1 of W; the index 3 of K_E8 in the
  A2 (= |det(1 - W^10) on V_3| = Phi_3(1)); the E8 Gram 3 x A2 of K.
- Following from it with one more fact about theta: the bits of the six are (1, -1, 0) repeated (one empty tick in
  three), so the counts are (10, 20), 10 = 30/3, and alpha omega = (1/3)(2/3) = 2/9.
- A further fact [exact, computed]: the factor x^2 + x + 1 survives in W_12 (x - 1, x + 1 and the factor of the fifths
  do not; they go into the Salem factor). It survives because K_E8 has a lift whose pixel offsets have x_1 = T; the
  lift's link Gram is 1 x A2, so K is 4 x A2 with 3/4 in E8.
- Independent of the bits [exact]: the squared length in V_3 of a root is 2 (the six), 2/3 (the 162), 0 (the 72); the
  squared length of (a, 0) in K's plane is 3/4 of that (3/2, 1/2, 0). A root of the 162 has 1/3 of its norm in V_3
  and 2/3 outside ([textbook]: the weights of the 3 of A2 have norm 2/3). The same two numbers as alpha and omega of
  the six; no link between the two was computed.

## The coordinator's predictions
1. "The three period-3 roots that add to zero, placed at the right pixels, hold together as a set of three." **Held**
   (exact; two such sets, at any base pixel).
2. "For the other 162 roots, the three copies do not hold exactly ... the non-growing lattice is the coarser one
   built from the differences of the six, so they part." **Held**, with the reason (K_E8 = (1 - W^10) A2, index 3).
   How slowly: section 3.
3. "Nothing outside this plane holds at all." **Held for chronons on the plate** (only the six occur). **Failed as a
   statement about E12's lattice**: norm-2 vectors whose E8 parts are not roots hold in sets of 2, 3, 4, 6 and 12.

## Failed predictions (mine)
- None of P1 to P8 failed. P4's guess (30 to 45 ticks for one link with |dx_i| <= 3) is at its low edge: 25 by the
  formula, 27 to 30 on exact paths. P8 held with an addition: the survival of x^2 + x + 1 in W_12 needs the lift.
- Not predicted: a set of three cannot be placed with all members of E12 norm 2 (mod 3); the sum of the three E8
  parts leaves nought at tick 2; the E8 parts return to roots for single ticks; within a triple of the 162 the
  tick's-frame labels are all alike and the old labels all differ; most norm-2 vectors near the origin have a
  partner (1.37 million of 2.5 million).

## Slips
- 'Ticks until one link apart' on exact paths (lattice time beyond its range in the first 12 ticks, plus one) fires
  early for large offsets (12 to 18 ticks at L >= 10), because the bounded part of a large separation moves by more
  than a link. The 10 and 100 link thresholds agree with the formula; the 1 link exact figures for L >= 10 are not used.
- The first dump printed a key that was not there ('plate' for 'plate_offset'); no result touched.
- The check 'W_12 on K projects to W^10' is the same statement as 'to W' (W = W^10 on V_3); not two findings.

## Limits
- (R) is enumerated only for E8 parts of norm <= 10; that sets larger than 12 are realised is by hand. Whether a
  norm-2 vector is a real root of E12 was not tested.
- Lifetimes use 50-digit c_+ and floats for the box searches (records re-evaluated at 50 digits); the box minima
  for L >= 100 come from a float search and may miss a better offset by rounding at the 1e-13 level (not near the
  records found).
- Everything is W_12 on single sources: nothing acts between the members of a set; 'holds together' means only
  that their differences do not grow. The centre still grows as rho^t. Whether this tick is the walk's step is not
  decided (the spine's limit stands).
- The plate layouts are run 2139's put-in. The five chi's orthogonality to V_3 (the coordinator's check) was not redone.

## What is new relative to which record
- Relative to run 2147 / CRY-1820 (twelve pairs never part; K holds no root state): K_E8 = (1 - W^10) A2 exactly;
  the pairs close into exactly two sets of three and nothing larger; their pixel triangle and plate pictures; the
  sets followed (shared c_+, period 3 and 12, E8 parts leave the roots within four ticks, the sum does not stay
  nought); no placement of a set of three has all members of norm 2; the Galois step replaced by an exact rank.
- Relative to CRY-558 and CRY-973 (72 + 6 + 162; W_3 = W^10): the dynamics of the three copies under E12's tick: the
  triples of the six hold, the 54 triples of the 162 part, no slower than any three roots; a - W^10 a is one of the
  six, each 27 times; the labels within a triple in both frames.
- Relative to CRY-1818 (no rule tried holds a finite pattern): with nothing put in, the full hop holds exactly these
  sets in shape (not in place): six pairs and two triangles of the six period-3 roots.
- Relative to CRY-1577, CRY-1815: norm-2 vectors of E12's lattice hold in finite sets on circles of K's plane (sizes
  2, 3, 4, 6, 12 found); near misses need separations growing as rho^(tau/3) for a lifetime tau.
- Reproduced, not new: K's basis and Grams; the twelve pairs; c_+ on links and on the six; rho; (-3,-4,2,4) at 3.7e-5;
  W^10 moves 168, products (+1: 162, -1: 6).
