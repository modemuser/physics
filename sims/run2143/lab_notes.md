# run2143: three thirds a tick, the pixel at x + d acts one way on x: where a change spreads, its hand, and what travels (7 Dec)

We on run 2142's one-way reflection (a change spread into one quadrant only).
Plan: `notes/PLATE-PLAN.md`. Words: pixel, the plate, chronon (a root with its opposite), third, tick.
Kinds: [exact] exact integers, every case enumerated or an identity checked on all cases; [computed] a simulation with seeds;
[by hand]; [reading]. Rules: [records] or [put in].

**The rule is a PUT-IN throughout** (as run 2142's arm B; nothing in the records says a pixel's root may act on its neighbour):
one E8 root a pixel; a tick is thirds in one fixed order (BOT-339 [records] gives only "the thirds come in a fixed order");
in the third with direction d_k the pixels are paired (x, x + d_k) and the pixel at x + d_k (the actor) acts one way on x:

    a_x  <-  s_b a_x = a_x - <a_x, b> b,   b = a_(x + d_k)   (b unchanged),   for every x with phi_k(x) = t mod 2.

**The run's own choices (all put in; `plate.py`):**
- actor's side: the pixel at x + d_k acts on x (run 2142's `plus`). So a change moves by -d_k.
- partition: each direction has a parity functional phi_k, odd on d_k; in tick t the targets of third k are the pixels with
  phi_k(x) = t mod 2. In two ticks every pixel is target once and actor once in every direction used (run 2142's
  alternation, with one direction a tick).
- phi_k: square plate: the coordinate along the direction (x1 for +-e1, x2 for +-e2). Triangular plate (coordinates on
  d1, d2; d3 = -d1 - d2): partition A: phi = (x1, x1 + x2, x2) for d1, d2, d3, carried into itself by the turn
  d1 -> d2 -> d3; partition B: (x1 + x2, x2, x1), its mirror image. BCC net: `sigma`: the sublattice (corner or centre) for
  every link, the one choice with the links' full symmetry; variant `m`: phi_k = the coordinate along link k in the basis
  s1, s2, s3 (link 4: the sublattice).
- idle direction: SQ3a: -e2 always (thirds +e1, +e2, -e1). SQ3b: direction number t mod 4 of (+e1, +e2, -e1, -e2), the other
  three in that order. BCC3: link 4 (thirds s1, s2, s3). BCC4c: link number t mod 4. BCC4p: none, four sub-steps a tick.
- arms: Q2 (run 2142's quadrant case: +e1, +e2, one direction a tick; identical to its `plus` for 80 ticks [exact]),
  SQ3a, SQ3b, TRI123, TRI132 (orders (1,2,3), (1,3,2), partition A), TRI123B, TRI132B (partition B), BCC3, BCC4c, BCC4p
  (sigma), BCC3m, BCC4cm, BCC4pm (m). Carrier search only: SQ3bu, BCC4cu (the parity flips each time a direction is used,
  not each tick), SQ3br (the idle direction cycles the other way).
- lattices: periodic; square and triangular L = 16, 32, 64 (L x L pixels); BCC L = 8, 12, 16 cubes (2 L^3 pixels; links
  (1/2)(+-1,+-1,+-1) with an even number of minus signs, CRY-532 [records]); damage also at L = 32 cubes.

## Searched first
The coordinator: `registry.py find` / `seen.py` for three thirds tick order, triangular lattice plate, hexagonal, three at
once in one tick: BOT-339 and CRY-1052 only. Mine:
- `registry.py find` and `seen.py`: "thirds order hand wake", "triangular plate damage spreading", "glider carrier one-way
  reflection", "three sub-steps tick partition", "partition thirds", "glider", "damage", "quadrant", "cellular automaton",
  "carrier compact travels", "collide mark left", "soliton". Records: CRY-1815 (run 2142), CRY-1812 (damage with the hop),
  nothing on a triangular plate, on thirds as sub-steps of a pair rule, or on a carrier.
- `seen.py glider`: `notes/DECK-PLAN.md` only (the deck is to be searched for gliders). No glider on file.
- Read: CRY-1815 (the one-way reflection; "carries nothing compact"; x <- -(x + h) mod 3), CRY-1052 (the lattice orthogonal
  to a link, modulo it, is A2: the triangular plate), CRY-532 (the four links, BCC), BOT-339 (fixed order, a hand, the rotor).
- H-074 ('t Hooft's cellular automaton) is a hollow diamond on the map; not touched here.

## Tested
(1) Reversibility (each third an involution; forward 120 ticks and back with the thirds in reverse order), W dropping out,
freezing (2000 ticks, 3 seeds, all sizes), recurrence (4 or 16 pixels, 8 seeds, 400,000 ticks). `run_basic.py`.
(2) Damage from one changed pixel on random plates: the changed set against the causal set (the pixels a change can reach,
fixed by the schedule alone: reached if target of a reached actor), counts, exponents, front speeds along +- every lattice
direction, filled share, healing, shape (support function h(theta) = max <r, u(theta)>, |c_m| / c_0; in 3D the design
defects D_1..D_4 of `sims/run2133/analyse.py`). (3) The hand: the averaged wake P(x) (share of plates in which the pixel at
x differs; 4096 plates on the plates, 1024 in the net, all pixel classes and start phases equally), its odd share under every
lattice symmetry g, odd(g) = sum (P_i - P_i g)(P_j - P_j g) / (2 sum P_i P_j) over independent quarters i != j (unbiased;
0 = symmetric); the orders (1,2,3) and (1,3,2) against each other. (5) Classes of the changed root. `run_damage.py`.
(4) Carriers: uniform, period-2 and period-3 backgrounds with one pixel changed (all 240 roots); the reduced rule and its
impulse response; `run_carrier.py`. Exhaustive search for patterns of the reduced rule that translate or repeat:
`run_glider.py`. The carriers found on SQ3b, on roots, and what happens when two meet: `run_sq3b.py` (not in the brief;
added when the search found them). Closed forms of the causal sets: `check_formulas.py`.
Random plates are uniform over roots^N, a measure the tick (a bijection) keeps, so no warm-up (run 2142 warmed 40 ticks).

## Predicted
`predictions.md`, written before any script: the coordinator's verbatim and mine (M1 to M10).

## Runtime
`run_all.sh`: run_basic 46 s, run_damage 51 s, run_carrier 45 s, run_glider 530 s, run_sq3b 35 s: about 12 minutes, not the
few minutes asked; the exhaustive search is nine tenths of it (200 ticks x all start phases x 16 arms x two tori).
`check_formulas.py` 3 s. `dashboard.html` reads `progress.json`; `results.json`; `summary.txt` (from `summarize.py`).

## Results

### (1) Reversible, counts, no freeze [exact / computed]
- The pair map (a, b) -> (s_b a, b) is an involution on all 57,600 pairs and well defined on chronons (s_(-b) = s_b,
  s_b(-a) = -s_b a) [exact]. Every third twice is the identity; 120 ticks forward and back (thirds in reverse order)
  return the start, all 13 arms, all sizes [exact]. One root a pixel, kept by construction (which roots are on the plate is
  not kept: L = 16 plates use 144 to 167 of the 240, L = 64 all 240).
- W at every pixel drops out: the run with W after every tick is W^t of the run without (60 ticks, all 13 arms) [exact].
- No freeze [computed, 2000 ticks, 3 seeds]: pixels whose root differs between the start and the end of a tick, last 100
  ticks: Q2 0.237 (run 2142: 0.234 to 0.239); SQ3a 0.511; SQ3b 0.510; TRI (four variants) 0.553 to 0.555; BCC3, BCC4c
  0.424; BCC4p 0.458; BCC3m, BCC4cm 0.554; BCC4pm 0.655. Least in any single tick: 0.16 (Q2, L = 16); 0.39 or more in the arms with three thirds. Every pixel changes.
- Recurrence [exact, 8 seeds, cap 400,000 ticks]: 2 x 2 plates (4 pixels; on the square plate x + e and x - e are then
  the same pixel) come back after 4 to 60 ticks; 4 x 4 plates (16 pixels) and the BCC net of 2 cubes (16 pixels): never
  within 400,000 ticks, in any arm.

### (2) Where a change goes
**Positive span of the directions a change moves along (-d_k) [by hand, checked]:** Q2: a pointed cone (the quadrant);
SQ3a: a closed half plane; SQ3b, TRI: the whole plane; BCC3: a pointed cone; BCC4c, BCC4p: all of space.
**The causal set [exact; class-0 source, start phase 0; closed forms checked to 60 ticks (plates), 18 (net)]:**

    Q2    the quadrant -e1, -e2, side t/2:                       n_c = floor(t/2) ceil(t/2)
    SQ3a  the rectangle |x1| <= t, -t <= x2 <= 0:                n_c = t (2t - 1)
    SQ3b  the square |x1|, |x2| <= t/2:                          n_c = t (t + 1)
    TRI   the TRIANGLE with corners at -t d_1, -t d_2, -t d_3:   n_c = (3 t^2 - 2t + 2)/2 (t even), (3 t^2 - 2t + 1)/2 (t odd)
    BCC3  the tetrahedral cone, corners at 0 and -t s_1, -t s_2, -t s_3:   n_c = t (t + 1)(t + 2)/6
    BCC4p the regular tetrahedron with corners at -t s_k:        n_c = (2 t^3 - 3 t^2 + 7t - 3)/3
    BCC4c a truncated tetrahedron (2/3 link a tick towards -s_k, 1/3 towards +s_k):   n_c about 0.58 t^3 (not one polynomial)
    BCC3m the cell spanned by -s_1, -s_2, -s_3:                  n_c = t^3

Front speeds of the causal set (pixels a tick on the plates; cube sides a tick in the net, a link is 0.866):
TRI: 1 towards each -d_k, 1/2 towards each +d_k (so three sides, not six: +d_1 = -d_2 - d_3 needs the thirds 2 then 3 in one
tick, and the parities allow that only every second tick, for partition A and B alike [by hand: phi_3(d_1) = 0 in A,
phi_2(d_1) = 0 in B; the offsets of the parities drop out]). SQ3a: 1 along +-e1 and -e2, 0 along +e2. SQ3b: 1/2 along all
four axes (a direction is used in three ticks of four but its parity fits in two). BCC3: 0.866 (one link) towards -s_1,
-s_2, -s_3, 0.289 towards +s_4, 0 towards -s_4 (with the sublattice partition a change makes ONE link a tick, because all
targets of a tick are on one sublattice). BCC4p: 0.866 towards every -s_k, 0.289 towards every +s_k. BCC4c: 0.577, 0.289.
**The changed set [computed; 16 plates a size (8 at L = 32 cubes), largest size, fits over the second half of the run]:**

    arm     ticks  changed/causal  in its own hull  exponent (changed; causal)  changed / t^D   front speeds (changed)
    Q2       58      0.49            0.95             2.11; 1.95                  0.126           -e1 0.43, -e2 0.45, +e 0
    SQ3a     30      0.53            0.95             2.20; 1.98                  1.09            +e1 0.87, -e1 0.85, -e2 0.94, +e2 0
    SQ3b     30      0.79            0.98             2.08; 1.91                  0.84            0.50 on all four axes, 0.56 to 0.61 diagonal
    TRI123   30      0.75            0.97             2.11; 1.95                  1.15            -d_k 0.70 to 0.76, +d_k 0.50
    TRI132   30      0.75            0.96             2.10; 1.95                  1.16            -d_k 0.75, +d_k 0.50
    BCC3     15      0.84            (1.3)            2.78; 2.62                  0.187           -s_1..3 0.66 to 0.73, +s_4 0.29, -s_4 0
    BCC4c    15      0.64            0.95             3.19; 2.96                  0.40            -s_k 0.50 to 0.52, +s_k 0.29
    BCC4p    15      0.85            (1.03)           3.12; 2.93                  0.58            -s_k 0.67 to 0.74, +s_k 0.29

  (Exponent at L = 16 cubes, 7 ticks: BCC3 2.37, BCC4c 2.75, BCC4p 2.77: the window is too short there; the causal sets'
  own fitted exponents show the bias. "In its own hull" counts lattice points against the hull's volume and overshoots for
  small sets.) TRI123B, TRI132B: the same within noise. BCC3m, BCC4cm, BCC4pm (7 ticks): changed/causal 0.36, 0.42, 0.49.
- Heals: never (no tick with no difference in any plate of any arm; least changed after tick 3: 1 pixel in Q2, 2 or more elsewhere). The changed
  pixel itself differs at every tick in the pointed-cone arms (Q2, BCC3: 1.000) and almost always elsewhere (0.98 to 1.00).
- Shape, plates: |c_m| / c_0 of the support function, m = 1..6. Reference: triangle (0, 0, 0.125, 0, 0, 0.029), regular
  hexagon (0, 0, 0, 0, 0, 0.029), square (0, 0, 0, 0.067, 0, 0), the six-sided figure with supports 1/2 and 3/4 alternately
  (0, 0, 0.075, 0, 0, 0.029).
  TRI123 changed: (0.031, 0.020, **0.082**, 0.006, 0.004, 0.012); causal (0.002, 0.002, 0.123, 0.001, 0.001, 0.028).
  SQ3b changed: (0.028, 0.021, 0.019, 0.032, 0.007, 0.004): a square with rounded corners. SQ3a (0.27, 0.13, 0.03, ...),
  Q2 (0.57, 0.03, 0.06, ...): one-sided. So on the triangular plate the front is **three-sided with blunt corners**: flat
  sides at 1/2 pixel a tick facing +d_k, corners at 3/4 pixel a tick towards -d_k; second and fourth moments 0.02 and 0.006.
  The averaged wake at tick 14 (L = 32, 4096 plates; x1 to the right, x2 up, skew coordinates; # > 3/4, + > 1/2, - > 1/4):

                         ....            . -   corners towards -d_1 (left), -d_2 (down), -d_3 (up right)
                   ......
                 ..----..
               .--++++-..
             .-++###++-.
           .-+#######+-.
         .-+#########+.
       .-+###########-.
     ..-+###########+-
    .-+#############+.
  ..-+#############+-
...-+##############+.
..-++##############-
..-+##############+.
..-+##############-
..-+#############+.
 ..-+###########+-
  .-+###########-.
   .-+#########+.
    .-++######+-.
     .-++###++-.
      .--++++-..
       ..----..
        ......
          ....

- Shape, net: D_1..D_4 of the directions of the changed pixels (tick 15, L = 32): BCC3 (0.61, 0.11, 0.26, 0.28): one-sided.
  BCC4c (0.014, 0.015, **0.14**, 0.021); BCC4p (0.024, 0.031, **0.21**, 0.026); of the changed set's hull corners: BCC4c
  (0.02, 0.04, 0.30, 0.04), BCC4p (0.03, 0.04, 0.50, 0.15). A tetrahedron's corners have (0, 0, 0.745, 0.509), a cube's
  (0, 0, 0, 0.509). So with all four links a change reaches every direction, balanced at degrees 1 and 2, but the front is
  tetrahedral (D_3), not a ball and not inversion-symmetric: it runs two to three times farther towards -s_k than towards +s_k.

### (3) The hand
- [exact] The rule with order (1,3,2) and partition B is the mirror image (d_2 <-> d_3) of order (1,2,3) with partition A,
  plate by plate (40 ticks). With the SAME partition, no lattice symmetry (12 point operations x 4 parity shifts x 2 start
  phases) takes order (1,2,3) to (1,3,2). So the hand sits in the order and the partition together.
- [exact] On a uniform plate the wake of one pixel (the impulse response of the reduced rule, 60 ticks, L = 128) has no
  symmetry but the identity on the triangular plate, and the (1,3,2) wake is not an image of the (1,2,3) wake under any of
  the 12 operations, 4 shifts, 4 pixel classes and a sign. A single wake has a hand.
- [computed] Averaged over random plates the hand almost vanishes. TRI123, odd share of the wake under the three mirrors
  that keep the triangle: 0.0012 (+- 0.00003) at tick 4, 0.00007 to 0.00010 (+- 0.00001) at tick 14; under the two
  rotations by a third of a turn: 0.00002 (+- 0.00001) at both ticks; under the six operations that turn the triangle over
  (d -> -d): 0.107. The averaged wakes of (1,2,3) and (1,3,2) differ by 0.004 (distance sum |P - P'| / (sum P + sum P')),
  below the split-half noise 0.006; no image fits better than the identity. So: mirror-odd part one part in a thousand of
  the wake's squared weight after 4 ticks, one in ten thousand after 14, falling.
- Does the pattern rotate? No [computed]: the centre of the changed weight stays within 0.03 pixel of the source (TRI), the
  phase of the third angular moment stays at 1/2 turn from tick 2 on (the corners stay on -d_k).
- SQ3b (the idle direction cycles): odd share 0.0018 to 0.0021 under the quarter turns and three mirrors, 0.0000 under the
  mirror x1 <-> -x2: the cycle leaves a small four-fold hand. BCC4c, BCC4p: no odd part under any of the 24 permutations of
  the links (below 0.0002 at tick 7); 0.152 and 0.294 under inversion (the tetrahedral front). BCC3: symmetric under the
  six permutations of s_1, s_2, s_3.

### (4) Carriers
**The reduced rule [exact].** On a plate whose roots lie in one A2 (a uniform plate of root c with one pixel a, <a,c> = +-1,
stays there), number the three chronons 0 (c), 1 (a), 2 (the third); then every third is

    x  <-  -(x + h)  (mod 3),   h = the actor's number,

linear over F_3 (checked on random A2 plates, 200 ticks, 9 arms). A full tick, where the actors are untouched in the tick
(the BCC net with the sublattice partition; checked on all targets):

    three thirds:      x' = -x - h_1 + h_2 - h_3,          four sub-steps:   x' = x + h_1 - h_2 + h_3 - h_4   (mod 3),

and in general the same expressions with h_k the actor's number at the moment of third k. With T_k f(x) = f(x + s_k),
K = -T_1 + T_2 - T_3, two ticks of BCC3 are U = [[-1, K], [-K, K^2 - 1]] on (corners, centres): det U = 1,
lambda + 1/lambda = K^2 + 1 = 1 + T_1^2 + T_2^2 + T_3^2 + T_1 T_2 - T_1 T_3 + T_2 T_3 (mod 3). A finite pattern that
translates needs an eigenvalue with lambda^p = +- (a monomial), and then lambda + 1/lambda has at most two terms: so **BCC3
has no finite pattern that translates or repeats, of any size or period [by hand]**; the same for BCC4p
(K_4 = T_1 - T_2 + T_3 - T_4, lambda + 1/lambda = K_4^2 - 1, eleven terms). With four sub-steps a uniform neighbourhood does
nothing (K_4 of a constant is 0); with three it turns the target (x' = -x - h).
Because the rule is linear, the difference made by a change inside the plate's A2 obeys the same rule on any background in
that A2: backgrounds of period 2 or 3 inside one A2 are not a new test; impurities outside it are.
**One pixel on a uniform plate [exact, all 240 roots, all pixel classes and start phases for <a,c> = -1]:** <a,c> = 0 (126
roots): the one pixel differs for ever, nothing else; a = -c: nothing differs; <a,c> = +-1 (112 roots): a wake in every arm
(differing chronons at the last tick: Q2 121 to 144 (42 ticks); SQ3a 516 to 540, TRI123 324 to 412, TRI132 345 to 437 (22
ticks); BCC3 37 to 40, BCC4c 131 to 197, BCC4p 71 to 75 (7 ticks)), **except on SQ3b**, see below. The wakes have growing
holes (impulse response of the reduced rule, 60 ticks: nonzero pixels grow as t^2.1 to t^2.2 on TRI, t^1.2 on SQ3a, t^2.4 on
Q2 over that window; in the net about t on BCC3 and BCC4p and t^2 on BCC4c over 15 ticks: thinner than the random-plate wakes).
**Search for patterns that translate or repeat [exact, exhaustive].** For every arm, every start phase, every pattern
supported in a 4 x 4 patch (plates) or in a block of 2 x 2 x 2 cubes (16 pixels, net), all 3^16 at once by linear algebra
over F_3: is U^t v = +- T_s v for some lattice translation s, t = 1..200, on a torus (24 pixels; 6 cubes)? Hits up to tick
40 are judged by simulation on a torus of 96 (no wrap); later hits must also show on a second torus (28; 8).
- Q2, SQ3a, TRI123, TRI132, TRI123B, TRI132B, SQ3bu, BCC3, BCC3m, BCC4c, BCC4cm, BCC4p, BCC4pm, BCC4cu: **none.** The only
  hits are one-tick coincidences (ticks 1 to 14, a pattern not touched in that tick; they fail on the next period) and wraps
  of the small torus (ticks near multiples of its size; absent on the second torus). TRI: no hit at all after tick 1.
- **SQ3b (and its mirror SQ3br): gliders, period 4 ticks, shift (+-2, +-2): half a pixel a tick along each axis, all four
  diagonals** (119 exact (period, shift, sign) solutions up to tick 40 over the four start phases, 111 for the mirror arm, all multiples of the period-4 family; later hits on
  both tori are multiples of 4, and 167, 169 = 168 +- 1, a common wrap of 24 and 28). The smallest is ONE pixel:

      tick 0: (1,0)=1    tick 1: (1,0)=1, (2,0)=2    tick 2: (2,0)=2, (2,1)=1, (3,0)=1, (3,1)=2    tick 3: (3,1)=2, (3,2)=1
      tick 4: (3,2)=1                                (pixel with x1 odd, x2 even, start phase 0; values mod 3)

  1 -> 2 -> 4 -> 2 -> 1 pixels, moved by (2, 2). It rides the corner of the causal square (|x1|, |x2| <= t/2): nothing in
  this arm is faster. The other diagonals at phase 0: (-,+) and (+,-) 4 pixels (3 to 8 through a period), (-,-) 16 pixels
  (9 to 16). Brute force over all 3^9 - 1 seeds of a 3 x 3 patch on the plane (28 ticks) agrees: SQ3b 8 seeds translate
  (the two class-(1,0) pixels of the patch and their sums), all by (2,2) in 4 ticks; TRI123 none.
- The glider needs this arm's timing: with the parity flipping at each use of a direction (SQ3bu) there is none in the patch.
**The SQ3b carrier on E8 roots [exact] (`run_sq3b.py`).** A uniform plate of root c, one pixel a at (1, 0), start phase 0:
for all 112 roots with <a,c> = +-1 the differing chronons number 2, 4, 2, 1, 2, 4, 2, 1, ... and after 4k ticks exactly the
one pixel (1 + 2k, 2k) differs, k = 1..100 (400 ticks). <a,c> = 0: the pixel stays put; a = -c: nothing.
- It needs the ordered plate: on a random plate the same change is an ordinary wake (11, 96, 431 differing at ticks 4, 12,
  24); on a uniform plate with a share 0.001 of random pixels 5 of 16 carriers are still whole at tick 200, with 0.01 none
  at tick 40 [computed].
- Striped plates (period 2 or 3 along x1), one pixel changed at the origin, all 240 roots, 22 ticks [exact]: carriers on
  SQ3b only (stripes with <c_0,c_1> = -1: 54 roots, 3 pixels; orthogonal stripes: 128 roots, 2 to 5 pixels; three
  orthogonal roots: 64 roots); every other arm: wakes or one still pixel. (The first run of this stage marked 12-pixel
  cases on TRI, SQ3a, Q2, BCC3 as possible carriers: they are slow one-dimensional wakes, growing by about a pixel every
  two ticks; the classifier was corrected.)
- **Two carriers meet [exact; 16 pairings x 7 offsets, 100 ticks].** Background c; first carrier root a_1, second a_2 with
  <c,a_i> = -1. If a_2 is in the A2 of c and a_1 (<a_1,a_2> = 2 or -1), or the tracks miss: both go on exactly as alone
  (linearity). If c, a_1, a_2 span an A3 (<a_1,a_2> = 1 or 0) and they hit (one offset of seven; 5 of the 8 such
  pairings had a hit): both carriers go on at the places where they would have been, and **a still mark of 2 to 5 pixels (all of
  one chronon) stays where they met**, unchanged from tick 60 to 100 (the count unchanged to tick 200 in the five cases, by
  hand); in two of the five the outgoing carriers have the same roots as alone, in three other roots at the same places.
  [reading] This has the shape of QUA-096 ("a mark needs a meeting; one chronon passing meets nothing") and of. It is a lead on a put-in rule with this run's timing, not a result.

### (5) Class of the changed root [computed, 3072 trials an arm]
Changed pixels after 10 ticks (plates; Q2 24 ticks; net 5 ticks), largest difference between the classes -1, 0, 1 in
standard errors (and as a share of the mean), trials with the opposite root left out:

    arm      mean (sd)      <new, u2>          bit <W new, theta>     <new, old>
    Q2       68.0 (19.2)    0.6 (0.8 %)        1.6 (2.3 %)            2.7
    SQ3a     98.2 (23.4)    0.5 (0.6 %)        1.3 (1.3 %)            1.2
    SQ3b     77.4 (18.4)    1.0 (1.0 %)        0.9 (1.1 %)            3.5
    TRI123  106.9 (19.7)    0.6 (0.5 %)        1.4 (1.4 %)            2.0
    BCC3     30.4 (10.4)    1.3 (1.9 %)        0.5 (1.0 %)            1.5
    BCC4c    43.9 (17.9)    1.3 (2.3 %)        0.6 (1.1 %)            2.9

No dependence on the class or the bit (all below 1.6 standard errors). The one thing that matters is <new, old> = -2 (the
same chronon): exactly 1 pixel differs for ever (all 75 such trials). Products 0 against +-1 differ by up to 3.5 standard
errors (SQ3b: 78.7 against 75.9), as run 2142 saw (64.1 against 62.4).

## Failed predictions (plainly)
Coordinator:
- "All arms are reversible and keep counts; none freezes": **held**.
- "Triangular plate: a change spreads to all sides": **held**. "The changed area grows as t^2": **held** (fitted 2.1; the
  causal set is 3t^2/2 exactly). "The front is six-sided": **failed**: three-sided (a triangle with blunt corners; the
  causal set is exactly a triangle).
- "The fixed order of the thirds gives the wake a hand, so it is not mirror-symmetric": **held for a single wake** (exact, on
  a uniform plate: no mirror symmetry; the order and the partition carry the hand together), **but in the averaged wake on
  random plates the hand is one part in a thousand at tick 4 and one in ten thousand at tick 14**; to the eye it is
  mirror-symmetric.
- "Square plate with one direction always left out: a half plane": **held**.
- "Three-dimensional net with three links: a one-sided cone, volume as t^3": **held** (causal t(t+1)(t+2)/6; fitted 2.8).
- "With all four links: all of space": **held**; the front is tetrahedral.
-: **failed on SQ3b** (square plate, the idle direction
  cycling): exact carriers, one pixel at their smallest, half a pixel a tick along the diagonals. **Held** in every other
  arm within the search (16-pixel patches, 200 ticks, uniform background; BCC3 and BCC4p for any size by hand).
Mine:
- M1 held. M2: no freeze held; "about 0.7 changes a pixel a tick" **failed** (0.42 to 0.66: I counted every third as a
  fresh change; a pixel changed twice in a tick is counted once and half the pixels of the net are not targets in a tick);
  "2 x 2 plates come back within some thousands of ticks" too long (4 to 60); 16 pixels not within the cap: held.
- M3: TRI "a hexagon" **failed** (a triangle; I had the speeds 1/2 and 1 right and drew the wrong figure); SQ3a, BCC3,
  BCC4 held; SQ3b a square: held, but I did not foresee its speed of 1/2.
- M4: filled share 55 to 75 per cent: **in part** (0.49 to 0.85). Exponents "a little under 2 and 3": **failed** for the
  plates (2.1) and for L = 32 cubes (3.1 to 3.2); "2.4 to 2.9 on L = 16 cubes": held (2.37 to 2.77). No healing: held.
- M5: "the causal hexagon is chiral by a pixel or two": there is no hexagon; "mirror asymmetry a few per cent": **failed**
  (a hundred times smaller). No rotation: held. The mirror needs the partition mirrored too: held (exact).
- M6: held, except "<a,c> = +-1: not a carrier" **failed on SQ3b**.
- M7 (no gliders): **failed on SQ3b**. I had named the arms where the upstream argument no longer applies (TRI, SQ3b,
  BCC4) as the place I could be wrong; it was one of the three. The BCC3 argument holds.
- M8: **failed on SQ3b** (carriers on striped plates); held elsewhere. M9, M10 held.

## Slips
- The first `run_carrier.py` called a 12-pixel difference at the last tick a possible carrier; those on TRI, SQ3a, Q2 and
  BCC3 were slow wakes. The classifier now compares the second and the last quarter of the run.
- `run_glider.py`, first version: shifts found on the torus of 24 were not unwrapped, so multiples of the period-4 family
  at ticks 28 to 40 were filed as coincidences; the hits at ticks that are not a multiple of the schedule's period were
  first counted as candidates (they are one-tick coincidences). Fixed; the stage was rerun alone (its `progress.json`
  entries replaced), the others are from the one full run of `run_all.sh`.
- The stages were written and tried one after another before the full run; the predictions were written before any of them.
- The first hand statistic (distance of the wake to its image, 480 plates) was below its own noise floor; replaced by
  the odd share from independent quarters, 4096 plates.
- `run_damage.py` first labelled the square's symmetries twice with the same name (a dictionary lost half of them); fixed.
- A 2 x 2 square plate is degenerate (x + e = x - e); its periods are listed but say little.
- Runtime 12 minutes, over the few asked.

## Limits
- Everything is the put-in rule with this run's choices. The carriers exist for SQ3b's timing (target parity = tick
  parity, idle direction cycling with period 4) and for its mirror; not for the variant where the parity flips at each
  use (searched in a 4 x 4 patch only). SQ3b's front speed 1/2 is the same timing.
- The search for gliders covers the reduced rule (uniform background, one A2), patches of 16 pixels, 200 ticks. Larger
  patterns on TRI and BCC4c are not excluded (BCC3, BCC4p are, by hand). Other backgrounds were only probed with one
  changed pixel (all 240 roots) and, on the plates, 2000 random 3 x 3 patches (none compact and moving outside SQ3b was
  looked for beyond the count: 8 to 21 patches stay small, the orthogonal ones).
- Meetings of carriers: 16 pairings, 7 offsets, one pair of roots each. Not a survey.
- Exponents come from 15 to 58 ticks before the torus wraps; the causal sets' exact polynomials are the firm part.
- The hand of the averaged wake is measured to 1e-5 of squared weight at 4096 plates; smaller effects are not excluded.
- The net's partition `m` treats link 4 differently (its damage is lopsided, D_1 = 0.17 for BCC4pm); the sublattice
  partition is the symmetric one and is the one reported.
- No x, no hop, no W in the dynamics (W drops out): this is run 2142's B-still with three thirds, nothing more.

## What is new relative to which record
- **To CRY-1815** (run 2142: the one-way reflection is reversible, never freezes with a same-side actor, spreads a change
  into one quadrant only, carries nothing compact; x <- -(x + h) mod 3 for two directions): (i) with three thirds a tick
  the change reaches every direction on the triangular plate and, with the idle direction cycling, on the square plate and
  in the links' net: does what he said; the reach is the positive span of the -d_k, with
  closed forms for the causal sets; (ii) the front is three-sided on the triangular plate and tetrahedral in the net, not
  six-sided and not round; (iii) the reduced rule is the same per third, with the full-tick forms above; (iv) CRY-1815's
  argument that nothing compact can travel (the most upstream changed pixel never heals) needs a pointed cone; where the
  directions span everything it does not apply, and on SQ3b **carriers exist**: the first on the plate; (v) two carriers
  from one A2 pass through each other, two from an A3 that hit leave a still mark and go on. All put in.
- **To BOT-339** (the thirds come in a fixed order; with it a hand): on the plate the order's hand is exact for a single
  wake and nearly invisible on average (1e-3 falling to 1e-4), and it is shared with the pair partition: the mirror image
  of order (1,2,3) is order (1,3,2) with the mirrored partition.
- **To CRY-1052** (the lattice orthogonal to a link, modulo the link, is A2) and **CRY-532** (the four links, BCC): used as
  the plate and the net; nothing added to them.
- **To `notes/DECK-PLAN.md`** (particles as gliders; a collision must give something): a first glider and a first
  collision table, on one arm of a put-in rule.
- Nothing here is a result for the map: an exploration. Leads: the SQ3b carrier and the mark left at a meeting; the
  three-sided and tetrahedral fronts (the plate's cone is not round under this rule).
