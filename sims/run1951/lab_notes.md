# Run 1951: the cloud without the line (AN EXPLORATION: a play-through continued, not a result for the map)

new: against CRY-1572 (the cloud of the 240 under the continued tick is one line, 120 forward and 120 backward): the line taken
away. Each chi = c_+ rho^t u_+ + c_- rho^-t u_- + a part in five planes that only turn; that part's shadow on space is a filled,
tumbling ball of rms radius 0.76 links (never above 1.65), flat at tick 0, opened by tick 5, near round in the long-run average
(variance ratio 1.16) but a three-axis ellipsoid on any one tick; no return within 10^6 ticks. Against CRY-1206, CRY-1012 (the angles;
'five rotation planes'): how each plane splits between E8 and the links; the third of a turn exactly: the plane of an A2 triangle
scaled by 4, 3/4 in E8 and 1/4 on the links, NOT a turn of two space directions; c_+ = <chi, k> with k exact in E8 (x) Q(rho); the
forward half is a system of positive roots of E8 (k is regular), its eight simple roots listed; the table kind -> (forward,
backward): mixed kind by kind; sign of the day sum f agrees for 170 of 212; c_+ multiplies by rho along a chi's empty ticks.
The same at E10 (1 + 1) and E11 (2 + 1); the mapped view; a page.
reproduced: CRY-1572's line (120 / 120, cosines 0.887, 0.450, 0.103, speed 0.148356, the line passing 1 per cent near tick 30);
CRY-1206's rho, null u_+ with link part (1, rho, rho^2, rho^3), 'half and half' (25.1722 = 0.5665 + |-25.7387|; 97.8 per cent of the
positive norm in E8), the five angles 0.138272, 0.239926, 1/3, 0.391191, 0.455289, c_+ non-zero for all 240; CRY-1012's factorisation.

(The predictions below were written BEFORE any code of this run.)

## Searched first

`registry.py find Salem eigenvector rotating`, `find subtract line transverse`, `find antimatter past` (0 records each);
`seen.py Salem unit circle`, `seen.py forward backward opposite`; the name run1951 was free (ls). On file:
- CRY-1572 (run 1946): the cloud of the 240 lifts under W_12 is one line, 120 forward and 120 backward in time, from about tick 33.
- CRY-1206: v_+ null, half in E8 and half on the links; link part (1, rho, rho^2, rho^3); the rest is rotations by 0.138272,
  0.239926, 1/3, 0.391191, 0.455289 of a turn (only 1/3 rational); c_+ non-zero for all 240.
- CRY-1012: rho the real root of (x^2 + x + 1)(x^10 - x^8 - x^5 - x^2 + 1); one boost pair and five rotation planes.
- CRY-781: the turn above E9 is a boost times turns that never repeat; rank-one stretch. CRY-1277: ln|c_+| is not a function of f.
- CRY-1347, CRY-1436 (Lean, E10): c_+ never zero.
- Not on file: the rotating remainder of the 240 once the line is taken away (its shape in 3 + 1, its size, its return times);
  the vector k with c_+ = <chi, k>; the table kind -> (forward, backward); how each rotating plane splits between E8 and the links;
  which plane the third of a turn is in.

## Tested

So: W_12's full spectrum; each chi's position split as c_+ rho^t u_+ + c_- rho^-t u_- + (rotating part);
the rotating part's projection onto the 3 + 1 of the links for all 240, t = 0..600; the forward half by kind; the co-moving view;
the same at E10, E11; the mapped view; a page.

Side: the continued tick W_12 is run 1946's Play C / (F) (node 9's full reflection: a tick applied above the stack; a play-through).
The labels are the tick's-frame labels of src/python/physics/labels.py (reading A); the old labels are given beside them.

## Predicted (before any code)

By hand (expected to hold exactly):
- P1. u_+ and u_- are both null and <u_+, u_-> != 0 (an isometry with eigenvalue rho != 1/rho). u_- is u_+ with rho -> 1/rho (the
  Salem factor is reciprocal): link part (1, rho^-1, rho^-2, rho^-3). Each is half in E8 and half on the links in the form's sense
  (CRY-1206). The five rotating planes are positive definite, orthogonal to each other and to u_+, u_-.
- P2. The eight unimodular roots of the degree-ten factor are not roots of unity (a Salem number's conjugates); with the third of a
  turn the angles are CRY-1206's 0.138272, 0.239926, 1/3, 0.391191, 0.455289 of a turn.
- P3. The third of a turn is NOT a rotation inside M. By hand: an eigenvalue omega of the turn belongs to an eigenvector of the
  diagram's adjacency table with eigenvalue 1, which on E12's tree is supported on nodes 1, 3 (-1), 5, 6 (+1), 8, 9 (-1), 11, 12
  (+1), zero on 2, 4, 7, 10: it sits across E8 and the links. So 'the tick rotates two space directions by 120 degrees' is expected
  to FAIL as stated; what its shadow on the links is, is to be computed (guess: a plane in M that is not purely space).
- P4. c_+(-chi) = -c_+(chi) and c_+ != 0, so the backward 120 are exactly the opposites of the forward 120. c_+ = <chi, k> with
  k = (E8 part of u_-)/<u_+, u_->, a vector of E8 (x) Q(rho). The rotating part R of a root has constant length
  |R|^2 = 2 - 2 c_+ c_- <u_+, u_-> for E12's form.
- P5. At t = 0 the link part is zero, so the transverse cloud in M starts ON the plane of the link parts of u_+ and u_- (in space:
  a flat sheet through the origin) and only then turns out of it.
- P6. Relative to the line the transverse part falls as rho^-t: transverse/longitudinal about 6e-3 at t = 30 (run 1946's second
  moments 4e-5), 6e-6 at 60, 5e-12 at 120, 1e-60 at 600.
Guesses:
- G1. The transverse cloud in space is a bounded, centrally symmetric, FILLED blob (not a shell, not a ring), radii of a few links
  (largest radius below 5), anisotropic in the time average (three unequal principal variances, ratio largest/smallest between 1.5
  and 5), never returning exactly (four irrational angles); best near-return within 600 ticks not better than 10 per cent of its size.
- G2. Forward/backward cuts ACROSS the kinds: it is not particle against antiparticle kind by kind, and it is not the sign of the
  day sum f (a_1 has f = -2 and theta f = +1 and both run to negative time in run 1946). k is not parallel to b; cosine between 0.3 and 0.9.
- G3. E10: what is left in 1 + 1 is one oscillating number per chi along the one space direction (four rotating planes); E11: the
  factor x + 1 is a flip every tick; the remainder fills the 2 space directions.
- G4. Through the wall (events, the ruler): the same picture; each chi's transverse part is scaled by its class's (2 omega)^2
  (0.16 to 4), so the radii's distribution changes, the principal directions little.

## Results (out.txt; results.json). Exact: the eigenvectors u_+, u_- and k in Q(rho) (integers modulo the degree-ten factor), the third
## of a turn (rationals). In digits: the unit-circle eigenvectors (mpmath, 150 digits), the cloud's statistics (floats)

### 1. The spectrum of W_12

Characteristic polynomial (x^2 + x + 1)(x^10 - x^8 - x^5 - x^2 + 1); rho = 1.26123096113713885194667150307, 1/rho = 0.79287619065.
- u_+ (W u_+ = rho u_+) and u_- = u_+ with rho -> 1/rho: both null EXACTLY; link parts (1, rho, rho^2, rho^3) and
  (1, 1/rho, 1/rho^2, 1/rho^3) exactly; <u_+, u_-> = -12.2005417675.
- Half and half (CRY-1206): u_+: <E8 part>^2 = 25.1722032983 = -(link part: space 0.5664930358 + time -25.7386963341);
  u_-: 6.2539368282 = -(0.1407430100 - 6.3946798382). Of the positive norm 97.80 per cent is in E8 for both.
- In space the two link parts point along (-0.887, -0.450, +0.103) and (+0.887, +0.450, +0.103): the shrinking line is the growing
  line's mirror in z (u_-'s link part is u_+'s read backwards), cosine -0.979 (11.8 degrees apart); both at speed 0.148356 relative to w.
- On the unit circle: ten eigenvalues in five planes, each plane positive, all orthogonal for the form (products below 1e-149).

| turn a tick (fraction of a turn) | factor | E8 share | links, space | links, time | ellipse drawn in space (half axes) | time amplitude |
|---|---|---|---|---|---|---|
| 0.138272339157 | degree ten | 1.157063 | 0.276939 | -0.434001 | 0.4831 x 0.2087 | 0.6588 |
| 0.239925554343 | degree ten | 0.608617 | 0.393903 | -0.002519 | 0.4580 x 0.4291 | 0.0502 |
| 1/3 | x^2 + x + 1 | 3/4 | 5/16 | -1/16 | 0.4330 x 0.3536 | 0.2500 |
| 0.391191416784 | degree ten | 0.878227 | 0.155578 | -0.033805 | 0.3106 x 0.2431 | 0.1839 |
| 0.455288583851 | degree ten | 0.680286 | 0.338424 | -0.018709 | 0.5590 x 0.1612 | 0.1368 |

  (shares of a unit vector's length for the form: E8 + space + time = 1; half axes for a unit complex eigenvector.) The degree-ten
  factor is irreducible with a root off the circle, so none of its roots is a root of unity: the four angles are not rational.
  No plane lies in E8 and none in M: every one is mostly E8 (61 to 116 per cent) with a shadow on the links.
- The third of a turn, exactly: the kernel of W^2 + W + 1 is spanned by v = (0,0,-1,0,1,0,0,1,0,0,1,0) (E12 simple-root coordinates;
  the support by hand in P3 up to node 9's change of basis) and W v; Gram ((8, -4), (-4, 8)): an A2 triangle scaled by 4. Its E8
  parts have Gram ((6, -3), (-3, 6)), its link parts ((2, -1), (-1, 2)) for M's form: 3/4 in E8, 1/4 on the links. The link parts are
  c = (0, 1, -1, 0) (the root n_2 - n_3 of the links' A3: pure space, (1, -1, 0)) and c = (1, -1, 0, 1) (space (-1/2, 1/2, 3/2), time
  part not zero). So the shadow on M is an A2 triangle for M's form, but it is NOT a plane of space, and W_12 does not turn it into
  itself: M is not invariant (the hop mixes link 1 with E8). The turn of the links alone is a 4-cycle: in space
  ((0,0,-1),(0,-1,0),(1,0,0)), determinant -1, order 4. 'The continued tick rotates space about one axis by 120 degrees a tick'
  is FALSE as stated; what holds: it turns one plane, three quarters of it in E8, by a third of a turn, and that plane's shadow in
  space is an ellipse 0.433 x 0.354.

### 2. The line subtracted: the rotating parts of the 240 (t = 0..600)

Every chi = c_+ u_+ + c_- u_- + R, error 1e-149; checked against the exact integer paths of run 1946 (4 chi, t up to 600, 150
digits): 6e-14. |R|^2 = 2 - 2 c_+ c_- <u_+, u_-> is constant in t: 0.984 to 3.377 over the 240.
- Size: R's shadow on space has rms radius 0.757 (mean over t; 0.105 at t = 0, at most 0.907); the largest distance of any chi on
  any tick is 1.642 links (bound by hand: 2.856); its time part has rms 0.54. Bounded for ever: it turns and does not grow.
- Birth: at t = 0 the shadow is minus the line's (P5 held: distance from the plane of the two link parts 3e-16): principal rms radii
  (0.1045, 0.0116, 0). It opens one direction a tick: (0.581, 0.066, 0.003), (0.555, 0.494, 0.033), ..., t = 5: (0.537, 0.500, 0.500).
- Shape after that: a FILLED blob, centrally symmetric. Radii over the largest: quantiles 0.17, 0.34, 0.47, 0.59, 0.76 (5 to 95 per
  cent); coefficient of variation 0.385 (thin shell 0, uniform ball 0.26, Gaussian blob 0.42). Not a shell, not a ring, not a few points.
- Isotropy: on any one tick a three-axis ellipsoid: principal rms radii on average (0.524, 0.424, 0.332), the smallest between 0
  and 0.50; the ellipsoid tumbles. In the long-run average the second moments are near round: principal rms radii (0.460, 0.431,
  0.427), variance ratio 1.16; the long axis is (0.92, 0.39, 0.00): close to the line's own direction. Shares of the transverse
  variance by plane: 0.276, 0.206, 0.202 (the third), 0.118, 0.198.
- In the line's own frame (the three directions of M perpendicular, for M's form, to the link part of u_+; 'subtract the
  dimension' taken literally): the same: rms 0.770, largest 1.684, long-run principal radii (0.473, 0.432, 0.427), CV 0.385; at t = 0 one
  direction only.
- Motion: five rates, four irrational: no exact return. Within 600 ticks the shape comes closest to its start at tick 246
  (0.33 of 'unrelated'); record near-returns of all five phases: t = 984 (phase miss 0.54, shape 0.24), 28 863 (0.28, 0.14),
  391 734 (0.15, 0.08): nothing below 0.08 in 10^6 ticks.

### 3. The forward half

c_+ = <chi, k>, k = (E8 part of u_-)/<u_+, u_->, exact in E8 (x) Q(rho) (the eight polynomials are in out.txt and results.json);
in simple-root coordinates k = -(0.19141, 0.22866, 0.30777, 0.32949, 0.35174, 0.31980, 0.24491, 0.13596); <k, k> = 0.042014.
c_+ of a_1..a_8: -0.07504, -0.12783, -0.09464, +0.22918, -0.05418, -0.04296, -0.03406, -0.02700 (the hub a_4 has the largest c_+ of
all 240; a_8, a_7, a_6, a_5 are in ratio rho: one empty tick apart). c_+ is odd, never zero: the backward 120 are exactly the
opposites of the forward 120. Because k is regular, THE FORWARD HALF IS A SYSTEM OF POSITIVE ROOTS OF E8 (a Weyl chamber): eight
simple roots with E8's diagram (checked), five of them one ladder c_+ = 0.002652 x rho^j (one chi on five successive empty ticks).
Only 45 of the forward 120 are positive in the diagram's own sense.
k against the day vector b: cosine 0.6767 (k = 0.02533 b + a part perpendicular to b, 46 per cent of |k|^2 along b); against
theta: -0.469. k_- (c_- = <chi, k_->): cosine -0.6767 with b; cosine 0.072 with k.

Tick's-frame labels (reading A), forward / backward:

| kind | fwd | bwd | conjugate kind | fwd | bwd |
|---|---|---|---|---|---|
| Q | 10 | 20 | Qbar | 20 | 10 |
| u^c | 14 | 1 | ubar | 1 | 14 |
| d^c | 7 | 23 | dbar | 23 | 7 |
| L | 17 | 3 | Lbar | 3 | 17 |
| e^c | 0 | 5 | ebar | 5 | 0 |
| W 1/1, gluon 3/3, X 6/6, nu^c/singlet 10/10 | | | | | |

MIXED, twice over: (a) within a kind (only e^c / ebar is clean); (b) across kinds: the forward majority is L and u^c but Qbar,
dbar, ebar. Old labels (reading B): e 4/0, -e 0/4, -e^c 4/0, u 2/10, -u 10/2, d 8/4, u^c 9/3, d^c 6/6, nu 2/2, nu^c 1/3: mixed too.
The nearest simple rule is the sign of the day sum f (tick's-frame hypercharge Y = -f/6): agrees for 170 of the 212 chi with
f != 0; by class: f = +1: 20/10, +2: 23/7, +3: 17/3, +4: 14/1, +5: 6/0, +6: 5/0; f = 0: 14/14. Exact only for |f| >= 5. Other signs
tried: charge (160 or 148 of 194, opposite), first bit (88 of 114, opposite), height (150 of 240, opposite), the bit g_1 (104 of 114).
The exact rule is the sign of <chi, k> and nothing simpler was found.
What the structure has, exactly: under the continued tick a chi and its opposite run opposite ways along the line; 'forward' is
one Weyl chamber's positive roots; which half is called matter is the labels' convention; and neither set of labels makes the
forward half 'all particles'. The forward half alone has a centre that swings about the origin (0.03 to 0.34, mean 0.21 links):
two overlapping clouds, each the other's point reflection.
E11 picks the same half for 238 of 240 chi (cosine of the k's 0.9984), E10 for 232 (0.9846).

### 4. Co-moving

Over rho^t the steady picture is 240 points ON the line at c_+ (120 distinct |c_+| from 0.00265 to 0.2292). Transverse over
longitudinal (rms): 1.4 at t = 0, 3.6 at t = 5, 0.79 at t = 10 (the line passes the transverse rms at tick 10), 10^-1.08 at 20,
10^-2.06 at 30, 10^-5.01 at 60, 10^-11.09 at 120, 10^-59.62 at 600. The shrinking mode: 7e-5 at t = 30, 3e-62 at 600. So relative
to the size of the world the transverse ball is a fossil of the first ten or so ticks; in links it never fades (0.5 to 0.9 for ever).

### 5. E10 and E11

- E10 (1 + 1): Lehmer's polynomial, four planes at 0.174485970136, 0.297215613947, 0.381277082136, 0.446150494114 of a turn (E8
  shares 1.118, 0.933, 0.930, 0.811). What is left is one number per chi along the one space direction: rms 0.47, at most 1.44,
  heaped at zero (median 0.24 of the largest).
- E11 (2 + 1): (x + 1)(x^10 - x^7 - x^5 - x^3 + 1): four planes at 0.154425819422, 0.265936817346, 0.360205811956, 0.411171000755
  and ONE real direction flipped every tick: the vector (0,-1,0,0,1,0,1,0,1,0,1) (nodes 2, 5, 7, 9, 11; 4/5 in E8); 126 chi have
  none of it, 112 have 0.632, 2 have 1.265. What is left fills the two space directions: rms 0.65, at most 1.57, long-run
  variance ratio 1.08.
- E12: the third of a turn: section 1.

### 6. Through the wall (events, each chi's ruler (2 omega_r(t))^2)

Time: 19/40 of an event a tick, so the turns per world event are 0.2911, 0.5051, 40/57, 0.8236, 0.9585. Lengths: each chi's
transverse part times its ruler: by class 0.081 ((24, 6)), 0.46, 0.67, 0.73, 0.93, 1.52, 3.53 ((0, 30)). The cloud is the same
ball with a few far points: rms 0.81, largest 6.51 (t = 1, where 114 chi have omega = 1 and the ruler 4), long-run principal radii
(0.519, 0.458, 0.445), variance ratio 1.36, radii heaped low (median 0.12 of the largest; CV 0.64). Nothing new appears: a
rescaling chi by chi and a unit of time.

## Failed predictions

- G1's anisotropy: 'variance ratio between 1.5 and 5 in the time average': it is 1.16 (near round). The rest of G1 held (filled,
  bounded, below 5, no return within 10 per cent in 600 ticks: best 0.33).
- G4 in part: 'the principal directions change little': they change (the cloud is near round, so its axes are soft), and the
  mapped cloud has a tail (largest 6.5) I did not predict.
- Not predicted: the forward half is a system of positive roots; the rho-ladder of c_+ along empty ticks; the shrinking line is
  the growing line's mirror (I had not worked out its direction); two principal radii at 0.500 (to four digits) at tick 5; the sign of f agreeing
  for as many as 170 of 212 (G2 said only 'not the sign of f': true, not exact).
- Held: P1 to P6 (P6: 8.7e-3, 9.8e-6, 8e-12, 2.4e-60 against 6e-3, 6e-6, 5e-12, 1e-60: the right powers, my prefactor 1.5 low),
  P3 (the third of a turn is not in M), G2 (mixed; cosine 0.68), G3.

## Slips

- The table line for the tick's-frame hypercharge first carried the docstring's 'Y = f/6'; the labels give Y = -f/6 (checked on all
  240); the line was corrected.
- The page's column 'share in E8' passes 1 for one plane (the time part counts negative); a footnote was added.

## Limits

- One order of the reflections (run 1946's). Other orders are conjugate in E12's Weyl group: the same spectrum, a different k, so
  a different Weyl chamber as the forward half: WHICH 120 run forward depends on the order; that they are a chamber does not.
- 'Space' is perpendicular to w (a convention, CRY-1206); the rotating parts have time parts too (rms 0.54), so the ball is a
  shadow of a turning in ten directions (mostly E8), not a thing in space.
- One pixel: all 240 start at the origin. Kinds: two label sets, both carried; nothing chooses.
- Statistics over t = 0..600 (returns to 10^6); the near-roundness is a number (1.16), not a symmetry.
- Nothing in Lean; an exploration: nothing here is a result for the map.

## A hostile reader

The continued tick is a tick applied above the stack, with one chosen order. 'The cloud without the line' is then nothing but the
unit-circle part of one 12 x 12 integer isometry, shadowed on four of its twelve coordinates: of course it is bounded and of
size one, because the chi have length sqrt 2 and the planes are positive. Its near-roundness is unexplained and partly owed to
the evenness of E8's roots (the sum of chi chi^T is 60 times the identity), not to anything about space. 'Forward and backward'
is the sign of one linear functional on a root system: ANY regular vector splits the 240 into 120 and their opposites, so
'antimatter runs to the past' says no more than 'a chi and its opposite are opposite'; with either set of labels the forward half
is not the particles, and the half itself moves with the order of the reflections. The ball does not grow, so against the line it
is 10^-60 of the world after 600 ticks: there is no sphere here to find.

## What is there once the line is subtracted

A ball of fixed size. Each chi keeps, beside its share of the growing line, a part that turns for ever in five planes (at 0.138,
0.240, 1/3, 0.391, 0.455 of a turn a tick), mostly inside E8; its shadow on space is a filled, tumbling ellipsoid of rms radius
0.76 links, never beyond 1.65, born flat at tick 0, open by tick 5, near round in the long run and never repeating. It does not
expand: against the line it is of order one at tick 10 and 10^-60 at tick 600. 'Forward and backward in time' is exactly 'a chi
and its opposite', and the forward 120 are the positive roots of one Weyl chamber (the side of the vector k); it is not 'matter and
antimatter' kind by kind in either set of labels (clean only for the charged lepton singlets; leaning to the sign of the day sum,
170 of 212). For a sphere something would have to grow in three space directions at once, and one isometry of a form with one
time direction cannot: it has one expanding null direction and no more (CRY-1206). What could be added: the tick's link-permuted
versions used together (the 24 copies of the line cancel in space, CRY-1206; their products can stop growing altogether), i.e. a
step that is not one fixed element at every pixel; or growth that is not carried by an isometry at all (the ruler from the
counts). Neither was tried here.

Files: run.py, out.txt, results.json, page_data.json, page_template.html, build_page.py -> cloud_without_the_line.html (72 kB, local,
no external requests; script checked with node; two headless screenshots looked at and deleted).
