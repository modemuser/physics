# run2142: the hop with the pixel acting (arm A, the full hop) and pixels acting on each other one way (arm B, a put-in) (7 Dec)

We after run 2141: and

Plan: `notes/PLATE-PLAN.md`. Words: pixel, the plate, the hop, chronon, M (the four null links of E12, Gram 1 - J).
Kinds: [exact] exact integers, every case enumerated; [computed] a simulation with seeds or float digits; [by hand];
[reading]. Rules: [records] or [put in].

## Searched first
The coordinator (before the brief): `registry.py find` / `seen.py` for one-way reflection, controlled reflection,
reflected in a neighbour's root, jitter, small loops, hop depends on pixel: nothing on file beyond CRY-1657, CRY-1572,
CRY-1057. Mine:
- `registry.py find` "one way reflection neighbour", "Pascal triangle modulo three", "Salem eigenvector growing line
  links turn period four"; `seen.py` "centre of the plate mirrors through origin". Nothing on a one-way pair rule, on a
  rule over F_3, or on the plate having a centre.
- **CRY-1206** (on file): the expanding eigenvector of the full turn is null, half in E8 and half on the links; its
  link part is (1, rho, rho^2, rho^3). Reproduced here; not new.
- **CRY-1577** (on file): the cloud with the growing line subtracted is a ball about one link across that never grows.
  Reproduced on the plate (at most 3 pixels); not new.
- CRY-1572 (F) (run 1946): W_12 = (links' turn)(hop)(loop), growth 0.2321 a tick in ln, E8 parts stay roots "up to 15
  ticks longer", 120 forward and 120 backward, common speed 0.148. Reproduced; the plate reading below is what is added.
- CRY-1812 (run 2139), CRY-1814 (run 2141): the dots-only hop; a dropped coordinate never shows; loops of period 60.
- CRY-1760 (the growing part reads the thirty bits as a polynomial in lambda): not used.

## Tested
**Arm A, the full hop [records: CRY-1657, CRY-1057, run 1946 (F)].** One tick t -> t+1, in the frame that turns with the
links (as run 2139), j = 1 + (t mod 4), L the eight reflections s8 s7 s6 s1 s5 s3 s2 s4:

    a1 = L a,   p = <(a1, x), beta_j> = -<x, n_j> - <a1, theta> = (sum of x_k, k != j) - <a1, theta>,   beta_j = -n_j - theta,
    a <- a1 + p theta,     x_j <- x_j + p.

At x = 0 this is run 2139's step (a -> W a, hop <W a, theta>). The step is LINEAR on (a, x): a 12 x 12 integer matrix T_j.
Layouts pi: Z^4 -> Z^2 from `sims/run2139/hop_paths.npz` (a put-in of run 2139): (i) n1..n4 -> +e1, +e2, -e1, -e2;
(ii) +e1, -e1, +e2, -e2; (iii) +e1, +e2, -e2, -e1.
**Arm B [put in, an exploration, nothing from the records but the reflection's form].** theta is replaced by the root b
of the neighbouring pixel; beta = -n_j - b. (B-still) one root a pixel, L x L torus, run 2139's partition (k = t mod 4:
pairs {x, x + e1} with x1 even; {x, x + e2} with x2 even; x1 odd; x2 odd); in each pair the tail's root a -> s_b(a) =
a - <a,b> b, the head's root b unchanged. Four conventions for who is the head: `plus` (always the +e pixel), `minus`
(always the -e pixel), `links` (head = tail + d_j with layout (i)'s d = +e1, +e2, -e1, -e2: the tail is always the pixel
with the even coordinate), `links_rev` (the reverse). (B-move) on M: a chronon (a, x) is acted on iff EXACTLY ONE other
chronon sits at x + n_j (all four coordinates); then (a, x) -> (a + p b, x + p n_j), p = -<x, n_j> - <a, b>; none or
several there: nothing happens; all from the old values.

## Predicted
Written before the scripts: `predictions.md` (the coordinator's verbatim, and mine A0 to A4, B1 to B4, B-move).

## Runtime
`arm_a.py` 6.4 s; `arm_b.py` 30.5 s; `arm_b2.py` 0.9 s (written after seeing arm_b's output: damage by parity of the
changed pixel, the B-move collisions, a gas in a box; no rule changed). One round each (arm_b2 twice, for a label).
`dashboard.html` reads `progress.json`; `results.json`; `full_hop_paths_t0_60.npz` (the 240 full-hop paths, 61 ticks).

## Results

### Arm A: the full hop
**A0 conventions [exact].** T_j equals core's E12 reflection in beta_j after c8, all four links (<beta_j, beta_j> = 2);
the Gram on (a, x) is diag(E8, 1 - J); T_j is an isometry; the hop on link 1 is node 9's reflection; reproduces run 1946
(F) (35 roots x 60 ticks). With P = s10 s11 s12 the links' turn (n1 -> n2 -> n3 -> n4 -> n1) and
W_12 = s12 s11 s10 s9 s8 s7 s6 s1 s5 s3 s2 s4 = P^(-1) T_1 (E12's Coxeter turn: loop, hop, links' turn, as CRY-1572 says):

    T_(t) ... T_2 T_1 = P^t W_12^t   (t = 1..40),      T_4 T_3 T_2 T_1 = W_12^4.

So the plate's tick IS E12's Coxeter turn, seen in a frame that turns with the links. No difference from CRY-1572.

**A1 reversible [exact].** Each hop (reflection in beta_j) twice is the identity; det T_j = -1; the inverse is an integer
matrix; the cloud of 240 run 240 ticks and back returns the start.

**A2 point source, all 240 roots at x = 0 [exact].** a.a + x^T(1 - J)x = 2 at every tick for every root; so the E8 part
is a root exactly while q(x) = sum x_k^2 - (sum x_k)^2 = 0. E8 parts still roots at tick 1, 2, 3, 4, 8, 12, 16, 20, 21:
240, 180, 136, 100, 70, 26, 10, 2, 0 (the first tick is the plain hop; the last root is lost after tick 20). First moved:
114 at tick 1, all by tick 7. Largest a.a: 6, 20, 48, 2216, 1.5e6, 1.6e12 at t = 2, 4, 8, 16, 30, 60; largest |x_k|: 2, 2,
3, 19, 486, 513146, 5.7e11, 7.1e23 at t = 2, 4, 8, 16, 30, 60, 120, 240. Growth a tick of max |x| over ticks 160..240:
1.2612309611371 = rho_12 to 13 digits (ticks 40..80: 1.2612314).

**The growing line [computed, float digits; CRY-1206 reproduced].** W_12 has one eigenvalue rho = 1.26123096, one 1/rho,
ten on the unit circle (angles 0.1383, 0.2399, 1/3, 0.3912, 0.4553 turns: eight Salem conjugates, not roots of unity,
and the two cube roots). Link content of the growing line in the fixed frame: (1, rho, rho^2, rho^3). Each root sits on
it with an amplitude alpha(a) (never 0: least |alpha| 0.1206; 120 positive, 120 negative). Its lattice time
T = (rho^4 - 1)/(rho - 1) = 5.858, space |s| = 0.7527 (speed |s|/T = 0.1285 in these units, 0.148 against a link's
sqrt3/2: CRY-1572's number).

**A3 dropped coordinates [exact]: they show, from tick 1.** Two sources with the same root and plate pixel, x = 0 and
x = k in ker(pi). The difference of their states is M_t (0, k), M_t = T_t ... T_1: linear in k and the same for every
root. At the first hop on link j:

    plate(k) - plate(0) = -<k, n_j> d_j = (sum of k's other three coordinates) d_j,   and the E8 part gets -<k, n_j> theta more.

Layout (i), k = m1 (1,0,1,0) + m2 (0,1,0,1) (so lattice time T = 2(m1 + m2), dropped space y = m1 - m2):

    tick 1: (m1 + 2 m2, 0);   tick 2: (X, Y) = (m1 + 2 m2, 2 m1 + m2);   tick 3: (0, 2 m1 + m2);   ticks 4, 5, 6: (0, 0);
    tick 7: (-(m1 + 2 m2), 0);   tick 8: (-(m1 + 2 m2), -3 (m1 + m2)).
    Read back from tick 2 (determinant -3):  m1 = (2Y - X)/3,  m2 = (2X - Y)/3;   X + Y = (3/2) T,   Y - X = y.

Layout (iii): the same matrices at ticks 1, 2. Layout (ii): tick 1 (m1 + 2 m2, 0), tick 2 (0, 0), tick 3 (0, 2 m1 + m2):
read back from ticks 1 and 3 together; from one tick's position first at tick 9. In all three the map k -> plate path is
injective (rank 2 within 2, 3, 2 ticks); 49 offsets x 15 roots give 49 distinct plate paths each (12 ticks); the linear
formula holds on all 735 sources. The difference then grows by rho a tick (1.2612309611, ticks 160..240). Also the root
on the pixel differs: the E8 part of the difference at tick 1 is (m1 + 2 m2) theta, so one of the two is not a root.
**The plate has a centre [exact].** The hop's mirrors pass through x = 0 (T_j n_k = n_k + n_j + theta, CRY-1057): a
source moved by ANY x0, also inside the plate, has its path changed by M_t (0, x0), not by x0. The full hop is not the
same at every pixel; run 2139's dots-only hop was.

**A4 plate paths over 240 ticks [exact for returns and steps; computed for the split].**
- No period: no root is back at its pixel at t = 30, 60, 120 or 240 in any layout; no state returns in 240 ticks. Run
  2139's loops of period 60 are gone.
- Every step on the plate is along the tick's own link direction d_j, and from about tick 35 always with the same sign
  for a given root (ticks 200..239, two roots checked): no back and forth along a link.
- The split: x(t) = alpha(a) rho^t P^t c+ + (bounded part), c+ = (1, rho, rho^2, rho^3). The bounded part on the plate is
  at most 2.95 pixels (L1, ticks 0..60) and quasi-periodic (CRY-1577's ball); the steady drift of run 2139 has become
  the growing line.
- Where the growing line lies, layout (i): plate part (1 - rho^2)(1, rho) = (-0.591, -0.745), length 0.951; dropped
  lattice time T = 5.858; dropped y = (1 - rho)(1 + rho^2)/2 = -0.338. Ratios |plate|/|T| = 0.1623, |y|/|T| = 0.0578 for
  every root from tick 120 on (to 10 digits). So 97 per cent of the growing line (by T^2 against plate^2 + y^2) is lattice time, dropped.
- **In layout (i) the links' turn P is the plate's quarter turn about the centre** (+e1 -> +e2 -> -e1 -> -e2). So in the
  turning frame the plate picture is a square spiral: the plate vector is (-0.591, -0.745), (0.745, -0.591),
  (0.591, 0.745), (-0.745, 0.591) x alpha rho^t at t mod 4 = 0, 1, 2, 3: a quarter turn a tick, one straight step a tick,
  longer by rho each time. Turn the plate back a quarter turn a tick (CRY-1572's fixed frame) and every chronon moves
  out along ONE straight line through the centre, direction (1, rho), stretched by rho a tick: smooth, no jitter.
- Layouts (ii), (iii): P is not a turn of the plate; |plate|/|T| alternates 0.0838, 0.1807 from tick to tick and the
  dropped space share 0.1140, 0.0132: a growing zigzag (a jitter of period 4 on top of the stretch).

### Arm B-still (put-in): one way, no move
**B0, B1 [exact].** beta = -n_j - b has norm 2 for all 240 roots b and four links. The pair map (a, b) -> (s_b a, b) is
an involution on all 57,600 pairs (run 2139's two-way X2 was idempotent, 56 to 1). Every tick is its own inverse; 120
ticks back return the start (L = 8, 16, 32, all four conventions). Counts: one root a pixel, kept. W commutes with the
pair map and drops out: the run with W at every pixel is W^t of the run without (all conventions).
**The convention matters [exact / computed].**
- `links` (head = tail + d_j, the links' own directions): pixels of parity (odd, odd) NEVER change; (even, odd) and
  (odd, even) are turned only by fixed (odd, odd) roots; (even, even) only by those. A changed pixel reaches 9, 3, 3, 1
  pixels for parity (odd,odd), (even,odd), (odd,even), (even,even), never farther than 1 pixel (20 seeds each, 60
  ticks). Nothing spreads. `links_rev`: the mirror (the (even, even) pixels never change). Share of pixels that ever
  change 0.60 to 0.63; the others stay at 0.23 to 0.25 changes a pixel a tick; periods of whole plates: L = 2: 4, 12;
  L = 4: 960, 2880, 30240; L = 6: 8640 to 20160; L = 8: 1440 to 60480.
- `plus` / `minus` (the actor is always on the same side): truly one way on the plate. No freeze: 0.234 to 0.239
  changes a pixel a tick at ticks 3900..4000, every pixel changes. Periods: L = 2: 24, 48; L = 4, 6: not back in
  400,000 ticks; L = 8: not in 200,000. Roots in use after 4000 ticks: L = 16: 157 to 163; L = 32: 236 to 238.
**Damage, `plus` / `minus` [computed; one-sidedness by hand and exact].** One pixel changed after 40 ticks, L = 32, 64,
3 seeds: the difference spreads ONLY into the quadrant (-e1, -e2) for `plus` ((+e1, +e2) for `minus`): extent on the
other side exactly 0. Front 0.31 to 0.50 pixel a tick along each axis (the partition allows 1/2), 0.42 to 0.73 in L1;
58 to 75 per cent of the reached square differs; it never heals, and the changed pixel itself differs at every tick.
[By hand] the most upstream changed pixel can never heal: its actors are unchanged and s_b is one-to-one. So **a
disturbance cannot travel as a compact thing under this rule: it stays where it was made and leaves a wake.**
**Classes [computed, 1500 trials, `plus`, L = 32, 24 ticks].** Differing pixels: mean 63.1 (sd 17.5). By <new root, u2>
= -1, 0, 1: 63.4 +- 0.9, 63.1 +- 0.6, 63.1 +- 0.9 (the +-2 classes have 6 and 10 trials: 53 +- 8, 53 +- 6); by the bit
<W new, theta> = -1, 0, 1: 63.4, 63.2, 62.5 (+- 0.9); by <old root, u2>: 64.9, 62.5, 62.6. No dependence seen. The one
thing that matters: <new, old> = -2 (the opposite root, the same chronon): the difference stays 1 pixel for ever
(s_(-b) = s_b); products -1, 0, 1: 62.4, 64.1, 62.6.
**Signal on a uniform plate [exact].** Every pixel root a, one pixel c, `plus`, read as chronons (a root with its opposite):
- <a, c> = 0 (126 roots) or c = -a: nothing ever differs beyond the one pixel (c = -a: nothing at all).
- <a, c> = +-1 (112 roots): only the three chronons of the A2 of a and c appear, and with them numbered 0, 1, 2 the rule
  is **x <- -(x + h) mod 3** (h the head's number), LINEAR over F_3 (checked 200 ticks, L = 32; also for `links`). The
  differing set is a product pattern in the quadrant: counts every 4 ticks 4, 16, 16, 36, 64, 64, 64, 64, 64, 100, 144,
  144, 196, 256, then 256 for thirteen readings, 324, 400 (always a square: n(t) = (count along one axis)^2); front at
  exactly (t - 2)/2 pixels along each axis (27 at tick 56); the row through the source every 4 ticks:
  `##`, `####`, `#..###`, `##.##.##`, `####..####`, `#..####..###`, `##.##....##.##`, `###......#..####`: a self-similar
  wake with growing holes, not a carrier. All 240 single impurities: 112 spread (64 pixels at tick 24), 128 do not.
- Checkerboard backgrounds (a, b with <a, b> = -1 or 0) with one pixel changed: the same quadrant, reach 27 pixels at
  tick 56, 391 and 349 differing; no carrier.
So the motion of a change is one way and monotone (the front never steps back), one pixel every second tick along each
axis (a staircase, alternating e1 and e2), and it is a wake, not a moving thing.

### Arm B-move (put-in, a small test; stopped there)
- Two chronons, target (a, x) and actor (b, x + n_1), 40 x 40 roots x 6 positions = 9600 states [exact]:
  a'.a' = 2 - 2 p <x, n_1> and a.a + q(x) kept (while b is a root). E8 part still a root: all 1600 where <x, n_1> = 0;
  380 or 378 of 1600 where <x, n_1> = +-1; 80 of 3200 at -2; 0 of 1600 at -3 (it is a root iff p = 0 or <x, n_j> = 0).
- **Not reversible as defined**: the same hop again returns the start in 1638 of 9600 (the mover has left its actor);
  3 pairs of different starts have one image (a target that lands on its actor's pixel). The naive reverse (the same
  hops in reverse order) does not return a gas of 40 to its start.
- Dropped coordinates show at the first meeting: plate difference = -<k, n_j> d_j (2000 of 2400 cases in each layout;
  the other 400 have <k, n_j> = 0 for that link).
- A gas of 40 chronons in a 3^4 box of M, 16 ticks: roots left 26, 22, 19, 16, 15, 15, 12 after ticks 1..7; acted on
  14, 4, 6, 5, 2, 0, 5, then none: the gas flies apart and no chronon has a neighbour at x + n_j again. Once an actor
  has left the 240 roots, a + p b is no longer a reflection and a.a + q(x) is not kept. Why it is not clean: "the
  neighbour" is defined by position, the move changes position, so the pairing is not kept by the step; and M is too
  empty for a sparse gas to keep meeting. I stopped the arm here.

## Failed predictions (plainly)
Coordinator:
- Arm A, "two sources that differ only in the dropped coordinates now give different plates": **held** (from tick 1).
- Arm A, "as a stretch growing about 1.26 a tick, not as a steady picture": **held** (1.2612309611); added: in layout (i)
  the stretch is a quarter-turn spiral in the turning frame and a straight line in the fixed one.
- Arm B-still, "reversible, counts kept": **held**. "No freeze": **held** for `plus`/`minus`; **failed in part** for
  `links`/`links_rev` (a quarter of the pixels never change, by parity; the rest keep changing).
- "A one-pixel change spreads in a cone and does not heal": **held** for `plus`/`minus` (a one-sided quadrant);
  **failed** for `links`/`links_rev` (reach at most 1 pixel). Does not heal: held everywhere.
- <root, u2>: not predicted; no dependence found.
- Arm B-move, "reversible": **failed** (as defined here). "E8 parts leave the 240 roots within a few ticks": **held**
  (14 of 40 at the first tick; all with <x, n_j> != 0 and p != 0).
Mine: A0, A1, A2, A3 held (A3: within 2, 3, 2 ticks, not 4). A4 held for layouts (ii), (iii) (a growing jitter of period
4); for layout (i) "jitter" was the wrong word: it is a quarter turn a tick, a spiral, straight in the fixed frame. B1
held. B2: the parity freeze and the one-sided quadrant held; **"all periods are short" failed** (`links`, L = 8: up to
60480; the reach of 2 pixels was 1). B3 held (the F_3 rule; I said Pascal's triangle mod 3: the rule is linear over F_3
and the wake is self-similar, but I did not check it against the binomials). B4 held. B-move: held.

## Slips
- `arm_b.py`'s first gas (6 chronons on a line of link 1) was trivial (<x, n_j> = 0 where anything met); replaced by the
  box gas in `arm_b2.py`. Its key in results.json (`gas_of_6_on_a_line`) is kept but says nothing.
- `arm_b2.py` ran twice (a label), so `progress.json` lists its two stages twice.
- A dead line in `arm_a.py` (a clumsy Gram check behind `if False`); the live check is the one after `else`.
- `dashboard.html` fetches `progress.json`; opened from the file system some browsers block that: serve the folder.

## Limits
- Arm B is a put-in throughout: the rule, the partition, who is the head. Nothing in the records says a pixel's root
  may stand in for theta.
- B-still has no x at all: it cannot show a dropped coordinate (there is none); B-move can, but is not reversible here.
- The F_3 rule is for a uniform background; random plates use the whole Weyl group and were only simulated.
- Periods of `plus` plates for L >= 4 are not known (not back within 400,000 ticks).
- The split into growing line and bounded part uses float digits for ticks 0..60; exact integers elsewhere.
- Layouts are run 2139's put-in. "The plate has a centre" is a property of the full hop as CRY-1657 states it (mirrors
  through the origin of M); a hop with its mirror through each chronon's own pixel is the dots-only hop again.

## What is new relative to which record
- To CRY-1812 / CRY-1814 (dots-only hop: dropped coordinates never show; period 60 in layout (i)): with the full hop
  they show from tick 1, linearly, with the read-back formula above; the period 60 and the loops are gone; the plate
  has a centre.
- To CRY-1572 (F), CRY-1206, CRY-1577 (the full turn, its growing line, the ball left over): the same turn read on the
  plate: P^t W_12^t; in layout (i) the links' turn is the plate's quarter turn, so the stretch is a spiral in the
  turning frame and one straight line in the fixed frame; 97 per cent of the line is dropped lattice time; the first
  tick-by-tick count of when the E8 parts stop being roots (240, 180, 136, 100, ..., 0 after tick 20).
- To CRY-1811 / CRY-1812 (X2 two-way: idempotent, 56 to 1, spreads both ways): the one-way pair map is an involution
  (reversible), spreads into one quadrant only for a same-side actor, not at all for the links' own directions; a change
  never travels as a compact thing; on a uniform plate the rule is x <- -(x + h) mod 3. All put in.
- Nothing here is a result for the map: arm A is a re-reading of records on the plate (computed), arm B an exploration.

- Driver removed from the package on 15 Dec, last in commit 1facc051: machine.plate.plot_picture, Mirror.picture, Mirror.put, Mirror.seed and _palette.
