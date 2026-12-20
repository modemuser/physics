# run2141: the plate, phase 3: the parallax test (7 Dec)

Plan: `notes/PLATE-PLAN.md`, phase 3: "View the plate at two or more nearby angles; do the pictures agree on ONE
consistent 3D scene (near shifts more than far)?" Plate dynamics: the hop of run 2139 (`sims/run2139/hop_paths.npz`,
recomputed here to t = 960 with the same rule and checked equal on t <= 240). No kernel K_theta is on file (run 2140),
so **every view rule below is a PUT-IN candidate**, not a rule of the modem. Written only inside `sims/run2141`.

Words: pixel (one E8 on the plate), chronon (here one root index), M = Z^4 (coefficients on the four null links
n_1..n_4; lattice time T = sum of the four, space (x, y, z) = sum c_i s_i, s_i = (1/2)(+++), (+--), (-+-), (--+)),
pi: M -> Z^2 the layout (a put-in of run 2139), level (the stack's n, CRY-1508), u_2 = (1, 2, 2, 3, 2, 2, 1, 1) (CRY-1635).

## Searched first
- The coordinator (before the brief) and runs 2138 to 2140: `registry.py find` / `seen.py` for plate, hologram,
  parallax, pixel, Mercator, screen (nothing under plate or hologram before CRY-1811); run 2139: CRY-1811, 1057, 1657,
  1572, 1635, 531, 532, and "u_2 W reverses minus alternating sum bits even odd ticks"; run 2140: kernel, projector
  position, Mercator, observer angle view, tilt frame, simultaneity, stereographic, Radon, Fourier slice, hologram, screen,
  boost link, and a regex sweep of every record (its lab notes list all words and the records read).
- Mine: `registry.py find` "parallax depth view", "triangulate age time of flight", "level lattice time hop sum bits",
  "alternating sum bits depth": 0 records each. `seen.py` "parallax": only CRY-1811's lines (MAP.md, BOXES.md) and the
  plan; "time of flight stream", "level minus bit lattice time": 0 lines.
- Read: CRY-1811, CRY-1316, CRY-129, CRY-185, CRY-208, CRY-1508, CRY-1512, CRY-1611, CRY-1572, CRY-1657 (statement and
  open note); `src/python/physics/frame.py`, `src/python/physics/tick.py` (`stack_level_after`: the stack's level moves by -g_(t+1), the hop's bit).
- Found: no record of a parallax, of a view by <a, u_2>, or of the level as lattice time.

## Tested
T1 information (exact): kernel of pi in (T; x, y, z) per layout; (a) two sources, same root and pixel, lost coordinates
differing by a kernel vector; (b), (c) flat start, all 240 roots, t = 0..960: which quantities are functions of which.
T2 candidate K1 (PUT-IN): a chronon is a ray from its pixel along the frame map's space part s(a) = sum_i f(C4^i a) s_i
(CRY-1512, `src/python/physics/frame.py`); plane of the plate = what pi keeps; one depth Z(t) a tick by least squares;
"perspective" p = -Z (in-plane)/(normal) and "simple" p = Z (in-plane); s of the current root and of the starting root.
T3 no view rule: is the table p(a_0, t) = tau Z(t), tau on the starting root (A) or on the current root (B)?
Then two sources seen through five views. T4 candidate K2 (PUT-IN): the seven Mercator classes as views.
T5 read only.

## Predicted (BEFORE run.py was written; the file `predictions_before_run.md` is the original)

### The coordinator's (verbatim)
"Rays along the frame map's directions from a point source do not meet at one depth, no better than a shuffled
assignment. A test free of any put-in map: the displacement table p(alpha,t) is not of the form tau(alpha) Z(t). An E8
pixel alone does not fix depth. With the level (an E9 pixel), lattice time T = sum_t g_t is recovered exactly; the depth
y, proportional to sum_t (-1)^t g_t, is not."
Added after phase 1, before this run: "in layouts (ii) and (iii) the long-run table IS rank one along one diagonal with
five slopes proportional to <alpha,u2>; in layout (i) nothing."

### Mine (by hand)
1. Kernels: (i) drops T and y, keeps (x+z, x-z); (ii) drops T and x; (iii) drops T and z. So the drift axis y is the
   DROPPED axis in (i) and lies IN the plate in (ii), (iii).
2. T1(a): identical at all ticks, trivially.
3. T1(b): a function of (current root, t): yes; of the current root alone: for no root; of (root, t mod 60): only the
   26 roots with D_60 = 0.
4. T1(c): level change = -(change of T) exactly. For the flat start, (current root, level) fixes the tick for the 212
   roots with f != 0 "(the root gives t mod the ring length ...)", and with it the depth; not for the 28 with f = 0.
5. T2: explained share at the level of the shuffles, |z| < 3, all rules and layouts.
6. T3: (ii), (iii): top share > 0.99 at T = 960, about 0.9 at 240, 0.5 to 0.8 at 60; tau ~ <a_0, u_2>(1, +-1), Z = t;
   Model B the same with Z = (-1)^t t. Layout (i): top share below 0.3, Z not growing.
7. Two sources: the label that works is sigma = (-1)^t <current root, u_2>; the starting root's only when all emission
   ticks have one parity. The two chronons sigma = +-2 move one pixel a tick (L1), so age = (L1 separation)/2 exactly,
   position = midpoint; the older shifts more. In M: motion along y at |sigma|/4 a tick, y in the plate: plain motion,
   a time of flight. In layout (i) no shift grows.
8. T4: every class centroid exactly 0.

## Runtime
`run.py` 129 s (110 s of it the layout (i) search over candidate scenes), `run_more.py` about 20 s. Dashboard
`dashboard.html` (rewritten at each stage, self-refreshing while running), rows also in `progress.json`; `run.out`,
`run_more.out`, `results.json`. One round. `run_more.py` was written AFTER the first results were seen (a control for
T2 and three look-ups); its output is under `after_the_fact` in results.json.

## Results
Kinds: [exact] integers, all cases enumerated; [computed] floats / random controls; [by hand]; [reading].

### T1 information [exact]
Kernel of pi and what the plate keeps (p = D . layout):

| layout | ker pi | drops | keeps |
|---|---|---|---|
| (i) | n_1+n_3 = (T=2; 0,1,0), n_2+n_4 = (T=2; 0,-1,0) | T and **y** | p = (x+z, x-z) |
| (ii) | n_1+n_2 = (2; 1,0,0), n_3+n_4 = (2; -1,0,0) | T and **x** | p = (y+z, y-z) |
| (iii) | n_1+n_4 = (2; 0,0,1), n_2+n_3 = (2; 0,0,-1) | T and **z** | p = (x+y, x-y) |

(a) Two sources with the same root and pixel and different lost coordinates: plate states identical at every tick, all
240 roots, every layout (50 random pairs; trivially so: the hop reads the root and the tick only).
(b) Flat start, t <= 960: the M position of a chronon is a function of (current root, t) for 240 of 240; of the current
root alone for 0 of 240; of (current root, t mod 60) for 26 of 240 (the roots with D_60 = 0).
(c) The level:

    n(t) - n(0) = - sum_(s=1..t) g_s = -T(t)      (every tick, all roots; and equal to core's stack_level_after)
    y(t) = (1/2) sum_(s=0..t-1) (-1)^s g_(s+1)     (every tick, all roots)

So (root, level) gives T for 240 of 240, without t. It does NOT give the tick (0 of 240), the depth (0 of 240 in every
layout) or the whole M position (0 of 240). Depth from the root alone: 0 of 240. Depth from (root, plate pixel): 10 / 44
/ 48 of 240 in (i) / (ii) / (iii); from (root, level, pixel): 74 / 52 / 48. T from (root, pixel) without the level: 28 /
140 / 140. After the fact: the level pins the tick only to a window: all t sharing one (current root, level) lie within
59, 28, 17, 11, 7, 4 ticks for |f| = 1..6, and not at all for the 28 roots with f = 0.

### T2 rays along the frame map (K1, a PUT-IN) [computed; t = 1..240]
- **Perspective rule: exactly 0 explained, every layout, both conventions.** The slope (in-plane)/(normal) is even in
  the root (s(-a) = -s(a) in both parts) and the displacement is odd (D(-a) = -D(a)), so sum p.q = 0 at every tick: a
  chronon and its opposite lie on the same ray and go opposite ways. No depth can fit. (Plain shuffles, which break the
  pairing, give 0.003 +- 0.002 to 0.005.) [the zero: exact by parity]
- **Simple rule p = Z(t) (in-plane part of s):**

| layout | current root | starting root | 200 shuffles keeping opposite roots (mean, sd) | z | 200 Weyl-turned frame maps (mean, sd) | z; turned at or above |
|---|---|---|---|---|---|---|
| (i) | 0.169 | 0.231 | 0.004, 0.003 | +50, +64 | 0.065, 0.037; 0.062, 0.048 | +2.8, +3.5; 5, 5 |
| (ii) | 0.170 | 0.155 | 0.003, 0.004 | +41, +41 | 0.043, 0.056; 0.042, 0.054 | +2.3, +2.1; 4, 30 |
| (iii) | 0.170 | 0.159 | 0.003, 0.004 | +58, +50 | 0.043, 0.056; 0.042, 0.054 | +2.3, +2.1; 5, 30 |

  Far above the shuffles, but 77 to 85 % of the variance is left: the rays do not meet at one depth. Why the shuffles
  lose (after the fact): both tables are LINEAR and odd in the root. f(C4^i a) = <a, b_i>, so the in-plane frame is
  (<a, w_1>, <a, w_2>), and in (ii), (iii)

      |w_k|^2 = 12,  <w_k, u_2> = +-2,  cos^2(w_k, u_2) = 4/(12 . 2) = 1/6 = 0.1667,

  which is the explained share once the drift -(t/4)<a, u_2> dominates (fitted Z(t) = -t/24). In (i) |w_k|^2 = 16,
  <w_k, u_2> = 0, and the 0.17 to 0.23 comes from the periodic part. A control that keeps linearity (the frame map
  turned by a random element of E8's Weyl group, 200 of them) gives 0.04 to 0.065 +- 0.04 to 0.055: the true map is at
  z = +2.1 to +3.5, with 4 to 30 of the 200 turned maps at or above it. [computed; the 1/6: exact to 1e-14]

### T3 with no view rule
Both models are rank-one questions (Model B is Model A on the table re-indexed by the current root), so the singular
values give the best fit; alternating least squares with 4 starts agrees (0.3547, 0.9833, 0.9842 at T = 60; same at 240).
Share of the table's sum of squares in the top singular pair [computed]:

| layout | T | Model A | Model B | the by-hand form -(t/4)<a_0,u_2> d | cos(tau, <a,u_2> d) | cos(Z, t) |
|---|---|---|---|---|---|---|
| (i) | 60, 240, 960 | 0.5951 | 0.3547 | (worse than nothing) | 0.215 | 0.78 |
| (ii) | 60 | 0.9880 | 0.9833 | 0.9805 | 0.996 | 1.000 |
| (ii) | 240 | 0.9992 | 0.9989 | 0.9987 | 1.000 | 1.000 |
| (ii) | 960 | 0.99995 | 0.99993 | 0.99992 | 1.000 | 1.000 |
| (iii) | 60 | 0.9884 | 0.9842 | 0.9820 | 0.997 | 1.000 |
| (iii) | 240 | 0.9993 | 0.9990 | 0.9988 | 1.000 | 1.000 |
| (iii) | 960 | 1.0000 | 0.9999 | 0.9999 | 1.000 | 1.000 |

Spectrum (Model A, shares): (i) 0.595, 0.128, 0.097, 0.078, 0.027, 0.017, rank 14, the same at every T (the table is
60-periodic); (ii) at T = 60: 0.988, 0.0039, 0.0016, .., rank 16; at T = 960: 0.99995, 1.5e-5, ...

**The exact form on M [exact, all 240 roots, t <= 960]:**

    y(a_0, t) = -(t/4) <a_0, u_2> + c_y(a_0, t mod 60),   |c_y| <= 3/2;      x, z: 60-periodic, |x| <= 2, |z| <= 5/2
    T(a_0, t) = (t/30) f(a_0) + 60-periodic part
    for a_0 = +-u_2:  y = -+ t/2 at every tick (no periodic part)

so on the plate p(a_0, t) = -(t/4) <a_0, u_2> d + c(a_0, t mod 60), d = (1, 1) in (ii), (1, -1) in (iii): five slopes
<a_0, u_2> = -2, -1, 0, 1, 2 on 1, 56, 126, 56, 1 roots, "depth" Z = t = the age, along ONE diagonal. In layout (i) the
drift is along the dropped axis and the plate shows only the periodic part.
Layout (i), not predicted: 59.5 % of its periodic table is still one product tau(a_0) Z(t), with tau exactly linear in
the root and Z of one sign, zero at t = 60, 120, .. (a bumpy hump, largest at t = 30; cos 0.84 with sin(pi t/60)): the
point source breathes out and back every 60 ticks. Nothing grows. [computed]

**Which roots are the five views [exact]:** sigma = +-2: u_2 and -u_2, which are the two "pure clocks" of CRY-1508
(Mercator class u = 1, a bit on every tick, f = 0); sigma = +-1: 26 roots of class u = 0 and 30 of class u = 1/15 each
(f odd: +-1, +-3, +-5); sigma = 0: all of the classes u = -3/5, -1/5, -1/15, 1/3 (f even). So a chronon drifts in space
iff its day sum is odd or it is +-u_2.

**Two sources [exact].** Views: I_sigma(pixel) = number of chronons at the pixel with sigma = (-1)^t <current root, u_2>,
t the viewing tick. Four cases (pixels, emission ticks, viewing tick): {(0,0) at 0; (40,-25) at 100; seen at 300},
{(3,7) at 17; (-60,11) at 222; at 401}, {(0,0) at 0; (10,10) at 60; at 180}, {(5,5) at 1; (5,5) at 131; at 500}.
- Layouts (ii), (iii): the shift between the two outer views (sigma = +2 and -2, one chronon each) is exactly
  2 x age pixels (L1): 600 and 400; 768 and 358; 360 and 240; 998 and 738. Between the views +1 and -1 (centroids of 56)
  it is exactly the age (384 and 179 in case 2). The source's pixel is the midpoint of the outer pair. Searching every
  (pixel, emission tick) consistent with one +2 point and one -2 point, and then every pair of such sources against all
  five pictures: exactly one scene reproduces them, the true one, in all 4 cases x 2 layouts (also two sources at the
  SAME pixel with ages 499 and 369). **The older source shifts more, in proportion to its age.**
- Which label: sigma (with the tick's parity) obeys centroid = x_0 - (sigma . age/4) d to within 1/2 pixel in every
  case (exactly at the ages tried that are multiples of 20). <current root, u_2> without the parity fails at odd viewing
  ticks (off by 384); the starting root's <a_0, u_2> fails for sources emitted at odd ticks (off by 384, 999/2).
  sigma is kept along a path because <W a, u_2> = -<a, u_2>.
- Layout (i): outer-view shift 0 or 2 pixels at any age; 289 to 1024 scenes reproduce the five pictures (every age
  congruent mod 60): the pixel is recovered, the age only mod 60.

**What this parallax is in M [exact + reading].** Motion along the space axis y at <a, u_2>/4 a tick (0, 1/4, 1/2; a
link's y part is 1/2, so u_2 goes one link's worth of y a tick while its lattice time stays 0: space-like, as run 1946
and 2139 found for all 114). y lies IN the plate in (ii) and (iii). So the shift between views is plain motion in the
plate, sorted by velocity class: a time of flight, and the "depth" it measures is the age t - t_emit. The axis the plate
actually drops (x in (ii), z in (iii)) stays within 2 and 5/2 links and never shows; a source's own lost depth and
lattice time never show (T1 a). In layout (i), where y IS the dropped axis, the depth of a chronon really grows as
-(t/4)<a, u_2> and the plate shows nothing of it.

### T4 Mercator classes as views (K2, a PUT-IN) [exact]
Each of the 7 classes is closed under a -> -a (u(-a) = u(a)) and displacements are odd: the sum of displacements over
any class is **0** at every tick <= 960, every layout, by starting or by current root. No class picture shifts; the
classes differ only in spread (mean square displacement about 1 to 2.7 pixels^2, and 38421, 38421, 153681 for u = 0,
1/15, 1 in (ii), which hold the drifting roots). tan(theta) times one depth fits nothing.

### T5 (read, not run)
- CRY-1316: the Lean file proves z_lambda(w) = exp(e^(i lambda) w) takes a rotated strip onto C minus 0. It is a map of
  points and it treats all 240 numbers of a pixel alike, so two angles give two conformal images of one flat picture:
  no depth. One correction to "one-to-one": that holds on the strip; over the whole plane the map has the period
  2 pi i e^(-i lambda), so it lays pixels a period apart on top of each other. That is a wrapping, still blind to the
  root, and gives no depth either. [a reading of the record; by hand]
- CRY-129/185/208: I(beta) = sum_a c(a, <a, beta>) has no pixel in it. To use it as a view of the plate one would have
  to add: (1) where the plate pixel x enters (the count would be c_t(x; a, n)); (2) what beta is for an observer (it is
  a vector of E8's lattice, not an angle or a point of the screen); (3) counts that carry the day or the place, since
  CRY-208 proves a still count read this way has no point source. Not invented here. One fact from this run that bears
  on (1): on the hop plate the level is n = -T, so "the count at root a and level n" is "the chronons with root a at
  lattice time -n".

## Failed predictions (plainly)
Coordinator:
- "Rays ... do not meet at one depth": **held** (perspective rays: exactly 0; simple rule: 77 to 85 % unexplained).
  "no better than a shuffled assignment": **failed as worded** for the simple rule (z = +41 to +64 against pair-keeping
  shuffles, 0.16 to 0.23 explained); against frame maps turned by the Weyl group it is z = +2.1 to +3.5. The cause is
  the exact product <w_k, u_2> = +-2 (cos^2 = 1/6), not a common depth.
- "the displacement table is not of the form tau(alpha) Z(t)": **failed** in (ii), (iii) (0.988 at T = 60, 0.99995 at
  960), as the coordinator's own later prediction said; **held** in (i) (0.595, Z periodic).
- "in layouts (ii) and (iii) the long-run table IS rank one along one diagonal with five slopes proportional to
  <alpha,u2>": **held** (exact form above). "in layout (i) nothing": **held** for a growing Z; not predicted: a periodic
  product carries 59.5 %.
- "An E8 pixel alone does not fix depth": **held** (0 of 240).
- "With the level, T is recovered exactly": **held** (n = -T). "the depth y ... is not": **held** (0 of 240, every layout).
Mine:
- 1, 2, 3, 7, 8: held. 6: held for (ii), (iii) at T = 240, 960 and for Model B; **failed** at T = 60 (0.988, I said
  0.5 to 0.8) and for layout (i) (0.595, I said below 0.3).
- **4 failed**: I argued that (current root, level) fixes the tick when f != 0 because "the root gives t mod the ring
  length". It does not: with all 240 present every current root occurs at every tick. The tick is a function for 0 of
  240 roots and so is the depth; the level only pins the tick to a window (59 ticks for |f| = 1 down to 4 for |f| = 6).
  The coordinator was right against me.
- **5 failed**: |z| < 3 against shuffles; it is +41 to +113. (Perspective rule: exactly 0, which I did not foresee.)
- Not predicted: the outer views are CRY-1508's pure clocks; <w_k, u_2> = +-2; the age mod 60 in layout (i).

## Slips
- In `run.py` the z-score for the perspective rule against pair-keeping shuffles is 0/0 (both exactly zero): a runtime
  warning and NaN in results.json; the zero itself is the result.
- The first dashboard line for "T3 exact form" prints a clumsy string ("y = -+t/2 exactly at every tick" for True).
- A by-hand guess made between the two scripts, that layout (i)'s hump is one eigen-plane of W with exponent 7, was
  wrong: this W (nine reflections of affine E8) has eigenvalue exponents 0, 6, 10, 12, 15, 18, 20, 24 of 30 on E8, not
  the Coxeter element's. Not used anywhere; the hump is reported as computed only.
- The layout (i) scene search is slow (110 s) for what it shows (age mod 60); not rerun.

## Limits
- **The hop is run 2139's "dots only" arm**: the term <x, delta> of node 9's reflection (CRY-1657) is dropped, so
  chronons never act on each other: 240 free streams from every pixel. The parallax found is therefore the time of
  flight of free streams sorted by a kept label sigma: each view is a velocity class, and what is triangulated is
  where and WHEN something was emitted. It is not a third space dimension stored in the plate (the dropped axis never
  shows), not an interference of fringes, and not a kernel K_theta from the records: the five views are a put-in of
  this run (natural, since sigma is the only kept label that moves anything, but still a put-in).
- By hand, not run: in the full rule p = <x, delta> - <a, theta> the first term is +-(c_2 + c_3 + c_4) = +-(T - c_1)
  on M (Gram 1 - J), which is not a function of the plate pixel. So the dropped term is exactly where the lost
  coordinates (through the level, n = -T) would act back on the plate. Not tested.
- All view rules are candidates; T2's plane of the plate is the one pi keeps; standard order of the nine reflections,
  core's turn of four; point sources hold all 240 roots; two-source test: 4 cases; shuffles and Weyl turns: 200 each.
- The triangulation uses the exact rule as the forward model; with noise or with interacting chronons it is untested.

## What is new relative to which record
- Relative to **CRY-1811** (run 2138: X2 / event of two, frame map as rays, no parallax): with the hop as the plate's
  dynamics there IS a parallax in layouts (ii), (iii): five views by sigma = (-1)^t <current root, u_2>, shift between
  views proportional to the age, two sources recovered exactly; and it is shown to be in-plate motion, not depth. The
  frame-map rays again give no scene, now with the reason for the perspective rule (parity: exactly 0) and the exact
  product <w_k, u_2> = +-2 behind the 1/6 of the simple rule.
- Relative to **CRY-1572** (run 1946 (S): 114 space-like drifts along one axis): the drift read as views of a plate;
  the kept label sigma; the exact form y = -(t/4)<a_0, u_2> + 60-periodic part with |part| <= 3/2; the outer views are
  +-u_2 = the pure clocks; drifting iff f odd or a = +-u_2; level = -T at every tick.
- Relative to **CRY-1657** (the hop, Lean): nothing new in the formula; noted by hand that the dropped term <x, delta>
  is not a function of the plate pixel.
- Relative to **CRY-1512** (the frame on the links): its in-plane part is linear in the root with <w_k, u_2> = +-2,
  |w_k|^2 = 12 in (ii), (iii) and <w_k, u_2> = 0, |w_k|^2 = 16 in (i); as a ray direction it gives no common depth.
- Relative to run 2139: which axis each layout drops (y in (i), x in (ii), z in (iii)), which explains its "nothing
  travels" in (i); the 60 % periodic product in (i).
- Relative to run 2140 / CRY-1508: the Mercator classes as views shift by exactly 0.

## Files
`run.py`, `run.out`, `run_more.py`, `run_more.out`, `results.json`, `progress.json`, `dashboard.html`,
`predictions_before_run.md`.

- Driver removed from the package on 15 Dec, last in commit 1facc051: machine.plate.lifted_picture.
