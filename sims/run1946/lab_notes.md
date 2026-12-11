# Run 1946: a cold start played through (AN EXPLORATION: a play-through, not a result for the map)

new: against CRY-1508, CRY-1562, CRY-1570 (the counts of every root; 19/40; '114 at tick 0'): the running shares from (1, 0) tick by
tick for one chi; that exactly 114 of the 240 carry a dot on EVERY tick, so the world's shares step from (1, 0) to (21/40, 19/40) in
one tick with no history at all; the two secondary readings that do move (lit at least once; the mean of each chi's own ruler, which
falls 19/10 -> 281/300). Against CRY-1206, CRY-1347, CRY-1436 (c_+ rho^t; the null eigenvector; a boost): the 240 lifts played tick by
tick in 3 + 1 as a cloud: the first dot is a null hop on a link; 52 (root, tick) pairs where the chi is WHOLLY on the links (E8 part
zero, the 12 roots of the links' A3); the cloud is one line (120 forward, 120 backward in time), common speed 0.148356, growth
ln rho a tick from about tick 33; 10^61 after 613 ticks = 202.6 doublings (E11: 688, E10: 882). Against CRY-1511, CRY-1512
(the complement, the four links, the link turn): Play D: E12 = pairs (tower state, pixel), the table 'interval of the pixel -> number
of root states above it' (0, 1, 240, 2160, 6720, ...), node 9's reflection as a hop along n_1 by (m - g), W_12 = turn . hop . loop
exactly, and what the continued tick does to neighbouring pixels (after four ticks every pixel offset is on the time axis:
P_4 = all ones; then all separations grow as rho^t along the one line).
reproduced: CRY-1508's classes (2, 6, 60, 52, 60, 50, 10); CRY-1562's 19/40 and 114; CRY-1570's '114 at tick 0, all 240 by tick 6';
CRY-1206's rho_12 = 1.2612309611, link part (1, rho, rho^2, rho^3), space cosines (0.887, 0.450, 0.103), boost velocities
0.16095, 0.20441, 0.22801, 'the first turn's link part is the bit on n_4'; CRY-1436's c_+ not zero for all 240 (here at E10, E11,
E12: all 240 grow); Lehmer's polynomial at E10; CRY-1512's turn of the links; 240 sigma_3(m) for E8's shells.

Sides, one line each (after our ruling during the run). PLAY A: the chi, its dots, E, Q, the level: counted side (E8, E9); u, N, ruler, own time: the
map's readings of those counts. PLAY B: the same for 240 chi; T ~ 1/ruler is CRY-1570's reading (assumed). THE MAIN PLAY (C' done
properly, play_c_map.py): counted side: the tower's loop and its dots; at the wall: a dot is a hop along a link (node 9's
reflection), an empty tick is rest, the counts give alpha, omega and the map gives u, N, the ruler; on the screen: positions in
links, time in events, lengths by the ruler. Two variants, kept apart: (S) only the dot crosses the wall (the tower stays on the
roots); (F) node 9's full reflection, in which the pixel acts back on the tower through m = <x, delta> (the tower's state then
leaves the roots: the one step here that still moves the counted side from above, and it is labelled so). PLAY C is (F) in the
raw description. PLAY D: a in E8 (counted side), x in the complement (the screen); (1), (2) are about E12's lattice alone.
An earlier section below ('PLAY C'': both together') was written before the ruling and is kept as the first pass.

Files: run.py (A, B, C raw, C' first pass), play_c_map.py (the main play), play_d.py (D), out.txt, out_play_c_map.txt, out_play_d.txt, page_clouds.json, results.json, plot_data.json (first-day transients, ln(size)
for 120 ticks), page_data.json, play_d.json, build_page.py + page_template.html -> cold_start.html (local page, 0.9 MB).

## Searched first

`registry.py find first distinction growth doubling`, `registry.py find cold start`, `seen.py cold start`,
`seen.py Lehmer expansion cloud`; the run name 1946 was free (ls). On file:
- BOT-118 (adopted, now history): a finite start, growth by design; 'a doubling a layer', 'some hundreds of
  doublings' are our guesses. BOT-121, BOT-122, COS-022, COS-029, COS-038: older growth pictures (gates; set aside).
- CRY-583: growth from one place: no tower rule gives a long exponential phase then a power law; turns and days are pure boosts.
- CRY-1508: the counts (E, Q) of every root: classes (0,30)x2, (10,20)x6, (14,16)x60, (15,15)x52, (16,14)x60, (18,12)x50, (24,6)x10.
- CRY-1562: every root meets every other on 19 ticks in 40 on average (114 of 240 have a nonzero product with any root).
- CRY-1570 (run 1944): 114 roots have a dot at tick 0, all 240 by tick 6; the logistic cold start fails the measured history
  (needed: (dH/dtau)/H^2 = -2, -3/2, then about -0.47; H ~ T^2 early); T_rad ~ 1/ruler.
- CRY-1383, CRY-1403, CRY-1410, CRY-1458: the logistic law (put in), D = +1/2 in its one cell.
- CRY-1347, CRY-1436 (Lean): the lift of each of the 240 roots to E10 grows as c_+ rho^t, c_+ never zero, rho Lehmer's number.
- CRY-1206: the full turn's expanding eigenvector is null, its link part (1, rho, rho^2, rho^3) in the n_j; a boost of rapidity ln rho;
  at E12 its space direction is neither a cube axis nor a body diagonal (cosines 0.887, 0.449, 0.103); first turn's link part is the bit on n_4.
- CRY-1511, CRY-1512: the complement of E8 in E12, the four null links. CRY-1563: own time per tick alpha, per event N.
- Not on file: the play-through itself (running shares from (1, 0) tick by tick; the world's share tick by tick; the cloud of
  the 240 lifted roots in 3 + 1 tick by tick, its shape, speeds, and the tick count to 10^61).

## Tested


Three plays, kept apart:
- PLAY A (E8 and the stack only; counted side; nothing added): one chi and its opposite, ticked 30 000 times.
- PLAY B (counted side; added: all 240 roots are there from the first tick): the world's shares tick by tick, read through the wall.
- PLAY C (the tick continued to E12, W_12 = the standard tick's order extended by nodes 9, 10, 11, 12: a tick applied ABOVE the
  stack, outside the strict split; used as a play-through): each root's complement part as a path in 3 + 1.
- PLAY C' (both): C's paths re-timed by the counted side's events and own time.

## Predicted (before any code)

By hand (expected to hold exactly):
- A1. Running shares equal the root's class values exactly at t = 30 and at every whole day; in between |omega(t) - Q/30| <= const/t.
  Level after d days = -f d. a_1 has g_0 = 0 (<a_1, theta> = 0), so it starts with alpha = 1 truly; theta has g_0 = 2 (a dot of size
  two on the very first tick; class (14, 16)); u2 has a dot on every tick: omega = 1 from tick 1, clock N = 0, own time 0, ruler 4.
  Nothing is created: one chi, one day sum a day.
- B1. The tick permutes the 240 roots, so the number with a dot is 114 on EVERY tick, not only tick 0. So the world's cumulative
  share is omega_w = 19/40 from the first tick on: a step from (1, 0) to (21/40, 19/40) in one tick; half the final value is
  reached in one tick; neither logistic nor exponential. Through the wall u, N, ruler, T are constant from tick 1: H = 0, no
  expansion history at all: against the two requirements it does WORSE than the logistic (which at least has a history).
- B2. Secondary readings that do move: (a) the share of chi lit at least once: 114/240 at tick 0 to 1 by tick 6 (on file);
  (b) the mean over chi of each one's own ruler (2 omega_r(t))^2: from 4 x 19/40 = 1.9 after one tick to 0.93667 at the end of
  day one (Jensen): it FALLS (a contraction, heating), then ripples with amplitude falling as 1/t. (guess for the path between.)
- C1. E12 = E8 + complement over the integers; E8 part's norm = 2 - (complement norm) >= 0, so the complement part is never
  space-like except with norm exactly 2 when the E8 part is zero; after the first dot it is null on n_4 (E8 part still a root).
- C2. Char poly of W_12 is E12's Coxeter polynomial, real root rho_12 = 1.26123096; W_11: 1.23039 (guess from CRY-1206's
  velocity); W_10: Lehmer 1.17628.
- C3. Every path settles onto ONE line: complement part -> c_+ rho^t (1, rho, rho^2, rho^3) in the links: time-like, speed
  relative to w tending to one constant for all 240: sqrt((4 sum c^2 - S^2)/(3 S^2)) = about 0.148 (my arithmetic by hand),
  rapidity artanh = 0.1495: the rapidity relative to w does NOT grow by ln rho a tick; what grows by ln rho = 0.23209 a tick is
  ln(size). So the cloud of 240 is NOT a shell and NOT isotropic: two opposite rays on one line (120 to the future, 120 to the
  past, by alpha -> -alpha), ordered by c_+. Inertia of the space cloud: one non-zero principal value (ratio of the second to
  the first below 1e-6 by t = 120).
- C4. 'Distance against speed': every coordinate scales by rho a tick only asymptotically; exact is only v(t+1) = W v(t). Speed
  relative to w is the same for all, so no Hubble law in that sense; d(distance)/dt = ln rho x distance holds asymptotically
  (trivially, a linear map).
- C5. Ticks for the cloud's space size to reach 10^61: 600 to 612 at E12 (605 from rho alone); about 678 at E11, 865 at E10
  (guesses +-10); 202.6 doublings.
- C6. (guess) After the transient the growth rate of ln(size) is within 1 per cent of ln rho by tick 30; the first day is not
  exponential (the remainder is bounded but of the same size as the growing part while t is small).
- C7. (guess) E8 part is a root only up to and including the tick of the first dot; afterwards its norm grows as rho^(2t).
- C'. Re-timing by events (Q(t) of the root's own E8 bits) or own time (alpha t) is linear on whole days, so the law keeps its
  form (exponential, D = 0); only the rate changes: ln rho/omega per event, ln rho/alpha per unit of own time; for the world
  ln rho x 40/19 = 0.4886 and ln rho x 40/21 = 0.4421. The 'bit' of the E12 path itself (what s_9 adds) is not a bit: it grows as rho^t.

What would look like our universe and is NOT expected: isotropy; a hot start cooling; H ~ T^2; deceleration then acceleration.

## PLAY D (added by the coordinator while the run was going). Predicted BEFORE play_d.py was written:

Uses: E12's lattice written as pairs z = (a, x), a in E8's lattice ('the tower's state at a pixel'), x in the complement M (a point
of the 3 + 1 lattice of the four null links). The continued tick again (outside the strict split).
- D1. E12 = E8 + M exactly: a_9 -> delta = a_9 + theta is a change of basis of determinant 1; Gram = Cartan(E8) + Gram(M); det M = -3 = det E12.
- D2. Root states over a pixel of interval q = <x, x> (always even): the number of E8 vectors of norm 2 - q: 0 for q >= 4, 1 for q = 2
  (the tower part is zero), 240 for q = 0, 2160 for q = -2, 6720 for q = -4, 17520, 30240 for -6, -8 (240 sigma_3(m)).
- D3. s_9 (a, x) = (a + p theta, x - p delta) = (a + p theta, x + p n_1), p = <x, delta> - <a, theta> = m - g with m = c_2 + c_3 + c_4.
  At m = 0: the chi turns to s_theta a and hops -g steps along n_1; an empty tick leaves it. At m != 0 the pixel adds m more steps
  along n_1 and adds m theta to the tower's state (which is then no longer a reflection of a): the hop depends on the pixel.
- D4. s_10, s_11, s_12 swap (n_1 n_2), (n_2 n_3), (n_3 n_4); in the order used, W_12 = T H L exactly: L the tower's loop without s_0
  (s_4 s_2 s_3 s_5 s_1 s_6 s_7 s_8 on a), H the hop of D3, T the turn of the links (the content of link 1 goes to 4, 4 to 3, 3 to 2,
  2 to 1). So in the fixed frame the hop is ALWAYS along n_1 and the turn then carries it to n_4; over four ticks a given hop's
  content visits all four links. (The coordinator's 'the hops go along all four links' holds in that sense, not as four different hop links.)
- D5. The tick is an isometry, so the mutual product of two states is the same on every tick (2 for the same chi at the origin and
  at a null neighbour); only its split into tower part and space-time part moves. By linearity the separation of two pixels with
  the same chi is W^t (0, n_i): it does not depend on the chi, and it grows as rho^t (guess: for every one of the four links; no
  link is spared). A block of pixels stays an affine image of a lattice block (not scattered) but is not rigid: sheared and, as a
  guess, flattened onto the one expanding line (second singular value over the first falling like rho^(-t)); the tower parts of
  neighbouring pixels become different.

## Results (out.txt, out_play_d.txt; exact integers and fractions; digits only where printed as decimals)

### PLAY A: one chi (E8 and the stack; nothing added)

| chi | class (E, Q) | day sum f | first dot | shares after one day (alpha, omega) | u | clock N | ruler | level after 1000 days |
|---|---|---|---|---|---|---|---|---|
| a_1 = (1,0,0,0,0,0,0,0) | (16, 14) | -2 | tick 2 | (8/15, 7/15) | -1/15 | 8/7 | 196/225 | +2000 |
| theta | (14, 16) | +1 | tick 0 (size two) | (7/15, 8/15) | +1/15 | 7/8 | 256/225 | -1000 |
| u2 = (1,2,2,3,2,2,1,1) | (0, 30) | 0 | tick 0 | (0, 1) from tick 1 | 1 | 0 | 4 | 0 |

The opposite chi has the same dots, opposite bits and opposite level. Running shares: (1, 0) before any tick; a_1 stays at
(1, 0) for two ticks (its first dot is the third tick), theta is at (0, 1) after one tick. They equal the class values exactly at
t = 15, 30, 45, ... (a_1 and theta carry half their dots in each half day) and between whole days deviate by at most about
0.062/d in day d (a_1), 0.060/d (theta); u2 never deviates. Level: -f d after d days, exactly, for 1000 days. Nothing is created:
one chi, one frame's worth of level a day, for ever.

### PLAY B: all 240 at once (counted side; added: all 240 are there from the first tick)

| quantity | value |
|---|---|
| chi with a dot on tick t | 114 on every tick (57 up, 57 down, 2 of size two) |
| world's cumulative shares | (1, 0) at t = 0; (21/40, 19/40) at every t >= 1 |
| ticks to half the final omega | 1 (a step: neither logistic nor exponential) |
| through the wall, t >= 1 | u = -1/20, N = 21/19, ruler 361/400, own time 21/40 a tick, T/T_final = 1 |
| H, (dH/dtau)/H^2 | 0 and undefined, in all four time readings: there is no history |
| (a) share lit at least once after t = 1..7 ticks | 19/40, 7/10, 5/6, 11/12, 29/30, 119/120, 1 |
| (b) mean over chi of own ruler (2 omega_r)^2 | 19/10 (t = 1), 1.45, 1.256, 1.084 (t = 5), 0.974 (10), 281/300 (30): falls monotonically |

The two requirements. The world's own reading has no expansion, so it does WORSE than the logistic (which has a history with the
wrong sign of D). The secondary readings, as a guide only (7 and 30 whole-number points): (a) as a scale factor decelerates at once
and for ever (D = -1.4, -2.6, -4.6, ... in ticks; k = 2.06 between the first two intervals, then 3.5, 6.1, ...: it passes 2 and runs
away; in own time and event time D turns positive only because those clocks stop as alpha -> 0); it saturates after 7 ticks and
never accelerates. (b) CONTRACTS (H < 0): by T ~ 1/ruler it starts at T/T_final = 0.49 and warms up. Neither gives a hot start
that cools, H ~ T^2 over a range, or deceleration followed by acceleration.

### PLAY C: the tick carried to E12 (and E11, E10) by node 9's full reflection: the RAW description (ticks, links)

Order as applied: (4, 2, 3, 5, 1, 6, 7, 8, 9, ..., n) (the standard tick with node 9 in the place of node 0); the literal order
1, 2, ..., n has the same characteristic polynomial.

| | E10 (1 + 1) | E11 (2 + 1) | E12 (3 + 1) |
|---|---|---|---|
| characteristic polynomial | Lehmer's x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1 | (x + 1)(x^10 - x^7 - x^5 - x^3 + 1) | (x^2 + x + 1)(x^10 - x^8 - x^5 - x^2 + 1) |
| rho | 1.1762808183 | 1.2303914344 | 1.2612309611 |
| ln rho (growth of ln size a tick) | 0.162358 | 0.207332 | 0.232088 |
| settled speed relative to w (all 240) | 0.081001 | 0.119065 | 0.148356 |
| its rapidity | 0.081179 | 0.119632 | 0.149459 |
| growth within 1 per cent of ln rho from tick | 54 | 31 | 33 |
| (root, tick) pairs wholly on the links | 14 | 32 | 52 |
| last tick on which some E8 part is still a root | 24 | 15 | 15 |
| ticks to size 10^61 (rho alone) | 882 (865.1) | 688 (677.5) | 613 (605.2) |
| ticks per doubling | 4.269 | 3.343 | 2.987 |

- Exact: E12 = E8 + complement; <E8 part>^2 = 2 - <link part>^2 >= 0, so a link part is never space-like except with norm exactly 2,
  and then the E8 part is zero. At E12 that happens on 52 (root, tick) pairs, ticks 2 to 8: the chi is for that tick one of the 12
  roots n_i - n_j of the links' own A3.
- The first dot is a hop: after the tick that reads it the link part is -g n_4 (null: speed 1); kinds of the 240 link parts at
  t = 1: 126 zero, 114 null; t = 4: 20 zero, 80 null, 128 time-like, 12 space-like; t = 15: 12 null, 228 time-like; t >= 30: all time-like.
- Path of a_1 in the links: (0,0,0,0), (0,0,0,0), (0,0,0,-1), (0,0,-1,0), (0,-1,0,0), (-1,0,0,-1), (0,0,-1,0), (0,-1,0,-1),
  (-1,0,-1,-1), (0,-1,-1,-1), (-1,-1,-1,-2), ..., t = 30: (-79,-100,-126,-159), t = 600: about -(2.2, 2.8, 3.6, 4.5) x 10^59 with
  ratios rho to 16 digits. Speed: 1 (null hops), 0.577, 0.333, 0.2, ..., 0.148356. Its time is NEGATIVE (as for theta and u2).
- 'Rapidity gained per tick': the path's rapidity relative to w does not grow; it settles at 0.149459. What grows by
  ln rho = 0.232088 a tick is ln(size). The boost of rapidity ln rho is in the plane of the two null eigenvectors, half in E8.
- The cloud of 240 at t = 30, 60, 120, 300, 600: size 10^2.26, 10^5.28, 10^11.33, 10^29.47, 10^59.71; second moments
  (1, 4e-5, 1e-5) at t = 30, (1, 3e-11, 3e-11) at 60, (1, 1e-16, 0) after: ONE LINE, direction cosines (0.887, 0.450, 0.103): not
  a cube axis, not a body diagonal; 120 forward and 120 backward in time; |x|/max from 0.0116 to 1 (quartiles 0.164, 0.342, 0.532):
  not a shell; amplitudes |x| rho^-t from 0.0020 to 0.1725, 120 distinct values. Speeds: 0.134 to 0.161 at t = 30, equal to 9 digits
  by t = 120; correlation of distance with speed about 0.1 and then undefined: no Hubble law in 'speed relative to w'. What is
  exact: v(t + 1) = W v(t) and nothing more; 'every coordinate scales by rho' holds only in the limit, and then d|x|/dt = ln rho |x| trivially.
- E11: a line in the plane (cosines 0.835, 0.551); E10: the line.
- The first day is not exponential: growth of ln(size) per tick at E12, t = 1..20: -0.04, -0.16, 0, 0, 0, 0, 0.20, 0.26, 0, 0, 0,
  0.28, 0.44, 0.28, 0.29, 0.20, 0.18, 0.18, 0.20, 0.25 (the size stays near 1 for 11 ticks: hops among the links); D in tick time is
  -0.04 at t = 30, -1e-5 at 60, 6e-11 at 120: de Sitter-like from about day one on, at a constant rate, for ever.
- 10^61 (the observable universe in Planck lengths, from memory, a GUIDE): 613 ticks = 20.4 days at E12 = 202.6 doublings, beside
  our old guess 'some hundreds of doublings' (a guide; a doubling takes 2.99 ticks, not a layer).

### PLAY C': both together (first pass, before the ruling)

- What is done: under W_12 the E8 part stops being a root (above), and what node 9 adds on a tick is no longer a bit: for a_1 it
  reads 0, 1, 0, 0, 1, -1, 1, 1, 0, 2, 1, 1, 2, 2, 3, 4, 5, 6, 7, 10, ... and agrees with the stack's own rule (-g_(t+1)) only up to
  the first dot (over the 240: for 1 tick x 114, 2 x 54, 3 x 32, 4 x 20, 5 x 12, 6 x 6, 7 x 2: exactly the first-dot histogram). So the
  events are taken strictly from the counted side: the chi's own thirty bits (Play A).
- Re-timing is linear on whole days, so the law keeps its form (exponential, D = 0); only the rate changes, and it differs by class:

| class (E, Q) x count | per event ln rho/omega | per own time ln rho/alpha | per unit of event time (d tau = N dt) |
|---|---|---|---|
| (0, 30) x 2 | 0.2321 | infinite (no own time) | infinite |
| (10, 20) x 6 | 0.3481 | 0.6963 | 0.4642 |
| (14, 16) x 60 | 0.4352 | 0.4973 | 0.2652 |
| (15, 15) x 52 | 0.4642 | 0.4642 | 0.2321 |
| (16, 14) x 60 | 0.4973 | 0.4352 | 0.2031 |
| (18, 12) x 50 | 0.5802 | 0.3868 | 0.1547 |
| (24, 6) x 10 | 1.1604 | 0.2901 | 0.0580 |
| the world (21/40, 19/40) | 0.4886 | 0.4421 | 0.2100 |

  605 ticks are 287 world events or 318 ticks of world own time. Inside a day the growth per event ripples with the gaps between
  dots (a_1: 0.23, 0.46, 0.23, 0.23, 0.46, 0.23, 1.62 over its run of seven empty ticks). In own time the 240 no longer scale together.

### PLAY D: a tower at every pixel (out_play_d.txt)

1. Exact: with delta = a_9 + theta (a change of basis of determinant 1) E12's Gram is Cartan(E8) + Gram(M), off-diagonal block
   zero; det M = -3 = det E12; the four null links are a basis of M. 'A state of E8 above every point of the 3 + 1 lattice' IS E12's lattice.
2. A pair (a, x) is a root when <a, a> + <x, x> = 2. Root states above a pixel of interval q: q >= 4: 0; q = 2: 1 (tower empty);
   q = 0: 240; q = -2: 2160; -4: 6720; -6: 17520; -8: 30240; -10: 60480; -12: 82560 (240 sigma_3, counted exactly in the D8+ model).
   In the box |c_j| <= 2 (625 pixels): 84 at q = 2, 57 null, 164 time-like, 320 space-like with q >= 4 (empty).
3. s_9 (a, x) = (a + p theta, x + p n_1), p = m - g, g = <a, theta>, m = <x, delta> = c_2 + c_3 + c_4: on 240 roots x 6 pixels.
   At m = 0: a -> s_theta a and a hop of -g along n_1; an empty tick leaves the chi. At m != 0 the pixel adds m steps and m theta:
   the tower part's norm becomes 2 + 2 m^2 - 2 m g (exact, 240 x 7).
4. W_12 = T H L exactly (240 roots x 40 ticks): L the tower's loop up through the eight nodes, H the hop along n_1, T the turn
   (link 1's content to 4, 4 to 3, 3 to 2, 2 to 1). The hop is along n_1 on every tick; it is the content that visits all four
   links over four ticks. While nothing sits on links 2, 3, 4 the hop is minus the tower's dot; afterwards earlier hops feed back through m.
5. Two pixels, same chi, x = 0 and x = n_i: both roots; their mutual product is 2 on every tick (the tick is an isometry), but its
   split runs away: (tower, space-time) = (2, 0), (2, 0), (1, 1), (0, 2), (-1, 3), ..., (-173188, 173190) at t = 30. Their separation
   is W^t (0, n_i) whatever the chi: (1,0,0,0), (0,0,0,1), (0,0,1,1), (0,1,1,1), (1,1,1,1) x 4 ticks, (1,1,1,2), ..., (166, 209, 264, 334)
   at t = 30: time-like, growing as rho^t for all four links (amplitudes 0.316, 0.350, 0.377, 0.398). The map of pixels after t ticks,
   P_t: P_1 has determinant -1; P_2, P_3 are singular; P_4 is the table of all ones: after four ticks EVERY pixel offset x has link
   part (sum of its c) x w: on the time axis; P_8 singular; then det -4 (t = 12), -16 (t = 30), with singular values
   (1, 8e-4, 5e-4, 2e-5) at t = 30. A 5 x 5 x 5 block (same chi a_1 at each; 19 of the 125 pixels are null) after 30 ticks: still the
   affine image of the block, all 125 distinct, but flattened onto the one line; all 124 displaced pixels time-like from the centre
   (before: 40 time-like, 18 null, 66 space-like); the tower parts of neighbours differ by vectors of norm about 10^6.
6. What is exact: E12's lattice is a tower state over every pixel of a 3 + 1 lattice, and which states are roots is fixed by the
   pixel's interval from the origin; node 9 is the hop and nodes 10, 11, 12 the turn of the links. What the continued tick does to
   neighbours: it does not keep them neighbours. It is not a translation-invariant step on the pixels (the hop depends on the
   pixel through m), it sends space-like and null separations to time-like ones within four ticks, and then stretches everything
   along one line. A lattice of towers that stays a lattice needs a different step (one that commutes with the pixels' translations).

## Failed predictions

- C7: 'the E8 part is a root only up to the tick of the first dot'. No: it stays a root for up to 15 more ticks (E12, E11; 24 at E10)
  while the link part hops as a null vector; only 50 of 240 leave at once.
- C5: 613 ticks at E12 against '600 to 612' (the largest amplitude is 0.17, which costs 8 ticks); E10: 882 against 865 +- 10. E11's 688 held.
- C6: within 1 per cent from tick 33 (E12), 31 (E11), 54 (E10), against 'by tick 30'.
- Not predicted: the 52 pairs where the chi is wholly on the links (C1 allowed them, I expected none); the shares exact at half
  days for a_1 and theta; P_4 = all ones and the singular P_2, P_3, P_8 (D5 expected a smooth flattening and non-zero determinants).
- Held: A1, B1 (the step; 114 on every tick), B2 (the fall 19/10 -> 281/300), C1 to C4, C', D1 to D4, D5's constant product,
  chi-independence and rho^t for every link.

## Slips

- A first comparison of 'what s_9 adds' with the bits g_t was misaligned by one tick and a sign (the stack reads -g_(t+1):
  tick.stack_level_after's note); corrected before these notes; a patch that silently did not apply was caught and re-applied.
- 'the 13 null ones' in the block was my guess in a printed line; counted: 19; the line was corrected.
- In Play B's small-number table the columns D and k for reading (b) are identical across the four time readings because omega is
  constant there (a constant rescaling of time); they are one result, not four.

## Limits

- One order of the reflections (the standard tick's, extended); other orders are conjugate, their transients will differ.
- The 240 lifts start with zero link part: one pixel. Play D shows a second pixel is not carried rigidly.
- The frame w (the sum of the links) and 'space perpendicular to w' are a convention (CRY-1206); sizes are in the form's unit
  (a link's space length is sqrt(3)/2); 10^61 is from memory, a guide.
- The 24 link-permuted copies (CRY-1206: their space parts cancel) were not played; nor the parabolic products.
- T ~ 1/ruler, the four time readings and 'the scale factor is the ruler' are CRY-1570's readings, assumed; no radiation or matter content anywhere.
- Nothing here is in Lean.

## What looks like our universe, and what does not

Looks like: after about one day the size grows exponentially at a constant rate (D = 0: like a de Sitter phase only); 10^61 is
reached in 20 days, about 203 doublings; a dot is a hop at the speed of light along a link; a body's link part is time-like.
Does not: the cloud is one line, not the same in all directions and not a shell; half of it runs backward in time; one common
speed and no Hubble law; no hot start and no cooling on the counted side's own reading (the ruler is constant from tick 1); never
a deceleration, never H ~ T^2; nothing is created (240 chi for ever, or one); the growth is put in by continuing the tick above the stack.

## PLAY C' AS THE MAIN PLAY (our ruling, relayed while the run was going). Predicted BEFORE play_c_map.py was written:

Two ways of carrying a tick through the wall are played, kept apart:
- (S) dots only: the tower runs its own tick on E8 (the chi stays a root; its dots are whole numbers, the same tick for every
  pixel); at the wall a dot hops the chi -g steps along link 1 and an empty tick is rest; then the links turn. The pixel never
  acts back on the tower.
- (F) the full reflection of node 9, c = <x, delta> - <a, theta>: the pixel acts back on the tower through m = <x, delta>
  (this is W_12 = turn . hop . loop of Play D; the tower's state then leaves the roots; that step is still 'a tick above the
  stack' in the old sense and is labelled so).
Both are then read through the map: observer's time in events n = Q(t) (and own time E(t) = alpha t = N n), lengths with the ruler
(2 omega)^2 from the chi's own running shares, light's speed N/psi^2 links a tick.
- M1 (by hand). (S) has NO expansion: over 60 ticks (4 and 30) the hops add to a fixed drift, so every chi moves at constant
  velocity: link content (A, B, A, B) per 60 ticks with A, B minus the sums of its dots on alternate ticks, A + B = -f twice over:
  so the time drift is the day sum, and the space drift is along ONE axis only, speed |A - B|/(sqrt 3 |A + B|) relative to w.
  The 28 chi with f = 0 do not advance in time. (guess) a minority are faster than 1 (space-like drift).
- M2. (F) read through the map keeps the exponential law (D = 0); rates ln rho/omega per event; the ruler rescales each chi by its
  class's (2 omega)^2 (0.16 to 4), so the line stays a line but its order changes. With one clock for all (the world's events) one
  Hubble-like rate 0.4886; with each chi's own events seven rates.
- M3 (guess). In (F) the chi's links per tick, ln rho |x|, pass light's N/psi^2 within the first two days for all but a few; in (S)
  every chi with alpha > 0 stays below light's N/psi^2.

## THE MAIN PLAY: results (out_play_c_map.txt)

### (S) only the dot crosses the wall (the tower keeps its own tick; the chi stays a root)

Exact: the hop on tick t is the tower's own dot g_(t+1) along link 1 (240 x 120 ticks); the four link contents add to minus the
level on the stack (n_1 = -delta); then the links turn. So without the turn everything sits on link 1 and is the stack's level.
With the turn the displacement over 60 ticks (4 and 30) is the same every 60 ticks: UNIFORM MOTION, no expansion. Its link content
is (A, B, A, B) with A, B the sums of the day's bits on even and on odd ticks, A + B = f: time advanced per 60 ticks = sqrt(3) f,
space = |A - B| along ONE axis.

| class (E, Q) | f | chi | time per 60 ticks | space per 60 ticks | kind of drift | chi's links a tick | light's N/psi^2 |
|---|---|---|---|---|---|---|---|
| (16, 14) | +-2 | 60 | +-3.46 | 0 | time-like, at rest in space | 0 | 1.312 |
| (18, 12) | +-4 | 30 | +-6.93 | 0 | time-like, at rest in space | 0 | 2.344 |
| (24, 6) | +-6 | 10 | +-10.39 | 0 | time-like, at rest in space | 0 | 25 |
| (14, 16) | +-1 | 60 | +-1.73 | 15 | space-like (8.66 relative to w) | 0.25 | 0.769 |
| (15, 15) | +-3, +-5 | 52 | +-5.20, +-8.66 | 15 | space-like (2.89, 1.73 relative to w) | 0.25 | 1 |
| (0, 30) | 0 | 2 | 0 | 30 | space-like, no time | 0.5 | 0 |
| (18, 12), (10, 20) | 0 | 26 | 0 | 0 | no drift at all | 0 | 2.344, 0.281 |

100 chi are bodies at rest advancing in time (forward for f > 0, backward for f < 0); 114 move along one axis with a drift that is
space-like for E12's form (faster than 1 relative to w) yet slower than light's N/psi^2 in links a tick (0.25 against 0.77 and 1;
ratio 0.33 and 0.25, the same number raw and mapped); 26 do not move. The cloud: 21 distinct positions at whole 60 ticks, on one
axis, size 30 at t = 60, 300 at t = 600: linear. Through the map: ruled space per event 0.533 (class (14, 16)), 0.5 ((15, 15)),
2 ((0, 30)); per own time 0.610, 0.5, none. The two notions of light's speed disagree here (null for E12's form against N/psi^2).
A lead, not followed: A and B are the sums CRY-1559 writes the charge with (Q = -(2 S_even + 3 S_odd)/15).

### (F) node 9's full reflection: through the map

| | raw (ticks, links) | through the map (events / own time, ruled lengths) |
|---|---|---|
| law after day one | ln(size) + 0.232088 a tick | + 0.48861 per world event, + 0.44207 per tick of world own time; D = 0 in each |
| per chi's own clock | the same for all | 0.232 to 1.160 per own event; 0.290 to 0.696 (and infinite) per own time: seven rates |
| lengths | links | each chi times its class's (2 omega)^2 (0.16 to 4): ln(size) + 0.4265; the largest chi changes class ((24, 6) raw, (0, 30) mapped) |
| 10^61 | 613 ticks | 611 ticks = 290 world events = 321 ticks of world own time |
| shape | one line, 120 / 120 | the same line (the ruler rescales along it) |
| Hubble-like relation | exact only in the limit: d|x|/dt = ln rho |x| | one rate with one clock for all; seven with own clocks |
| against light | 0.148356 relative to w (time-like) | links a tick pass light's N/psi^2 from tick 12 to 33; 'Hubble radius' 5.28 links = 4.76 ruled |

What the map changes: the unit of time and a fixed factor on each chi's length. What it does not change: the law (exponential at
a constant rate, no deceleration), the line, the two signs of time. The first day is not steady in either description.

Predictions of this part: M1's 'a minority faster than 1' FAILED (112 of 212 that advance in time; 114 of 240 drifts are
space-like); my first sign for the hop (-g) was wrong (it is +g_(t+1) along n_1; checks printed False, then corrected); M1's
uniform motion, one axis, (A, B, A, B); M2; M3 held.
