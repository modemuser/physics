# run2148: question 6 (CRY-1823): observer against machine on the plate; the order of events (7 Dec)

Plan: `notes/PLATE-PLAN.md`, the question marks, row 6. Plate dynamics: the dots-only hop of run 2139
(`sims/run2139/hop_paths.npz`), extended here to t in [-900, 1100] by the rule and its inverse. 1 + 1 dimensions: the
machine tick t and the one drifting space axis y. Written only inside `sims/run2148`. Words: chronon (one root index),
sigma = <a, u2>, u2 = (1,2,2,3,2,2,1,1); lattice time T (links forward minus back); y2 = 2y (an integer).

## Searched first
- `registry.py find` / `seen.py`: "relativity of simultaneity", "Einstein synchronisation" -> CRY-1374 only (and run
  2140's table citing it); "radar coordinates", "order of events observer", "proper time lattice time dilation" -> 0
  records, 0 lines; "radar" -> STA-010 (Bondi's radar factor alpha/omega), CRY-1426, CRY-1563 (a radar exchange between
  places on the gravity side); "time dilation" -> old map HL-52 (Lean: a boost on (T, x) keeps E12's form with time
  dilation; that is a boost on (lattice time, space) at link speed sqrt3/2, not on (tick, space)).
- CRY-1374 (by hand, rung 'Lorentz to fourth order'): machine simultaneity is the one tick t; for a walker of rapidity
  phi the observer's slice is t' = t cosh phi - (n.x) sinh phi. Its own open note: "Not shown: a tick-by-tick relativity
  of simultaneity on single events; that the observer's synchronisation is the walk's own".
- CRY-1426 (computed, batch22): radar times from reflections on the 1D walk and the BCC Strang walk, v = 0.5:
  t_e = v x_e / c_sig^2 (5, 10, 20), wave packets with dispersion; boosts add as velocity labels.
- Run 1679 / CRY-655 (two times): the tick t and lattice time T are different coordinates; E12's form
  Q_E = |x|^2 - (3/4) T^2 lives on (T, x); the walk's light goes at 1/2 with T = 0.
- CRY-1812, CRY-1814 (runs 2139, 2141): y(a0, t) = -(t/4) sigma + c(t mod 60), five velocity classes, T by 2f a 60 ticks.
- CRY-1823: the open question; this run is its first probe.

## Tested
(A) radar coordinates of events (t, y) for observers = chronons of the 126 roots with sigma = 0 and the 112 with
sigma = +-1 (each started at y = 0 at t = 0), signal = the roots +-u2. Ideal (lines y = v t, fractions) and true
(the worldlines with their wobble, integers). (B) the order of pairs of events. (C) Lorentz. (D) lattice time against
speed. (E) what an observer keeps.
True radar, defined on the lattice (y2 units, light |dy2| = dt):

    t1 = the last tick t with  t + |y2_E - y2_O(t)| <= t_E      (light released then does not arrive late)
    t2 = the first tick t with t - |y2_E - y2_O(t)| >= t_E      (E's light has arrived)
    tau = (t1 + t2)/2,   rho = +-(t2 - t1)/4 pixels  (c = 1/2)

Alternates (first tick not early; last tick not late) give the bracket reported as the uncertainty.

## Predicted
`predictions_before_run.md` (written before run.py; it says what had been seen in a loading check). The coordinator's,
verbatim: "Observers riding sigma = 0 and sigma = +-1, using +-u2 as light, disagree on the order of events that light
cannot connect, while the machine's order is fixed. Their coordinates obey Lorentz in one space direction with
beta = 1/2, up to the bounded wobble of 3/2 pixels. The lattice's own time does not dilate by Lorentz's factor: the
rates are f/30 a tick with f even at rest and odd when moving, and no pair of them has the ratio
sqrt(1 - beta^2) = 0.866." Mine: nine points in that file.

## Runtime
`run.py`, 47 s, one round. `dashboard.html` (self-refreshing while running), `progress.json`, `run.out`, `results.json`.

## Results
Kinds: [exact] integers or fractions, all cases enumerated; [computed]; [by hand]; [textbook]; [reading].

### Light [exact]
W u2 = -u2, so one chronon is in root +u2 and -u2 on alternate ticks; the chronon in root (-1)^t0 (+-u2) at tick t0 has

    y(t) = y_0 -+ (t - t_0)/2      exactly, for each of 60 release phases and 240 ticks,

both directions at every tick. NO wobble along y: light's wobble (period 4) is in x and z only; its lattice time is
0 at every second tick and -+1 between (f = 0: no advance). So the signal is an exact straight line in (t, y).

### Observers [exact]
None of the 238 is ever a straight line: the 126 + 56 + 56 worldlines y(t) are all different; the step dy2 per tick is
0 (53 %), +-1 (46 %: for one tick the observer goes at light's speed) or +-2 (60 observers, about twice in 60 ticks: twice
light's speed for one tick). Wobble |c| <= 3/2 (rest), 5/4 (moving).

### (A), (C) ideal [exact, fractions; textbook kinematics of straight lines and one signal speed, not a discovery]

    t1 = (s c t - y)/(s c - v),   t2 = (s c t + y)/(s c + v),   s = sign(y - v t),  v = -sigma/4,  c = 1/2
    tau = gamma^2 (t - v y / c^2),   rho = gamma^2 (y - v t),   gamma^2 = 1/(1 - v^2/c^2) = 4/3 (movers), 1 (rest)
    c^2 tau^2 - rho^2 = gamma^2 (c^2 t^2 - y^2)

At rest tau = t, rho = y. For a mover tau = (4/3)(t + sigma y), rho = (4/3)(y + sigma t/4): this is gamma TIMES the
Lorentz transform (beta = 1/2, gamma = 2/sqrt3), because tau and rho are counted in machine ticks along the mover's
line. It is the Lorentz transform itself only if the mover's clock runs at 1/gamma = sqrt3/2 of a tick; the plate
supplies no such clock (D). Slices of simultaneity, order of events and speeds do not depend on that scale. The five
speeds (-1, -1/2, 0, 1/2, 1) c are seen by the mover of beta = 1/2 as (-1, -4/5, -1/2, 0, 1) c: the set of speeds is
not kept by the boost, so a mover that sees the other streams can tell it is not at rest on the plate.

### (A), (C) true [computed, integers; 95,025 events x 238 observers]
- Light lands on the event to the tick for 78.6 % (t1) and 78.6 % / 83.6 % (t2, rest / movers) of the cases; else it
  brackets it. Bracket (alternate minus primary definition): up to 3 ticks at rest, up to 5 for movers; 0 for 61 to
  65 %.
- Departure from the ideal, largest over all events and observers, the same in every band of distance out to 180
  pixels (not growing):

| class | max abs(tau - ideal) | max abs(rho - ideal) | with the observer's mean wobble taken off |
|---|---|---|---|
| rest | 3/2 ticks | 3/2 pixels | 3/2 ticks, 3/4 pixel |
| moving | 8/3 ticks | 5/3 pixels | 11/6 ticks, 5/6 pixel |

- Signal speed: +-1/2 in the machine's chart for both directions and whoever releases it (one pair of roots, and the
  hop reads only the root and the tick) [exact]. That it is the same both ways FOR A MOVER is the radar convention
  (in the machine's chart light closes on a mover at 1/4 one way and 3/4 the other); nothing in the plate makes it so
  beyond source-independence [by hand].

### (B) the order of events
Criterion [exact for the ideal lines]: for E1, E2 with dt = t_2 - t_1 > 0, dy = y_2 - y_1,

    tau_2 - tau_1 = dt                     at rest: always the machine's order
    tau_2 - tau_1 = (4/3)(dt + sigma dy)   moving: reversed iff sigma dy < -dt, simultaneous on dy = -sigma dt.

Reversal needs |dy| > dt = 2 c dt (it is |dy| > (c^2/|v|) dt). Light can connect iff |dy| <= c dt = dt/2. So the pairs
with c dt < |dy| <= 2 c dt cannot be joined by light and yet NO plate observer reverses them: there are only the
speeds 0 and +-c/2. Pairs simultaneous for the machine (dt = 0) are ordered by dy, oppositely by the two movers.

Counts, true radar in machine ticks [computed]: 60 first events, dt = 0..120, dy2 = -240..240; entries are (pairs) x
(observers of the class); "rev" = E2 before E1.

| kind of pair (pairs) | rest x126: later / tie / rev | sigma = +1 x56 | sigma = -1 x56 |
|---|---|---|---|
| light can connect, abs(dy) <= c dt (878,400) | 110,678,092 / 308 / **0** | 49,190,331 / 69 / **0** | 49,190,326 / 74 / **0** |
| c dt < abs(dy) < 2c dt (856,800) | 107,956,658 / 96 / 46 | 47,892,363 / 57,468 / 30,969 | 47,925,452 / 39,301 / 16,047 |
| abs(dy) = 2c dt (14,400) | 1,812,488 / 1,426 / 486 | 637,389 / 89,193 / 79,818 | 669,674 / 80,987 / 55,739 |
| abs(dy) > 2c dt (1,713,600) | 215,478,998 / 325,754 / 108,848 | 48,138,843 / 188,560 / 47,634,197 | 48,181,101 / 213,844 / 47,566,655 |
| dt = 0 (28,800) | 1,121,642 / 1,385,516 / 1,121,642 | 804,247 / 3,892 / 804,661 | 804,785 / 3,947 / 804,068 |

Ideal: light-connectable and middle band all "later" for everyone; abs(dy) > 2c dt: rest all later, each mover exactly
half reversed (47,980,800); dt = 0: rest all ties, movers half and half.
- **Light-connectable pairs: the machine's order is never contradicted, by any of the 238 observers** (0 of
  209,059,200; 451 ties). [computed; and by hand it cannot be: if abs(dy2) <= dt then t + abs(y2_E2 - Y(t)) - t_E2 <=
  t + abs(y2_E1 - Y(t)) - t_E1 for every t by the triangle inequality, so t1 and t2 are both non-decreasing, for ANY
  worldline.]
- Pairs beyond 2c dt: some mover reverses 1,713,014 of 1,713,600; for 1,678,820 of them every resting observer keeps
  the machine's order while a mover reverses it.
- The wobble's share: every true/ideal difference of sign has abs(dt + sigma dy) <= 5/2 (movers), dt <= 2 ticks (rest).
  So resting observers reverse only pairs at most 2 ticks apart, and the reversals in the middle band (11,956 pairs by
  some mover, 38 by some rester) all sit within 5/2 of a slice.

### (D) lattice time against speed [exact]
Rate of T: f/30 a tick (2f per 60 ticks); speed abs(sigma)/4 a tick = abs(sigma)/2 of light.

| abs(sigma) | speed/c | abs(f) : roots | count class (E, Q) |
|---|---|---|---|
| 0 | 0 | 0: 26, 2: 60, 4: 30, 6: 10 | (10,20): f 0 x6; (16,14): 2 x60; (18,12): 0 x20, 4 x30; (24,6): 6 x10 |
| 1 | 1/2 | 1: 60, 3: 40, 5: 12 | (14,16): 1 x60; (15,15): 3 x40, 5 x12 |
| 2 | 1 | 0: 2 | (0,30) |

- Light: T returns to 0 every second tick, f = 0: T for light is exactly 0 (no advance).
- A W-ring has one f and one abs(sigma) (W only changes sigma's sign): 0 of 23 rings have both resting and moving
  members. Kinds (old labels) do have both, with several f each (in `results.json`): e.g. e: rest 4, 6, moving 3, 5;
  u: rest 0, 2, 4, 6, moving 1, 3, 5; gluons (6) all at rest; the two W bosons both moving (f = 3); the two light
  roots are labelled Higgs_10_6.
- Ratios f_moving / f_rest: 1/6, 1/4, 1/2, 3/4, 5/6, 5/4, 3/2, 5/2. **sqrt3/2 = 0.8660 does not appear** and cannot:
  f_m^2/f_r^2 = 3/4 has no solution in integers. Nearest 5/6 = 0.8333 (3.8 % off; in kinds u, e, -u, -e,
  other_triplet). No one m per ring (no ring has both), per kind or per count class.
- Invariant: on 60 ticks E12's form is Q_E = y^2 - (3/4) T^2 = 225 sigma^2 - 3 f^2: -3f^2 at rest, 222, 198, 150 moving,
  900 light. k (2f)^2 - y^2 equal for a mover and a rester needs k = 225 / (4 (f_m^2 - f_r^2)): 225/4, 25/4, 9/4, 45/4,
  75/28, 25/4 for the pairs with f_m > f_r, none otherwise: no one k.
- T is not a clock tick by tick: its increments are the bits (0, +-1, +-2); over a day T is monotone for 10 of 240
  roots (ten resting ones); one value of T is held on 5 to 48 of 60 ticks; abs(T - f t/30) <= 1.97. The 26
  resting roots with f = 0 (and light) have no advancing lattice time.
- Radar read in lattice time (tau_T = (T_O(t1) + T_O(t2))/2, oriented by the sign of f; the 212 observers with
  f != 0): light-connectable pairs ARE reversed: 31,044 (rest), 37,094 and 37,392 (movers) cases, all with dt <= 47
  ticks; ties 181,208 / 246,876 / 250,203. [computed]

### (E) what "not reversible in observer space" can mean here [exact statements only]
The machine's step (x, a) -> (x + g(a) n_j, W a) is a bijection with an exact inverse (used here to run every
worldline back to t = -900). What an observer's radar keeps is less: (1) a reading is (t1, t2); the event's root (240
values), its x, z and its lattice time T never enter, and +-u2 light moves along y only, so events off the observer's
y-line are not reached at all. (2) Even in (t, y) the true map event -> (t1, t2) is injective for none of the 238
observers: up to 32,248 of 95,025 events (rest) or 9,389 (movers) share a reading with another, at most 2 (rest) or
3 (movers) events to a reading; the ideal map is a bijection. (3) An observer who has only its lattice time for a
clock reads a many-to-one function of the tick (above) and can get the order of light-connectable events wrong within
47 ticks; 26 observers have no clock. (4) The absolute tick is not in a radar reading; the machine's rest (sigma = 0)
is not visible to radar alone but is visible to anyone who sees the other streams (the set of speeds is not
boost-invariant). (5) The dropped axis of the layout (CRY-1814) stays lost: nothing here touches it.

## The coordinator's predictions
1. "disagree on the order of events that light cannot connect, while the machine's order is fixed": **held in part.**
   Disagreement only for abs(dy) > 2c dt (and dt = 0), by the mover with sigma dy < -dt; the band c dt < abs(dy) <= 2c dt
   is not reversed by any plate observer except within the wobble (5/2 of a slice).
2. "obey Lorentz ... beta = 1/2, up to the bounded wobble of 3/2 pixels": **held in part.** Slices and speeds are
   Lorentz's with beta = 1/2; the coordinates are gamma times Lorentz's in machine ticks (interval scaled by 4/3). The
   departure is bounded and does not grow: 3/2 pixels and 3/2 ticks at rest, 5/3 pixels and 8/3 ticks for movers
   (slightly over 3/2).
3. "the lattice's own time does not dilate by Lorentz's factor ... no pair has the ratio 0.866": **held.**

## Failed predictions (mine)
- 9: I wrote "collisions of a few events"; it is up to a third of all events for a resting observer (two events to a
  reading): understated.
- 5: held, but my bounds were loose (4.5 ticks, 2.5 pixels guessed; 8/3 and 5/3 found).
- 1, 2, 3, 4, 6, 7, 8 held. Not predicted: the count class (E, Q) fixes abs(sigma) and almost fixes abs(f); every
  observer goes at light's speed on some tick; 60 at twice light's speed for a tick.

## Slips
- A first loading check multiplied by the transposed link table (an error message, nothing computed from it).
- That loading check showed light's y to be wobble-free before I wrote predictions; said in the predictions file.
- rho's sign near the observer's own line is ambiguous within the wobble; the rho departure is reported for events
  more than 3 pixels from the line (tau for all events).
- The count "true against ideal mismatches" in results.json includes ideal ties (the whole dt = 0 row at rest).

## Limits
- "Releasing" and "receiving" light are put in: under the dots-only hop chronons never act on each other, so radar is
  a bookkeeping over free streams (CRY-1812's limit). The observer is assumed to count machine ticks.
- 1 + 1 only: coincidence in x and z (light's period-4 wobble, the observers' period-60 motion there) is not required.
- Each observer starts at y = 0 at t = 0 in its starting root (one phase of the day); 60 first events; dt <= 120.
- Three observer speeds only, so the criterion cannot be tested between c/2 and c.
- No Lean; the ideal part is textbook special relativity.

## What is new relative to which record
- CRY-1374 named as not shown "a tick-by-tick relativity of simultaneity on single events": here it is done on single
  events with integer worldlines, and with the plate's own roots as observers and as light, not the walk's wave
  packets (CRY-1426). New: the exact criterion sigma dy < -dt and the band no plate observer reverses; zero
  contradictions on light-connectable pairs with the triangle-inequality reason; the bounded departure 3/2, 8/3, 5/3.
- Relative to CRY-1812/1814: light's y-line has no wobble; every observer touches light's speed; the radar chart is
  gamma times Lorentz; the speed set is not boost-invariant.
- Relative to run 1679 / CRY-655 (two times): lattice time against the speed along the plate's axis: rates f/30 with
  f even at rest, odd moving, 0 for light; no sqrt3/2; T fails as a tick-by-tick clock (monotone for 10 roots).
- Reproduced: CRY-1374's tilt of the slice (t' ~ t + sigma y), CRY-1814's five classes and closed form, CRY-1812's
  inverse step.

## Reading (not a result)
On this plate the observers' simultaneity differs while the machine's order is one, and causal order is safe; but the
plate's lattice time does not behave as Lorentz's proper time, so the chart is Lorentz's only up to each observer's
clock scale.
