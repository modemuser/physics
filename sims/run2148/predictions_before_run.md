# run2148: predictions, written BEFORE run.py was written or run (7 Dec)

Seen before writing these (a loading check of sims/run2139/hop_paths.npz, nothing else): sigma counts 1, 56, 126, 56, 1;
the two roots +-u2 have y = -+t/2 with NO wobble along y (their wobble, period 4, is in x and z; T alternates 0, -+1);
the wobble span of c is at most 1.25 for sigma = +-1 and 1.5 for sigma = 0.

## The coordinator's (verbatim)
"Observers riding sigma = 0 and sigma = +-1, using +-u2 as light, disagree on the order of events that light cannot
connect, while the machine's order is fixed. Their coordinates obey Lorentz in one space direction with beta = 1/2, up
to the bounded wobble of 3/2 pixels. The lattice's own time does not dilate by Lorentz's factor: the rates are f/30 a
tick with f even at rest and odd when moving, and no pair of them has the ratio sqrt(1 - beta^2) = 0.866."

## Mine (by hand)
1. Light: at every tick both directions exist (the chronon in root (-1)^t (+-u2)); a released light chronon keeps
   y = y_0 +- (t - t_0)/2 exactly, whatever the release tick. Speed does not depend on who released it.
2. Ideal radar (lines y = v t, v = -sigma/4, c = 1/2), in machine ticks along the observer's line:
   tau = gamma^2 (t - v y / c^2), rho = gamma^2 (y - v t), gamma^2 = 1/(1 - v^2/c^2) = 4/3 for the movers, 1 at rest.
   So at rest tau = t (the resting observer's order IS the machine's), and for a mover tau = (4/3)(t + sigma y).
   This is gamma times Lorentz, not Lorentz: c^2 tau^2 - rho^2 = gamma^2 (c^2 t^2 - y^2). Lorentz exactly only if the
   mover's own clock runs at sqrt3/2 of a tick. So "obey Lorentz" will hold only up to the clock's scale.
3. Order criterion (ideal): a mover reverses the machine's order of E1, E2 (dt > 0) iff sigma dy < -dt, i.e. only
   if |dy| > dt = 2 c dt. Pairs with c dt < |dy| <= 2 c dt cannot be joined by light but NO plate observer reverses
   them (only three observer speeds). So the coordinator's first sentence holds in part: disagreement only beyond
   |dy| > 2 c dt, and only by the mover of the right sign.
4. True version: with t_1 = the last tick whose light does not arrive late and t_2 = the first tick at which E's light
   has arrived, radar time is monotone along light-connectable pairs (triangle inequality), so the machine's order is
   never strictly contradicted for them; ties will occur. Resting observers: |tau - t| <= about 2 ticks, so they
   reverse only pairs with dt of a few ticks, none light-connectable.
5. Departure from the ideal: bounded, not growing with distance. Guess: movers |tau - ideal| <= 4.5 ticks,
   |rho - ideal| <= 2.5 pixels; rest |tau - t| <= 2 ticks, |rho - y| <= 2 pixels. (More than the 3/2 pixels of the
   coordinator for the movers in time, because a wobble of 5/4 is chased at relative speed 1/4.)
6. Lattice time: rates f/30 are rational, sqrt3/2 is not: no ratio equals it; nearest 5/6 = 0.8333. On a W-ring
   sigma only changes sign and f is constant, so NO ring has both resting and moving members. Kinds (old labels) will
   have both, with several f each: no one m per kind. No k makes k (2f)^2 - y^2 constant on a kind.
7. With the lattice time T_O as the observer's clock: T_O is not monotone in the tick for roots whose bits change
   sign, so (i) the reading is many-to-one in the tick and (ii) the order of light-connectable pairs CAN be
   contradicted for close pairs (dt within a day). Observers with f = 0 have no clock at all.
8. The set of speeds {0, +-1/2, +-1} c is not kept by a boost of 1/2: the mover's radar sees the others at
   {-1, -4/5, -1/2, 0, 1} c. So a mover can tell it is not at rest on the plate.
9. True radar map event -> (t_1, t_2): not injective for wobbling observers (collisions of a few events).
