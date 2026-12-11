# Run 1155: what sets h: a closed world filled by matter alone



## By hand, before the run
Counts tau, eta in a cell, budget B = tau + eta alike in every cell, h = (d eta/dt)/tau alike in every cell.
The energy equation (RicciSharesTime.einstein_00_time, any counts): (eta/tau)^2 G_00 = 12 h^2 - lap(eta)/(4 eta^5).
 - If space itself marks (runs 1153, 1154): bits obey the plain rule, the left side is 12 h^2 in every cell, a
   density alike everywhere. Then h is whatever that fluid's own law makes it. A fixed h is a cosmological
   constant. Nothing in ticks and bits sets it.
 - If the world is closed on itself and holds matter and NOTHING ELSE: in an empty cell the left side must be
   zero, lap(eta) = 48 eta^5 h^2; second differences add to nothing over a closed world; so
        h^2 x 48 x (sum of eta^5 over the empty cells) = S,   S = what the matter puts in
   (ClosedWorld.rate_second_order). Nothing is free: the matter sets h.
 - With matter that marks only the ticks that were there (run 1154), S = S0/B. Far from matter eta = B/2, so
        h^2 = (2/3) S0 / (cells x B^6),     h = c / B^3.
   Then d(B^3)/dt = 3 B^2 (h B) = 3c: B^3 grows evenly, and a = B^2 goes as t^(2/3): Einstein's universe of dust.
   (In his letters: 3 H^2 = 8 pi M/(V a^3), with H = 2h.)

Setup: 20^3, the cells with all coordinates even (1000 cells), second difference lap = avg(avg(.)) - 1.
Five masses, S0_i between 0.01 and 0.03 (total 0.1). At a given budget B: find eta with mean B/2, lap(eta) =
48 eta^5 h^2 in empty cells, lap(eta) = 48 eta^5 h^2 - S0_i/B at the masses, h^2 from the sum. Then step the
budget, B <- B (1 + h), 3000 steps from B = 1.

## Predictions
D1. The state exists: the iteration settles (residual below 1e-12), and the sum holds to rounding.
D2. h^2 is below the even-world figure (2/3) S0/(cells B^6), by less than 5% (the bits pile up round the masses and
    eta^5 weighs them), and the shortfall shrinks as the world swells.
D3. B^3 grows evenly: over the 3000 steps the slope of B^3 against the step changes by less than 3%, and the
    fitted power of a = B^2 against (step + offset) is 0.667 within 0.01.

## Results (dust1155.py; ClosedWorld.dust_rate, budget_cubed)
D1. Held: the state settles in 3 to 6 rounds, residual 2e-16 to 9e-16; the sum holds by construction.
D2. Held: h^2 over the even world's figure: 0.9998 at budget 1, 1.0000 at budgets 2 and 4 (below it, and closing).
    At budget 1 the bits range from 0.4987 to 0.5379 (0.5 far from the masses).
D3. Held: slope of B^3 over the first 500 steps 2.4537e-2, over the last 500 2.4498e-2 (0.16% apart); the even
    world's 3c = 2.4495e-2. Power of a = B^2 against (step + 40.8): 0.6661. Budget 4.21 after 3000 steps.

## What it means
What sets h depends on what fills the world.
 - Space that marks (a fluid everywhere): h is that fluid's own law; a fixed h is a cosmological constant;
   nothing in ticks and bits sets it.
 - A world closed on itself with matter and nothing else: the sum sets it. Second differences add to nothing,
   the empty cells need 48 eta^5 h^2 each, the matter puts in S: h^2 = S / (48 sum eta^5). No freedom.
 - With matter that marks only the ticks that were there (run 1154), S falls as one over the budget, and the
   sum gives h = c/B^3: B^3 grows evenly, a goes as t^(2/3). That is Einstein's universe of dust, with the
   thinning of matter coming from the matter's rule and the count of cells, not put in.
So the same rule for matter that the boost asked for makes the closed-world sum the textbook universe.
Limits: the energy equation is taken from the top (the ladder's count-down), not from ticks and bits. This is a
state at each instant plus the budget's growth; it is not a step-by-step rule for the counts, and in such a
world the bits do not obey the plain rule in empty cells (their second difference is 48 eta^5 h^2), unlike the
boosted world. How the two fit, and the full equations in time for a world of matter alone, are not done.
One lattice, five masses, weak fields.
