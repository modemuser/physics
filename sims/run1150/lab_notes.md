# Run 1150: the oddity: matter makes heat for ever. What if the world is closed?

The oddity: with entropy the count of bits, a body at rest makes
heat steadily at a rate set by its mass and loses nothing (HeatLaws.lean).

By hand. The steady state of paper one holds the far field at a fixed level: ticks arrive from far away for ever,
bits leave. By the budget the two flows are equal and opposite (HeatLaws.one_for_one). So a body is a converter,
ticks in, bits out, and its mass is the rate at which it uses up time. That needs an endless supply from outside.
Close the world (a lattice closed on itself, nothing held): paper one's own rule, step by step,
   tau <- (1 - k) avg(tau),     eta <- avg(eta) + k avg(tau),
has no steady state but tau = 0. The free share runs down.

Setup: 20^3 cells closed on itself, mean over the eight neighbours, start alpha = omega = 1/2 everywhere. Matter:
(A) one cell with k = 0.5; (B) five cells with k between 0.2 and 0.8 scattered. 4000 steps.

## Predictions (before the run)
O1. The budget tau + eta stays the same in every cell at every step (to rounding).
O2. After a transient the total of ticks falls by the same factor every step: a rate Gamma = (heat made in a
    step) / (ticks present), constant to 1e-6. Its size: Gamma = sum of the open world's source strengths
    Q_s / (2 x number of cells), with Q_s = 2k/(1 + k(G0 - 1)), G0 = 1.3932, within 10%.
O3. In that late state the rate of swelling omega-dot/alpha is THE SAME IN EVERY CELL (to 1e-6 of itself), near
    matter and far from it: exactly the count-down's condition for the shares to change in time with no flow
    (RicciSharesTime.ricci_0i_time_zero_iff).
O4. By a cell's own clock the ruler grows at a constant rate H = 2 omega-dot/alpha = 2 Gamma (clock alpha/omega,
    ruler (2 omega)^2), until the free share is gone.
O5. The time left on a far cell's own clock, the sum of alpha/omega over all steps to come, is finite, and close
    to ln(2)/Gamma counted from the start (within 5%).

## First pass: my setup was wrong
With the mean over the eight neighbours every coordinate changes parity at every step, so the cells fall into
four sets that never exchange anything, and inside a set the walkers sit on one half at even steps and on the
other at odd steps. Case A's matter touched one set only (three quarters of the cells never saw it; "rate" and
"spread" meant nothing), case B's matter was spread over several sets, and I compared a cell with itself one
step later, when it holds the other half. Second pass: all matter in one set, only that set counted (2000
cells of 8000), every comparison over two steps. Predictions unchanged, with the number of cells that of the set.

## Results (second pass; closed1150.py)
                                             A (one cell, k = 0.5)        B (five cells)
O1 budget, largest departure from one        2.0e-15                      8.9e-16
O2 heat made / ticks present, steps 2000,    2.170263719e-04 (all three)  1.060892179e-03 (all three)
   4000, 6000; over the open world's figure  1.039                        1.042
O3 omega-dot/alpha: spread over the cells    4e-12, 6e-12, 1e-11          6e-12, 2e-10, 7e-10
   (the same far away, two cells from matter and on matter, to all digits printed)
O4 ruler's rate by own clock                 4.3405e-04 = 2 Gamma         2.1207e-03 against 2.1218e-03
O5 time left on a far cell's clock           3296 (ln 2/Gamma 3194: 1.032) 679 (654: 1.039)
All five held.

## What it means
The oddity is real and has a shape. A body makes heat for ever only because the far field is held: it turns
ticks from far away into bits, equal flows. Close the world and paper one's own rule runs the free share down,
the same rate in every cell: the one kind of change in time the count-down allows the shares alone. By a cell's
own clock space then swells at a constant rate 2 Gamma, and that clock has a finite time left, ln 2 / Gamma.
What does not fit: the count-down's energy equation, 3 H^2 = 8 pi rho. Case A: M = (2/pi) Q = 0.532 on 2000
cells, rho = 2.66e-4, so that equation would give H = 0.047; here H = 4.3e-4, a hundred times slower, and it
goes as the density, not as its root. Also the matter here does not thin as space swells. Not resolved.
Limits: paper one's hopping rule only (not paper III's rule in time); two cases; one lattice size; the open
world's figure for Gamma is 4% off (the closed lattice's own walk is not the open one's); the time left is
from a geometric tail after step 6000.
