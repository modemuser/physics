# Run 1143: the count-down with a tick in it: shares that change in time

The ladder paper's largest open thread: nothing covers change in time.
This run is the count-down only (exact computer algebra on the curvature), not the lattice and not solids
measured link by link.

Setup: clock alpha/omega, ruler (2 omega)^2, now alpha(t, x), omega(t, x), any functions. A dot is d/dt.
h = omega-dot / alpha (the rate of swelling: the ruler's rate of growth by the cell's own clock is 2h).

## Predictions (by hand, before the algebra)
T1. The three mixed equations, shares alone: R_0i = c (alpha/omega) d_i (omega-dot/alpha), c = +4 or -4, and
    nothing else. So the shares alone can change in time only if h is the same everywhere at an instant: a
    uniform swelling. Anything that moves from place to place needs more than the shares.
T2. The energy equation, exactly: G_tt/N^2 = 12 h^2 - lap(omega)/(4 omega^5). With uniform shares and a
    uniform density rho that is 3 H^2 = 8 pi rho with H = 2h: the swelling rate squared is set by the density.
T3. Control: one body moving at a small speed V, exact in its field: the shares carried along,
    omega(x - V t), alpha(x - V t), plus the flow with g_0i = -(L^2 - N^2) V_i (Boost.lean, boost_cross):
    all ten equations hold at first order in V. Without the flow the mixed ones do not.
    Far away L^2 - N^2 = 8u = 4U: the flow's strength 4 (Boost.lean, wanted_series) seen from the top.
T4. Waves: add to flat space a small part of the five-number kind that changes along z and in time,
    h_xx = -h_yy = f(t, z), h_xy = g(t, z). Then R_xx = (f_tt - f_zz)/2 and R_xy = (g_tt - g_zz)/2 and every
    other component is zero: two free numbers, each obeying the wave rule at speed one.

## Results (time1143.py, exact)
T1. Held: R_0i = -4 (alpha/omega) d_i(omega-dot/alpha), both components checked, nothing else.
T2. Held exactly: G_tt/N^2 = 12 h^2 - lap(omega)/(4 omega^5).
T3. Held: with the flow the largest first-order entry of the ten is 1.6e-142 at the test point; without the flow
    8.6e-2 (the mixed ones). L^2 - N^2 = 8u - 2u^2 + ...
T4. Held: R_xx = (f_tt - f_zz)/2, R_xy = (g_tt - g_zz)/2, R_yy = -R_xx (I had said "every other component zero";
    R_yy is the partner of R_xx, the rest are zero).

## What it means
With a tick in it the count-down says: the two shares alone carry only a uniform swelling, whose rate is set by
the density; anything that moves forces the flow, with strength four; and waves are two of the five numbers
that are not alike in all directions. T3 is a check, not a discovery: a body seen in motion is the body at rest
relabelled.
Open, and important: paper III lets the field U itself obey a rule in time, with waves of U at a speed. Here the
shares do not wave. Both can be right, as two ways of labelling the same ten numbers (which of them carries the
change), but that has not been shown, and it must be before the ladder paper and the dynamic paper sit side by
side. Not done: two moving masses beyond first order; solids measured link by link in time; the lattice.
Lean: RicciSharesTime.lean (sub-agent, checked): ricci_0i_time, ricci_0i_time_zero_iff, einstein_00_time; nothing assumed steady.
