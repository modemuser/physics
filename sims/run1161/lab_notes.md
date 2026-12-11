# Run 1161: why the heat goes as the arrivals do

A why is usually hard in physics; if our framework can answer it, that is valuable.

## By hand, before the run
Two things we already hold:
 (a) no flow: the mixed equations hold with no flow exactly when bits are made at the same rate
     h = (d eta/dt)/tau in every cell (RicciSharesTime.ricci_0i_time_zero_iff);
 (b) the first law: the budget tau + eta is alike in every cell.
Then: in a cell far away tau = eta, so the budget grows at h B. With (b) that holds in every
cell, so d tau/dt = h eta as well as d eta/dt = h tau: every cell is boosted at the rate h, the
matter cell too. Then eta^2 - tau^2 is kept in every cell, and the heat of the matter cell is
forced: e^-phi times paper one's (SwellingWorld.boost_matter read backwards).
So the why would be: NOTHING FLOWS TO OR FROM THE BODY, AND THE BUDGET IS ALIKE.
The other side: a rule that is not this one must break (a) or (b). Under the handshake hop the
budget stays alike, so it must break (a): a flow.

## Set-up
Run 1158's lattice (32^3, one matter cell, handshake hop, boost of h = 0.005 a step, 400 steps).
Per cell and step, the rate at which bits are made, read as
   h_x = (eta_new - cosh(h) eta) / (sinh(h) tau),     eta, tau the counts before the step.
For the boosted world this is exactly 1 in every cell.

## Predictions
 W1  Matter that marks the ticks that were there: h_x = 1 in every inner cell at every step, to 1e-10.
 W2  Matter that marks every arriving tick: the budget stays alike (to 1e-10), and h_x is not
     alike: above 1 next to the matter (bits pile up: the body gains mass), by more than 1% at
     2.5 to 5 cells by the end, and less at 9 to 12 cells than near.
 W3  Under W2's rule the excess of h_x near the matter grows with the budget (no excess at step 1,
     since the two rules agree at budget one).

## Results
 W1  HELD. h_x off 1 by at most 2.6e-13; budget alike to 1.8e-14.
 W2  PARTLY. Budget alike to 1.9e-14 (held). h_x above 1 round the matter (held), more near than
     far (held): +4.7% at 2.5 to 5 cells at step 100, +0.26% at 9 to 12. But by the end the excess
     is +0.35% near, not above 1% (FAILED): it falls again once the budget is large.
 W3  FAILED IN PART. No excess at step 1 (held). It does not keep growing: it peaks and falls
     (4.7%, 2.6%, 0.35% at steps 100, 200, 400). Both rules' heats shrink against h tau as the
     budget grows; I had not thought of that.
 Largest excess outside the matter cell: 26%. At the matter cell itself h_x is 2 to 3.
Lean: far_cell_budget, no_flow_first_law, kept_number_kept, heat_forced.
Limits: "nothing flows" is what a body at rest means; the mixed equation is from the top (count-down),
not from ticks and bits. One lattice, one body.
