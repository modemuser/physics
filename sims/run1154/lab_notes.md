# Run 1154: the swelling is a boost of every cell's pair of counts



## By hand, before the run
Run 1153's exchange, d tau = h eta, d eta = h tau, is a boost of the pair (tau, eta) with rapidity phi = sum of h:
   tau = cosh(phi) tau0 + sinh(phi) eta0,     eta = sinh(phi) tau0 + cosh(phi) eta0,
the same phi in every cell. Then
   tau + eta = e^phi (tau0 + eta0)        (the budget grows),
   eta - tau = e^-phi (eta0 - tau0)       (the field's count shrinks),
   eta^2 - tau^2 = eta0^2 - tau0^2        (kept: budget x field's count),
   clock tau/eta = (N0 + v)/(1 + v N0), v = tanh(phi)   (clock and swelling add as two speeds do).
With e^phi = sqrt(a) and paper one's one-body counts tau0 = (1 - u0)/2, eta0 = (1 + u0)/2 this is McVittie's
world exactly: tau = sqrt(a)(1 - u0/a)/2.
The mean over neighbours is linear and the boost is the same in every cell, so hopping and the boost commute.
So the boost of ANY steady state of paper one is carried along exactly, provided matter does to the boosted
counts what it did to the unboosted ones: paper one's matter moves k avg(tau0) from ticks to bits; in the
boosted counts that is  e^-phi k (cosh(phi) avg(tau) - sinh(phi) avg(eta)): matter marks the ticks that were
there, not the ones the swelling made. With the budget B = tau + eta (alike in every cell, so a cell knows it)
and B0 its starting value, that is (k/2) [ B0^2/B - (avg(eta) - avg(tau)) ].
Paper one's own matter marks k avg(tau), new ticks included; run 1153 found its field cut off.

Setup: 32^3, the matter's set of cells, the outer shell of cells held at the far value (half the budget each), one
matter cell, k = 0.5. First paper one's rule to its steady state (budget one). Then 400 steps of: hop, matter,
boost by h = 0.005 a step (phi = 2: the budget grows 7.4 times, a = 55).
 (i)  matter that marks the ticks that were there;   (ii) paper one's matter.

## Predictions
B1. (i): (eta - tau)(eta + tau) stays what it was at the start in every cell, to rounding (1e-10 of its largest),
    for all 400 steps; so r x (field) keeps its full 1/r form, only fading as one over the budget squared.
B2. (i): the clock at every cell is (N0 + v)/(1 + v N0) with v = tanh(phi), to rounding.
B3. (ii): the same product is NOT kept: at 9 to 12 cells from the matter it falls to less than half its starting
    value by the end, the field being cut off; nearer the matter it changes less.
B4. Lean: the boost's four identities, that it is McVittie's world for one body, and the matter's rule.

## Results (boost1154.py; SwellingWorld.lean)
Start: paper one's steady state in the box, residual 0; field count 0.068 at 3 cells, 0.010 at 10.
B1. Held: with matter that marks the ticks that were there, (eta - tau)(eta + tau) departs from its starting
    value by at most 4.3e-14 of its largest, over all cells and all 400 steps; budget grew 7.389 times = e^2.
B2. Held: clock against (N0 + v)/(1 + v N0): 3.0e-15.
B3. Half held. With paper one's matter the product is not kept, as said. But I said it would FALL to under half
    at 9 to 12 cells; it GROWS, 41 times near the matter and 29 times at 9 to 12 cells. That matter marks the new
    ticks too, so its heat grows with the budget. In shares (divide by the budget squared, 54.6) its field is
    0.75 of the static one near the matter and 0.53 farther out: it stays about as it was, cut off somewhat,
    where Einstein's fades to 1/54.6.
B4. Held: boost_budget, boost_field, boost_invariant, boost_compose, boost_clock, mcvittie_is_boost, boost_mean,
    boost_matter, matter_rule.

## What it means
Einstein's swelling world with matter at rest is paper one's world with every cell's pair of counts boosted by
one rapidity, phi = ln sqrt(a). The boost keeps eta^2 - tau^2 (the budget times the field's count); the budget
grows as e^phi, the field's count shrinks as e^-phi, and the clock composes with the swelling as two speeds add.
Hopping commutes with the boost, so ANY steady state of paper one is carried along exactly, on the lattice too,
if matter marks only the ticks that were there: heat = (k/2)[B0^2/B - (field's count)], which a cell can work
out from its own budget. Paper one's matter, which marks every tick that arrives, is not that matter.
A fixed chance h for space to mark is, by run 1153's pressure with H constant, a density 3H^2/8 pi with a
pressure equal and opposite: a cosmological constant, Lambda = 3 H^2 = 12 h^2 (by hand from the computed pressure).
Limits. This is still Einstein's solution read in our counts, now in the papers' own words (coil, rapidity,
Bondi's factor); the two new things (space marks; ticks are made) are not adopted. The lattice run is exact by
construction once the matter's rule is chosen; what it shows is that the rule is local and that paper one's
matter fails. Nothing sets h. For several bodies the boosted world meets the mixed and the energy equations
(Lean), but paper one's shares for several bodies already miss the five-number part, and the boost does not
mend that. Bodies that move are not covered.
