# Run 1156: fitting the two worlds: the boosted one (space marks, bits obey the plain rule) and the one of matter alone



## By hand, before the run
Counts tau, eta; no flow, so h = (d eta/dt)/tau is alike in every cell: every cell gains h tau bits a step.
Let bits move by hopping (paper one's transport). Then in a cell with no matter
     h tau = g + d,     g = bits made on the spot,     d = bits arriving by hopping = lap(eta)/2.
The energy equation there, 12 h^2 - lap(eta)/(4 eta^5) = 8 pi rho_f, reads
     8 pi rho_f = 12 h^2 - d / (2 eta^5).
 - d = 0: all bits made on the spot; plain rule; rho_f = 3 h^2 / 2 pi: the boosted world (runs 1153, 1154).
 - d = 24 eta^5 h^2: rho_f = 0: the world of matter alone (run 1155).
 One family, one number d per cell between 0 and 24 eta^5 h^2 (if rho_f is not to be negative).
Consequences:
 (1) Space marks in both. Hopping can bring at most 24 eta^5 h^2, second order in h; the cell gains h tau,
     first order. So g >= h tau - 24 eta^5 h^2 > 0 for small h: bits are made on the spot in every cell of any
     world that swells without flow, whatever fills it. Not an extra that comes with a fluid.
 (2) Friedmann as a balance of heat, world of matter alone: the bits arriving in the empty cells are the bits
     matter made: (heat made by matter in a step) = 24 h^2 x sum of eta^5 over the empty cells.
 (3) The share that arrives, d/(h tau) = 24 eta^5 h / tau, is 1.5 c B for h = c/B^3 and eta = tau = B/2: it GROWS
     with the budget and reaches one at B = 1/(1.5 c). Beyond that hopping at paper one's pace would have to
     bring more than a cell gains. So paper one's hopping, unchanged, cannot be the transport for ever.
 (4) The budget. In the boosted world it is alike in every cell exactly. For the world of matter alone use the
     equation for the clock (from the rate of change of the swelling; textbook form, checked by hand against
     the boosted world for any a(t)):  (eta lap(tau) - tau lap(eta)) / (16 eta^6) = 12 h^2 tau/eta + 6 dh/dt.
     With the budget alike (tau = B - eta), lap(eta) = 48 eta^5 h^2 and dh/dt = -3 h^2 (from h = c/B^3):
     left - right = 30 h^2 (1 - B/(2 eta)): zero far from the masses (eta = B/2), not zero near them.
     So the budget must bend near the masses, by an amount of order h^2 times the field.

## Predictions (on run 1155's lattice state, budgets 1, 2, 4)
G1. Share of a far cell's bits that arrive by hopping: 1.5 c B within 2% (c = 8.165e-3): 1.2%, 2.4%, 4.9%.
G2. Heat balance: (sum over masses of S0_i/B)/2 = 24 h^2 x sum of eta^5 over all cells but the masses, to 1%
    (the masses' own cells are five of a thousand).
G3. The clock's equation with the budget alike: left - right over 6 h^2 is below 1% in the cells farthest from
    the masses and equals 5 (1 - B/(2 eta)) within 3% of its largest value in the cells next to a mass.

## Results (fit1156.py on run 1155's state; TwoWorlds.lean)
G1. Held: share of a far cell's bits that arrive by hopping: 1.2245%, 2.4494%, 4.8989% at budgets 1, 2, 4; 1.5 c B
    gives 1.2247%, 2.4495%, 4.8990% (ratios 0.9998, 1.0000, 1.0000). Bits made on the spot are never less than
    0.987, 0.975, 0.951 of what a cell gains.
G2. Held: 24 h^2 sum eta^5 over the other cells is 0.9936, 0.9947, 0.9949 of the heat the matter makes in a step
    (the rest is the masses' own five cells).
G3. Held: clock's equation with the budget alike, (left - right)/(6 h^2): at most 7e-4, 2e-4, 5e-5 in the far cells;
    next to a mass 0.007 to 0.050 at budget 1, equal to 5(1 - B/2 eta) to 1e-12 (it is an identity once
    dh/dt = -3 h^2 is put in; the content is that the far cells close and the near ones do not).
Lean: split_density, boosted_world, matter_alone, space_must_mark, heat_balance, arriving_share, clock_residual,
clock_far.

## What it means
The two worlds are the two ends of one family. Each empty cell gains h tau bits a step; a part is made on the
spot, the rest arrives by hopping; the energy equation reads the density a cell counts as holding off the part
that arrives. Nothing arrives: the boosted world, full of fluid. As much arrives as can: the world of matter
alone, the cells empty. In between: both a fluid and matter, and Friedmann's sum counts both.
Space marks in every one of them: even in the world of matter alone 95 to 99% of a cell's new bits are made on
the spot. So "space marks" is not a second kind of filling. It is what swelling without flow IS when bits move
by hopping.
Friedmann's equation for matter alone is a balance of heat: what matter makes in a step is 24 h^2 sum eta^5.
Two warnings from the numbers. (a) The arriving share is 1.5 c B and grows with the budget; at budget 82
(a = 6700 here) hopping at paper one's pace would have to bring everything, and beyond that more than a cell
gains. So paper one's hopping cannot be the transport unchanged for ever. (b) In the world of matter alone the
budget cannot be exactly alike in every cell: the clock's equation leaves 30 h^2 (1 - B/2 eta) next to the
masses. The first law in space bends there, at second order in the rate.
Limits: hopping as the transport is assumed, not shown; the clock's equation is the textbook one, checked by
hand against the boosted world, not from our Lean; a state at each instant, still no step-by-step rule.
