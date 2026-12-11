# Run 1159: nodes that swell

The conflict of run 1158 (paper one's node rule gives a ruler that does not swell) is to be
fixed in paper one. Question: which fix gives the ruler (2 eta)^2 of the swelling world, exactly,
and leaves the statics as they are.

Where the node rule is used (checked before the run): shape.tex one paragraph and one table row;
ladder.tex one paragraph; Lean Stage2, Stage6, Stage8, TypeBlind897, Race900, Exists904,
ExistsInteger, ExistsGeneral, Profile933. All of it statics, budget one, where a share is a count.

Set-up: cells with u0 = 0, 0.1, 0.3, 0.6; counts boosted with constant h (eta' = h tau,
tau' = h eta), eta0 = (1+u0)/2, tau0 = (1-u0)/2, h = 0.01, 200 steps (budget grows e^2 = 7.4).
Three rules for the node count n of a cell:
  R0 paper one:   n' = A eta^2 - D (tau+eta)^2 n
  R1 fixed rate:  n' = A eta^2 - D n          (the new things do not remove nodes)
  R2 pairs:       n = number of pairs of bits in the cell; no removal
Read: n / n(far cell), against (2 eta)^2 / (2 eta_far)^2; and n(far) against the budget squared.

Predictions, written before the run:
 N1  R0: the ruler against far away stays paper one's (1+u0)^2 at all times and n(far) does not
     grow (Lean, run 1158). Expect to rounding.
 N2  R1: n(far) grows as the budget squared but the ruler against far away is NOT (2 eta)^2 over
     far: the part linear in u is too large by the factor 1 + 2h/D, the part in u^2 by
     (D+2h)/(D-2h). So the mass read from the ruler is 1 + 2h/D times the mass read from the clock.
     With D = 0.25: 8% too large. With D = 1: 2%.
 N3  R2: exact to rounding at every step.
 N4  R2 with whole numbers: bits drawn as coins on N walkers; the mean number of pairs of bits
     against far away is (theta/theta_far)^2 with no correction, for small N too (N = 5), within
     the scatter of the draw.

## Results
 N1  HALF FAILED. n(far) does not grow (held). But the ruler against far away is not (1+u0)^2: the
     shares themselves change under the boost (u falls as 1/a), and with budgets alike the ruler of
     the shares against far away IS the ruler of the counts against far away (1.003672 against
     1.003666 wanted; the rest is a small lag). Paper one's rule has the right shape and misses only
     the factor alike everywhere. I had forgotten that the shares move.
 N2  HELD. (ruler-1)/(wanted-1) = 1.0801, 1.0803, 1.0805 at D = 0.25; 1.0200 at D = 1. n(far) over
     the budget squared D/(D+2h) = 0.9259, 0.9804. Closed form to 5e-14.
 N3  HELD. 2e-16.
 N4  HELD within the scatter (4e6 draws; ratios within about 1e-3 of (theta/theta_far)^2 for N = 5
     and N = 40; means on the exact N(N-1)/2 p^2 theta^2 to 1e-3). The exact statement is in Lean.
Lean: NodesSwell.lean.
