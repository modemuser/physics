# Run 1183: the turning oval of run 1176, in the smooth field (a cheap check)

23 Nov 2026. Run 1176's oval turned 10.4 degrees a turn; not known then how much was the rule.

## By hand, before the run
The adopted step (rapidity += pull, place += tanh(rapidity)), in the exact field ln((1-u)/(1+u)),
u = M/2r: the pull is Newton's to third order; the tanh slows the body near the mass, which acts
as a pull of -(2M^2/3)/r^3 more. Expected turn 2 pi M/(3p), p the oval's half width at the mass
(semi-latus rectum): about 3 degrees forward. Einstein's turn 6 pi M/p: about 30 degrees.

## Set-up
No lattice. M = 0.12279 (run 1176's), start at r = 7 with 0.8 of the circle's speed. Steps of
1, 0.1, 0.01 ticks. Four ways to step: (a) the adopted pull; (b) the same, place moved by light's
speed in the cell N/L times tanh; (c) the static paper's energy H = N E(p/L), clock's slope only;
(d) H in full (clock's and ruler's slope), which is Einstein's path of a body round one mass.

## Results (degrees a turn, step 0.01)
 (a) 3.39   (by hand 3.30: held)
 (b) 15.1
 (c) 22.1
 (d) 35.9   (first-order formula 6 pi M/p = 32.2; the field is not weak at r = 2.9)
The smooth oval stays between 3.28 and 7.00; the lattice's went from 3.22 to 10.26. So run
1176's 10.4 degrees was mostly the lattice (cube edge, filling in between cells), not the rule.

## What it says
The adopted pull (R10) is right at Newton's order and gives about a ninth of Einstein's turn.
The rest needs light's speed in the cell and the ruler's slope acting on a moving body, as for
the bending of light. The static paper's H has both. Not done: R10 restated so that it has them.
