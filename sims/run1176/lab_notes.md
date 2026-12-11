# Run 1176: a body run forward under the pull


Adopted: a body's rapidity grows at each step by the arriving ticks' vector over the arriving
ticks, less the arriving bits' vector over the arriving bits (run 1175).

## By hand, before the run
Run forward, a rule that gives Newton's pull must give Kepler's orbits. For a circle of radius r
round the far mass M: speed^2 = M/r, time for one turn 2 pi sqrt(r^3/M). The mass is twice the
A of the fitted field (eta - tau = A/r + B), which is 8/pi times the heat.

## Set-up
Run 1164's lattice, ONE matter cell with k = 0.1 (a weak field), settled. The pull is read at
every cell from what arrives on its eight links (as run 1175). The body is a point: its place
is not held to the cells; the pull at its place is taken from the cells with even coordinates
by straight-line filling in between. Each step: rapidity vector += pull; place += tanh(size of
rapidity) along it. Started at r = 7 on the x axis with the speed sqrt(2A/7) along y. Three turns.
Also: the same start with 0.8 of that speed (an oval), and a body twice as "heavy" (nothing
changes in the rule, so it is the same run: equal fall is built in, noted, not run).

## Predictions
 K1  The circle: r stays within 3% of 7 over three turns.
 K2  One turn takes 2 pi sqrt(r^3/(2A)) steps, within 3%.
 K3  The oval closes on itself: the nearest place to the mass comes back at the same angle each
     turn, within 5 degrees a turn (Newton's ovals do not turn; the lattice's edge may turn it).

## Results
 K1  HELD. r from 6.961 to 7.123 (-0.6%, +1.8%) over three turns.
 K2  HELD. One turn 335.0 steps over Kepler's 332.1: 1.0088.
 K3  FAILED. The oval (3.22 to 10.26 cells) has its nearest place at 189.1 and 559.6 degrees: it
     turns by 10.4 degrees a turn. It reaches 10 cells, where the cube's edge at 14 bends the
     field, and 3 cells, where the filling-in between cells is coarse. Not known how much is the
     rule itself. Not chased.
Lean: kepler_turn. Limits: the body is a point with a place between cells; the field is settled
and does not feel the body; one lattice.
