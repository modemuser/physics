# Run 1136: solids in space and time, for fields that do not change in time (2026-11-20; probing)



By hand. For a steady field the solids of five cells are solids of four cells in space swept through a tick.
Their hinges are a link in space swept through a tick, of area (link's length) x (clock there); the gap round
it is the gap in space. (Hinges lying in space add up to a term on the boundary only.) So Einstein's
equations for steady fields come from
      S = sum over links of  N_e x gap_e x l_e ,       N_e the clock at the link (mean of its two ends).
S unchanged when the clock at a cell is varied: sum of gap x length = 0 there (run 1135: the gap is the matter).
S unchanged when a link's length is varied:
      G_e = N_e gap_e - sum over the solids at e of sum over their links e' of N_e' l_e' d(angle_e')/d(l_e) = 0.
These tie the clock to the shape of space; they are the equations with two space directions.
Test: paper one's exact field outside a ball (u = m/2r, ruler psi = 1 + u, clock N = (1 - u)/(1 + u)), m = 1.2,
lattice 32^3 cut into solids as in run 1135, links' lengths from the formula; derivatives of the angles by small
changes of each link of each solid. Read between 5.5 and 12 cells from the centre.
Single links are noisy on this lattice (run 1135), so sums over shells are used, in two ways:
   T = sum of l_e G_e                              (the part alike in all directions),
   Q = sum of l_e G_e (3 cos^2 - 1), cos between the link and the line to the centre   (the part by direction).

## Predictions
E0. Flat space with a clock that is the same everywhere: every G_e zero to 1e-10.
E1. Exact field: T and Q small. Measured against the clock switched off (N = 1, same ruler), for which Q should
    be large (the shape of space alone is curved by direction at first order): |Q exact| < 15% of |Q with N = 1|.
E2. Clock right to first order only (N = 1 - 2u): T is not small: at least five times |T exact|.
E3. Flat space with paper one's clock (ruler switched off): Q comparable with the N = 1 case (within a factor 3)
    and of the opposite sign: clock and ruler cancel each other only together.

## Results (sums between 5.5 and 12 cells; the warnings in the output are from the single cell at the centre)
   case                                              T         Q
   exact field                                       -0.137    +0.149
   clock off (N = 1), paper one's ruler              +0.683    +71.16
   clock right to first order (N = 1 - 2u)           +3.608    -14.14
   ruler off (flat space), paper one's clock         -3.318    -58.76
E0. Flat space with a uniform clock: largest |G_e| 3.9e-10 (my bound said 1e-10; the angles' derivatives are by
    small differences).
E1. Held, strongly: |Q exact| is 0.2% of |Q with the clock off| (bound 15%). Shell by shell the exact field
    leaves 0.097, 0.034, 0.018 where the clock-off case has 28.8, 21.3, 21.1.
E2. Held: with the clock right to first order only T is +3.61, 26 times |T exact| (bound 5 times), and Q is -14.
E3. Held: the clock alone on flat space gives Q = -58.8, of the opposite sign to the ruler alone (+71.2) and of
    like size. Each alone is far from closing; together they cancel to two parts in a thousand.

## What it means
For fields that do not change in time, with the clock on, the solids close up for paper one's exact field of
one body: the equations that tie the clock to the shape of space, read purely from link lengths and the
clock at the links, hold to 0.2% of what either the clock or the ruler alone would leave. Take the clock
away, or the ruler, or give the clock only its first order, and they fail, by amounts of opposite sign.
With run 1135 that is all of Einstein's equations for one body at rest, on the lattice of solids.
Not done: the flow's links (a turning body); fields that change in time; the pair's part; the inside of a body
(needs its stress).
