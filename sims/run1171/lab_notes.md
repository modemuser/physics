# Run 1171: straight towards the ten: the three flow links from the bottom



## By hand, before the run
Yes: no guess is needed. The ladder has it (Lean): five cells have ten links; one is the clock,
six are the ruler's, and three are the flow: the two links from a cell to its two neighbours a
tick later differ in squared length by 4 (alpha/omega)^2 F.
What each needs from ticks and bits:
 - the clock link: ticks over bits. Paper one. Done.
 - the six: one number is paper one's ruler; the other five matter only for pairs.
 - the three: what is on a link to a neighbour a tick later. Two facts:
   (a) NOTHING read from the shares at a link's two ends gives a flow that is more than a
       relabelling: any such reading differs between the two links by G(omega) x slope of omega,
       which is the slope of a function of omega. (Stage9.no_circulation said this for currents.)
       So a flow is a count ON the link: more going along it than along its opposite.
   (b) Einstein's flow round one moving body (Boost.boost_cross), -(L^2 - N^2) V, says how much:
       over the ruler squared it is V (1 - (N/L)^2). N/L is light's speed in that cell. So the
       things in a cell are carried along with the body by the share 1 - (light's speed there)^2:
       nothing far away, wholly at a wall. That is Fresnel's dragging of light by a moving medium
       with the index L/N, and it is what adding two speeds gives: (c + V)/(1 + cV) = c + V(1 - c^2).
       Both pieces are ours already: light's speed N/L from the shares, and speeds that add so.
So the three of the flow, for a body in motion, come from the bottom: the body's cells carry
their things, and how far a cell is carried is read from its own two shares.

## Set-up
Run 1170's moved ball (r <= 3, cells that mark every tick, moved two cells every 20 steps: 0.1
of a cell a tick). Now the hop is uneven: a thing goes along the link d with the chance
(1 + f d_x)/8, f = V (1 - (N/L)^2) with N/L from the cell's own shares, ticks and bits alike.
Against run 1170 (even hop): front heat over back 1.354 (of which the edge 1.04).

## Predictions
 Z1  The front's excess over the back falls to less than a third of what it was (ratio below
     1.14), since at the wall the things now go with it.
 Z2  The budget is no longer alike in every cell: it departs by 1% to 10% near the body (things
     are carried unevenly). That would be a cost of this simple form.
 Z3  The whole heat is nearer the ball's at rest than the 1.061 of run 1170.

## Results
 Z1  FAILED. Front over back 1.226 (was 1.354; edge 1.04): the excess fell by about 40%, not to a third.
 Z2  FAILED, worse than feared: budget off one by up to 0.28 (predicted 1% to 10%).
 Z3  FAILED. Whole heat over rest 1.064 (was 1.061).
 Field 7 cells ahead 0.264, behind 0.205 (was 0.137, 0.338): the wake is gone, but so is the budget.
So the share is right by algebra (Einstein's flow for one moving body), but an uneven hop on paper
one's lattice is not the rule that carries it: the hop spreads, and things carried unevenly pile up.
Not to be retried in this form. Lean: FlowLinks.lean.
