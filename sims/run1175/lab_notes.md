# Run 1175: what moves a body



## By hand, before the run
Adopted: each link of a cell carries a chi; a cell is at rest when its links' ticks add to
nothing; a boost makes them add to something (CellChi.net_rest_to_motion).
In a field a cell's links are NOT balanced. Ticks that arrive along a link come from the cell
behind it; there are more of them on the side away from the mass. So the arriving ticks add to
a vector that points to the mass, and the arriving bits to one that points away.
PROPOSAL: that is what moves a body. Each step its rapidity grows by
     (arriving ticks' vector over arriving ticks)  less  (arriving bits' vector over arriving bits).
By hand that is minus the slope of ln(alpha) plus the slope of ln(omega) = minus the slope of
the logarithm of the clock = slope of omega over (alpha omega). For one body, with u = M/2r:
     pull = M / (r^2 (1 - u^2)),
Newton's M/r^2 with the mass that is 8/pi times the heat, and equal for all bodies (nothing of
the body is in it). The dynamic paper has the fall from the body's step at first order (Lean);
this would be the same fall said in counts on links.
What uses the lattice: the sum over the eight links of (link)(link) is the unit table; for a net
the links' own table takes its place.

## Set-up
Run 1164's lattice, a ball r <= 3 of cells that mark every tick, settled. At every cell: the
vector sum over links d of d x (ticks in the cell behind), over their sum; the same for bits;
pull = the first less the second. Field fitted outside as eta - tau = A/r + B (run 1167).
Read along the axes, the face diagonals and the body diagonals, r from 5 to 10.

## Predictions
 P1  The pull points to the centre: its part across the radius is below 2% of it.
 P2  Pull x r^2 x (1 - u^2) / (2A) = 1 within 3% for r from 5 to 10, in all three kinds of direction.
 P3  Ticks and bits give unequal halves: ticks' part over bits' part = omega/alpha, above one,
     within 2%.

## Results
 P1  HELD (1e-15; by the symmetry of these lines, so not a strong test).
 P2  FAILED its tolerance. 0.934, 0.986, 1.062 along the axis (r = 6, 8, 10); 1.065, 1.010 on the
     face diagonal; 0.968, 1.020, 1.007 on the body diagonal. Mean 1.006, spread up to 7%, not 3%.
     A ball of radius three is not round, and the edge is a cube at 14 cells. Not chased.
 P3  HELD exactly (ticks' part over bits' part = omega/alpha to four figures): with the budget
     alike the two vectors are equal and opposite, so this is an identity.
Lean: pull_two_imbalances, pull_halves, pull_one_body.
Limits: a reading of a settled field, not a body run forward; the rule for the rapidity is a
proposal; why bits count against ticks is not shown.
