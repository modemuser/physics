# Run 1168: the smallest body with a membrane



## By hand, before the run
 - The smallest membrane: a wall no smaller than a cell. That is b = 1, a cell that marks every
   tick, with its inside: two cells, the one seen from outside and the one behind the wall.
 - Its heat is a number of the lattice alone. With G0 the expected number of visits of the hop
   to its start: 1/heat = 2/k + 2(G0 - 1), so h1 = 1/(2 G0). Its far mass is 8 h1/pi =
   4/(pi G0) cells, its wall at half that. For this hop G0 should be Watson's number for the
   body-centred lattice, 1.3932, so the smallest body's mass is 0.914 cells and its wall is
   0.457 of a cell out: it fits in its cell.
 - The dynamic paper already has a body that cannot be more: the mass is an angle with a
   largest value, a quarter turn a tick, and the heaviest body cannot move (ticking.tex).
   PROPOSAL: these are one thing. The smallest wall is the heaviest body.
 - Then both masses are known for one thing, and Newton's constant in cells follows:
   g = (4/(pi G0)) / (pi/2) = 8/(pi^2 G0) = 0.582.
   A bit of heat is worth 8/(pi g) = pi G0 = 4.38 of phase.
 - Lighter bodies: the mass that writes must go as the mass that is pushed (dynamic paper,
   forced by momentum). With k a ratio of two sizes (adopted) the heat is h1/b, so a body of
   mass angle theta is the smallest body drawn b = (pi/2)/theta times larger: the wall's size
   over the cell's is the mass angle over a quarter turn. A lighter body is a larger drawing:
   size goes as one over mass.

## Set-up
The lattice's number only: G0 = mean over all phases of 1/(1 - cos q1 cos q2 cos q3), by a sum
on a grid of phases (midpoints), and the box value from run 1166 (held edge at 14 cells).

## Predictions
 V1  G0 = 1.3932 to four figures (grids 128, 256, extrapolated).
 V2  Run 1166's box value 1/(2 h1) = 1.3536 is below it by about 3% (a held edge cuts visits).

## Results
 V1  HELD. Grids 64, 128, 256: 1.384513, 1.388858, 1.391031; extrapolated 1.39320; Watson 1.393204.
 V2  HELD. Box value over Watson's: 0.9716.
Numbers: h1 = 0.35889; far mass 0.91389 cells; wall at 0.45695; g = 0.58180; phase for a bit 4.37688.
Limits: that the smallest wall is the heaviest body is a proposal resting on both being extremal
and unable to move; nothing here tests it. No comparison with measurement.
