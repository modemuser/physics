# Run 1167: the one number at the wall



## By hand, before the run
The number was: temperature times the count of nodes to the wall, alike for every wall.
What can be counted with no scale is the heat that crosses.
 - The hop carries, across a unit of area in a tick, one eighth of the slope of the tick share
   (a quarter of the sites carry cells; a hop spreads by one half a step). So a body's heat in
   a tick is pi M/8, the same through every sphere.
 - In nodes and in the local clock: the bits that cross one node of area in one local tick are
   (1/32) (slope of alpha per node)/(alpha omega). Next to a wall alpha = nodes to the wall
   over 4M and omega = 1, so
        bits crossing a node of area in a local tick  x  nodes to the wall  =  1/32,
   for every wall of every mass. 1/32 is the hop's one eighth over the ruler at a wall, 4.
 - That is a count of bits. A temperature in the body's own unit (phase a tick) needs to know
   how much phase one bit of heat is worth. The papers have two masses: the flow of bits
   through any membrane (8/pi times the heat a tick), and the body's mass as phase a tick. The
   number that turns one into the other is Newton's constant counted in cells, which is put in
   nowhere and fixed nowhere. So the one number IS that constant.

## Set-up
Run 1164's ball of cells that mark every tick (r <= 4). Fit the field outside, eta - tau =
A/r + B over 6 <= r <= 10. Heat by hand: pi A/4 (A = M/2).

## Prediction
 U1  The whole heat is pi A/4 within 3% (a ball of 65 cells is not round; the edge is a cube).

## Results
 U1  HELD. Ball r <= 4: heat 3.36006 against pi A/4 = 3.36393 (0.9988). Ball r <= 6: 7.04438
     against 6.97956 (1.0093).
Lean: heat_through_sphere, flux_in_nodes, wall_flux, two_masses.
Limits: the 1/32 is by hand and Lean from paper one's shares and the hop's constant; not measured
next to a wall on the lattice (a wall of cells is too coarse there). Newton's constant in cells is
not found; what would find it is named.
