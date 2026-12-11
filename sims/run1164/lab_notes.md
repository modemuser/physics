# Run 1164: the membrane

(Our image of run 1129: inside a membrane a body
knows its parameters; outside only what lives on the surface counts.)

## By hand, before the run
 - The floor paper has the membrane already: the wall reads the box and never writes; nothing
   goes back from the wall into the box; a matter cell's mark is a reading. So the third answer
   to "what keeps the matter's pair" (run 1163): it is READ, not swapped away. A reading leaves
   what is read as it was. That is the store without end, with a reason, and no K.
 - The heat is B_mu (omega_mu - omega): it flows only where the share of bits jumps. Inside a
   body whose cells have come to the matter's share there is no heat. So only the surface counts.
 - A closed shell of cells that mark every tick: ticks inside reach the shell and are marked, so
   the inside becomes all bits (alpha = 0, the clock stands still seen from outside). In the
   inside's own hand, bits for ticks, it is all ticks and no bits: a brand-new chi. So the
   matter's pair is the inside of a membrane, and the mirror between the two hands is the
   membrane.

## Set-up
Run 1158's lattice (32^3, far level held at the box's edge), statics, 12000 steps to settle.
Matter cells with one k: a SOLID ball r <= 4, and a HOLLOW shell 2 < r <= 4 (a hop is 1.73 long
and cannot cross it). Far field: the mean of (eta - tau) r over 8 <= r <= 11.

## Predictions
 M1  k = 1: hollow and solid have the same field outside, to 1e-9 at every cell with r > 4.
 M2  k = 1, hollow: the cells inside (r <= 2) end with a share of ticks below 1e-9.
 M3  k = 1, solid: heat is made only in matter cells that have a neighbour outside the ball;
     the others make less than 1e-9 of the whole.
 M4  k = 0.9: the hollow's far field is below the solid's by less than 1%, and more than 90% of
     the solid's heat is made in cells with a neighbour outside.

## Results
 M1  HELD. Largest difference outside 0.0 (exactly); far field 1.698604 both; whole heat 3.360060 both.
 M2  HELD. Share of ticks inside the hollow 0.0.
 M3  HELD. Heat in cells with a neighbour outside: 1.000000 of the whole; any other cell 0.0.
 M4  HELD. k = 0.9: far field ratio 0.999841; 98.75% of the solid's heat at the surface;
     inside the hollow the tick share is at most 6.6e-3.
Limits: statics only; one lattice; one shape. That a reading leaves the read as it was is the
floor paper's construction ("how the box is built, not a theorem").
