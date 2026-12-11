# Run 1173: the wait in bits

Open from run 1172: what a thing waits at, with a wait that
gives light's speed N/L from a cell's own shares.

## By hand, before the run
Light's speed in a cell is clock over ruler, so the steps it needs for one cell are
   L/N = (2 omega)^2 x (omega/alpha).
Both factors are counts we already hold:
 - (2 omega)^2 is the cell's nodes along a link, and a node is a pair of bits (adopted);
 - omega/alpha is paper one's "bits between two ticks": in a cell's run of draws, the number of
   bits before the next tick, on average omega/alpha (a tick comes with the chance alpha).
So the rule would be: A THING GOES ONE NODE FOR EACH TICK, AND WAITS OUT THE BITS IN BETWEEN.
Far away there is one node a cell and one bit between two ticks: one cell a step. Nothing is
fitted. Also clock x ruler = 4 alpha omega, the product of the shares that paper one left unread.
If that is the rule, the wait of run 1172 is the cell's bits, and when a body moves its bits
move with it: Fresnel's dragging is then waiting at bits that move.

## Set-up
A line of cells past one body: shares from paper one, u = M/(2r), r^2 = x^2 + b^2, M = 1, b = 10,
x from -200 to 200. A thing crosses cell by cell. In each cell it has K (2 omega)^2 nodes to go
(K = 4 far away; the odd part of a node drawn by chance) and at each node it waits out the bits
drawn before the next tick (a tick with the chance alpha); K bits are one step. 20000 things.

## Predictions
 W1  The mean time over the 401 cells, less 401, is the sum of (4 omega^3/alpha - 1) over the
     cells, within 0.5%.
 W2  That sum is Shapiro's delay to first order, 2M (arsinh(a/b) + arsinh(d/b)) = 14.76 steps,
     within 10% (the rest is second order in the field).
 W3  One thing is not one cell a step at every step: far away its time for a cell scatters
     about one, with a spread of about 1/sqrt(2) of a step (four nodes, each a wait of mean one
     and spread sqrt 2, over four).

## Results
 W1  HELD. 15.394 +- 0.103 against 15.321 (ratio 1.0048, inside the scatter).
 W2  HELD. The sum over Shapiro's first order: 1.038.
 W3  HELD. Far cell: mean 0.998, spread 0.708 (0.707); 50% of cells crossed in less than a step,
     6.3% in no time at all.
Lean: wait_in_bits, bits_between_ticks, wait_far, clock_times_ruler.
Limits: one line; a thing's own run is not one cell a step, only its mean; the number of nodes in a
far cell (four here) is put in.
