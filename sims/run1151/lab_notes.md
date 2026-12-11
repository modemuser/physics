# Run 1151: why the closed world's rate goes as the density and not as its root

Run 1150: in a closed world of paper one's rule the free share runs down at one
rate Gamma ~ density; the ladder paper's energy equation, (omega/alpha)^2 G_00 = 12 h^2 - lap(omega)/(4 omega^5)
= 8 pi rho with h = omega-dot/alpha, would give a rate whose SQUARE goes as the density (100 times faster in case A).

## By hand, before the run
In a world closed on itself the second differences of anything add to nothing over all cells (what leaves one
cell enters another). So the matter's part of lap(omega), negative, must be balanced by the empty cells'.
 - Paper one's rule in an empty cell is eta <- avg(eta): the bit share spreads by diffusion,
       lap(omega) = 2 omega-dot = 2 h alpha                  (first order in the rate).
 - The energy equation in an empty cell asks
       lap(omega) = 48 omega^5 h^2                            (second order in the rate).
Summed over a closed world: the first gives h ~ (matter)/(cells), the second h^2 ~ (matter)/(cells), which is
3 H^2 = 8 pi rho: Friedmann's equation is the statement that second differences add to nothing on a closed world.
So the misfit sits in one place: what the bit share does in empty space while it changes.

Setup: run 1150's two cases on 20^3, state at step 3000. Because cells alternate between two halves, all
differences are over two steps, and the lattice's second difference is lap = avg(avg(.)) - 1 (two steps of the
mean; for a smooth field that is the sum of second differences).

## Predictions
C1. In cells with no matter within two steps: omega(t+2) - omega(t) = lap(omega) exactly (1e-12).
C2. Gauss: lap(omega) summed over the matter's set of cells is zero to rounding.
C3. The energy equation's left side in empty cells, 12 h^2 - lap(omega)/(4 omega^5), is NEGATIVE, nearly the same
    in every empty cell, and equal to 12 Gamma^2 - Gamma alpha/(2 omega^5) within 2%; the first-order term is
    more than 1000 times the second-order one.
C4. The rate the energy equation would need to balance the same matter by its own empty-cell law, from the same
    sum: h_E = sqrt( S / (48 sum omega^5) ), S = minus the matter's part of lap(omega). Over Gamma: about 100 in
    case A (run 1150's estimate), and smaller in case B, falling as 1/sqrt(density) (so about 45).

## Results (misfit1151.py, state at step 3000)
C1. Held exactly: in empty cells the change of omega over two steps is lap(omega), to 0.0.
C2. Held: lap(omega) over the set adds to 1e-14 (A: matter's part -0.2227, empty cells' +0.2227).
C3. Form held, my claims about it FAILED. The left side in empty cells equals 12 Gamma^2 - Gamma alpha/(2 omega^5)
    to four figures (ratio 1.0000) in both cases. But I said it is negative with the first-order term over 1000
    times the second: in A it is negative with the ratio 228; in B (alpha = 0.021, nearly spent) it is POSITIVE
    and the ratio is 1. The first-order term carries alpha and dies with it; the two meet at
    alpha/omega^5 = 24 Gamma.
C4. FAILED as predicted numbers: 15.1 (A) and 1.0 (B), not 100 and 45. Two causes, both mine: I estimated for
    the start (alpha = 1/2), and run 1150's "100" took the matter's set as 2000 cells of volume one, when each
    stands for four (density a quarter, rate half). The ratio is sqrt(alpha / (24 omega^5 Gamma)):
    54 at the start for A, 15.1 at step 3000 (check: sqrt(0.2611/(24 x 0.2203 x 2.17e-4)) = 15.1).
Lean: ClosedWorld.closed_gauss, rate_first_order, rate_second_order, friedmann_uniform.

## What it means
The misfit has one cause. On a closed world the empty cells must balance the matter. Paper one's rule lets the
bits spread (second difference = twice the rate), the energy equation wants the second difference to be the
rate squared (times 48 omega^5). The first gives a rate that goes as the matter, the second Friedmann's.
So what is missing is not matter and not counting: it is a rule for the bit share in empty space while it
changes in time. Paper one's rule was made for matter at rest.
New, small: late in the run-down the two meet (alpha/omega^5 = 24 Gamma) and cross.
Not done: the same with paper III's rule in time; a rule that gives the energy equation's empty-cell law.
