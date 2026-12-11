# Run 1109: is run 1107's 10-20% the rays'? Wider lumps, the same packet (2026-11-20; probing)



Run 1108: the lattice's own balance of momentum closes to 1e-12. So the 10-20% between the body's gain and
the rays' is in the rays: they take the packet as small against the table's changes; in run 1107 the
packet was 5 sites wide and the table changed over 7 to 10.
Test: run 1107 again (64^3, cleaned packet, 24 steps, two places) with the packet 4 sites wide and the two
lumps at three widths: width^2 = (98, 72) as before, (220, 170), (450, 350). Heights unchanged, so the
table's entries stay about the same size and its slopes fall.

## Predictions
W1. Measured gain over rays, on components where the rays give at least a third of their largest: moves
    towards one as the lumps widen; within 5% at the widest.
W2. At the first width it is as in run 1107 (0.8 to 0.9).
If W1 fails, the rays are not the (whole) cause.

## Results
W1. FAILED. Measured over rays on the large components:
       width^2 (98, 72):    0.905, 0.863
       width^2 (220, 170):  1.053, 0.977
       width^2 (450, 350):  1.223, 1.091
    It passes through one and overshoots; it does not settle at one as the lumps widen.
W2. Held (0.86, 0.91, as run 1107).
So the size of the packet against the table is not the whole cause.

## Second look (prediction)
The rays took the packet's momenta as a bell curve round the starting momentum, of the width the packet was
made with. But the packet is cleaned before it is let go, by energy, which changes its momenta; the force
goes as momentum squared. Rays again with momenta drawn from the packet's actual spread on the lattice
(48 draws; along x folded, since the body on both sublattices holds p and p + pi together).
W3. With that, measured over rays on the large components is within 5% of one at all three widths.
    If not, I do not know the cause and say so.

## Second look: results
W3. FAILED, and worse. The packet's actual momenta are mean (0.217, 0.278, 0.233), spread 0.10 (made with
    (0.2, 0.3, 0.25), spread 0.125; 48 draws). Rays from them are smaller, and measured over rays on the
    large components becomes
       width^2 (98, 72):    1.097, 1.048
       width^2 (220, 170):  1.208, 1.086
       width^2 (450, 350):  1.437, 1.187
    Above one everywhere and growing with the width of the lumps.

## Where this leaves it
Not explained. I stop here, as said: two looks at one remainder.
Firm: the lattice's balance of the body's momentum (1e-12, run 1108); the step against the law on uniform
tables (1 to 4%, run 1107); among two lumps the gain has the right sign on every large component and is
within 5 to 45% of rays, depending on the lumps' width and on which momenta the rays are given.
Not firm: any figure for how well a packet follows rays. No convergence is shown; the gap grows as the
lumps widen, which the size of the packet cannot explain.
Not tried: one long wave of the table with a single plane wave of the body (no packet, no rays): the
strength with which the body is turned against the slope of its own uniform-table energy, as the table's
wave lengthens. That would say where the gap is without rays.
