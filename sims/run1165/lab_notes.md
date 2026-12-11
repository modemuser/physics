# Run 1165: the membrane in a world that swells; matter with no rule of its own

Adopt "read, not swapped"; the membrane is central; probe deep what it means for
the whole box tower.

## By hand, before the run
The sharpest consequence I can see: with a membrane, matter needs NO rule of its own.
 - A cell that marks every tick is a cell behind a wall: whatever arrives, it shows the inside.
 - Let the inside be plain cells that nothing from outside enters, swelling as every cell does.
 - Let a wall cell read: it takes the share of bits of its neighbours on the inside, and keeps
   the budget that arrives at it.
 - Everything else is the handshake hop and the swelling, the same for all cells.
Then the heat rule B_mu (omega_mu - omega) is not put in: it is what the hop carries across the
wall. And the inside's clock seen from outside, ticks over bits, should be tanh(phi): at rest it
stands still, in a swelling world it runs at the swelling's speed.

## Set-up
Run 1164's ball (r <= 4; wall = the hollow shell 2 < r <= 4, inside = r <= 2), started from
paper one's steady state for cells that mark every tick. Then 400 steps of handshake hop and a
boost of h = 0.005, for ALL cells alike; wall cells take the bit share of their neighbours in
the ball; no heat rule anywhere. Against it: the boost of the starting state (Einstein's
swelling world round this body).

## Predictions
 T1  Outside the ball eta^2 - tau^2 is kept to 1e-11 of its largest and the clock is on
     (N0 + v)/(1 + v N0) to 1e-11.
 T2  Inside, ticks over bits is tanh(phi) to 1e-11 at every step, with nothing holding it.
 T3  Without the reading (wall cells left as plain cells) the body dissolves: eta^2 - tau^2
     outside changes by more than 10%.

## Results
 T1  HELD. Outside: eta^2 - tau^2 kept to 1.1e-13; clock on the formula to 2.4e-15.
 T2  HELD. Inside: ticks over bits = tanh(phi) to 2.8e-15 (0.964028 at the end), nothing holding it.
 T3  HELD. Wall cells left plain: eta^2 - tau^2 outside off by 0.90 of its largest; clock off by 0.36.
Lean: Membrane.lean (inside_alone, outside_from_reading, inside_clock, wall_shows_inside, horizon_area).
Limits: cells that mark every tick only (k = 1); a ball at rest; one lattice; the wall's one-way-ness is put in.
