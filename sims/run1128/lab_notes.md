# Run 1128: the strength of a turning body's flow when its own field is strong (2026-11-20; probing)



Seen: run 1127, a turning lump (M = 1, width 1.5, U about 0.5 inside): the flow outside is 2.14 times what
its source gives at first order. Run 1124: the same at second order.
By hand. Far away the flow is set by the angular momentum, the moment of the momentum. A lattice body
writes energy x net hopping = E v per cell (run 1115). Its momentum is E v / c^2, c = N/L at the place
(run 1114: E v is the momentum times the ruler's table). In the terms of general relativity: with n the
number of grains per proper volume, the lattice's source per cell is n L^3 (N m) v and the angular
momentum's density per cell is n m L^5 v / N; their ratio is L^2/N^2 = 1/c^2.
So, if the exact form on the lattice (run 1127) is right inside a body as well as outside:
   strength outside / first-order strength = sum of (x s_y - y s_x) / c(U)^2  over  sum of (x s_y - y s_x).
No number to choose.

## Predictions
S1. For run 1127's lump: that ratio is 2.14 within 3%.
S2. For lumps of other strength and width (M = 0.5, 0.25 at width 1.5; M = 1 at width 2.5), each solved in
    full on the lattice: the measured strength outside equals that ratio within 3% each.
S3. Other weights fail: with 1/w = L/N^3 or L^5/N or 1/c^4 the ratio is off by more than 10% for the strong lump.

## First result
S1, S2. FAILED. Measured strength outside over first order: 2.14, 1.54, 1.26, 1.71, 2.61 (five lumps); the moment
    weighed by 1/c^2: 3.58, 1.89, 1.37, 2.11, 4.47. Too large every time. Other weights tried (L/N^3, L^5/N, 1/c^4,
    1/c) do not fit either; the measured values lie between 1/c and 1/c^2.

## What I left out (second prediction)
A body's momentum is E (v - v_drift) / c^2: its speed counts relative to the frame that the flow drags
(run 1117: a body with no momentum moves at v_drift = -c^2 F). Inside a turning body its own flow drags.
So the momentum per cell is s/c^2 + e F, e the energy per cell (here the lump's density, in the units
where U is the sum of density over distance), F the flow as solved, which points against the motion.
   strength outside / first order = [ sum (x s_y - y s_x)/c^2 + sum e (x F_y - y F_x) ] / sum (x s_y - y s_x).
S4. This equals the measured strength within 3% for all five lumps.

## Second result
S4. FAILED its bound for the strong lumps; held for the weak one. Predicted over measured:
       M = 0.25 (U 0.14 inside): 1.024      M = 0.5 (0.29): 1.091      M = 1, width 1.5 (0.57): 1.41
       M = 1, width 2.5 (0.32): 1.058        M = 2, width 2.5 (0.65): 1.33
    The gap goes as the square of the field inside (0.024, 0.091, 0.41 for M = 0.25, 0.5, 1 at one width).
    So to FIRST order in the body's own field the strength outside is the moment of the momentum,
    E (v - v_drift)/c^2; beyond first order the two part.
I stop here: two looks.

## What it means
The hint resolves at first order. What looked like "the lump's inside changes the strength" is: the flow
outside is set by the body's angular momentum, the moment of its MOMENTUM, while what it writes is its
energy times its speed. Momentum is that over c^2 at the place, less the drag of the body's own flow.
Both corrections are of first order in the field and the lattice's exact form reproduces them. That is
the angular momentum of `static_flow_moment` and of 2J/R^3.
Beyond first order I cannot yet say which side is off. My comparison takes the energy per cell to be what
lays down U (the lump's density). At second order that is itself the question of the strength of the
field's own sources, which paper III lists as open, and I have no consistent account of both at once.
Not done: that account; the same test for a moving lump (momentum in place of angular momentum).
