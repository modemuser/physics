# Run 1087: the frame of the move, changing from site to site; what a body writes into it (2026-11-20)

Also: in the
tower a day is split into ticks and at the lowest level a full turn into thirds (noted; a step's move is three
moves in a row, one per axis; not identified with it here).

## How the frame is built on the lattice

A tilted move along an axis is the plain move with a turn of the spin at every site before it and the turn
back after it: (turn back at the site of arrival) x (plain move) x (turn at the site of departure). With the
same tilt everywhere this is the move along the tilted direction (run 1086). With tilts that differ from site
to site it is still a product of maps that keep sizes, so the step keeps sizes whatever the frame.
Where the tilts of two neighbouring sites differ, the two turns do not cancel: the body's spin is turned on
the way. That is not put in; it comes with the construction.

## Tests (`vary1087.py`: one period along x solved as a matrix, waves in all three directions; mass angle
0.3, dwell 0.25, no direction b)

V0. The same frame at every site: the law of run 1086 (check of the code), 1e-13.
V1. The y direction tilted towards z by an angle phi that changes along x: phi = phi0 + phi1 cos(2 pi x/L),
    phi0 = 0.2, phi1 = 0.15, L = 4, 8, 16, 32.
    Prediction: at long waves the ruler's yz part is the MEAN of sin(phi) over the sites times the law's
    factor, already at L = 4 (it is of first order, so no cross terms), up to terms of second order in phi1
    that fall with L. Rest energy unchanged to 1e-3. Spin states: differ a little (the spin is turned on the
    way), falling with L.
V2. The x direction (the one along which the frame changes) tilted towards y, same angles.
    Prediction: the same for the xy part; larger spin effect than V1.
V3. Sizes: the step is unitary for a random frame at every site (1e-13).
W. What a body writes into the frame: minus the slope of its energy in phi at fixed momentum.
    Prediction (by hand): -F p_y p_z cos(phi)/E with F = 2 E_r cos^2(theta) cos^2(mu)/sin(2 E_r): linear in
    the body's stress between the two axes, and not zero at phi = 0.

## Results (`vary1087.py`, `res_vary.json`)

V0 held: the same frame everywhere, 20 random frames and momenta: the law to 6e-16.
V3 held: a random frame at each of 8 sites: the step keeps sizes to 7e-16.
V1, V2 held, and more exactly than I said. With the tilt angle 0.2 + 0.15 cos(2 pi x/L), L = 4, 8, 16, 32:
   the tilted part of the ruler is the mean of sin(angle) over the sites times the law's factor, ratio 1.0000
   at EVERY period, also L = 4; rest energy unchanged to 1e-15; the two spin states alike to 3e-15 (I had
   said they would differ a little: they do not).
   One more thing shows, which I had not predicted. For y tilted towards z the ruler along y drops by 0.0112
   (in units of the law's factor), the same at every period. The variance of sin(angle) is 0.0108 and of
   cos(angle) 0.0004: together 0.0112. So the long wave reads the MEAN of the tilted direction, as a vector,
   and the mean of unit directions that differ is shorter than one: yy = |mean direction|^2.
   For x tilted towards y (x is the line along which the tilt changes) the drop is again in yy, not xx: along
   x the body always goes one site per step; in the spin frame that the x move carries, it is the y direction
   that is seen to swing. So the reading is of the frame relative to the frame carried along.
W held: minus the slope of the energy in a uniform tilt is F p_y p_z cos(angle)/E to 1.5% at the momenta
   tried (the difference is of the order of the momentum squared): what a body writes into a tilt is its
   stress between the two axes, and it is not zero at no tilt.

## Reading

- A frame field needs nothing more than turns of the spin at the sites round each part of the move, and the
  step keeps sizes exactly for any frame.
- A wave long against the changes reads the mean of the frame, exactly in the cases run: the shears as the
  mean of the tilts (first order), and each axis shortened by the spread of its direction (second order).
  So the frame alone holds all six parts of a slowing ruler: three shears and three lengths; the one
  direction b is not needed for that. And the "spread" appears once more, here as the spread of the frame's
  directions over the sites.
- A body sources a tilt linearly, by its stress.
Not done: tilts that change along more than one line, where the frame carried along a closed path need not
come back to itself (that is curvature); a packet; the frame as a field with a rule in time; the flow (a tilt
of the frame's time direction?); Lean.
