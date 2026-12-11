# Run 1086: part 5 of the Einstein ladder; turns between the three axis moves (2026-11-20; probing)

(the tensor count on the lattice).

What part 5 has to do: the continuum ladder takes the field, the flow and the tensor count as given fields
(ten numbers, a chronon taken twice). On the lattice: the field is written and read; the flow is put in on
links; the tensor count is read as one direction per site and no more (run 1080), and several sources need
the spread (`Reading.two_sources_spread`), read so far only as a mean over many sites or many steps.

One place the scan of run 1080 did not look. The move of a step is three moves in a row, along z, then y,
then x; run 1080 put turns only after the whole move and round the mass and dwell flips. Each of the three
moves is along one lattice axis. A turn placed BETWEEN them could act on one axis alone. And "the smaller
step is the tick": an axis move may be the tick.
Test (`inside1086.py`): the scan of run 1080 (fourth pass: both spin states alike at three random momenta, no
slope of the energy at zero momentum, then the ruler by direction), with two more places: after the z move
and after the y move. Singles, and pairs with at least one turn in a new place.
Prediction I1 (uncertain, about even): some pair with a turn inside the move gives three different slowings,
   along the lattice's own axes, with both spin states alike.
Prediction I2: single turns inside the move give at most one direction, along a lattice axis.
First scan void: I split the move as if both halves took the axes in the same order; the second half takes x, y, z. Parts of the move are now (z | x), (y | y), (x | z) for (first | second) half.

## Results of the scan (`inside1086.py`, `out2.txt`)

Singles (360): alike in 48. New: a plain spin turn sigma_y after the middle part of the move, with the sign of
the parity, slows two lattice axes by 0.036 and leaves the third and the rest energy alone.
Pairs with a turn inside the move (79,200): alike in 928; several directions in ONE class: the spin turn
sigma_x by +0.2 before the middle part of the move and by -0.2 after it, the same at every site (no parity):
principal changes (-0.353, 0, +0.353), rest energy untouched. I1 held, but not as I pictured it: it is not a
slowing along two axes. It is a shear, without trace, of FIRST order in the angle (0.353 = sin 0.4 x 0.907).
I2 held.
What it is, by hand: turning the spin before and after the y move makes that move go along a tilted spin
axis, y cos 2a + z sin 2a. The move's axes in spin space are then not at right angles, and the ruler is the
table of their products: 1 on the diagonal, sin 2a between y and z.

## The frame of the move (`frame1086.py`)

So try it directly. Let the three parts of a move go along three unit directions n_x, n_y, n_z in spin space
that need not be at right angles (the same on both halves of the body: the move is one quaternion
w = e(n_x p_x) e(n_y p_y) e(n_z p_z) on the first half and its conjugate on the second, as now). Keep the
dwell flip and the flip with one direction b.
By hand: `Direction.direction_law` holds for any move quaternion (its rules do not ask how w is built), so
   sin^2 E = cos^2 theta (sin^2 mu r^2 + |q|^2 - sin^2 beta (q.b)^2),  w = r + q,
exactly, both spin states alike, rest energy untouched. At long waves q = sum p_a n_a, so the ruler is
   K_ab = cos^2 theta (n_a.n_b - sin^2 beta (n_a.b)(n_b.b)).
Count: the dwell 1, the frame 3 (the angles between the three directions), the direction 3: seven numbers for
the six parts of a ruler by direction.
Predictions:
J1. Random frames, directions, masses, dwell: the two-step's phases obey the law above to 1e-13 at every
    momentum, both spin states alike.
J2. The ruler at long waves is the table above (1e-5 by finite differences).
J3. A ruler with three different slowings about tilted axes, drawn at random (slowings only), is hit by
    solving for dwell, frame and direction, and the walk then shows it (1e-5).

## Results (`frame1086.py`, `res_frame.json`)

J1 held: 400 random frames (tilts to about 0.4), directions, masses, dwell angles, momenta over the whole
   zone: the phase per step is the law to 4e-15, the two spin states alike to 3e-16.
J2 held after a correction of mine: for a body with mass the table at long waves is
   cos^2 theta (cos^2 mu n_a.n_b - sin^2 beta (n_a.b)(n_b.b)), not cos^2 mu times all of it (the direction's
   term has no cos^2 mu). With that: 7e-6 (finite differences); rest energy to 2e-16.
J3 held: 20 of 20 rulers drawn at random (three different slowings of 2% to 20% about tilted axes) are solved
   for dwell, frame and direction, and light on the walk shows them to 1e-6.

So at ONE site, with the adopted step kept: the dwell flip (1 number), the frame of the move (3: the angles
between the three directions the parts of the move go along in spin space) and one direction (3) read every
ruler by direction that only slows. Exactly, on waves, by `Direction.direction_law`, which never asked how the
move's quaternion is built. Seven numbers for six parts.
The frame's part is of FIRST order in its angles (a shear, n_a.n_b); the direction's and the dwell's are of
second order (sin^2). So the three shears between the lattice's axes come in linearly, and the two
differences between the axes themselves (xx - yy, 2zz - xx - yy) only through the direction, squared, with
the shears set to cancel what the direction adds off the diagonal.

Not adopted, and new: a frame at every site. To discuss with us. Not done: a frame that changes from site to
site (only uniform frames here); what is written into the frame (by hand: linear in the body's stress between
two axes, p_a p_b / E, so a body at once sources it; into the direction: in proportion to the direction itself,
as before); Lean (the law is covered by `direction_law`; the frame as three unit quaternions and the long-wave
table are not stated); the field's own reading of a frame.
