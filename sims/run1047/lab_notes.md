# Run 1047: does a body's own winding give the offset, and of what size? (2026-11-18, probe; box W45)

Our picture: time is a straight line with a spiral round it; a hand on every site; the hands can wind round
a loop. My idea from the last message: a turning body's own amplitude winds round its axis; winding over
pitch is a time; that might be the offset that drags.

Worked out before the run (by hand).
1. A body moving with momentum p has the amplitude e^{i(p x - E t)}. Its surfaces of one phase are tilted:
   t = (p/E) x. So the body's own tilt is p/E steps per site: winding per site over pitch. For paper I's body
   p/E is its speed v.
2. Paper II fixes the label by asking that moving matter look like matter at rest, boosted. For light near the
   body that means: where the field slows light to c (= clock over ruler, about 1 - 2U), light is carried
   along by (1 - c^2) v. That is the old formula for light in moving water (Fresnel's), and to first order
   (1 - c^2) v = 4 U v: the 4 of the label is 1 - c^2.
3. Run 1045 (from the law): an offset of a steps per site carries things by -c^2 a. So the offset needed is
   a = -(1 - c^2) v / c^2, to first order -4 U v: the body's own tilt, times 1 - c^2 over c^2, backwards.
   For a body turning round an axis the tilts of its parts add up round a loop; far away the offset round a
   loop of radius r is 4 pi J / r steps = 2 U(r) x (2 pi J / M): twice the field times the climb per turn of
   the body's own spiral.
4. This does not say what carries the offsets out to r. It says what the size has to be, and that the source
   is the body's winding (its momentum), which is what paper II's forced source of the label is already.
5. A constraint seen while setting up: the adopted step takes its dwell flip +theta and -theta at even and odd
   steps. Across a link with an offset of one step, even and odd change places. Round a loop that only fits if
   the offsets add up to an even number.

What the run measures (`fresnel1047.py`): the statement of run 1045 that the referee rightly called a
calculation. A ring of 400 sites, one dimension, the adopted step (half mass, dwell +-theta, half mass, move)
with theta = 0.45 so that light goes at 0.90; four links with an offset of one step, evenly spaced (a = 0.01
steps per site), the dwell's sign following the local count.
Predictions.
F1. The kept sum (sites, plus what waits in the four links, minus the four early copies) is kept to 1e-12.
F2. Lap time of the centre of a packet: with the four links, 4.00 steps more going + and 4.00 less going -,
    to 0.1, for light and for mass 0.3 (momentum 0.3). So the speed changes by -+ c^2 a (v^2 a for matter) to
    first order: for light from 0.861 (the packet's speed without links) by about 0.0074.
F3. Sizes of point 1 on the lattice (from the law, no run): tilt p/E against speed for the adopted step.

Results (`fresnel1047.py`, `res_fresnel.json`).
F1 held: 4e-13.
F2: light held exactly: lap 449.33 plain, 453.33 and 445.33 with the four links (+4.000, -4.000); its speed
    changes by -0.00786 and +0.00800, against -+ c^2 a = 0.00792. This is now a measurement on a lattice with
    slowed light, not a calculation. Matter (mass 0.3): +4.141 and -4.133: outside the 0.1 I allowed. The
    method is not that good for matter with a dwell: the two plain laps, which must be equal, come out as 659.73
    and 660.89. So for matter: four steps to within the method's error of about one step; not better.
F3 (from the law): the tilt p/E is not the speed on the lattice or in a field. Mass 0.3, no field: 0.557
    against 0.540 at p = 0.2 (3%). In a field (dwell 0.45, c = 0.90): 0.621 against 0.480: the tilt is the
    speed over c^2 (0.480 / 0.811 = 0.592) and a lattice part on top. Heavy body (mass 1): 0.198 against 0.127.
    1 - c^2 over 4U with paper I's clock and ruler: 0.998, 0.979, 0.901 at U = 0.001, 0.01, 0.05.

What follows (by hand, from points 1 to 3 and F3). Since in a field the tilt is v / c^2, the offset needed is
   a = -(1 - c^2) x (the body's own tilt p/E),
with no other factor: where the body's field slows light to c, the step count is tilted back by the share
1 - c^2 of the body's own tilt. To first order that is paper II's label with its 4 and its forced source (the
momentum, which is the winding). On the lattice "winding over pitch" and "mass times speed" differ by a few
per cent for bodies with a large flip angle; the forced source is the winding.

Summary.
- Measured: links that offset the step count carry slowed light by c^2 a, in whole steps, sizes kept.
- The size rule: offset = -(1 - c^2) x the body's own tilt. The 4 of the label is 1 - c^2 (light in a moving
  medium). The source is the body's winding.
- A constraint: with the adopted step (+theta, -theta in turn) the offsets round any loop must add up to an
  even number of steps. The steady ruler of run 1039 would not need that (not checked).
- Not shown: what carries the offsets from the body out to where light is slowed; nothing here derives the
  rule, it is what "moving matter looks boosted" needs. Nothing in Lean.
- Predictions: F1 held; F2 held for light, missed for matter by 0.04 beyond the allowance, with a method not
  good enough; F3 no prediction.
