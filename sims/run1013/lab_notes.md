# Run 1013: the whole-step walk in three dimensions, in a field (2026-11-18, overnight)

`Dirac3.lean` proves the law of the walk at a given momentum with the same angles everywhere:
sin^2 E = sin^2 mu r^2 + cos^2 theta (1 - r^2), r the half trace of the move. This run asks whether the walk
follows a field when the angles change from site to site: mu = m N(U), cos theta = N(U)/L(U),
N = (1 - U/2)/(1 + U/2), L = (1 + U/2)^2, in the static field U = M/r of a body at the centre.

The walk (`walk1013.py`): four complex amplitudes per site (two handednesses, two spin states each) on a cubic
grid of 128^3 points (the lattice of the papers is one of its four interleaved copies; a step moves every axis by
one, so the copies never mix). One step: for the first handedness move along z, then y, then x by +1 or -1
according to the spin along that axis; for the second handedness the inverse order and directions; then turn the
two handednesses into each other by the angle mu + theta at even steps and mu - theta at odd steps.

Tests.
  free   uniform angles: velocity of a packet (width 8 sites) along an axis, a face diagonal and a body diagonal
         against the group velocity of the proven law.
  fall   a body (m = 0.3) at rest 30 sites from a mass M = 1: its gain of momentum per step.
  bend   light (p = 0.8) passing the mass M = 1 at 24 sites: its change of direction over 90 sites.

Predictions, written before the run.
T1. free: the velocity agrees with the group velocity of the proven law to 2% in size and 0.02 rad in direction,
    for light (mu = 0, theta = 0.3, |p| = 0.5) and for a body (mu = 0.2, theta = 0.3, |p| = 0.5), in all three
    directions. Light runs at about 0.95 sites per step in every direction.
T2. fall: the gain of momentum per step is the packet's mean of (m/(1 + U/2)^2) x grad U to 3%, towards the mass:
    about 3e-4 per step.
T3. bend: the direction of the light turns towards the mass by the angle a ray turns in the same field
    (refractive index L/N), to 5%: about 0.15 rad, close to 4M/b x (the share of the path covered). With theta = 0
    everywhere (no ruler) light does not turn at all.

Results, first pass.
- T1. The phase per step of the walk equals the proven law to five digits in all six cases (0.47576, 0.47074,
  0.51316; 0.51218, 0.50760, 0.54647). Directions agree to 0.006 rad. Speeds came out 3 to 4% low. Two causes, both
  mine: (a) the packet with one spinor everywhere holds 0.8% of the other branch, which runs the other way; after
  projecting onto the right branch (`project`) the deficit is 1.8%; (b) the rest is the packet's spread of momenta:
  the measured speed equals the group velocity of the law averaged over the packet to five digits (0.92645 against
  0.92645; 0.84400 against 0.84401). Also my first measurement of the centre failed for wide packets on the
  periodic grid; it is now tracked every four steps.
  Wrong in T1: "light runs at about 0.95 in every direction". At |p| = 0.5 the law itself gives 0.943 along an
  axis and 1.076 along a body diagonal. The half trace r = c c c - s s s has a term of third order, p_x p_y p_z,
  so the walk's speed depends on direction at first order in |p|. It is isotropic only for small momenta.
- T2 wrong: the gain of momentum is 1.22 times my prediction (-3.90e-4 against -3.20e-4). I had used the formula
  for a body at rest. A packet 7 sites wide has momenta of 0.07 per axis, and that motion couples to the field
  too (through the ruler): by hand the law gives about +25%.
- T3 wrong: the light turned by 0.229 rad, 1.41 times the ray in a continuous medium (0.162). At p = 0.8 the
  law is far from E = c |p|. The packet also drifted 6.8 sites sideways, across the plane of the turn: the
  third-order term again. Without the ruler light does not turn at all (0.0000), as predicted.

So the comparisons were made against the wrong thing. The right question is whether the packet moves by its own
proven law: Hamilton's equations with H(x, p) = E of `dirac3_dispersion` at the local angles.
Second pass, prediction (before the run): the walk's mean momentum and position after the run agree with the mean
of 300 rays of that law, drawn from the packet's spread of positions and momenta, to 3% of the change, for the
fall and for the bend, including the sideways drift.

Results, second pass (rays drawn in mirrored pairs, 3000 of them; my first 300 unmirrored rays were too noisy).
- fall: momentum after 60 steps -0.02330 (walk) against -0.02391 (rays of the law): ratio 0.975. Held (3%).
- bend, M = 1: change of p_y -0.1835 (walk) against -0.1809 (rays): 1.4%. End position (110.75, 81.75, 57.23)
  against (110.82, 81.59, 56.93); p_z 0.0286 against 0.0268. The sideways drift is the law's own. Held.
- bend, M = 0.25: -0.0392 against -0.0390 (0.5%); end positions agree to 0.1 site.
So the walk moves by Hamilton's equations for its proven law, with the angles taken from the field at each site.

The limit of long waves (`res_limit.json`): one ray of the law past M = 0.25 at 24 sites, against the ray of a
continuous medium with index L/N (turn -0.03757 rad; 4M/b times the share of the path covered is -0.03676):
  |p|     turn over continuous medium    sideways drift (sites)
  0.8     1.301                          -1.77
  0.4     1.059                          -0.71
  0.2     1.015                          -0.34
  0.1     1.005                          -0.17
  0.05    1.002                          -0.08
  0.025   1.002                          -0.04
The law's rays go over to those of general relativity as the wave gets long; the difference falls with the square
of |p|, the sideways drift in proportion to |p|.

What stands and what does not.
- Stands: the walk has whole steps, every axis moves by one at every step, it feels clock and ruler, and it
  follows the field by its proven law. For long waves that law bends light as general relativity does and lets a
  slow body fall as Newton does.
- Does not: at wavelengths of a few sites the walk is not isotropic (speed 0.94 along an axis and 1.08 along a body
  diagonal at |p| = 0.5), and light drifts sideways. Both come from the term of third order in the half trace,
  c c c - s s s. They vanish in proportion to |p|, which is slow.
- Not tested here: the walk joined to the field it writes (three dimensions), and the square root at a flat field.
