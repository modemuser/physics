# Run 1010: the forced amount for a body in motion, read from its own amplitudes (2026-11-17)

`Source.lean`: without a field a body must write E + p E'(p) per step. Readings in the body's own terms, exact for
E = sqrt(m^2 + p^2) (`beats_and_crossings`, `run_rates`, `run_squares`):
- its mass once per beat of its own clock (m/E beats per step) and twice its momentum per site crossed;
- E + p per step while it runs right, E - p while it runs left;
- as a zigzag with runs L_r, L_l (L_r L_l = 1/m^2): each run writes the square of its length, m^2 L^2.

Question: can the amount be read off the body's amplitudes locally, step by step? Paper I's body in one dimension is
the walk with a right-moving and a left-moving amplitude, flip angle m, dispersion cos E = cos m cos p. Candidate
rule, "paced by phase": at each site and step write
    (phase turned per step) x (weight) + (phase per site) x (weight moving right - weight moving left).
For a plane wave the first is E, the second p, and the net weight moving right is E'(p) exactly (the usual
argument for the group velocity of such a walk). So the sum over sites should be E + p E'(p).

`walk1010.py`: 4096 sites, a packet 80 sites wide of positive energy at momentum p0, 200 steps, the rule read at
steps 100 to 110.

Predictions, written before the run.
M1. Written per step over E + p E'(p), with the lattice E: 1 to 1e-3 for (m, p0) = (0.1, 0), (0.1, 0.05),
    (0.1, 0.2), (0.1, 0.5), (0.02, 0.3); for m = 0 it is 2 p0 to 1e-6 (light writes twice its energy).
M2. The packet's centre moves E'(p0) sites per step, and the net weight moving right equals that, both to 1e-3.
M3. The reading "mass per beat plus twice momentum per site" is exact only for sqrt(m^2 + p^2). On the lattice the
    body's own phase rate E - p E' differs from m dE/dm by less than 0.5% for p0 <= 0.2 and by a few per cent
    at p0 = 0.5.

Results (`res_walk.json`).
- M1 held for five of six cases, missed at rest. Written over E + p E'(p0): 1.0042 (m = 0.1, p0 = 0), 1.0010
  (0.05), 0.99988 (0.2), 0.999994 (0.5), 0.999998 (m = 0.02, p0 = 0.3), 1.000000 for light. The miss at rest is the
  packet's own spread of momenta (1/80): its mean energy is 0.10039, and the target was taken at p0 alone. My
  tolerance did not allow for that.
- M2: the centre of the packet moves by exactly the net weight moving right (0.44257 and 0.44257, equal to 1e-5 in
  every case). Against E'(p0) the two agree to 5e-4 except at (0.1, 0.05), where they are 0.7% low, again the spread.
- M3 wrong as stated. The body's own phase rate E - p E' on the lattice is within 0.3% of the continuum m^2/E in
  every case (0.019672 against 0.019612 at p0 = 0.5). What differs is m dE/dm, which I had taken as its lattice
  form: 1.4% off at p0 = 0.2 and 9.4% at p0 = 0.5. The lattice dispersion is not homogeneous in m and p, so
  "mass per beat" has to be read as the own phase rate, not as m dE/dm.

So the forced amount of a moving body can be read off its own amplitudes, locally and step by step: phase per step
times weight, plus phase per site times net weight moving right. Not done: three dimensions, a field, and joining
this to the rule in time.
