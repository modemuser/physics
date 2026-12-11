# Run 1045: what in a step drags, light included (2026-11-18, probe; boxes W45, W42)

Where the papers stand (read again before this run). Paper II section 4: the two shares carry no rotation
(proven); dragging is put in as a vector label stamped on bits, read as g_0i = -4 L_i, with the coefficient 4
chosen so that moving matter looks boosted. In a body's energy it is the term + 4 L.p / (2 omega)^4: flow times
momentum. The step of section 7 has the clock and the ruler in it and no label. W42: with the label the pair
radiates -3/2 of general relativity's power; with a stress potential added, +1.

Question of this run: which change of the step (the quaternion step of runs 1040, 1041, on "each four by
itself") adds flow x momentum to the phase per step, for light as well as for matter. The test that tells a
drag from a shift of momentum: for light with momentum p along +x and along -x,
     drag:   the phase changes by +V p and -V p, going to zero with p;
     shift:  it changes by -+ b x (speed), the same size at every p.
Light can only be dragged where it is already slowed (a uniform field under everything): on the lattice
nothing goes faster than one site per step.

A step has three hops in it: the one in the move (A in A Gamma), the one in the mass (the flip about A) and the
one in the dwell (the flip about X A). A phase e^{i eps e_x} on a hop shifts the momentum of that hop.
Candidates:  C1 the phase on all three hops;  C6 on the mass hop and the dwell hop;  C7 on the dwell hop only;
C8 on the mass hop only;  C9 on the move's hop only.
Predictions.
G1. C1 is a pure shift of momentum: the phases are those without it at p_x - eps, exactly.
G2. Guess: C7 (the dwell's hop out of step with the move's) is a drag: for light the change of phase is
    proportional to p_x and of opposite sign for the two senses. C8 does nothing to light (no mass).
    I do not know the size; if it is a drag I give the flow speed per unit eps.

Results, first part (`drag1045.py`, `res_drag.json`; dwell angle 0.45, light's speed 0.900).
G1 held: 1e-15.
G2 failed. A phase on the dwell's hop, the mass's hop, or both, changes the phase per step by nothing at first
   order, for light and for mass 0.3, along and across (0.0000 in every entry). A phase on the move's hop alone
   is the same as on all three: a shift of momentum (light: -0.900 / +0.900 at every momentum, not going to
   zero). With different phases on the mass's and the dwell's hop and a mass, sizes are not kept (1e-4): those
   two rows are not steps.
   Why none can work, after the run: in "the move times one quaternion" the momentum enters the law only
   through the move's phase nu0, and nu0(p) = nu0(-p). Every such law is even in the momentum, up to a shift.
   Also a link's pair of amplitudes is turned by a 2 x 2 unitary, which sends back the same share from either
   side: a link cannot make things wait longer one way than the other.

Second part, worked out after the first failed (`offset1045.py`; from the law only, no step built).
A uniform label is, in general relativity, the same as resetting the clocks from place to place: t -> t + a x.
In the model's words: the step count read at a neighbouring site is offset by a steps per site along x. A wave
e^{i(p x - E t)} then has E = E0(p_x - E a): its momentum is shifted by its own phase per step times a. That is
a shift in proportion to the energy, which is what a fixed phase on a hop cannot be.
Prediction, written before the numbers: the change of the phase per step is -c^2 a p_x for light and for light
bodies alike (c the speed of light in the field underneath), nothing across; heavy bodies (flip angle of order
one) less, as with falling.
Result: change over (a p_x), for p_x = +-0.02 ... +-0.3; -c^2 = -0.811:
   light       -0.796 / -0.826 (mean -0.811) at every momentum
   mass 0.05   -0.787 / -0.833 ... -0.786 / -0.815
   mass 0.3    -0.672 / -0.883 (mean -0.777) ... -0.753 / -0.781
   mass 1.0    -0.235 / -0.588 (mean -0.41)
   across the flow: 1.5e-5 and 4.4e-5.
The difference between the two senses is of second order in a. Held: light and light bodies are carried alike,
by the flow -c^2 a; the heaviest bodies less (a lattice effect of the large flip angle).

Summary.
- No change of the quaternion step on a link drags. Reason above.
- An offset of the step count between neighbouring sites drags light and matter alike. A uniform offset is
  only a relabelling (nothing to see). What cannot be relabelled away is an offset that does not close round a
  loop: go round and come back one step later. That is the circulation of paper II's section 4 (the square),
  and the label L_i would be this offset per site. The rule at every site stays what it is.
- This is a reading by hand plus a calculation from the law. No step with an offset that does not close has
  been built. It is a new way to say what the label is: to discuss with us before anything is built or
  written into the papers.
- Predictions: G1 held; G2 failed; the offset prediction held.

Added after the hostile read. The second part measures nothing: `offset1045.py` solves the assumed
E = E0(p - E a) and compares it with its own first-order expansion. "Held" there means only that the
expansion is right; -0.811 for light is the mean of -0.796 and -0.826. The test of the offset is run 1046.
