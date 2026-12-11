# Run 1088: the frame as a field with a rule in time (2026-11-20; probing)



## The build (one tilt, y towards z, angle phi(x) at every site; 64^3)

- The step: as adopted (uniform field 0.02 under it, held fixed here so that only the frame acts), but the
  middle part of the move, along y, has a turn of the spin about x by -phi/2... before it and the turn back
  after it, at every site, on both halves of the body: exp(+i phi sigma_x/2) before, exp(-i phi sigma_x/2)
  after. That makes the y move go along y cos(phi) + z sin(phi).
- What the body writes at a site: minus the slope of its phase per step in phi at that site. Both turns have
  the generator sigma_x/2 at the site, with opposite signs, so the amount is the spin about x at the site
  before the y move less the spin about x there after it. It is the single amount, written at every step.
- The rule in time for phi: the field's own rule, phi_new = 2 mean8(phi) - phi_old + 2 g_phi x amount, read and
  written through a site with its eight neighbours, as for the field. By the table of the energy weights
  (`EnergyWeights.weights`), phi = -4 W_yz and the energy of W_yz counts 4 W_yz^2 = phi^2/4, so g_phi = 4 g.
By hand: with this sign the tilt a body lays down is minus four times the potential of its stress p_y p_z/E.

## Tests and predictions
A. A fixed uniform tilt 0.1, a packet with momentum (0, 0.3, 0.25), width 5: the phase per step is the law's
   (averaged over the packet) to 1e-4; the total written per step is minus the slope of that phase in the tilt,
   taken from two runs at 0.1 +- 0.01, to 1%.
B. The tilt grown by the body itself from nothing, g_phi = 0.4, 50 steps: momentum of body plus tilt field
   constant to 1e-10 of what the body gives up. The tilt beside the body is negative (minus the potential of a
   positive stress).
C. A tilt given from outside and fixed, a bump of height 0.05 and width 8 beside the body's path, the body
   passing with momentum (0, 0.3, 0.25): the body gains momentum along x, towards or away from the bump, equal
   to minus the sum over steps of (slope of the phase in the tilt) x (mean slope of the tilt over the body), to
   5%.
D. The same bump and a body at rest: no momentum gained (1e-6): a tilt does not move a body at rest.

## Results (`field1088.py`, `res_field.json`; the passing body redone with all three components, `res_pass.json`)

A. Uniform tilt 0.10: phase per step 0.502255; its slope in the tilt +0.11826; written per step -0.1235
   (between -0.129 and -0.116 from step to step): written over minus the slope 1.044. The sign and size are
   right; my 1% FAILED (4%, with a wobble of 5%).
B. The tilt grown by the body from nothing: momentum of body plus tilt field along y and z constant to
   2e-16 and 1e-15, where the body's own changes by 7e-5 and 6e-5: exact, as the general theorem says.
   Along x it is not constant (6e-6 against the body's 2.4e-5). That is not the frame: the sign of the dwell
   is the parity of x, so the step is the same only after two sites along x, and the earlier runs of the body
   on both sublattices tracked y alone. The tilt beside the body is negative (-2.3e-4 six sites away after 50
   steps), as minus the potential of a positive stress. B held for y and z.
C. A body passing a tilt given from outside: it is deflected in the direction the slope of A says, in both
   geometries; in size 1.23 and 1.18 (y, z) of the first-order estimate for a bump beside its path, 1.07 and
   1.04 for a bump ahead and to the side. My 5% held in the second and FAILED in the first. (My first version
   compared along x only, the axis on which the body's momentum is not well defined; void.)
D. A body at rest in the same bump gains 1.7e-5 in 30 steps, where the passing body gains 3e-3: half a per
   cent of it, not the 1e-6 I said. FAILED as written; a body at rest is nearly, not exactly, unmoved (a
   packet at rest has momenta in it).

## Reading

- One tilt of the frame can be a field of the same kind as the field itself: the body reads it through the
  turns round the y move and writes into it, at every step, the change of its spin about x at the site
  during that move; the rule in time is the field's own.
- With that, momentum of body and tilt field is kept exactly (y and z), the body lays down minus the
  potential of its stress, and another body is deflected by the tilt's slope times its own stress.
- Not exact, and not understood to better than 4% to 20%: the size of what is written against the slope of
  the energy (a wobble from step to step), and the size of the deflection.
- Not done: the other two tilts and all three at once; the lengths (the spread); two bodies exchanging
  momentum through the tilt; a wave of the tilt; the field's own stress writing into it (needed for bodies at
  rest); Lean. And the x axis is special for the body on both sublattices, which is older than the frame.
