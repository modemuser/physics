# Run 1120: the spin read against the curl of the flow (2026-11-20; probing)



What fixes it. A body at rest in a flow drifts with velocity v = -(E_rest d^2E/dp^2) F (run 1117). Where F has
curl the drift swirls and the frame turns at half the curl of v. A spin should turn with the frame, at that
rate. With phases on the links alone it turns at twice that (the same doubling as in run 1119, by hand).
Missing piece: at every cell, a turn of the spin about the curl of F by the angle
      2 kappa |curl F|,   kappa = (E_rest d^2E/dp^2) / 4,
of the sign that slows the turning. Then the rate is the frame's. Nothing free but the sign and whether
both halves of the body take the same sign.
Build: a flow given from outside, F_z = -eps sin(q (y - y0)), eps = 0.5, q = 2 pi/64; its curl is along x,
-eps q cos(q (y - y0)). A packet at rest, spin up, width 5, at y0. Spin read as P^+ sigma P + M^+ sigma M;
only the ANGLE it turns through is used. 30 steps.

## Predictions
C1. Link phases alone: the spin turns about x at 2.0 times the frame's rate (within 10%).
C2. With the extra turn, for one choice of sign (the same on both halves): 1.0 times the frame's rate
    (within 10%). The other sign gives 3 times.
C3. With that term the body writes the curl of its spin density as well, and by run 1119's figures the
    spin is then counted 0.9 to 1.0 times in what is written (computed from the measured spin; mass 0.3).

## Results (frame's rate 0.01891 per step; spin of the packet at the start (0, 0, 0.8025))
   no flow:                       rate 0.000000
   link phases alone:             1.704 of the frame's rate
   extra turn, same sign on both halves (+,+):   0.851
   extra turn, (-,-):             2.550
   extra turn, opposite signs on the halves:     1.688, 1.716 (the two halves cancel)
C1. FAILED its bound: 1.70, not 2.0 (15% low).
C2. FAILED its bound: 0.85, not 1.0 (15% low); the other sign 2.55, not 3.
    But the two are in the ratio 0.851 / 1.704 = 0.4994: the extra turn of size (E_rest d^2E/dp^2)/4 halves
    the spin's turning exactly, and adds or takes away 0.85 of the frame's rate either way. So the build is
    as intended; it is my figure for "the frame's rate" against which both are 15% low. Not explained
    (0.852 is close to the fourth power of the dwell's cosine, 0.8525; one case, not a finding).
    The sign is the same on both halves of the body.
C3. Held by arithmetic from run 1119: flipping the spin of a body at rest wrote b = 1.6775; the extra term
    writes the curl of the spin density, whose moment is -1/2 of the measured spin each way (0.4447 for
    that packet); b becomes 0.788 and the spin is counted 0.92 times (a = 0.859). Not run as a balance.

## What it means
A turn of the spin at each cell about the curl of the flow, by a quarter of the drift's unit times the curl
(twice that as an angle), halves what the link phases do to a spin, exactly, and then the body writes its
orbital turning plus its spin about once. That is the piece that separates a flow from a vector potential.
Against the rate at which the dragged frame itself turns (half the curl of the measured drift) the spin
then turns at 0.85, not 1: at mass 0.3 the lattice's spin answers the link phases 1.70 times, not twice.
Open: that 15% (mass, field, packet width not varied); the momentum balance with the extra term written;
a steady turning body; all of this belongs with the follow-up on matter as much as here.
