# Run 1024: two bodies with the adopted step, joined to their field in three dimensions (2026-11-18)

The set-up of runs 1014 and 1018: 128^3 sites, two bodies with flip angles 0.3 and 0.6 in packets 7 sites
wide, 30 sites apart, at rest; the field by the rule in time with a coupling of 3; a uniform field of 0.02
under everything; 90 steps. The bodies now take the adopted step (the move, half the mass flip, the dwell flip,
half the mass flip; `Physics/Dwell.lean`), read the arriving field, and write per flip minus the slope of the
angle times the overlap just before that flip (`three_flip_momentum`). The field's momentum is counted through
the mean, between the two field values on either side of the step. `two1024.py [forced | paper1 | bare]`.

Predictions, written before the run.
M1. forced: the total momentum of bodies and field is constant to 1e-11 of the momentum a body gains.
M2. forced: each body writes a positive amount at every step; from step to step the amount of a body changes
    by less than 3%; over the last 30 steps it is within 2% of the forced amount of the law at rest at the
    field the body reads (mean over the body).
M3. Step by step the momentum a body gains equals the sum over its sites of the amount it writes times the
    slope of the field it reads, to 1e-12 of the gain.
M4. The momentum gained by the first body is within 10% of the gain with the clock alone in run 1018
    (5.44e-3) times the square of (what the two write per step here over 0.853 there).
M5. If the bodies write by the rule of paper I, m (1 - U/2) per unit weight, or their bare mass, the total
    changes by several per cent of a body's gain (the walk with two angles: 13 and 14% on the way).

Second part, `two1024.py alike`: does a body with its own field fall like a test body? Run 1021 found that the
walk with two angles does not (it wrote a third more and fell a third faster); run 1022 found 0.97 to 0.99 for
the adopted step with a heavy body (flip angle 1.2), where the large angle makes the amount depend strongly on
the field. Here lighter bodies: m = 0.3 and 0.6, 7 sites wide, in a field from outside
U = 0.02 + 0.002 sin(2 pi (x - centre) / 128) (slope 9.8e-5 per site at the body), 100 steps, once with a field
of its own (coupling 3) and once without.
What I expect, worked out before the run. A body's own field has no net force on it, so the force is the
amount times the slope of the outside field. But the body reads its own field together with the outside one:
the amount m / ruler falls by the own field U_own (mean over the body), and the momentum per unit of speed,
m x ruler^2 / clock, rises by 3 U_own. So with its own field the body should write less by U_own, gain
momentum less by U_own, and accelerate less by 4 U_own: the same (1 - 4U) by which any field slows the fall of
a test body in paper I. U_own at the centre of a bell 7 sites wide is about g m 0.114 / (2 pi): 0.016 for
m = 0.3, 0.033 for m = 0.6, less in the mean over the body (about 0.7 of it).
N1. Own field over none: amount 1 - U_own to 0.3% of one, with U_own the measured mean of the own field over
    the body (about 0.99 and 0.98).
N2. Gain of momentum per step: the same ratio as the amount, to 0.3%.
N3. Acceleration of the centre: 1 - 4 U_own, to a quarter of the difference from one (about 0.95 and 0.91).
This is a free packet, not a body held together by anything, so N3 is not yet a statement about whether bound
bodies fall alike (in general relativity that needs the body in equilibrium).

Results, first part (`res_forced_paper1_bare.json`, `log.txt`).
- M1 held: total momentum constant to 2.8e-13 of a body's gain (first body +1.011e-2, second -1.040e-2).
- M2 in parts. Each body's amount, summed over its sites, is positive at every step (0.362 to 0.384; 0.742 to
  0.773). From step to step it changes by up to 4.4% (first body: failed, I had said 3%) and 1.7% (second).
  "Within 2% of the forced amount at rest" failed, 1.19 and 1.04: the mistake of run 1013 once more, made in
  runs 1023 and 1024 on the same day. A packet 7 sites wide is made of moving parts and the forced amount
  counts their motion. Against the forced amount averaged over the momenta of the packet (worked out
  afterwards, `adopted1023.py lone` has the average): first body 0.3637 against 0.3693 at the field it reads,
  0.985. Site by site the amounts are not all positive (least -1.2e-4 and -2.9e-5; see run 1023).
- M3 held: step by step the gain of a body equals the sum of amount times slope, to 3e-15 and 1e-14 of the gain.
- M4 held, barely: the first body's gain over the estimate from the clock alone 1.097.
- M5 held: with the rule of paper I the total changes by 4.9% of a body's gain, with the bare mass by 4.6%.

Results, `alike`, first version (the outside field a sine; `log_alike.txt`). All three predictions failed.
  m = 0.3: own field 0.0072 (mean over the body); amount 0.977 (1 - U_own = 0.993); gain of momentum 1.006;
           acceleration of the centre 1.058 (1 - 4 U_own = 0.971)
  m = 0.6: own field 0.0259; amount 0.954 (0.974); gain 0.982; acceleration 0.924 (0.896)
The set-up was unfit, my fault. The packet with m = 0.3 has parts moving at 0.4 and is some 40 sites wide after
100 steps; in a sine of period 128 it then feels a third of the slope at the centre, and the packet with its own
field, which holds it together a little, feels more. So gain and acceleration here measure how the packets
spread. Rerun with an outside field of constant slope (a ramp; its jump is 64 sites from the body).
Second predictions, before the rerun (`alike` with the ramp, slope 1e-4):
N4. Gain of momentum per step, own field over none: equal to the ratio of the amounts to 0.3% (with a constant
    slope it is the amount times the slope, whatever the shape of the packet).
N5. Acceleration of the centre, own field over none: the ratio of the amounts times (1 - 3 U_own), to a
    quarter of its difference from one.
I do not predict the ratio of the amounts: the own field changes how fast the parts of the packet move, and
the amount counts that.

Results, `alike ramp` (`res_alike_ramp.json`, `log_alike_ramp.txt`): the outside field with a constant slope.
  m = 0.3: own field 0.0072 (mean over the body, 0.0096 at the centre); own field over none: amount 0.9774,
           gain of momentum 0.9780, acceleration of the centre 1.0010; width along the slope at the end 19.3
           against 20.3 sites
  m = 0.6: own field 0.0259 (0.0377 at the centre); amount 0.9542, gain of momentum 0.9485, acceleration 0.8974;
           width at the end 8.9 against 11.6 sites
- N4: held for m = 0.3 (the two ratios differ by 0.06%); for m = 0.6 they differ by 0.6%, twice my bound. The
  body's gain is the sum of amount times slope of all it reads, its own field included, and that sum held step
  by step (M3). With a strong field of its own, part of the momentum goes into that field as the body picks up
  speed.
- N5: failed for m = 0.3 (predicted 0.956, measured 1.001), held for m = 0.6 (0.880 predicted, 0.897 measured,
  inside a quarter of the difference from one). The two masses do not follow one rule. The own field also
  holds the packet together (the widths above), which changes how its parts move and with that both what it
  writes and its inertia. I cannot separate these in a free packet.
- So: no excess of the old kind (run 1021: 1.32 in the amount, 1.31 in the acceleration; here 0.95 to 0.98 and
  0.90 to 1.00). Whether a body with its own field falls like a test body is not answered by a packet that is
  flying apart. It needs a body held together, which we do not have.

Summary of run 1024.
- Two bodies with the adopted step, joined to their field in three dimensions: total momentum constant to
  2.8e-13 of a body's gain; step by step each body's gain is the sum of amount times slope (1e-14). With the
  rule of paper I 4.9%, with the bare mass 4.6%.
- Each body's sum is positive at every step and within 1.5% and 0.6% of the forced amount averaged over the
  momenta of its packet; it changes from step to step by up to 4.4% and 1.7%.
- A packet with its own field against one without, in a field of constant slope: it writes 2 to 5% less, gains
  momentum less by the same factor (to 0.6%), and its centre accelerates at 1.00 and 0.90 of the other.
- Predictions: M1, M3, M4, M5 held; M2 failed in two parts (4.4% against 3%; and the comparison with the amount
  at rest, the mistake of run 1013 again). The first `alike` set-up was unfit (a sine, and a packet that
  spreads over a third of its period): N1 to N3 all failed there. With the ramp N4 and N5 each held for one
  mass and failed for the other.
