# Run 1041: the quaternion step on the lattice, and what it writes (2026-11-18, probe; boxes W39, W40)

Follow this lead, use what we found, see its limits. First limit to look at: the amounts written, where
the adopted step has its trouble (single sites take back; the square root near a flat field, W40).

Worked out before the run. The hop A swaps the two amplitudes of one link (the one counted from this end and
the one counted from the other end). So the quaternion Q acts on that pair, link by link:
   new phi(x, e) = q0 phi(x, e) + (-i qA + qK chi_e) phi(x + e, -e),
and with X = chi the three units are the three turns of that pair. The angles may differ from link to link:
mu = m x ruler and cos(theta) = clock over ruler at the field on the link (mean of its two ends), q0 = cos(theta)
cos(mu), qA = cos(theta) sin(mu), qK = sin(theta). One step = Q on every link, each four turned around by itself
at every site, every amplitude counted from the other end. Every step is the same; nothing alternates in time.
The amount written on a link (the forced one, as in eq:perstep): minus the slope of Q in the field, taken
between the amplitudes after and before Q; half of it goes to each end.

Set-up (`lattice1041.py`): a grid of 32^3 sites, period 32; a packet at rest, 4 sites wide, mass 0.3, built from
the travelling waves of the step with the phase near +E; a field given from outside (not joined: the thing's
own field is not fed back in this run).

Predictions.
L1. In a field that differs from site to site (random, 0.01 to 0.05) the sum of squares is kept to 1e-12.
L2. Uniform field 0.02: the total written per step is the same at every step to 1e-10, and equals minus the
    slope of the law in the field, averaged over the momenta of the packet, to 1e-5. The phase per step of the
    packet equals the law averaged over its momenta to 1e-6.
L3. Site by site, the test. Guess: on single links the amounts are large and of opposite sign on the two fours
    (as the dwell's sign is), and at a site the eight add up to a steady positive amount: one width from the
    centre the amount at a site, over the weight there, stays within 1% of its mean over 40 steps, at a field of
    0.02. For fields of 1e-3 and 1e-5 I do not know: if the swing grows as one over the square root of the
    field, W40 is still there in this form.

Results (`lattice1041.py`, `res_lattice.json`; grid 32^3, mass 0.3, packet at rest 4 sites wide).
The step on the lattice against the 8 x 8 matrix on a plane wave: 7e-15.
L1 held: sum of squares off by 1e-16 after 5 steps in a random field.
L2 held for the amounts: written per step = the forced amount averaged over the packet, and the same at every
   step, at all three fields:   0.02: 0.483790 / 0.483790 (swing 2e-15);  1e-3: 0.501534 / 0.501534 (1e-14);
   1e-5: 0.502493 / 0.502502 (6e-14). The total stays finite as the field goes flat.
   The phase per step: 0.349683 against the law's 0.349694: off by 1e-5, not the 1e-6 I said (I took the phase
   of the mean overlap, which is not the mean phase).
L3 failed. Amount over weight at a site is not within 1%: it drifts by 0.18 to 0.25 over 40 steps (the packet
   spreads), and the share of negative amounts is 0.1% at a field of 0.02, 5.5% at 1e-3, 170% at 1e-5.

Diagnostics (`diag1041.py`, `width1041.py`), not predicted.
- At one site the amount does not go back and forth from step to step: at (2,2,2), field 1e-5, the part from
  qK over the weight is +1.299 +1.306 +1.309 +1.308 +1.303 ... over the first steps. It is a pattern in space
  that stands still, not a taking back in time.
- It comes from the part of Q along the hop with the sign of the four (slope in the field 6.6, 31.5, 316 at
  0.02, 1e-3, 1e-5: one over the square root of the field). Totals of the three parts at 1e-5: -0.495 (q0),
  +0.244 (qA), +0.754 (qK); the sizes of the qK part at the sites add up to 2.30.
- It falls fast with the width of the packet. The qK part away from its total times the weight, sizes summed,
  over its total:    field 1e-3: 0.53, 0.31, 0.11, 0.033 for widths 3, 4, 6, 8
                     field 1e-5: 4.8, 2.7, 0.60, 0.049
  and the share of negative amounts is zero from width 6 (1e-3) and width 8 (1e-5). From width 4 to 8 it
  falls by 10 to 50, at least as the cube of the width; the adopted step's pattern falls as one over the width.
  At a fixed width it still grows as one over the square root of the field (0.31 to 2.7 for a field 100 times
  flatter).

Summary. The quaternion step runs on the lattice: Q acts on the two amplitudes of a link, with angles that may
differ from link to link; sizes are kept in any field. It writes the forced amount, the same at every step,
finite as the field goes flat. The square root is still there (W40): narrow things take back at some sites
near a flat field. But the pattern stands still in time and falls at least as the cube of the width, so a
body 8 sites wide writes no negative amount even at a field of 1e-5. Not done: joined to its own field
(momentum, fall, a lone body, two bodies); a field with a slope; spin.

Corrections after the hostile read of 18 Nov (checked by me, `check64.py`, `res_check64.json`).
- RETRACTED: "falls at least as the cube of the width", "a body 8 sites wide writes no negative amount even at
  a field of 1e-5", "zero from width 6 (1e-3) and width 8 (1e-5)". On the 32^3 grid the wide packets were not
  packets: the mode k = 0 carries 28%, 73% and 96% of the weight at widths 4, 6 and 8. On 64^3 (3%, 11%, 25%):
      field 1e-3:  pattern over total 0.534, 0.315, 0.135, 0.071;  negative share 13.5%, 5.6%, 0.8%, 0.08%
      field 1e-5:  pattern over total 4.79, 2.75, 1.10, 0.53;      negative share 290%, 169%, 61%, 23%
  for widths 3, 4, 6, 8. Widths 3 and 4 agree between the grids; 6 and 8 do not. From 4 to 8 the pattern falls
  by 4.5 and 5.2: about the square of the width, and width 8 is still not free of the grid. A body 8 sites
  wide does take back at some sites, at both fields.
- What stands: the total written is the forced amount at every step and finite as the field goes flat; at a
  site nothing goes back and forth in time; the pattern grows as 1/sqrt(field) and falls with the width, faster
  than the adopted step's 1/width.
- Line "drifts by 0.18 to 0.25 over 40 steps": at a field of 1e-5 the site (2,2,2) swings by 0.84.
