# Run 1052: the offset of the step count on the octonion's links, in three dimensions (2026-11-18, probe; box W45)

Try putting the step-count offset on the octonion's links in three dimensions.
Why: the offset has only been shown on a ring in one dimension with the plain two-mover walk (runs 1046,
1047). Run 1051 showed that no turn of the octonion at a site drags; the candidate is this offset on links.

Set-up (`links3d1052.py`). Grid 48^3, period 48. Every site holds one octonion (eight numbers; the run uses
complex ones, that is two real copies). One step: each site adds what its eight neighbours send through the
three mirrors (run 1051, K1), then the mass flip. No dwell flip (flat field): with the dwell taken +theta and
-theta in turn a count that is off by one step round a loop cannot be matched (run 1047, point 5).
Offset links: the links between the planes x = c-1 and x = c. A hop from c-1 to c arrives one step later (it
uses the sender's amplitude of one step before); a hop from c to c-1 arrives one step earlier (it uses the
sender's amplitude of the same step, which is computed first).
  sheets   four whole planes (c = 6, 18, 30, 42): a uniform offset of 4/48 steps per site along x.
  line     one plane (between x = 23 and 24) cut off at a line: only links whose middle has y > 24. Round the
           line the count does not close. (The box is periodic, so the half-plane ends on a second line at the
           edge of the box.)
Packets 5 sites wide, built from the body's waves with positive phase; light (mass 0) and mass 0.3.

Predictions.
V1. sheets: light going round along +x takes 4.00 steps more for one lap than without sheets, along -x 4.00
    less (to 0.05); mass 0.3 likewise to within 0.3 (the centre of a spreading packet is less sharp). A packet
    going along y is not changed (0.00 to 0.02).
V2. line: after 24 steps a packet of light that goes through the half-plane along +x is 1.00 site behind
    where it is without the half-plane (one step late), along -x 1.00 site ahead (one step early); a packet
    that passes on the other side of the line (y < 24) is where it would be (0.00 to 0.02).
V3. Sizes: I do not know. Guess: the plain sum of squares stays within 2% of its start over 100 steps in both
    set-ups and does not grow. If it grows near the line, the offset as built here does not exist there.

Results, timing of packets (`links3d1052.py`, `res_links3d.json`).
V1 failed as measured: four sheets: light +4.21 / -4.14 steps per lap (I said 4.00 to 0.05); mass 0.3
   +5.19 / -5.12 (I said within 0.3 of 4); along y +0.07 and +0.13 (I said 0.00 to 0.02).
V2 failed as measured: through the half-plane +0.81 sites behind, the other way 0.71 ahead (I said 1.00);
   on the other side of the line 0.08 (I said 0.00 to 0.02); aimed at the line 0.64.
V3: the plain sum of squares moves by 2 to 7% and does not grow over 100 steps.
Why the timing is not clean (worked out after the run): with offset links the amplitudes of one step of the
run are a slanted cut through time (beyond a sheet they belong to one step earlier), and a packet spreads. The
centre of a spreading packet on a slanted cut is not a clock, and the plain sum of squares is not the kept
quantity. The ring had the same for matter (4.14 for 4, run 1047).

Results, exact comparison (`exact1052.py`, `res_exact.json`; grid 32^3, a packet 2 sites wide, 8 steps,
compared only where the edges of the box cannot have reached). The first version of this check was spoiled:
packet 3 sites wide starting 8 sites from the edge of the box, where the count cannot be matched; the mismatch
spreads inward at a site per step (difference 0.09). Redone:
- A whole sheet. The run with the sheet equals the plain run, read one step earlier beyond the sheet,
  amplitude by amplitude: 3.6e-16 (light), 4.1e-16 (mass 0.3) of the largest amplitude. So on the octonion
  body in three dimensions a sheet of offset links is exactly "one step later beyond it" and nothing else.
- A sheet that stops at a line (the packet aimed at the line). Away from the line the same holds to rounding
  (2e-17 at 7 to 9 sites after 2 steps). At the line the run differs from the relabelled plain run by 0.2 to
  0.3 of the largest amplitude, and the difference spreads outward at about a site per step (0.07 at 7 to 9
  sites after 8 steps). The line is where something happens: it scatters.

Summary.
- The octonion body on the lattice takes the offset on its links with the rule at every site unchanged.
- A sheet by itself does nothing that can be seen locally: it is a relabelling of the steps (exact).
- What cannot be relabelled away is the line where a sheet ends. A wave that meets the line is changed
  there, strongly for one whole step of offset, and the change travels out from the line.
- So dragging, in this form, would be made of such lines: none needed where the count closes, more of them
  where it does not. Not built: many lines, what makes them, how sizes are counted exactly with a line (the
  plain sum of squares is not the kept quantity).
- Predictions: V1, V2 failed as measured (a poor measure, not the offset); the exact comparison was not
  predicted in numbers; my first exact check was spoiled by the edge of the box.
