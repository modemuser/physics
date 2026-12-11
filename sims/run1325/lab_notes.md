# Run 1325: a phase round the wall between the slits (Aharonov-Bohm gap)

## Searched first
registry find "Aharonov Bohm", "flux loop phase fringes", "vector potential gauge": no record has it. seen.py: only the
named-gaps note. Read: MAT-024 (gauge: a phase on links), MAT-025/BOD-048 (a phase round a loop is seen), WAL-186,
BOT-014 + TopDown/Rule/ComplexEventGauge (gauge_net: wire-phase relabelling unseen on any net of events; loop_phase_seen),
QUA-124/run1314 (two slits, hand wall; code reused unchanged: packet, tick, wall, screen), QUA-125 (diamond).
sims/run1325 was free.

## Tested
Run 1314's hand-wall two-slit set-up (square net, four links a place, field theta=0 and body theta=0.3, k0=1, 330 ticks,
openings A at Y0-8 and B at Y0+8, wall closed between them). Link phases (a factor e^{i g} on the hop of an amount from a
place to the next, e^{-i g} back) are added to the tick and to the hand-on at an opening.
FLUX: a phase Phi on every vertical hop that crosses between row Y0 and Y0+1 for columns XW+1..XS (a string running from
the closed wall piece between the slits out to the screen). Every other link phase is nothing. The hand-on links are
nothing. The sum of link phases round the loop (hand-on A, up column XW+1 across the string, hand-on B back, down the
wall) is Phi (computed from the same phase arrays, not assumed). Nothing is ever put on the closed wall piece: it
absorbs, so the body never visits the "flux".
RELABEL: the same string plus the phase Phi on the hand-on at B: this is the relabelling chi = Phi on places
x>XW, y>Y0 (so the loop sum is nothing). Also RANDOM relabelling: a random chi per place (fixed seed 7), every link
phase chi(to)-chi(from) including the hand-ons: loop sum nothing.
Phi in 0, pi/4, pi/2, pi, 3pi/2, 2pi, plus 2pi/3 (also -pi/2 equivalent to 3pi/2), both theta.

## Predicted before (saved before the first real run)
- The tally per row is exactly |psi_A + e^{-i Phi} psi_B|^2 (flux = relabelling with B's input phase taken off), so
  I_Phi = I_A + I_B + 2 Re(e^{-i Phi} X), X = sum over ticks of conj(psi_A) psi_B per row. Check: I_Phi against the
  prediction from Phi = 0, pi, pi/2 runs to rounding (1e-14 of the peak).
- Fringes shift by Phi/2pi of the 28-row spacing (sign by convention); not exactly because the envelope I_A+I_B is
  not flat: expect a deviation of a fraction of a row, reported.
- Phi = 2pi: I identical to Phi = 0 to rounding. Phi = pi: the fringes are turned by half a spacing (maxima where minima were).
- RELABEL (also RANDOM): I equal to the Phi = 0 pattern to rounding for every Phi, field and body.
- Contrast unchanged by Phi (to the envelope).

## Results
Computed, one round (run.py, results.json, run.log). Field theta=0 (spacing 27.93 rows) and body theta=0.3 (27.77).
- Loop sum from the same phase arrays: Phi for the flux, 0 for the relabelling and the random relabelling.
- I_Phi = I_A + I_B + 2Re(e^{-i Phi} X) holds to 1.5e-15 of the peak for all seven Phi (predicted from the Phi = 0, pi, pi/2 runs). The
  flux equals the relabelling with B's input phase taken off, exactly.
- Fringe shift (signed, in my string convention, by peak position, parabola through three rows), shift / spacing:
  Phi/2pi = 0.125: -0.132 (field), -0.132 (body); 0.25: -0.261, -0.261; 0.333: -0.345, -0.345; 0.5: peaks at 114.4 and
  141.6 against 100.1, 128.0, 155.9: half a spacing (the shift column of results.json reads 0 there: the nearest-peak
  matching is blind at exactly half a spacing, a slip of the reading code, not of the run); 0.75: +0.261; 1: 0.
  So the shift is Phi/2pi of a spacing to within 5 to 8 percent of itself (0.132 against 0.125, 0.261 against 0.25,
  0.345 against 0.333): the envelope I_A+I_B is not flat, as predicted. Exact statement is the identity above.
- Phi = 2pi against 0: 4.5e-16 (field), 4.0e-16 (body) of the peak. Phi = pi: I(pi) = I_A + I_B - (I_AB - I_A - I_B), maxima
  where minima were.
- Relabelling (flux plus the hand-on phase at B, Phi = pi/2, pi, 3pi/2): 6.8e-16, 9.0e-16, 5.6e-16 of the peak (field),
  5.0e-16, 6.0e-16, 6.0e-16 (body). Random relabelling of every place (initial packet gauged too): 1.6e-15, 1.4e-15.
  Nothing moves at all.
- Contrast with the flux: 0.990 at 0, 0.997 at pi/2, 1.0 at pi (the envelope, as the window moves).

## Slips
- First run: the relabelling (and the flux) were not exact (4 to 7 percent of the peak, a random relabelling 0.92): (1) chi = Phi on
  y > Y0 reaches the periodic edge of the net, where it jumps back to 0: a second string. Fixed by putting the opposite string
  at row Y0+128, which meets the wall where it is closed (it is a flux -Phi there; the torus needs total flux nothing).
  (2) for a random relabelling the initial packet must be gauged too (psi -> e^{i chi} psi), which I had forgotten. (3) my first
  loop-sum code closed the loop through the wall column; rewritten left of the wall. All three are in the code now.
- Hence the flux set-up has a pair of fluxes, Phi and -Phi, 128 rows apart in the wall; the second is the net's periodic image
  and is also never visited. A loop through A and B the short way encloses only the first.

## Limits
- Hand wall only (an opening is a place that hands on). With the scatter wall (run 1314: an opening is an ordinary place) the
  amount is not psi_A + psi_B and the identity would not be exact; not run.
- The string runs over open places to the screen: a gauge choice; the relabelling run shows it is nothing but a relabelling of
  the hand-on at B. The flux is on the closed wall piece only as the loop sum; the body never meets it.
- The two fluxes (torus). Reading by squares is put in. One packet width, one k0 (1.0), two theta values, one separation (16 rows).
- Not shown: that the map's Maxwell field is what puts such phases on links (MAT-024 asserts a phase on links, not that this
  one comes from a field inside a loop).

## What it is and is not
It is the run of the map's own gauge statement (BOT-014): link phases that are a relabelling are unseen on a net with a
wall and slits, a loop sum is seen, and the seen part moves the fringes by Phi/2pi of a spacing and returns at one full turn.
It is not a derivation of where the phase comes from, and not a comparison with any measurement.
Lean: TopDown/Quantum/LoopPhaseSeen.lean, the diamond with a phase on one arm (shares cos^2 and sin^2 of Phi/2).
