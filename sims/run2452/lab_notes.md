# Run 2452: the cheat sheet of holon theory (concepts by layers, one landscape table)

Searched first: CRY-NEW-244 to 250 (energy, momentum, mass, the seesaw, the families), the old map's equivalence
principle (CRY-160 weight equals inertia, CRY-174), the dictionary (modem.dictionary), thermo.information, quantum.

Asked: one big table, rows energy, momentum, mass, velocity, charge, time, temperature, entropy, light (gravity added),
columns the holon (E8); the modem's layers: the waves (modulation), the projection, the screen, the lens (depth);
then the views: relativistic, quantum, statistical, Newtonian.

Rule of the sheet: a cell is either checked when the sheet is built (physics.cheatsheet.CHECKS), or points at a test
that exists in the suite, or at the package function that defines it; an empty cell is open, drawn as a dot.
tests/test_cheatsheet.py runs every check and resolves every pointer.

Found while probing the cells (predicted: nothing new; wrong, two new facts):
- f = sum_day g_t = -6 Y for all 240 roots: hypercharge is the steady wave's amplitude.
- s2 = sum_day (-1)^t g_t = -30 T3 for all 240 roots: weak isospin is the wave of period two.
  With p = -f s2 / 15 (the sign fixed here; the docstring of run 2449 had f s2/30 per link under 't mod 4'),
  momentum is the cross term of the two charges: p = -12 Y T3.
- My first weights for energy by brightness were wrong (30/d on |P_d a|^2): the test of run 2448 has them,
  E = b_1 + 15 b_2 + 10 b_3 + 6 b_5 with b_d = |P_d a|^2.

Results: physics/cheatsheet.py holds the sheet (10 rows by 9 columns, 64 cells filled, 26 open); every filled cell
is checked when the sheet is built (15 checks) or resolved to a test or a function (tests/test_cheatsheet.py, 3 pass).
The sheet: sims/run2452/cheatsheet.pdf (A3 landscape, one page), built from cheatsheet.tex by tectonic.
Slip: the source line under a formula ended the table row (a LaTeX row break inside a cell); fixed.
Owed, found on the way: projection.interval computes N psi^2 and divides by zero at u = -1 (a light running back);
1 - u^2 = 0 there. The check asserts exactly this failure.
Open in the sheet: Heisenberg's relation (nothing in the package), temperature and entropy in the holon and the waves,
charge in the projection, the lens and the views; gravity in the holon, the waves, the screen.

Correction, same day (the test-driven workflow was not followed). The facts above were found
by probes and the sheet then checked them itself (CHECKS in physics/cheatsheet.py): physics in the wrong place, found
before testing. Moved: every fact is a test in its module's test file (tests/modem/test_seesaw.py
test_the_charges_are_the_day_sums_and_momentum_their_cross_term, written first and run red against a missing
machine.tick.alternating_sum, then green; tests/modem/test_views.py: the projection's clock, ruler, depth and
temperature, the owed interval at u = -1, Einstein and Newton); the sheet only points at tests.
Sign slip: my probe counted ticks from 1, tick.bits from 0, which flips the alternating sum. In the package's convention
s2 = sum_t (-1)^t g_t = +30 T3 and p = f s2 / 15 (not -30 T3 and -f s2/15). CRY-NEW-251 corrected the same day.

Second page (asked the same day): the cheat sheet of things, from the whole down to its parts (water, molecule, the
elements, atom, nucleus, nucleon, quark and electron, chronon) by the same layers. 36 of 72 cells filled, each pointing
at a test of the suite. The atom's row: holon (p and e never annihilate), waves (neutral), screen (one body at rest),
relativistic (Dirac's levels), quantum (1, 1/4, 1/9 from the walk's kernel, alpha put in), statistical (1s as an
ensemble); grey: projection, lens, Newtonian. The atom's binding lives only in the quantum view, with alpha and the
charges' sign put in; through the modem (projection, lens) the atom has nothing yet: that is the work.
