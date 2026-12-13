# Run 2342: Dirac's equation in the atom engine, and the elements still missed
## Searched
registry 'relativistic atom', 'Douglas Kroll', 'Dirac hydrogen fine structure', 'Darwin term', 'scalar relativistic',
'Dirac Coulomb levels': nothing on point. Before: CRY-088 (Dirac, whole: the walk's mass tick, cos w = cos m cos phi,
whose long-wave limit is E^2 = m^2 + p^2), CRY-NEW-124 (run 2340: exact exchange, 16 of 22; misses W, Th, U, Cm, which
lie where relativity is known to matter, Ce's singlet, V).
## What is tested
The one-electron part of matter.exchange_field is replaced by Dirac's equation in the nucleus's field, with c = 1/alpha
from the ledger (alpha_em), decoupled exactly to the electron's two components and averaged over spin (the spin-free
exact two-component method, X2C): in an orthonormal basis, the modified Dirac matrix
    [[V, T], [T, W/(4c^2) - T]] C = [[1, 0], [0, T/(2c^2)]] C E,    W = <p.Vp>,
its electron half gives X = C_S C_L^-1, R = (1 + X^T T X/(2c^2))^-1/2 and
    h = R (V + T X + X^T T + X^T (W/(4c^2) - T) X) R.
The electrons' repulsion and exchange stay as in run 2340. Spin-orbit splitting is left out (it averages out of a
configuration's energy to first order); so is the nucleus's size.
## Predicted
R1. One electron: the 1s and 2s of Dirac's hydrogen-like atom, c^2 (sqrt(1 - (Z/c)^2) - 1) at Z = 80, to 1e-4
    relative (for s the spin-free equation is Dirac's).
R2. Relativity pulls the outer s in (6s, 7s) and pushes d and f out. So in every row moving an s electron into d or f
    costs more (Delta up) and moving f into d costs less (Delta down).
R3. W (-2.94, measured stays) turns to staying; Pt and Au (-3.7, -5.1) keep moving; 5d separates.
R4. 5f to 6d: Delta falls by 1 to 3 eV: Th turns (it needs -4.2), U and Cm perhaps not; Bk (+5.4) stays. Ce, V
    unchanged (relativity is small there): they stay misses.
## Results (out.txt, results.json, control.txt)
- R1 HELD: one electron in the 46-function basis, Z = 20: 1s -201.07651 (Dirac -201.07652); Z = 80: -3532.0035 against
  -3532.1921 (5e-5 relative; the 34-function basis was 1e-3, so relativistic runs use 46 functions to 30 Z).
- A calibration not predicted: ionization of silver 5.921 -> 6.355 eV with Dirac (measured 7.576), of gold 5.931 ->
  7.683 (measured 9.226). Without relativity the two are equal; Dirac's equation lifts gold by 1.75 eV and silver by
  0.43: the known reason gold is not silver. What is left (1.2 and 1.5 eV) is correlation.
- Control (control.txt): the same 46-function basis without relativity gives run 2340's Delta to 1e-3 for Cu, W, Th, U,
  Bk, so every shift below is relativity's.
- R2 HELD in sign everywhere: s to d costs more (3d +0.17 to +0.43 eV, 4d +0.46 to +1.58, 5d +1.66 to +3.27), f to d
  costs less (4f -2.7 to -3.7, 5f -4.7 (Th, per electron; two move) to -6.8 per electron).
| row | atom | Dirac | nonrel | measured | right |
|---|---|---|---|---|---|
| 3d | V, Cr, Mn, Ni, Cu | -0.20, -1.01, +3.51, +1.00, +0.07 | | stays, moves, stays, stays, moves | V no, Cu no (0.07) |
| 4d | Nb, Mo, Tc, Pd, Ag | -1.17, -2.34, +0.86, -2.66, -3.87 | | all right | yes, separated |
| 5d | W, Pt, Au | -1.29, -0.79, -1.86 | -2.94, -3.71, -5.13 | stays, moves, moves | W no |
| 4f | La, Ce, Eu, Gd, Tb | -2.75, -1.63, +2.54, -4.54, -3.54 | | moves, moves, stays, moves, stays | Tb no |
| 5f | Th, U, Cm, Bk | -5.24, -1.38, -2.79, -1.41 | +4.21, +3.96, +3.60, +5.40 | moves x3, stays | Bk no (0.03) |
  17 of 22 (exact exchange 16, local 12). Turned right: Ce, Th, U, Cm. Turned wrong: Cu (by 0.07 eV), Tb, Bk.
- R3 FAILED: W moved toward staying (-2.94 -> -1.29) but not past zero. R4 FAILED in size: the f-to-d shift is 2 to 3
  times what I predicted, so Th, U and Cm turn, and Tb and Bk overshoot.
- Separation by row: 4d separates; 5f overlaps by 0.035 eV; 3d by 0.27; 5d by 0.49; 4f by 1.9 (Tb below Ce).
## What this says
Dirac's equation is the right physics at the size measured (gold against silver), and it settles the actinides'
first three. What is left is no longer one missing effect: the 3d and 5d misses sit within half an eV of zero, the f
misses are overshoots. Two things are still out of the engine, both known to be of this size: the electrons' correlation
(pairs avoiding one another beyond the sign; it favours the configuration with more compact electrons) and the
spin-orbit splitting (the measured ground is the lowest level J of a configuration, not its spin-averaged term; it
lowers the configurations with open 5f and 6d by up to an eV).
## Slips
None in the run. My predicted sizes (R4) were too small by a factor of two to three.
Ported 13 Dec: the logic now lives in physics.matter.valence (configs, outlier_move, OUTLIER_STUDY), physics.matter.field.move_energy, physics.matter.exchange_field (move_energy, ionization, first_ionization, one_electron_1s) and physics.matter.correlation (ionization, move_energy) (tests in tests/test_field.py).
