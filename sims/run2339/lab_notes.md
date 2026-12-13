# Run 2339: the engine on the outliers and their neighbours
## Searched
registry 's d transfer energy', 'chromium configuration', 'transition metal configuration': none. Before: CRY-NEW-121
(the outlier pattern, a lead), CRY-NEW-122 (matter.field, first version: local exchange, 5 to 11 per cent low on He and
Li). Engine sped up for this run: levels warm-started from the previous step by inverse iteration and checked by one
Sturm count (He unchanged to 1e-8 Ha; Cr in 6 s).
## Tested
For each atom the two configurations, the built one and the one with an electron (two for Pd, Th) moved, each in its
own self-consistent field, spins by Hund within each subshell and all open subshells parallel:
    Delta = E(moved) - E(built);  the engine moves the atom iff Delta < 0.
Measured moved: Cr, Cu (3d); Nb, Mo, Pd, Ag (4d); Pt, Au (5d); La, Ce, Gd (4f); Th, U, Cm (5f).
Measured stays: V, Mn, Ni (3d); Tc (4d); W (5d); Eu, Tb (4f); Bk (5f).
Ce: the measured ground is a singlet (4f 5d coupled to S = 0); the engine compares the triplet; noted, not hidden.
## Predicted
My note in run 2338 guessed local exchange would push tight d and f too high and so move too few. On reflection the
known behaviour of local-density fields is the opposite: they favour d^(n+1) s^1 over d^n s^2. I go with that:
M1. All late movers (Cu, Ag, Au, Pd, Pt) moved, and the early s-to-d movers (Cr, Nb, Mo) moved.
M2. Too many moves among the stayers: V, W and Ni moved (wrong); Mn and Tc stay (their half-filled d would break).
M3. f to d: La, Gd, Cm, Ce, Th, U moved; Eu, Tb, Bk stay.
M4. Score about 19 of 22, the misses among V, W, Ni.
## Results (out.txt, results.json; Delta = E(moved) - E(built), eV)
| row | movers (measured) | stayers (measured) | zero must sit between |
|---|---|---|---|
| 3d | Cr -2.596, Cu -2.182 | V -1.697, Ni -1.299, Mn +1.384 | -2.18 and -1.70 |
| 4d | Pd -4.805, Ag -4.750, Mo -3.146, Nb -2.023 | Tc -0.287 | -2.02 and -0.29 |
| 5d | Au -4.545, Pt -3.436 | W -2.952 | -3.44 and -2.95 |
| 4f | La +1.445, Ce +2.759, Gd +2.774 | Tb +3.897, Eu +7.531 | +2.77 and +3.90 |
| 5f | U +4.855, Cm +5.872, Th +6.118 | Bk +7.511 | +6.12 and +7.51 |
- Against the zero: 12 of 22 right. M1 HELD (every s-to-d mover moved). M2 HALF: V, W, Ni moved wrongly as predicted,
  and Tc too; Mn stays (after the redo). M3 FAILED: every f-to-d atom stays, movers too. M4 MISSED (12, not 19).
- Read backwards: in every row every measured mover has a lower Delta than every measured stayer. The engine ranks all
  22 atoms rightly within their rows; it misplaces one zero per row. By chance alone the five rows would all separate
  about once in 10 x 5 x 3 x 10 x 4 = 6000 (orderings of movers among stayers, by hand).
- Calibration: K 4s to 3d +2.456 eV (measured 2.670), Ca +1.455 (about 2.7, from memory): the sign right where it is
  plain, the size short.
## Slips
- Mn's moved configuration did not settle at mix 0.4 (800 steps, -71.956 eV): noise. Redone (redo_mn.py) after the
  engine was taught to retry with gentler mixing: +1.384 eV at mix 0.1, stays, right.
- My run 2338 note guessed the engine would push d and f too high. It pushes d below s (every s-to-d atom moves) and f
  below d (every f-to-d atom stays): the tighter subshell is favoured in both, by eV.
## What this says
What decides the outliers is in the engine already, as an order within each row; what is wrong is a level offset per
row, the tighter subshell placed too low by roughly 2 eV (3d, 4d), 3 eV (5d), 3 to 4 eV (4f) and 6 to 7 eV (5f). That
is the size of what the next engine must correct, and it says where: the energy of a tight subshell against a diffuse
one. The windows are a guide, not a fit; no offset is put into the engine.
## Next
Exact exchange from the fermion sign (Hartree-Fock), orbital by orbital, with no self-part: does it move the zeros into
the windows, row by row?
Ported 13 Dec: the logic now lives in physics.matter.valence (configs, outlier_move, OUTLIER_STUDY), physics.matter.field.move_energy, physics.matter.exchange_field (move_energy, ionization, first_ionization, one_electron_1s) and physics.matter.correlation (ionization, move_energy) (tests in tests/test_field.py).
