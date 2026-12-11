# Run 1732: the day's volume Vp_k as a finite determinant in Lean (`Physics/Masses/DayVolume.lean`)

Folder and Lean name were free (`ls`). No registry/MAP/PREMISES/the assistant edit, no commit, nothing published. Files: `lib.py` (Lean coordinates, certificate maker), `check.py` (python reproduction), `gen.py` + `header.txt` (write the Lean file), `body.lean` (copy of the output).

## Searched first
`registry.py find day volume` and `find bases` (output long; the relevant records are CRY-704 (run 1722), CRY-711 (run 1729), CRY-713 (run 1730)); read runs 1722, 1729, 1730 notes and the neighbours `IslandFromTodaMasses`, `FamilyHelix`. Nothing in `Physics/Storeys/` states these determinants (ls / grep of Vp).

## Predicted (coordinator): items 1 to 4 go through; 5 at nine values; 6 maybe.
Mine: 1 to 5 go through with certificate determinants (fraction-free LU, `P*M = U`); the all-n polynomial identity needs only the degree bound, so no symbolic determinant.

## Tested (python, `check.py`, exact sympy, Lean coordinates)
rho_{k+15} = -rho_k (k < 25); c^15 = -1; det R8 = +1; det C = 1; det A = det(CA) = 2025; Vp_11, 20, 28, 30 = 80, 16625, 278208, 518400; the three class laws as identities in n (sympy expand) and at m = 0..3; the 6435 minors of the fifteen lines (float determinants rounded): 4410 zero, 1035 equal +1, 990 equal -1, none other; 2025 nonzero.

## Results (Lean, `lake build Physics.Storeys.DayVolume` passes, 46 s wall with imports replayed; axioms propext, Classical.choice, Quot.sound only)
1. rho_fifteen, rho_add_fifteen (all k), rho_table (the fifteen lines).
2. det_R8 = +-1 (explicit integer inverse), Vp_eight = 1.
3. det_C = 1, det A = 2025 (A = G_15), Vp_15 = 2025; Gk_class: G_{15n+r} = n G_15 + G_r; Gk_fifteen_add.
4. Vp_11 = 80, Vp_20 = 16625, Vp_28 = 278208, Vp_30 = 518400 = 720^2 (M = G_30 C is also shown, `M_eq_Gk`).
5. Class laws for every integer n (degree bound + nine certificate values n = 1..9 + two polynomials of degree < 9 agreeing on nine points): r = 5, 11, 13; then Vp_{15n+r} for natural n; Vp_{15n} = 2025 n^8; class_values recovers the four values.
6. NOT done: the 6435 minors. Not attempted in the build: the Leibniz determinant of an 8x8 matrix has 40320 terms, 6435 of them is ~2.6e8 terms in the kernel; a certificate per subset (6435 triples of matrices) or a Cauchy-Binet bridge would be a separate piece of work. Computed in python only.

## Slips
- `decide` cannot find `Decidable` for `∀ i j : Fin 8, i < j → P i j = 0` with `P` a matrix (works for `Fin 8 × Fin 8` pairs): triangularity hypotheses are stated over pairs.
- `M_eq_Gk` is not `rfl` (sum_mul, heartbeat timeout); first poly_law with `set` hit a kernel deep recursion; replaced by `obtain` (no change in content).
- det R8 is proved only as +-1 (inverse argument); +1 is the python value.
- `Polynomial.eval_one` is an unused simp argument in class 5 and 13 (lint warning only).

## Limits
Determinants are exact finite checks; Vp_k = number of bases is not proved (that needs item 6 and Cauchy-Binet). Only r = 0, 5, 11, 13. Nothing about masses.
