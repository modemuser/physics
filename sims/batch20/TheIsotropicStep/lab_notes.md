# Lab Notes — J5 `TheIsotropicStep`

## Registry & Seen Searches (run BEFORE computation)
1. `.venv/bin/python scripts/seen.py Strang Lorentz merger shell entropy oblateness` -> 0 lines.
2. `.venv/bin/python scripts/registry.py find "CRY-1159" Lense-Thirring "pass_on" "4.6"` -> `CRY-1159` flagged in Batch 19 `LorentzBounds` (`O(|q|^2)` fractional anisotropy in nonrelativistic `1/m` kinetic curvature under fixed-order thirds `F_2 F_1 F_0`).

## Goal
Test symbolically (SymPy) and numerically on the 16-wire massive walk (`CRY-1159`) and the rule-in-time (`CRY-168`):
1. Reproduce `CRY-1159`'s fixed-order product `U_fixed = F_2 F_1 F_0` `O(|q|^2)` directional band splitting between `[1,0,0]` axis and `[1,1,1]` diagonal at low `q`.
2. Construct the **symmetric square-root Strang splitting** `U_sym = F_0^{1/2} F_1^{1/2} F_2 F_1^{1/2} F_0^{1/2}` (where each `F_a = exp(i K_a(k))`), compute its exact Baker–Campbell–Hausdorff effective Hamiltonian `H_eff(k)` to order `O(k^4)` in SymPy, and evaluate exact eigenfrequencies across `(axis, face-diag, body-diag)` numerically.
3. Quantify rest-mass single-valuedness across directions, residual `O(p^2)` isotropy error, `O(p^4)` / `E_LV,2` Planck-scale shift (with `CRY-582` `1 axis-step = 1.14349 l_P`), and whether `CRY-168` (`nu != 0`) `2 a b c nu` handed term vanishes in parity-symmetric pairs.

## Predictions (written BEFORE running `run.py`)
- **P1 (`U_fixed` fails `O(p^2)` isotropy):** Fixed-order `F_2 F_1 F_0` carries nonzero commutator `[K_a, K_b]` at first order in `k`, tilting the effective dispersion at `O(k^2)` so different axes/diagonals have unequal effective masses `m_eff^{-1}` (`0.04..0.31` splitting, matching Batch 19 `B7`).
- **P2 (`U_sym` Strang splitting restores `O(p^2)` isotropy identically to `0`):** Because `U_sym` is time-reversal / axis-reversal symmetric (`U_sym(-k)` conjugate/unitary equivalent and `H_1(k)` odd-commutators vanish identically in symmetric BCH: `e^{A/2} e^B e^{A/2} = e^{A + B + O([A,[A,B]], [B,[A,B]])}`), every `O(p^2)` directional anisotropy term **cancels to zero** (`< 1e-14`), leaving a single scalar effective mass at `k -> 0` and pushing the leading rotational breaking strictly to **`O(p^4)`** (`E_LV,2 ~ O(M_Pl)`, safe against Hughes–Drever bounds!).
- **P3 (Physical `E_LV,2` comparison):** After Strang symmetrization, leading quadratic LIV dispersion `|dv/c| = c_2 (E/M_Pl)^2` sits at `O(0.1..0.3) (E/M_Pl)^2`, i.e., `E_LV,2 ~ (1..3) x 10^19 GeV`, `> 7` orders of magnitude above Fermi-LAT / HESS / HAWC bounds (`from memory`).
