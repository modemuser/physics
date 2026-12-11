# Lab Notes — R1 `TwoHandsAsTwoHalves`

- **Searched first:** `registry.py find "hand" "backward"` (`BOT-025`, `BOT-131`, `CRY-1203`), `seen.py "anomaly" "three"`, checked `sims/batch21/TheStepAsASquareRoot/run.py` (`W_fixed`, `W_rev`, `W_strang`, `lift_4d`).
- **Tested:**
  1. Exact 2x2 and 4x4 factorisation identities for `W_fix(p/2) @ W_rev(p/2)` vs `W_strang(p)` and `W_fix(p/2)^dag`.
  2. 4x4 (`C^2_hand x C^2_spin`) and 16-wire (`C^2_hand x C^8_link`) alternating half-step + hand-swap decomposition: `(L: W_fix(p/2)) @ Swap @ (R: W_rev(p/2)) @ Swap`.
  3. Second-order isotropy scaling (`q in {0.005, 0.02, 0.05, 0.10}`) and Lorentz `E_LV,2` bound for single-step `Strang` (`q`) vs half-step (`q/2`).
  4. Discrete mass shells across all 23 `E8` `W`-ring lengths `L in {2, 3, 5, 6, 10, 15, 30}` (`m = 0.08`).
- **Predicted BEFORE running:**
  - `W_fix(p/2) @ W_rev(p/2) == W_strang(p)` to `< 1e-14`, so with hand-swaps `L_half @ Swap @ R_half @ Swap == diag(W_strang(p), W_strang_rev(p))`, PROVIDED `R` uses `W_rev(+p/2) = W_fix(-p/2)^dag` (not `W_fix(+p/2)^dag`, which would cancel to `I`).
  - Single-step Strang anisotropy ~ `2.8e-6` at `q=0.005` (`E_LV,2 ~ 1.3e19 GeV`), scaling cleanly as `q^2`, vs `11.6%` for fixed order.
