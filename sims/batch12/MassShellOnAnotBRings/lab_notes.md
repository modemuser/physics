# Lab Notes: B1 MassShellOnAnotBRings

## Searched first
- `.venv/bin/python scripts/registry.py find mass shell branch` (103 records, including CRY-312, CRY-1026, CRY-1028, CRY-1050, CRY-1066)
- `.venv/bin/python scripts/seen.py mass shell branch` (and `sims/batch11/CombinedStepTickByTick/lab_notes.md`, `sims/run1845/run.py`)
- Found: On the combined step tick-by-tick (`CRY-1066`, `sims/batch11/CombinedStepTickByTick/`), the 8 moving rings with `A = B != 0` obey `omega_day^2 = (30 m)^2 + (|f|/30)^2 |q|^2`, while the 9 rings with `A != B` retain linear branches `+-|A - B|/30` (and 6 of 8 bands approximate a shell) with no pure `+-m^2` shell across all branches.

## Tested
- Couple opposite-chirality branches `(A, B)` on the 23 rings (especially the 9 rings with `A != B`) through an `E8`-invariant mass swap `cos m - i sin m X` each tick (testing both `X16` swapping the two hands `L <-> R`, and also checking branch-mixing between `A` and `B` / opposite-gain branches in `H1(q; A, B)`).
- Compute the characteristic polynomial / exact series of the day operator's eigenphases to second order in `|q|` using `sympy` (on representative `A != B` rings) and high-precision numerics (residuals stated) across all 23 rings.
- Report rings by kind in Frame A (`L, Lbar, Q, Qbar, X, W`) and Frame B (`matter, Higgs-shaped`).

## Predictions (written BEFORE running)
- Either curvature appears with `c = |A - B|/60` (the average of the two branches) on the coupled branches, OR no curvature appears on the `+-|A - B|/30` branch because the standard `X16` swap commutes with the `A` and `B` blocks identically (`U_L` and `U_R` share the same `A` and `B` on each tick, so `X16` only couples `L` to `R`, not the `+1` and `-1` eigenspaces of `S_8`).
- Wait to see which holds; if `X16` leaves the `A != B` linear branch massless/uncurved, also test an `E8`-invariant swap coupling the two chiralities in the effective generator `H_eff(q; A, B)` to check the exact threshold.

## Results
- Checked six `16×16` chirality couplings `(M(m) = cos m I - i sin m X16)` across all 9 `A != B` rings (`[2, 3, 6, 7, 13, 14, 16, 18, 22]`) numerically (`m = 0.01`, `lam = 1e-4`) and by exact rational `sympy` 2nd-order perturbation (`x` and `xyz`):
  1. **`baseline_X16` (`U_L(g_t), U_R(g_t)`)**: repeats Batch 11 — `6` bands shell at `c_tick = |f|/60` (`c_light = |f|/30`), while `2` branches stay linear at `±|A-B|/30` (`0.5` for `L=6,10,30`, `1.0` for `L=2`).
  2. **`R_neg_gain` (`U_L(g_t), U_R(-g_t)`)**: swaps which branches shell — the `|A-B|/30` branches acquire shells (`0.4998–0.5000`, `1.0000` on ring 22), while the `|f|/30` branches drop to linear slopes (`0.1, 0.0333, 0.1667`).
  3. **`R_S8_conj` (`U_L(g_t), S_8 U_R(g_t) S_8`) and `R_shift1_ABswap` (`U_L(g_t), U_R(g_{t+1})`)**: **BOTH couple `A <-> B` on `R` against `(A, B)` on `L`, collapsing ALL `16` bands on ALL `9` `A != B` rings to zero first-order slope (`h1_zero = True`) and exact Klein-Gordon / `+-m^2` shells** along BOTH `x` and `xyz`:
     - `cp_neg1 = (16 w +- 1)^2 * (400 w +- 1)^6` (`rings 2, 3, 16, 18`; `L=10, |f|=3, |A-B|=15`): `c = |A-B|/60 = 1/4` (`0.50` of light, mult 2) and `c = |f|/60 = 1/20` (`0.10` of light, mult 6);
     - `cp_neg1 = (16 w +- 1)^2 * (3600 w +- 1)^6` (`rings 6, 7`; `L=30, |f|=1, |A-B|=15`): `c = |A-B|/60 = 1/4` (mult 2) and `c = |f|/60 = 1/60` (mult 6);
     - `cp_neg1 = (16 w +- 1)^2 * (144 w +- 1)^6` (`rings 13, 14`; `L=6, |f|=5, |A-B|=15`): `c = |A-B|/60 = 1/4` (mult 2) and `c = |f|/60 = 5/60` (mult 6);
     - `cp_neg1 = w^6 * (4 w +- 1)^2` (`ring 22`; `L=2, f=0, |A-B|=30`): `c = |A-B|/60 = 1/2` (`1.00` = light speed, mult 2) and `c = 0` (mult 6).
  4. **`R_neg_shift1` and `R_S8_neg`**: neither `|f|` nor `|A-B|` branches shell (`cp_neg1 = w^8`, `h1_zero = False`).
- Prediction status: Both halves of the prediction were sharp — standard `X16` leaves `|A-B|` linear, whereas conjugating/shifting `R` (`S_8 U_R S_8` or `g_{t+1}` -> `(B, A)` on `R`) puts an exact mass shell on ALL branches, with `c = |A-B|/60` (not divided by 2 again — in units where light = `1/2`, `c/c_light = |A-B|/30`) and `c = |f|/60 = |A+B|/60`!

## Slips / Limits
- First `sympy` attempt ran `sp.Poly` on unsubstituted `(qx, qy, qz)` over `L = 30`; rewritten with exact `Fraction`-pair tuple arithmetic after direction substitution (`~15s` total).
- Small-`q` 2nd-order analysis only (`|q| ~ 1e-4` numerics + exact 2nd-order rational series). Note `R_S8_conj` introduces a coin conjugation `S_8` (or 1-tick offset `g_{t+1}`) on one chirality.
