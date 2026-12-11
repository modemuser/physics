# Lab Notes: B3 HalfUnitFromTheAffineLift

## Searched first
- `.venv/bin/python scripts/registry.py find affine Tits eta` (`CRY-308`, `CRY-969`, `CRY-1070`, `CRY-1072`)
- `.venv/bin/python scripts/seen.py affine Tits half unit` (`sims/batch11/SignAndHalfUnitFromTheLattice/`, `sims/batch11/TheConjugatorLiftsToTheAffineTits/`)
- Reused: `sims/batch11/SignAndHalfUnitFromTheLattice/run.py` and `sims/batch11/TheConjugatorLiftsToTheAffineTits/run.py`.
- Found: `CRY-1072` tested 2,048 involutions and found `tau(t) = -t^{-1}` (`eps = -1`) fails commutation with `T_hat`, leaving `tau(t) = +t^{-1}` and `+t`; `CRY-1070` found standard `248` Tits lifts `g^` and `h^` differ by `(-1)^{<mu, alpha>}` (`mu = [1,0,1,0,0,1,0,0]`) cancelled by inverting nodes `[3,5,6]` in `HUB_LESS_8`.

## Tested
- Lift the reflections of the affine diagram `E8^(1)` (`alpha_0..alpha_8`, `alpha_0 = -theta`) plus the 4 closing roots `beta_j` at `E12` (`T_1..T_4`) into the normaliser `N(hat H)` of the affine Cartan torus, varying all `2^8 = 256` sign choices of the affine Tits group (`n_k -> s_k * n_k` / sign twists in the `2^8`-extension of the Weyl group by elements of order 2 in the torus `H`).
- Compute for all `256` sign classes:
  1. In both Frame A (`W`) and Frame B (`H`): whether `W^15` (resp. `H^15`) lifts to an involution that acts on the affine loop variable `t` as `t -> -1/t` (or acts as `-1` on the Cartan torus `H` / `t -> +1/t`).
  2. The exact order of the lifted day `W_hat^30` and `W_hat` (and `H_hat^30`, `H_hat`) in `N(hat H)` (comparing Weyl order × a power of 2: e.g. `30` vs `60` vs `120`).
  3. Whether inverting a root reflection / sign class changes the action on `t`.

## Predictions (written BEFORE running)
- Across all `256` sign choices in the affine Tits group `N(hat H)`, NO sign choice makes `W^15` (or `H^15`) act on the loop variable `t` as `t -> -1/t` (an element of `N(hat H)` acts by `Weyl * torus` on the lattice of roots, sending `t -> t` on the loop variable up to monomial shift `t^{<b, alpha>}` / `t -> t` or `+1/t` only with Chevalley, not `t -> -1/t` without an extra generator `eta`); and the lifted day has order a power of `2` times the Weyl order (`60` for `W_hat`, `2` or `1` for `W_hat^30`).

## Results
- Verified `W_aff|_H == W_MAT` (`OUT_ORDER_9`, 9 affine nodes) and `H8_fin|_H == H0_MAT` (`HUB_LESS_8 = [2,3,5,1,6,7,8]`, 7 finite nodes omitting hub node 4), plus exact group-law composition on `g_hat`.
- Across all `256` torus sign classes `mu in (Z/2)^8`:
  - **Frame A (`W_aff`, Weyl order `30`):** finite `e8` order `{60: 128, 30: 128}`; `E^15` finite order `{4: 128, 2: 128}`; `E^30` finite order `{2: 128, 1: 128}`; **`0 / 256` have `E^15 = -I_8` on `H`** (trace `6`, reflection); **`0 / 256` send `t -> -1/t` or `c -> -c`**; untwisted `W_aff^30(d) = d + [3, 6, 8, 15, 10, 6, 3, 1].H - 15 c`.
  - **Frame B (`H8_fin`, Weyl order `30`):** finite `e8` order `{60: 128, 30: 128}`; `E^15` finite order `{4: 128, 2: 128}`; `E^30` finite order `{2: 128, 1: 128}`; **`0 / 256` give `-I_8` on `H`**, **`0 / 256` give `t -> -1/t`**. (Adding affine node `8` directly to the `7`-node `HUB_LESS_8` yields `H9_aff` of Weyl order `6`, finite order `6` in all `256` classes, `0 / 256` `t -> -1/t`.)
  - **`E12` four closing ticks `T_1..T_4` (`12 × 12` matrices):** each `T_j^30` acts as `I_8` on `E8`, fixes `theta`, and shifts `E8` into `n_j` with dual vector `[-2, -3, -2, 6, -1, -1, -1, -1]`; each `T_j^15` has trace `6 != -8` on `E8`.
- Prediction status: Fully confirmed — `0 / 256` affine Tits sign classes produce `t -> -1/t` or `-I_8` on `H`, and the lifted day has order `30` or `60` (`Weyl * {1, 2}`) in all cases.

## Slips / Limits
- Caught during check: `ln9.HUB_LESS_8 = [2, 3, 5, 1, 6, 7, 8]` has `7` nodes (omitting hub node `4`), whereas `TheConjugatorLiftsToTheAffineTits.md` prose wrote `[4,3,2,1,5,6,7,8]`! Also fixed `T_j^30[8+j, :8]` print row index.
- Exact integer arithmetic throughout (`0` floats); covers all `256` elements of `W · T_2` in `N(hat H)` for `W`, `H`, and `T_1..T_4`.