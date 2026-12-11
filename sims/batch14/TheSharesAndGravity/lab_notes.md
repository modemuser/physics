# Run B7: TheSharesAndGravity

## Search Before Compute
Ran both required searches prior to writing or running `run.py`:
1. `.venv/bin/python scripts/registry.py find "alpha" "omega" "gravity"` & `scripts/seen.py "alpha" "omega" "gravity"`:
   - Found `EIN-108` (`4 alpha omega = 1 - u^2`), `CRY-084`, `CRY-111`, `CRY-188` (`N = alpha/omega = (1-u)/(1+u)`, `L = (2 omega)^2 = (1+u)^2`), `CRY-640` (clock rule put in as axiom of static model).
2. `.venv/bin/python scripts/registry.py find "share" "lapse"` & `scripts/seen.py "share" "lapse"`:
   - Found `BOT-092`, `BOT-015..020`, `BOT-069`, `CRY-662`, `CRY-649`, `CRY-651`, `CRY-739` (`A10 VeryDarkNotBlack`).
   - Also from `A7` / `CRY-1106` (`run1864`): `gBit` on all 240 roots gives `126` empty (`g = 0`) vs `114` non-empty (`g != 0`), with per-ring `(alpha_R, omega_R, u_R)` spanning `(0, 1, +1)` on `W` to `(4/5, 1/5, -3/5)` on `e^c`.

## Pre-Registered Predictions
1. **P1 (Per-vertex `(alpha, omega, u)` on E12 tick-walk & `1/2` ensembles):**
   - Across all `240` roots unweighted, `alpha = 126/240 = 0.525`, `omega = 114/240 = 0.475`, `u = -0.05` (not `1/2, 1/2`).
   - Ensembles giving exact `(alpha, omega) = (1/2, 1/2)` (`u = 0`): among the 23 rings, ONLY the `X` (`12` roots, `L = 6`), `L` (`20` roots, `L = 5, 15`), and `Lbar` (`20` roots, `L = 5, 15`) rings (`52` roots total — check exact breakdown!) have `alpha_R = omega_R = 1/2`. On a dynamical lattice E12 walk where "tick" vs "bit" is measured either as probability current in the mass/hop coin or as spin-flip (`X16`) vs forward propagation fraction per step `(cos^2 m, sin^2 m)` or `(1 - P_flip, P_flip)`: free massless propagation gives `u` fixed by the coin weights (`3/4` vs `1/4` or `1/2` vs `1/2` on wire pairs), whereas a localized mass patch `m(x) > 0` increases bit/flip density `omega(x)` near the mass, lowering `N(x) = alpha(x)/omega(x)` smoothly only if `m(x)` is put in as a radial profile!
2. **P2 (`N = alpha/omega` vs `|f|/30` & lagged speeds):**
   - Because `30 * sum g = -L * f` depends on the **signs** of `g`, whereas `alpha_R = #{g=0}/L` and `omega_R = #{g!=0}/L` count only support, `N_R = alpha_R / omega_R` is **NOT** a single-valued function of `|f|/30` or of the lagged `O(q^2)` inverse-mass speed across the 23 rings (e.g. `W` has `|f|/30 = 0`, `|A-B|/30 = 1/2`, `N_R = 0`; `L` has `|f|/30 = 1/10`, `N_R = 1`; `e^c` has `|f|/30 = 1/5`, `N_R = 4`).
3. **P3 (Order-4 elements & closing directions):**
   - Permuting the `4` E12 closing directions `beta_1..beta_4` via order-4 elements of `S_4` (`(1 2 3 4)`, `K = s_{12} s_{11} s_{10}`) permutes the 4 link phases without changing `(alpha, omega)` of any root; by contrast, the order-`4` generators `W_7^3, H_7^3` of `G_8` (or `C_4` of copies) do not preserve `gBit` / `W` (moving roots across `W`-rings and altering `(alpha, omega)`).

## Put-ins
- Definition of what counts as a "tick" (`0`) vs a "bit" (`1`) on the E12 walk (either `gBit == 0` vs `gBit != 0`, or mass-flip `X16` vs free link hop, or radial `m(r)` profile on lattice sites).
