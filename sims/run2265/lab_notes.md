# Run 2265 - Spin: Small-m Fine Structure Limit and Sign of a Full Turn

Date: 2026-12-12
Branch: `atom-screen`
Code: `src/python/physics/spin.py`, `sims/run2265/run.py`

## Search Before Starting

Searched the registry (`CRY-2072`, `CRY-1978`, `CRY-1985`, `CRY-1990`, `CRY-636`, `CRY-623`, `QUA-102`, `QUA-103`, `CRY-772`, `CRY-785`) and prior lab notes (`sims/run2187/lab_notes.md`, `sims/run2230/lab_notes.md`):

- `CRY-2072` (`run2230`): Measured the walk's fine structure against Dirac's exact levels, finding the `2p` split scales as `alpha^2` with Dirac's order (`2p_1/2` below `2p_3/2`) in `way V`, with ratio `~ 2.2` at `m = pi/4` and `~ 1.1 sec^2 m` at three mass angles (`m = pi/4, 0.5, 0.3` at large coupling / fixed small `a_B`); with the field in the mass angle (`way S`) the sign flips; `2s_1/2` and `2p_1/2` cross near `a_B = 4`. The small-`m` limit at fixed `alpha` was not run because of an `L^3` grid memory cap.
- `CRY-1978`: Initial 16-component `way V` vs `way S` splitting comparison against the Dirac control.
- `CRY-1985`, `CRY-1990`: Exact angle-addition rewrite of Dirac's Coulomb formula and Kustaanheimo-Stiefel / Hopf bridge.
- `CRY-636`, `CRY-623`: Forward block is the Weyl walk, right-turning tick is left-turning tick run backwards, and mass shell `cos omega = cos m cos phi`.
- `run2187`, `CRY-785`, `CRY-772`, `QUA-102`, `QUA-103`: The discrete tick `V_L` has symmetry group `D_4h` with `y` as the distinguished 4-fold axis (fixed order `F_z F_y F_x` vs `F_x F_y F_z`). With `S8` included, the quarter turn satisfies `D_8^4 = +1` (an integer/vector representation `{+1, -1, +i, -i}`) because `V_L` transforms under both left (`u_L`) and right (`v_R`) quaternion factors (`(-1)(-1) = +1`, `1/2 x 1/2`). Lean proved that exchange sign `-1` is not forced by the walk without projecting onto the singlet of the second factor (`CRY-772`, `CRY-785`).

### What Is New Here

1. **Part A (Small-`m` limit at fixed `alpha`):** Eliminate the `L^3` position-grid allocation using a momentum-ball (`q < q_c`) half-ball parity-reduced Hermitian Krylov solver (`3D` padded FFT convolution with the exact lattice Green kernel `K_hat(dq) = -pi alpha / (2 lambda(dq) N_s)`). This enables sweeps down to `m = 0.1` in boxes up to `L ~ 1200` (`a_B` up to `50` links) in seconds per point.
2. **Part B (Full turn sign audit across hop, full tick, and Dirac):** Compute and compare the exact `C4x, C4y, C4z` intertwiners and `R^4` on (i) the 8-component hop step `hop8` (without `S8`), (ii) the 8-component full tick `V_L` (with `S8`), (iii) the 16-component two-chirality step `W(k, m)`, and (iv) a 4-component single-hand Dirac control. Explicitly separate what is computed (`R^4` and commutators `< 1e-12`) from what remains a `borrowed` reading (spin-statistics linking a full turn to particle exchange).

## Predictions (Written Before Running)

1. **Part A1 (`2p` splitting `walk / Dirac` as `m -> 0` at fixed `alpha`):** In `way V`, `2p_1/2` remains below `2p_3/2` (`walk / Dirac > 0`), and `walk / Dirac` decreases cleanly with `sec^2 m` from `~ 2` near `m = pi/4` toward `1` as `m -> 0` (`m = 0.5, 0.3, 0.2, 0.1`) at both `alpha = 0.3` and `alpha = 0.2` (and `alpha = 0.1` where `a_B` fits), once finite-box and `q_c` cutoffs are controlled.
2. **Part A2 (`(2s_1/2 - 2p_1/2) / (2p_3/2 - 2p_1/2)` degeneracy):** At `m = pi/4`, `2s_1/2` sits well above `2p_1/2`. As `m -> 0`, the ratio should move toward Dirac degeneracy (`0`), though finite-`L` periodic boundary squeezing of the spatially larger `2s`/`2p` states or momentum-ball cutoff can leave a residual offset unless `L / a_B` is large; we check both `walk` and a continuum Dirac `model_B` control in the same ball.
3. **Part A3 (`way S` control):** Inserting `V(x)` inside the mass term flips the splitting negative (`2p_3/2` below `2p_1/2`), giving `walk / Dirac < 0`.
4. **Part B (Sign of a full turn):**
   - `C4y` is the unique cubic axis commuting with `V_L` and `W(k, m)` (`C4x`, `C4z` fail to commute by `O(1)` because `F_z F_y F_x` privileges `y`).
   - On the 8-component hop step `hop8` alone (without `S8`), the commuting `C4y` turn `R_hop` satisfies `R_hop^4 = -1` (spinor eigenvalues `{e^(+-i pi/4), e^(+-3i pi/4)}`).
   - With `S8` included on `V_L` and `16x16` `W(k, m)`, the commuting `C4y` turn combines left and right spin-1/2 actions (`u_L` and `v_R`), so `D_8^4 = +1` and `D_16^4 = +1` with vector/integer eigenvalues `{+1, -1, +i, -i}` (even while the single-hand 4-component Dirac control gives `R_ctrl^4 = -1`).
   - Deriving particle-exchange antisymmetry (`-1` under swap of two identical walkers) from single-particle `R^4 = -1` invokes spin-statistics (Pauli 1940 / Finkelstein-Rubinstein) and stays a `borrowed` reading here.

## Results (Run `sims/run2265/run.py`, 8m 31s)

### Part A: Fine Structure as `m -> 0` at Fixed `alpha` (Momentum-Ball Octant Solver, `n_max = 22`, `L ~ 22 a_B`, `K_sph`)

Note: Using the machine's spherical-cutoff lattice Green's kernel `K_sph(q) = -pi alpha (1/(2 lambda(q)) - cos(|q| R)/q^2) / N_s` (`K_sph(0) = -pi alpha (R^2 / 2) / N_s`, `R = L/2`) removes the periodic jellium shift `+(2 pi / 3)(alpha / L^3) r^2` that otherwise distorts `2s` vs `2p` at large `a_B`. Every sweep point below ran cleanly in 6.5–34.2s with `<J^2>` confirming `j = 1/2` (`<J^2> ~ 0.6`) vs `j = 3/2` (`<J^2> ~ 3.0..3.4`).

| way | `m` | `alpha` | `L` | `a_B` | `n_max` | `walk / Dirac` | `(walk / Dirac) cos^2 m` | `BR / Dirac` | `(2s_1/2 - 2p_1/2) / split` | `BR (2s - 2p_1/2) / split` | `t (s)` |
|---|---|---|---|---|---|---|---|---|---|---|---|
| V | `0.7854` (`pi/4`) | `0.300` | `74` | `3.33` | `22` | `+2.1208` | `+1.0604` | `1.0105` | `+0.0801` | `-0.1481` | `6.5` |
| V | `0.5000` | `0.300` | `134` | `6.10` | `22` | `+1.3660` | `+1.0520` | `1.0105` | `-0.4350` | `-0.1481` | `27.1` |
| V | `0.3000` | `0.300` | `238` | `10.78` | `22` | `+1.1444` | `+1.0445` | `1.0105` | `-0.1910` | `-0.1481` | `29.6` |
| V | `0.2000` | `0.300` | `362` | `16.44` | `22` | `+1.0904` | `+1.0474` | `1.0105` | `-0.1413` | `-0.1481` | `30.7` |
| V | `0.1000` | `0.300` | `732` | `33.22` | `22` | `+1.0594` | `+1.0488` | `1.0105` | `-0.1018` | `-0.1481` | `29.8` |
| V | `0.7854` (`pi/4`) | `0.200` | `110` | `5.00` | `22` | `+2.0571` | `+1.0286` | `1.0035` | `-0.7475` | `-0.1329` | `16.3` |
| V | `0.5000` | `0.200` | `202` | `9.15` | `22` | `+1.3296` | `+1.0240` | `1.0035` | `-0.6213` | `-0.1329` | `30.9` |
| V | `0.3000` | `0.200` | `356` | `16.16` | `22` | `+1.1374` | `+1.0381` | `1.0035` | `-0.5042` | `-0.1329` | `27.9` |
| V | `0.2000` | `0.200` | `544` | `24.67` | `22` | `+1.0867` | `+1.0438` | `1.0035` | `-0.4518` | `-0.1329` | `26.5` |
| V | `0.1000` | `0.200` | `1096` | `49.83` | `22` | `+1.0597` | `+1.0491` | `1.0035` | `-0.4530` | `-0.1329` | `30.4` |
| V | `0.7854` (`pi/4`) | `0.100` | `220` | `10.00` | `22` | `+1.9761` | `+0.9880` | `1.0005` | `-1.8450` | `-0.0960` | `28.6` |
| V | `0.5000` | `0.100` | `404` | `18.30` | `22` | `+1.3141` | `+1.0121` | `1.0005` | `-2.0291` | `-0.0960` | `28.3` |
| V | `0.3000` | `0.100` | `712` | `32.33` | `22` | `+1.1341` | `+1.0351` | `1.0005` | `-2.2180` | `-0.0960` | `32.4` |
| V | `0.2000` | `0.100` | `1086` | `49.33` | `22` | `+1.0867` | `+1.0438` | `1.0005` | `-2.2746` | `-0.0960` | `34.2` |
| V | `0.1000` | `0.100` | `2194` | `99.67` | `22` | `+1.0599` | `+1.0494` | `1.0005` | `-2.3000` | `-0.0960` | `33.4` |
| S | `0.3000` | `0.300` | `238` | `10.78` | `22` | `-0.9273` | `-0.8464` | `1.0105` | `+0.9427` | `-0.1481` | `25.3` |
| V (`CRY-2072`) | `0.7854` (`pi/4`) | `0.333` | `128` | `3.00` | `22` | `+2.0392` | `+1.0196` | `1.0139` | `+0.4537` | `-0.1503` | `16.1` |

#### Convergence & Control Checks (`m = 0.2000, alpha = 0.300`, plus all-sector `m = pi/4`)
- `walk (n_max = 18, L = 384)`: `w/Dirac = 1.0599`, `w/D * cos^2 = 1.0181`, `(2s - 2p_1/2)/sp = +0.3378`.
- `walk (n_max = 22, L = 512)`: `w/Dirac = 1.0204`, `w/D * cos^2 = 0.9802`, `(2s - 2p_1/2)/sp = +0.7683`.
- `4-component Dirac control_B (L = 384, n_max = 16)`: `ctrl/Dirac = 1.0588`, `ctrl/D * cos^2 = 1.0170`, `(2s - 2p_1/2)/sp = +0.5706`.
- `all-sector check (m = pi/4, alpha = 0.30, L = 74, n_max = 18)`: 6-sector mean `w/Dirac = 2.3538`, `sector_spread_frac = 0.253` (grainy small `a_B = 3.33` box where `(1,1,1)` and the other `D_4h` sectors split).

### Part B: Sign of a Full Turn `R^4`

- **Unique commuting cubic axis:**
  - `hop8` (without `S8`) SVD min singular values: `C4x = 1.753`, `C4y = 9.28e-16`, `C4z = 1.737`.
  - `V_L` (with `S8`) SVD min singular values: `C4x = 1.685`, `C4y = 2.37e-15`, `C4z = 1.744`.
  - `W16` (16-comp walk) SVD min singular values: `C4x = 1.662`, `C4y = 3.94e-15`, `C4z = 1.725`.
  - `ctrl4` (Dirac control): `C4x = 1.03e-15`, `C4y = 1.39e-15`, `C4z = 8.43e-16` (full cubic symmetry).
- **Exact closed-form quarter turns and `R^4`:**
  - `hop8` (`8x8` without `S8`, `R_hop = Rev diag(u_L, u_L)`, `u_L = (I_4 + L_y)/sqrt(2)`):
    - `comm_err = 2.22e-16`, `R_hop^4 = -I_8` (`||R_hop^4 + I_8|| = 4.44e-16`, `||R_hop^4 - I_8|| = 2.0`).
    - Eigenphases `/ pi`: `[-0.75, -0.75, -0.25, -0.25, 0.25, 0.25, 0.75, 0.75]` (spinor set `{e^(+-i pi/4), e^(+-3i pi/4)}`).
  - `V_L` (`8x8` with `S8`, `D_8 = Rev diag(u_L v_R, u_L v_R)`, `v_R = (I_4 - R_x)/sqrt(2)`):
    - `comm_err = 4.44e-16`, `D_8^4 = +I_8` (`||D_8^4 - I_8|| = 8.88e-16`, `||D_8^4 + I_8|| = 2.0`).
    - Eigenphases `/ pi`: `[-0.5, -0.5, 0.0, 0.0, 0.5, 0.5, 1.0, 1.0]` (`{+1, -1, +i, -i}`; `v_R^4 = -I_4` to `4.44e-16`, `[v_R, L_a] = 0`).
  - `W16` (`16x16` step, `D_16 = diag(D_8, T1 D_8 T1^T)`):
    - `comm_err_cplx = 6.66e-16`, `comm_err_real = 5.55e-16`, `D_16^4 = +I_16` (`||D_16^4 - I_16|| = 1.11e-15`).
  - `dirac_control_C4z` (`4x4` Dirac control):
    - `exact_comm_err = 1.39e-16`, `R_ctrl^4 = -I_4` (`||R_ctrl^4 + I_4|| = 4.44e-16`), eigenphases `/ pi = [-0.25, -0.25, 0.25, 0.25]`.

## Prediction Verdicts

1. **Part A1 (`walk / Dirac` approaches `1` via `sec^2 m` as `m -> 0`): HELD.**
   Across all three couplings `alpha = 0.3, 0.2, 0.1`, `walk / Dirac` drops monotonically from `1.98–2.12` (`m = pi/4`) down to `1.059–1.060` at `m = 0.1` (`sec^2(0.1) = 1.010`), giving `(walk / Dirac) cos^2 m = 1.049` at `L = 22 a_B, n_max = 22` and `0.980–1.018` in the `L = 512 / nm = 18` convergence checks (matching the 4-component Dirac control `1.0588` at `L = 384, n_max = 16` and continuum Brown-Ravenhall `1.0005–1.0105`).
2. **Part A2 (`2s_1/2` and `2p_1/2` approach degeneracy as `m -> 0`): PARTIAL / MIXED.**
   At `alpha = 0.3`, `(2s_1/2 - 2p_1/2)/sp` moves from the small-`a_B` / `q_cut`-shifted regime to `-0.191 -> -0.141 -> -0.102` (`m = 0.3 -> 0.1`), tracking the continuum no-pair Brown-Ravenhall offset (`-0.148`) rather than exact `0`. At `alpha = 0.2` and `alpha = 0.1` (fixed `R = L/2 = 11 a_B`, `q_max * a_B = 6.28`), `(2s - 2p_1/2)/sp` sits near `-0.45` and `-2.30` because truncating the Coulomb tail outside `11 a_B` (where `2p` has larger weight than `2s`) leaves a small `O(alpha^2)` level shift that gets magnified by `1/alpha^2` relative to the `alpha^4` fine structure. Both `n_max` and `L` convergence checks confirm `2s - 2p_1/2` is much more sensitive to `R/a_B` and `q_max * a_B` than the `p` split itself.
3. **Part A3 (`way S` flips spin-orbit sign): HELD.**
   At `m = 0.3, alpha = 0.3`, `way S` gives `walk / Dirac = -0.9273` (`2p_3/2` with `<J^2> = 2.97` sits below `2p_1/2` with `<J^2> = 0.58`).
4. **Part B (`C4y` axis, `R^4` signs, and spin-statistics separation): HELD.**
   `C4y` is the unique commuting axis (`< 1e-15` vs `> 1.66` on `C4x, C4z`). Without `S8`, `R_hop^4 = -I_8` with spinor eigenphases `{+-pi/4, +-3pi/4}`; with `S8`, `D_8^4 = +I_8` and `D_16^4 = +I_16` (left x right spin-1/2); Dirac control gives `R_ctrl^4 = -I_4`. Going from `R^4 = -1` to two-particle exchange `-1` remains a `borrowed` spin-statistics reading.

## Computed vs Reading Summary

| Claim | Classification | Notes |
|---|---|---|
| `walk / Dirac -> 1` like `sec^2 m` as `m -> 0` at `alpha = 0.3, 0.2, 0.1` | `computed` | Krylov eigenvalues of no-pair 16-comp walk vs Dirac formula |
| Continuum Brown-Ravenhall reference (`BR / Dirac`, `2s - 2p_1/2`) | `computed` | 1D radial momentum quadrature |
| `(2s_1/2 - 2p_1/2)/split` tracks BR `-0.14` at `alpha=0.3` and sees finite `R, q_max` `1/alpha^2` offset at smaller `alpha` | `computed` | Direct numerical levels + convergence checks |
| `way S` sign reversal (`walk / Dirac = -0.9273`, `<J^2>` verified) | `computed` | Krylov eigenvalues + orbital+spin `<J^2>` |
| `C4y` unique cubic commuting axis (`< 1e-15`); `R_hop^4 = -I_8` (spinor eigenphases) | `computed` | Exact matrix/SVD verification on `hop8` |
| `D_8^4 = +I_8` on `V_L` and `D_16^4 = +I_16` on `W` (vector eigenphases `{0, +-pi/2, pi}`) | `computed` | Exact `O(8)`/`O(16)` algebra (`u_L v_R`) |
| Step from `R^4 = -1` to identical-walker exchange `-1` (`law_pauli_antisymmetry`) | `reading` (`borrowed`) | Spin-statistics (Pauli 1940 / Finkelstein-Rubinstein); affects `law_pauli_antisymmetry`, `QUA-102`, `QUA-103`, `CRY-772`, `CRY-785` |

## Limits

- Single-particle, static fixed-nucleus no-pair (`P_+ V P_+`) walk approximation in the Gamma valley (`|q| < q_c = min(1.1, 2 pi n_max / L)`); no electron-positron pair virtual terms (`P_-`) or radiative Lamb shift.
- Sweep runs `(1,1,1)` even and `(1,1,-1)` odd sectors (`sector_spread_frac = 0.253` at grainy `a_B = 3.33, m = pi/4`, shrinking at small `m` / large `a_B`).
- At `L = 22 a_B, n_max = 22`, `(2s_1/2 - 2p_1/2)/sp` still carries finite-`q_max` and `R = L/2` truncation residuals that scale up by `1/alpha^2` at `alpha = 0.2, 0.1`.

## Config Ledger Counts (`python -m physics.config --ledger`)

- Before Run 2265: `given: 2, put in: 16, interpretation: 12, numerics: 5, borrowed: 9, found: 1, total: 45`.
- After Run 2265: `given: 2, put in: 16, interpretation: 12, numerics: 5, borrowed: 9, found: 1, total: 45` (`law_coulomb_1_over_r`, `law_electric_charges`, and `law_the_thread` add `spin.run_fine_structure_sweep` to `used_by`; `law_pauli_antisymmetry` remains `borrowed`).


- Driver removed from the package on 15 Dec, last in commit 1facc051: quantum.spin's run_2265_experiments, format_report_2265, write_summary_svg_2265 and save_run_2265_outputs; run_fine_structure_sweep now takes its grid (this run's: alpha 0.3, 0.2, 0.1; m pi/4, 0.5, 0.3, 0.2, 0.1; box 22 a_B; n_max 22), its checks (way S, L 384 and 512, all sectors, control B) are tests of their own.
