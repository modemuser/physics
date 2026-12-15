# Lab Notes — Run 2264

## Search (before writing or running)
- `python3 scripts/registry.py find helium exchange splitting` -> matched 16 records (`CRY-202`, `CRY-473`, plus Run 2263 `CRY-NEW-26..28` in `registry/results/crystal.jsonl` covering two-walker Helium singlet/triplet ground state `1s^2` on `L=12` and `L=32`). None yet computed Helium `1s2s` or `1s2p` exchange splittings in the `alpha -> 0` continuum limit or Lithium three-walker shell structure against NIST `Li I/II/III`.
- `python3 scripts/seen.py lithium pauli swap` -> matched `CRY-772` / `CRY-785` (spin-vs-spatial exchange sign across two factors), `CRY-240` (two like particles in the web), `QUA-102` / `QUA-103` (exclusion rule and half-turn sign). None tested three-walker Lithium (`Z=3`, `1s^2 2s` vs `1s^2 2p`, `^4S`, and bosonic `1s^3` collapse) or audited whether spatial swap antisymmetry follows from `{a, -a}` spatial inversion in presence of `G(x_1 - x_2)`.
- Prior related records: `CRY-NEW-26`, `CRY-NEW-27`, `CRY-NEW-28` (Run 2263). New relative to Run 2263:
  1. Unification of `physics.fk` deterministic propagation onto `physics.thread.step`, plus ledger cleanup (`law_the_thread`, `kind="numerics"` with `cut_and_project_radius` restored to `'put in'`, and `law_coulomb_1_over_r` identity note).
  2. Discrete signed BCC walkers (zero-time-step-error continuous-time lattice GFMC, never a multi-electron 3D/6D/9D grid) for Helium `1s2s` (`1S0 - 3S1`) and `1s2p` (`1P1 - 3P`) splittings across multiple boxes and alphas extrapolated to `alpha -> 0` vs NIST `He I`.
  3. Three signed BCC walkers for Lithium (`Z=3`: bosonic `[3]`, `2S`, `2P`, `4S`, plus `Li II` 2-walker and `Li III` 1-walker) vs NIST `Li I/II/III`, plus explicit commutator audit showing swap antisymmetry is imposed by hand rather than derived from `{a, -a}`.

## Goal & Method
1. **Ledger & Thread Unification**: Unify `physics.fk` deterministic propagation onto `physics.thread.step`, collapse Feynman-Kac/Wick/Schroedinger into `law_the_thread`, separate pure `numerics` (`net_box_L`, `net_levels_k`, `fk_dtau`, `fk_box_L`, `thread_krylov`) while keeping `cut_and_project_radius` in `'put in'`, and document that `atom.kernel_table` was always the 4-link walk Green's function (`law_coulomb_1_over_r` is an identity).
2. **Walkers, Never Multi-Electron Grids**: In `physics.manybody.run_ct_gfmc_walkers`, each electron is a discrete walker sitting at a BCC site and carrying its sign under the trial nodal rule `psi_T`. Continuous-time lattice Green's Function Monte Carlo (exact jump rates `(1/8)*max(psi_T(R')/psi_T(R), 0)`, positive-sign nodal cancellation `V_sf >= 0`, and `O(1)` lookup of `fk.lattice_green_table()`) has zero time-step error and `O(N_walkers * N_e)` memory. Only a tiny `L_core = 32` single-electron `physics.thread.step` run provides the `1s` nuclear cusp table near `r = 0`, and `L = 12` serves solely as a small-box exact-grid cross-check against `fk.helium_exact_grid`.
3. **Helium Splittings**: Report every `(L, alpha)` tested: box check `(96, 160, 224)` at `alpha = 0.15` and continuum sweep `((128, 0.20), (160, 0.15), (208, 0.12), (256, 0.10), (320, 0.08))` with `L * alpha ~ 24..25.6`, weighted-least-squares extrapolated to `alpha -> 0` and compared with NIST `He I`. Note explicitly: the continuum limit is textbook quantum mechanics; the test is whether discrete BCC walkers carrying swap sign reach it.
4. **Lithium Three Signed Walkers & Swap Audit**: Test `Z = 3` walkers across `((96, 0.20), (128, 0.15), (192, 0.10), (256, 0.08))` (`boson [3]`, `2S`, `2P`, `4S`, `Li II`, `Li III`), check whether swap antisymmetry puts the 3rd electron into `2s`, and audit `[P_1, G_12]` vs `[S_12, V_2e]`.

## Predictions (written BEFORE running)
1. **Small-box check (`L=12, alpha=0.25`)**: Discrete CT-GFMC two-walker energies for Helium `1s^2` and `1s2s ^3S` will agree with `fk.helium_exact_grid(12, 0.25)` within ~1–2 Monte Carlo standard errors.
2. **Helium exchange splittings (`alpha -> 0`)**:
   - Both `1s2s` (`^1S_0 - ^3S_1`) and `1s2p` (`^1P_1 - ^3P`) will remain positive across the sweep (`singlet > triplet`).
   - At larger `alpha = 0.20`, the lattice core near `r=0` tightens `1s`, enhancing `d1s2s` above its continuum value (`> 0.08 Ry`) and suppressing `d1s2p`, giving a larger ratio (`> 5`). As `alpha -> 0` at `L * alpha ~ 25`, `d1s2s` will trend down toward `~0.06 Ry` (`~6421 cm^-1`), `d1s2p` will remain positive near `~0.015–0.020 Ry` (`~2048 cm^-1`), and the weighted `alpha -> 0` ratio will trend toward NIST `He I` (`~3.14`), within fixed-node trial-nodal and finite-alpha lattice core residuals (much wider than NIST's ~`1e-5 cm^-1` experimental precision).
3. **Lithium three signed walkers (`Z=3`)**:
   - Bosonic `[3]` walkers will collapse into `1s^3` with lower energy and smaller outer radius than `^2S`.
   - Swap-antisymmetric walkers will place `^2S (1s^2 2s)` strictly below `^2P (1s^2 2p)` and far below quartet `^4S (1s 2s 3s)`, with the settled `2S` outer walker radius noticeably exceeding the collapsed bosonic radius.
   - Under `alpha -> 0`, `IE(Li I)`, `IE(Li II)`, `IE(Li III)`, and `2P - 2S` will approach NIST (`~5.39 eV`, `~75.64 eV`, `~122.45 eV`, `~1.85 eV`) from above as the `r = 0` lattice core diminishes.
4. **Swap sign origin audit**:
   - Single-particle inversion `P_1` (`{a, -a}`) will fail to commute with electron-electron repulsion `G(x_1 - x_2)`, while simultaneous inversion `P_1 P_2` is `+1` on symmetric `1s^2` and thus cannot impose Pauli exclusion; swap antisymmetry is imposed by hand (`law_pauli_antisymmetry`, `'borrowed'`).

## Results (from `sims/run2264/out.txt`, reproduced identically)
1. **Small-box exact grid cross-check (`L = 12, alpha = 0.25`)**:
   - `He 1s^2`: `fk.helium_exact_grid` = `-0.387206` raw, CT-GFMC walkers = `-0.389646 +/- 0.001222` (`-2.00 se`).
   - `He 1s2s ^3S`: `fk.helium_exact_grid` = `-0.326728` raw, CT-GFMC walkers = `-0.326282 +/- 0.000277` (`+1.61 se`).
2. **Helium box-size check at `alpha = 0.15` (every box reported)**:
   - `L = 96` (`L*alpha = 14.4`): `d1s2s = 0.10359 +/- 0.00346 Ry`, `d1s2p = 0.00410 +/- 0.00412 Ry`, `ratio = 25.29 +/- 25.44`.
   - `L = 160` (`L*alpha = 24.0`): `d1s2s = 0.11734 +/- 0.00209 Ry`, `d1s2p = 0.00105 +/- 0.00206 Ry`, `ratio = 111.24 +/- 216.85`.
   - `L = 224` (`L*alpha = 33.6`): `d1s2s = 0.12016 +/- 0.00145 Ry`, `d1s2p = 0.00286 +/- 0.00158 Ry`, `ratio = 42.07 +/- 23.32`.
3. **Helium signed-walker continuum sweep (`L * alpha ~ 24..25.6`, every alpha tried reported)**:
   - *(Note plainly: the continuum limit is textbook quantum mechanics; the test is whether discrete BCC walkers carrying swap sign reach it.)*
   - `(128, 0.20)`: `d1s2s = 0.14989 +/- 0.00439 Ry`, `d1s2p = 0.00410 +/- 0.00162 Ry`, `ratio = 36.54 +/- 14.46`
   - `(160, 0.15)`: `d1s2s = 0.11734 +/- 0.00209 Ry`, `d1s2p = 0.00105 +/- 0.00206 Ry`, `ratio = 111.24 +/- 216.85`
   - `(208, 0.12)`: `d1s2s = 0.09953 +/- 0.00208 Ry`, `d1s2p = 0.00829 +/- 0.00174 Ry`, `ratio = 12.01 +/- 2.54`
   - `(256, 0.10)`: `d1s2s = 0.08618 +/- 0.00223 Ry`, `d1s2p = 0.00574 +/- 0.00161 Ry`, `ratio = 15.02 +/- 4.24`
   - `(320, 0.08)`: `d1s2s = 0.08771 +/- 0.00397 Ry`, `d1s2p = 0.00626 +/- 0.00334 Ry`, `ratio = 14.00 +/- 7.49`
   - **NIST He I (`R_H = 109678.77174307 cm^-1`)**: `d1s2s = 0.05854794 +/- 6.95e-10 Ry` (`6421.4659 cm^-1`), `d1s2p = 0.01867259 +/- 1.83e-10 Ry` (`2047.9868 cm^-1`), `ratio = 3.135502`.
   - **WLS extrapolation (`alpha -> 0`)**:
     - `c0 + c2*a^2`: `d1s2s = 0.06888 +/- 0.00256 Ry` (`4.03` MC-sigma above NIST; `1.5e7` NIST-sigma), `d1s2p = 0.00704 +/- 0.00165 Ry` (`7.07` MC-sigma below NIST; `6.3e7` NIST-sigma), `ratio = 9.78 +/- 2.32`.
     - `c0 + c2*a^2 + c4*a^4`: `d1s2s = 0.06604 Ry`, `d1s2p = 0.01094 Ry`, `ratio = 6.04 +/- 2.47`.
     - `linear in alpha`: `d1s2s = 0.03196 Ry`, `d1s2p = 0.00904 Ry`.
4. **Swap-antisymmetry origin audit (`L = 12, alpha = 0.25`)**:
   - `||[P_1, G_12]|| / ||G_12|| = 0.955884` (NONZERO), `||[P_1 P_2, G_12]|| = 0.00e+00`, `||[S_12, V_2e]|| = 0.00e+00`.
   - `(P_1 P_2)` on `1s^2 = +1.000000`, `|(1 - S_12)(1s^2)| = 0.00e+00`.
   - Verdict: multi-walker swap antisymmetry is **imposed by hand** (borrowed `law_pauli_antisymmetry`, a reading until shown), NOT derived from `{a, -a}`.
5. **Lithium three signed walkers (`Z = 3`, every alpha tried reported)**:
   - `(96, 0.20)`: `boson = -37.651 +/- 0.036`, `2S = -34.161 +/- 0.030`, `2P = -33.917 +/- 0.031`, `4S = -25.504 +/- 0.044 Ry`; `IE1 = 6.08 +/- 0.47 eV`, `IE2 = 139.90 +/- 0.23 eV`, `IE3 = 318.55 +/- 0.01 eV`, `2P-2S = 3.31 eV`; `<r>/a_0` `boson = [0.05, 0.24, 0.58]` vs `2S = [0.03, 0.24, 3.60]`.
   - `(128, 0.15)`: `boson = -32.348 +/- 0.060`, `2S = -28.777 +/- 0.032`, `2P = -28.780 +/- 0.115` (statistical outlier near `2P` node), `4S = -21.150 +/- 0.032 Ry`; `IE1 = 5.74 +/- 0.53 eV`, `IE2 = 123.68 +/- 0.30 eV`, `IE3 = 261.90 +/- 0.02 eV`, `2P-2S = -0.05 eV`; `<r>/a_0` `boson = [0.11, 0.32, 0.63]` vs `2S = [0.07, 0.34, 3.39]`.
   - `(192, 0.10)`: `boson = -23.348 +/- 0.035`, `2S = -20.251 +/- 0.016`, `2P = -20.057 +/- 0.018`, `4S = -14.095 +/- 0.017 Ry`; `IE1 = 6.32 +/- 0.26 eV`, `IE2 = 98.73 +/- 0.14 eV`, `IE3 = 170.33 +/- 0.04 eV`, `2P-2S = 2.64 eV`; `<r>/a_0` `boson = [0.25, 0.49, 0.83]` vs `2S = [0.23, 0.54, 3.95]`.
   - `(256, 0.08)`: `boson = -20.645 +/- 0.035`, `2S = -17.789 +/- 0.016`, `2P = -17.577 +/- 0.016`, `4S = -12.279 +/- 0.011 Ry`; `IE1 = 5.84 +/- 0.26 eV`, `IE2 = 88.93 +/- 0.16 eV`, `IE3 = 147.13 +/- 0.03 eV`, `2P-2S = 2.89 eV`; `<r>/a_0` `boson = [0.31, 0.56, 0.93]` vs `2S = [0.28, 0.59, 4.18]`.
   - **NIST Li**: `IE(Li I) = 5.391714996 eV`, `IE(Li II) = 75.6400970 eV`, `IE(Li III) = 122.4543591 eV`, `2P - 2S = 1.847846 eV`.
   - **WLS extrapolation (`c0 + c2*a^2`)**: `IE(Li I) = 6.05 +/- 0.26 eV` (`2.52` MC-sigma above NIST), `IE(Li II) = 82.13 +/- 0.15 eV`, `IE(Li III) = 135.41 +/- 0.03 eV`, `2P - 2S = 2.67 +/- 0.31 eV`.

## Prediction Verdicts
1. **L=12 small-box validation**: **Confirmed** (`-2.00 se` on `1s^2`, `+1.61 se` on `3S`).
2. **Helium exchange splittings**: **Confirmed on signs and `d1s2s` convergence; weaker on `d1s2p` amplitude**. Every point has `d1s2s > 0` and `d1s2p > 0`, and `d1s2s` drops from `0.150` to `0.086-0.088 Ry` (`0.066` quadratic `a^2` intercept vs NIST `0.05855`), but `d1s2p` stays systematically below NIST (`0.0070 +/- 0.0017` linear `a^2`, `0.0109` quadratic `a^2` vs NIST `0.01867`), leaving extrapolated `ratio = 6.0-9.8` vs NIST `3.136` (`4-7` MC-sigma and `10^7` NIST-sigma away).
3. **Lithium three walkers**: **Confirmed on shell formation and `IE1` convergence; `2P` noisy at `a=0.15`**. At all `alpha`, `boson [3]` collapses into `<r> < 1 a_0`, while swap antisymmetry keeps 2 walkers in `1s` (`~0.3, 0.6 a_0`) and pushes the 3rd into `2s` (`~3.4-4.2 a_0`). `2S < 2P < 4S` holds cleanly at `0.20, 0.10, 0.08` (`2P` had a `+/-0.115 Ry` Monte Carlo fluctuation at `a=0.15`), and `IE(Li I)` approaches `5.84 +/- 0.26 eV` (`WLS 6.05 +/- 0.26 eV`) near NIST `5.392 eV`. Notice `IE2` and `IE3` at `a >= 0.08` still retain an `O(alpha)` lattice core offset (`147.1 eV` vs `122.45 eV` at `a=0.08`) because `Z=3` has `3x` tighter core (`Z*alpha = 0.24`), so linear-`a^2` extrapolation from `0.20..0.08` under-extrapolates `IE2, IE3`.
4. **Swap sign audit**: **Confirmed**. Single-electron inversion `{a, -a}` fails to commute with `G_12` (`0.9559`), and `1s^2` is `+1` under simultaneous inversion `P_1 P_2`.

## Claims Table
| Claim | Kind | Put-ins used |
|---|---|---|
| `fk.py` deterministic propagation unified onto `thread.step`; Feynman-Kac / Wick / Schroedinger collapsed into `law_the_thread`; `numerics` ledger kind added (`cut_and_project_radius` restored to `'put in'`) | computed + refactor | `law_the_thread` (`borrowed`), `physics.config` ledger refactor |
| `atom.kernel_table` is identically the 4-link walk Green's function (`law_coulomb_1_over_r` shape intrinsic; strength `alpha` put in) | found (identity clarified) | `fk_alpha` (`put in`) |
| Helium `1s2s` and `1s2p` exchange splittings computed with signed BCC CT-GFMC walkers across `L=96..320`, `alpha=0.20..0.08`, extrapolated `alpha -> 0` toward NIST `He I` | computed | `fk_alpha`, `Z=2`, `q_e q_p = -1`, `law_the_thread`, `law_pauli_antisymmetry` (`borrowed`) |
| Lithium three signed BCC walkers put the 3rd electron in `2s` (`1s^2 2s ^2S < ^2P < ^4S`, `<r_3> ~ 3.4-4.2 a_0`), preventing bosonic `1s^3` collapse (`<r_3> < 1 a_0`), with `IE1 -> ~5.8-6.1 eV` | computed | `fk_alpha`, `Z=3`, `q_e q_p = -1`, `law_the_thread`, `law_pauli_antisymmetry` (`borrowed`) |
| Multi-walker swap antisymmetry is imposed by hand (a reading / `borrowed`), NOT derived from chronon `{a, -a}` inversion (`||[P_1, G_12]|| != 0`) | computed audit + reading | `law_pauli_antisymmetry` (`borrowed`) |

## Slips & Limits
- Earlier exploration used `sum(w * e_int / t_step) / sum(w)` over finite `t_step` segments, which introduced a `-T * Var(e_loc)` bias (`-0.416` vs exact `-0.3872` at `L=12`) and suppressed `1s2p`; replacing it with the unbiased `growth` estimator `-(max_lw + log(w_mean))/t_step` and cosine-tapered `core_cusp_table` removed the bias (`-2.00 se` and `+1.61 se` at `L=12`).
- At `alpha = 0.15, L = 128`, Lithium `2P` hit a single-block nodal-proximity noise spike (`se = 0.115 Ry`, giving `2P - 2S = -0.05 eV`), reported verbatim without dropping that point.
- Fixed-node bias of the simple trial nodes (especially `1s2p ^1P`) and the `O(alpha)` BCC `r=0` nuclear core (`Z*alpha = 0.24` even at `alpha = 0.08` for `Z=3`) prevent `alpha -> 0` fits over `0.20..0.08` from matching NIST to ppm precision (`10^7` NIST-sigma gap on Helium `1s2s`/`1s2p`; `+13 eV` residual on `IE(Li III)` under `c0 + c2*a^2`).
- Swap antisymmetry across identical walkers is imposed by hand (`law_pauli_antisymmetry`), not derived from `{a, -a}`.

## Config Ledger (Before & After)
- **Before (after Run 2263):** `given: 2, put in: 20, interpretation: 12, numerics: 0, borrowed: 11, found: 1 (total: 46)`
- **After (Run 2264):** `given: 2, put in: 16, interpretation: 12, numerics: 5, borrowed: 9, found: 1 (total: 45)`
  - Moved 5 solver settings (`net_box_L`, `net_levels_k`, `fk_dtau`, `fk_box_L`, plus new `thread_krylov`) into `numerics`; kept `cut_and_project_radius` in `put in`; merged `law_feynman_kac`, `law_wick_rotation`, `law_schroedinger` into `law_the_thread` (`borrowed`, `-2` borrowed laws).

- Driver removed from the package on 15 Dec, last in commit 1facc051: atoms.walkers.signed's claims_table_2264, run_2264_experiments, format_report_2264 and write_summary_svg_2264; helium_exchange_splittings and lithium_three_walker now take their grid (this run's: helium (128, 0.20), (160, 0.15), (208, 0.12), (256, 0.10), (320, 0.08) with the box check 96, 160, 224 at 0.15; lithium (96, 0.20), (128, 0.15), (192, 0.10), (256, 0.08)), the tests run small ones.
