# Lab Notes — E3 `TheStaticObserverFindsItWarm`

- **Ran before 7 Dec stop/update:** Tolman 3-distance / 3-size run completed before stop (`L = 800, 1600, 3200`, `s = 12, 20, 32`). After the stop/update, the `2x2` matrix was re-run with a wider switching window (`sig_tau = 4.5 / a_loc`, `tau_f = 12 / a_loc`, `L = 260`) on Floquet-free `H_queue = {N, H_walk}/2` (`[two-rule comparison]`).
- **Searched first:** Same Part E searches (`CRY-113`, `CRY-445`, `CRY-1311`, `CRY-1366`, `notes/batch22-draft-notes.md`).
- **Tested & Predicted:**
  - Tolman test on `U_queue` (`[two-rule comparison]`, `kappa = 0.02`, `scale = 4`, `s = 12, 20, 32`, `N = 0.235, 0.400, 0.667`, `L = 800, 1600, 3200`): predicted `T_obs * N_loc` constant across `s` in `dirac_k_le_0.6` (`T_obs / Ctrl ~ 1.04–1.09`), while `all_k` has the UV `D[j]` floor.
  - `2x2` table on `H_queue`: predicted `(|0_flat>, Static)` = WARM, `(|0_flat>, Falling)` = EMPTY, `(|0_queue>, Static)` = COLD/EMPTY, `(|0_queue>, Falling)` = EXCITED.
- **Results:**
  - Tolman at `L = 3200` (`dirac_k_le_0.6`): `s = 12`: `T_obs/ex = 1.3877`, `Ctrl/ex = 1.3302`, `T_obs/Ctrl = 1.0432`; `s = 20`: `1.4091`, `1.3312`, `1.0584`; `s = 32`: `1.4596`, `1.3432`, `1.0866`. (`all_k`: `T_obs/Ctrl = 5.5522, 4.2987, 1.0956`.)
  - `2x2` (`L = 260, s_st = 8, N = 0.16, T_ex = 0.01989`):
    - `(Static, |0_flat> Dirac)`: `mean_W_up = 1.12e-2`, `r = 1.24e-2 -> 5.21e-4`, `T_fit = 0.02152` (WARM).
    - `(Falling, |0_flat> Dirac)`: `mean_W_up = 1.72e-3`, `r = 1.67e-3 -> 2.16e-5` (EMPTY).
    - `(Static, |0_queue> all)`: `mean_W_up = 1.76e-3`, `r = 2.28e-4 .. 3.22e-3`, `rms = 3.48` (COLD / non-thermal `dtau` floor).
    - `(Falling, |0_queue> all)`: `mean_W_up = 7.09e-2`, `mean_r = 1.51e-2` (EXCITED).
- **Slips & Limits:** Earlier `2x2` attempt (`sig_tau = 2.2/a`) leaked `W_up ~ 0.12` even in `|0_queue>`; widening to `sig_tau = 4.5/a` fixed that. Also, raw `U_queue` `D`-slot diagonalization mixes Floquet copies `2 pi n / D`, so `|0_queue>` was constructed on the Floquet-free `H_queue = {N, H_walk}/2`.
