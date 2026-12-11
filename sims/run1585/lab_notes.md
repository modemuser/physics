# Lab Notes: Run 1585 (Pre-Registered Trial #13: 32D E_10 Dwell Split & 1:1 Lockstep 3D A_3 Two-Body Free-Fall / Orbits)

**OPEN DEBT #1 (PLAINLY STATED): `One -> E_8` IS NOT SOLID.** The root system `E_8` and its tower/spinor representations are taken as the clean-crystal mathematical substrate here; how `One` forces `E_8` remains an open mathematical debt. Nothing below compares any output with measured physical constants. All physics-facing labels (`gravity`, `active mass`, `light bending`, `orbit`, `kepler`, `shapiro`, `PPN gamma`) describe **shape, not a result**.

**Clean-Crystal Scope:** 100% pure clean crystal only (`tower/` + pure Python 3.9 stdlib using system `python3`). Zero old-map files (`Physics/Bridge/`, `Dynamics/`, `Statics/`, `Einstein/`, `Charge/`, `MAP-old.md`, `rebase.jsonl`) were read, imported, or used.

---

## 1. Searched First

1. `python3 scripts/registry.py find 32D Z32 PF32 E10 dwell`:
   Found 2 clean-crystal records: `CRY-392` (`ChiralCliffordAndKasner.lean`, runs `1577, 1578, 1579`, `PF32`/`ZP32`/`Z32` sole mixers `T32_5` and `T32_9`) and `CRY-367` (`Spinor32AndEuler.lean`, runs `1547, 1548, 1556, 1558`, `T32_0..T32_9` construction).
2. `python3 scripts/registry.py find orbit kepler "3+5" two-body A3`:
   `0 records`.
3. `python3 scripts/seen.py two channel dwell orbit A3`:
   `0 lines`.
4. `python3 scripts/seen.py spatial mass split E10 Z32 PF32`:
   `0 lines`.
5. Reference clean-crystal baseline: Trial #12 (`sims/run1584/run.py`, `notes/atlas-stack-web/clean-crystal-dwell-stub-and-forced-gravity.md`), where single-channel `DwellFlip` forced source failed `(1 + v^2)/sqrt(1 - v^2)` (`1.0858` instead of `2.1697` at `mu = 0.02`, matching `1/sqrt(1 - v^2)` instead) and `3D A_3` two-body test ran only `T_matter = 2` ticks with `36` field substeps rather than full `1:1` lockstep free-fall and orbits.

---

## 2. What Is Put In

- **Clean-crystal algebraic inputs (not derived from `One`):**
  - `32D E_{10}` spinor generators `T32_0..T32_9` from `Spinor32AndEuler.lean` (`T32Mask`/`T32Sgn`), cross-checked directly against `tower/` + `build_32d_generators()`.
  - `PF32`-graded `3+5` splitting (`cl3` spatial, `cl5` internal) inside `<T32_0..T32_9>`.
  - Local `DwellFlip` parity-alternating operator `W = P D U_0`, extended in `32D` to a two-channel dwell `D_space(theta_s) = cos(theta_s) I + sin(theta_s) G_s` and `D_mass(theta_m) = cos(theta_m) I + sin(theta_m) G_m`.
  - **Put-in coupling ratio `r_split = theta_s / theta_m` (tested at `r_split = 1` vs `r_split = 2`):** Specifically, `cos(theta_s) = cos(theta_0)(1 - r_split U)` and `cos(theta_m) = cos(theta_0)(1 - U)` (and background dwell `theta_0 > 0` for linear sensitivity).
  - **Local `ReadMustWrite` forced-source coupling:** `src(x) = -dE/dU(x) = Im<phi | G_d | phi>` (or two-channel weighted sum) driving a local norm-conserving 2-step Householder memory stub `(b, h)` on `3D A_3` (`z = 12`, stub parameter `k_stub = 0.15`, coupling `g_couple`).
  - **Lattice & `1:1` lockstep parameters:** `8D` invariant block `V8` of `16D 3+5` (`Q_8` commutant), `1`-hop-per-tick `W_single` palindrome `[0,1,2,3,4,5,5,4,3,2,1,0]` paired `1:1` with `1` Householder field substep per matter tick on periodic even-parity `3D A_3` (`48 x 48 x 16` for radial free fall and `R_0 = 12` causality; `40 x 40 x 16` for `T = 24` 3-kick orbit sweep), `mu = 0.11`, `theta_0 = 0.45`, packet width `sigma = 2.0`, `R_0 = 8` (`x_A0 = -4`, `x_B0 = +4`), tangential wavevectors `ky0 in {0.0, 0.06, 0.16, 0.28}`.

---

## 3. Pre-Registered Predictions (Written Before Running `run1585/run.py`)

- **P1 (32D `E_{10}` Algebra & Two-Channel Construction):**
  1. `T32_0..T32_9` match `Spinor32AndEuler.lean` and `build_32d_generators()` (`err = 0`) and generate `2^{1+10}_+` (`order = 2048`), containing all three `E_{10}` gradings (`PF32`, `ZP32`, `Z32`).
  2. Inside `32D E_{10}`, `PF32`-graded `cl3` (`Gamma_{0..2} x I_2`) admits an exact canonical two-channel tuple `(M32, G_s, G_m, P) = (cl5[0]*Z32, cl5[1]*T32_9, T32_9, Z32)` with `{G_s, Gamma_a} = 0`, `[G_s, M] = 0`, `[G_m, Gamma_a] = 0`, `{G_m, M} = 0`, `[G_s, G_m] = 0`, `{P, G_s} = {P, G_m} = 0`, `[P, Gamma_a] = [P, M] = 0` (`err = 0`).
  3. Extending to `d` spatial `Gamma` matrices succeeds for `d = 1..7` and is algebraically impossible at `d = 8` (`exists = False`).
  4. A single-angle double spatial dwell `P D_m(th) D_{s1}(th) D_{s2}(th) U_0` with `{G_{s1}, G_{s2}} = 0` splits the spectrum into two distinct energy bands instead of maintaining degenerate `sin(E)`.

- **P2 (Honest Non-Forcing Audit of `r_split = 2`):**
  `r_split = 2` is **NOT** forced by `32D E_{10}` or its gradings (`Z32`, `PF32`, `ZP32`). Because `G_s` and `G_m` satisfy completely isomorphic single-generator Clifford relations (`G^2 = -I`, `spec = (+-i)^16`) and `PF32`, `Z32` each possess `1` sole mixer (`T32_5` vs `T32_9`), `(theta_s, theta_m)` remain two independent free parameters. Setting `r_split = 2` is strictly an irreducible put-in (analogous to choosing spatial vs temporal metric coupling).

- **P3 (Two-Channel Dispersion & Active-Source Velocity Scaling):**
  1. `W_2ch_F = P D_m Fm2 D_s Sk Fm2` obeys `sin^2(E) = cos^2(th_s) sin^2(s) + cos^2(th_m) cos^2(s) sin^2(mu)` and `W_2ch_S = P D_s Sk2 D_m Fm Sk2` obeys `sin^2(E) = cos^2(th_s) cos^2(mu) sin^2(s) + cos^2(th_m) sin^2(mu)` (plus `W_2ch_split`) to `< 1e-14` across 1D, `3D A_3`, and `8D Q(E_8)` (and in an exact `< 1e-15` `8D` invariant block `V8_2d` extracted from `32D`).
  2. For `ReadMustWrite` forced source `src(v)/src(0)` (`mu = 0.15`, `v/c_0 in [0, 0.85]`) and lightlike `mu = 0.02`:
     - `r_split = 1` scales close to `1/sqrt(1 - v^2)` and **fails** `(1 + v^2)/sqrt(1 - v^2)` (giving `~ 1.0` instead of `~ 2.0` at `mu -> 0`).
     - `r_split = 2` tracks `(1 + v^2)/sqrt(1 - v^2)` within `<= 3%` across `v/c in [0, 0.83]` and achieves ratio `~ 2.0` at `mu = 0.02`.

- **P4 (`2D` Clean-Crystal Wavepacket Bending, `shape, not a result`):**
  Inside the `0.00`-error `8D` invariant block of `32D E_{10}` on periodic `2D` (`norm_err < 1e-13`, ZERO `exp(-i m Phi)`), over equal transit past the same `U(r)` well:
  - `Delta theta_light(r_split = 2) / Delta theta_light(r_split = 1)` is `2.00 +- 0.20` (clean doubling of lightlike deflection).
  - For a slow massive wavepacket (`mu = 0.45, v/c ~ 0.45`), `Delta theta_light / Delta theta_slow < 1.0` (slow bends more due to `(1-v^2)/v^2` mass dwell), and increases by factor `~ 1.5..1.8` from `r_split = 1` to `r_split = 2`, matching the eikonal ratio `r_s / (r_s + r_m (1-v^2)/v^2)` within `~ 25%` (finite packet width).

- **P5 (`3D A_3` `8D` Block Reduction, Causality, & `P_body + P_field` Budget):**
  - `V8` reduces all 7 `16D 3+5` operators to `8 x 8` with `< 1e-15` error.
  - Both matter and field cones on `3D A_3` at `1:1` lockstep have `0.0` superluminal leak beyond graph distance `t` after `t` ticks.
  - Exact `3D A_3` field telescoping `P_field(t) - P_field(t-1) = -sum_x src_{t-1}(x) D_x U_t(x)` holds to `< 1e-13`. In an asymmetric two-body `3D A_3` momentum check, cumulative `Delta P_body_K + Delta P_field` cancels to within `< 10%` of `|Delta P_body|` (non-zero lattice/Floquet micromotion residual is expected on a `1`-hop 12-tick cycle and will be reported honestly).

- **P6 (`3D A_3` `1:1` Lockstep Two-Body Radial Free Fall, `shape, not a result`):**
  At `R_0 = 8, ky0 = 0.0, mu = 0.11, th0 = 0.45, k_stub = 0.15, g = 120.0` (`48 x 48 x 16`, `T = 36`, ZERO FFT, ZERO `exp(-i m Phi)`):
  - `max norm_err < 1e-12`, `max com_err < 1e-12` (before wall tail), `Umax < 1.0 < pi/2 - th0` through `t = 36`.
  - Separation closes monotonically below `R_0 = 8.000` (`R(36) <= 7.92`, `Delta R_vs_free(36) <= -0.07`).
  - Causal onset delay `t_onset(R_0)` at `R_0 = 8` vs `R_0 = 12` increases linearly with `R_0` (strictly `dR = 0.0` until fields/tails connect).

- **P7 (`3D A_3` `1:1` Lockstep Tangential-Kick Orbits across 3 Speeds, `shape, not a result`):**
  Across `ky0 in {0.06 (sub-circular), 0.16 (near-circular), 0.28 (fast/escape)}` at `R_0 = 8, g = 110.0, T = 24` (`40 x 40 x 16`, compared to `g = 0.0` free flight):
  - All runs preserve `norm_err < 1e-12` and `com_err < 1e-12`.
  - Gravity strictly pulls every orbit inward vs free flight (`R_g(24) < R_0_free(24)`) and enhances orbital sweep (`Delta phi_g(24) > Delta phi_0(24)`), with `R_sub(24) < R_near(24) < R_escape(24)` and `R_escape(24) > R_0 = 8.0`.
  - **Pre-registered honest limits/failures expected:**
    1) Because the `1`-hop cycle `[0..5, 5..0]` places `+z` before `-z`, `z_A(t)` exhibits `O(0.1..0.4)` site sub-cycle micromotion rather than `1e-12` exact planar invariance.
    2) Because `k_y != 0` induces an initial cycle `-0.1..-0.35` outward `x`-shift and finite tangential speed `v_y`, at `T = 24` we expect `R_g(24) > 8.000` (above initial `R_0`) even for `sub-circular` `ky0 = 0.06`, so bound capture is observed relative to `g = 0` (`R_g < R_0_free` and `x_A` turning inward `dx_A/dt > 0` at `t=12..24`) rather than a closed `360 deg` Kepler ellipse inside `R_0`.

---

## 4. Observed Results (`sims/run1585/results.json`, `total_elapsed_s = 119.742`)

### Part 13a (`32D E_{10}` Audit, Velocity Scaling, `2D` Bending, `elapsed = 34.374s`, computed)
- **`32D E_{10}` Algebra & Gradings:**
  - `grp2048_order = 2048` (`527` symmetric, `496` skew pairs mod `+-1`).
  - Sole mixers: `PF32` has `[T32_5]`, `ZP32` has `[T32_5, T32_9]`, `Z32` has `[T32_9]`.
  - Canonical `P = Z32` two-channel tuple in `<T32_0..9>`: `M32 = cl5[0]*Z32 = [0,0,0,4,6,8]`, `Gs32 = cl5[1]*T32_9 = [0,0,0,3,9]`, `Gm32 = T32_9 = [9]`, `P32 = Z32 = [1,4,6,8]`, with `[Gs32, M32] = 0`, `{Gm32, M32} = 0`, `[Gs32, Gm32] = 0`, `{P32, Gs32} = {P32, Gm32} = 0`.
  - Exhaustive signed enumeration: `145152` valid two-channel tuples mod `+-1` (`2304` with `P = Z32`; `145152` naive `{Gs, M} = 0` tuples exist algebraically inside the group but fail single-band `W_F` dispersion).
  - Spatial Clifford dimension bound `d = 1..8`: `d = 1..7` all `True`, `d = 8` is `False`.
  - Double spatial dwell `D_{s1}(th) D_{s2}(th)` splits `sin(E)` into `[0.27527366, 0.39003635]` (vs single degenerate `[0.34030038]`).
  - **Honest non-forcing verdict:** `r_split_2_forced_by_E10 = False` (`"strictly irreducible put-in (spatial-vs-mass dwell coupling ratio)"`).
- **Dispersion & `32D -> 8D` Block Reduction:**
  - `1D_32D_E10`: `unit = 5.55e-16, W_F = 2.22e-15, W_S = 2.89e-15, W_split = 6.66e-16`.
  - `3D_A3_32D_E10`: `unit = 7.77e-16, W_F = 3.77e-15, W_S = 3.55e-15, W_split = 8.88e-16`.
  - `7D_32D_max`: `unit = 8.88e-16, W_F = 1.01e-14, W_S = 1.32e-14, W_split = 6.66e-16`.
  - `2D` `8 x 8` block isometry error from `32D`: `block_2d_iso_err = 0.0`.
- **Active-Source Velocity Scaling (`mu = 0.15, th0 = 0.25`, `max fd_err = 3.17e-8`, `shape, not a result`):**
  - `v/c_0 = 0.0, 0.2, 0.4, 0.6, 0.8`:
    - Target `gamma = 1/sqrt(1-v^2)`: `1.000000, 1.020621, 1.091089, 1.250000, 1.666667`.
    - Target `(1 + v^2) gamma`: `1.000000, 1.061446, 1.265664, 1.700000, 2.733333`.
    - `F_first (r=1)`: `1.000000, 1.021108, 1.093500, 1.258408, 1.705908` (tracks `gamma`; fails `(1+v^2)gamma` by `-37.6%` at `v=0.8`).
    - `S_first (r=1)`: `1.000000, 1.020622, 1.091117, 1.250277, 1.670397` (tracks `gamma`; fails `(1+v^2)gamma` by `-38.9%` at `v=0.8`).
    - `F_first (r=2)`: `1.000000, 1.062946, 1.272756, 1.722810, 2.827183` (`+3.43%` vs `(1+v^2)gamma` at `v=0.8`).
    - `S_first (r=2)`: `1.000000, 1.060593, 1.262081, 1.691288, 2.719664` (`-0.50%` vs `(1+v^2)gamma` at `v=0.8`; `<= 0.51%` across all speeds).
  - Lightlike limit (`mu = 0.02, k = 0.5, v/c_0 = 0.990113, 1 + v^2 = 1.980323`):
    - `r = 1`: `1.085815` (fails `1 + v^2`).
    - `r = 2`: `2.170177` (exact doubling `1.99866x` over `r = 1`; sits `+9.59%` above `1.980323` due to finite-`k` `cos(k)/cos(E)` lattice dispersion).
- **`2D` Wavepacket Bending (`Lx=60, Ly=52, b=6, U_peak=0.08, sigma=2.4, T_light=20, T_slow=39, v_slow/c_0=0.51634, norm_err=4.66e-15`, `shape, not a result`):**
  - `r = 1`: `dth_light = +0.044125` (`dx = 12.0384`), `dth_slow = +0.078613` (`dx = 13.7697`), `ratio_light_over_slow = 0.56129` (idealized infinite-line eikonal `0.26661`).
  - `r = 2`: `dth_light = +0.089757` (`dx = 12.0384`), `dth_slow = +0.137769` (`dx = 13.7697`), `ratio_light_over_slow = 0.65150` (idealized infinite-line eikonal `0.42098`).
  - `light_doubling_r2_over_r1 = 2.03415`.

### Part 13b (`3D A_3` `1:1` Lockstep Dynamics, `elapsed = 85.364s`, computed)
- **Reduction, Causality, & Momentum Budget:**
  - `16D 3+5 -> 8D` isomorphism error: `1.1102e-16`.
  - `1:1` causality check (`t = 1..6`): `max_field_superluminal_leak = 0.0`, `max_matter_superluminal_leak = 0.0`.
  - Field telescoping (`t = 1..12`): `max_wave_telescoping_err = 6.106e-16`, `max_dP_field_telescoping_err = 1.570e-16`.
  - Asymmetric two-body momentum cancellation at `t = 12`: `dP_body_K = -0.00786934`, `dP_field = +0.00801503`, `residual = +0.00014569` (`1.8514%`; naive lattice-sine momentum `dP_body_sin = -0.005955` leaves `34.59%` residual as a discrete lattice sine artifact).
- **Radial Free Fall (`42 x 38 x 22`, `R_0 = 8`, `g = 120.0`, `T = 36`, `shape, not a result`):**
  - `max_norm_err`: `2.35e-14` (`g = 0`), `2.51e-14` (`g = 120`); `U_max_obs = 0.77826 < pi/2 - 0.45`.
  - Selected ticks `(t: R_grav / R_free / dR_vs_free / zA_grav)`:
    - `t = 0`: `8.000000 / 8.000000 / 0.000000 / +0.000000` (`com_err = 0.0`)
    - `t = 4`: `8.000075 / 8.000000 / +0.000075 / +0.000038` (`com_err = 7.99e-15`)
    - `t = 6`: `8.000087 / 8.000000 / +0.000087 / +0.001945` (`com_err = 6.26e-6`)
    - `t = 9`: `7.984465 / 8.000000 / -0.015535 / -0.011998` (`com_err = 0.002170`)
    - `t = 12`: `7.983263 / 8.000000 / -0.016737 / -0.011743` (`com_err = 0.004753`)
    - `t = 18`: `8.044887 / 7.999997 / +0.044891 / -0.081291` (`com_err = 0.093507`)
    - `t = 24`: `7.963196 / 7.999668 / -0.036472 / -0.147779` (`com_err = 0.264905`)
    - `t = 30`: `7.938973 / 7.973452 / -0.034479 / -0.196049` (`com_err = 0.381360`)
    - `t = 36`: `7.831514 / 7.904362 / -0.072848 / -0.219430` (`dR_vs_R0 = -0.168486`, `com_err = 0.430794` for `g = 120`, `0.696731` for `g = 0`).
  - Causal onset (`R_0 = 8` vs `R_0 = 12` at `g = 120`):
    - At `|dR| > 1e-6`: `t_onset(R_0 = 8) = 4` vs `t_onset(R_0 = 12) = 9` (`R_0 = 12` has `dR = -5e-7` at `t = 4..8` from tiny Gaussian overlap before crossing `-0.000540` at `t = 9`).
    - At `|dR| > 1e-4`: BOTH `R_0 = 8` and `R_0 = 12` first cross `1e-4` at `t = 9`.
- **Tangential-Kick Orbits across 3 Speeds (`36 x 34 x 22`, `R_0 = 8`, `g = 110.0`, `T = 24`, `shape, not a result`):**
  - `sub_circular (ky0 = 0.06)`: `R_grav(24) = 8.17120 < R_free(24) = 8.24956` (`dR_vs_free = -0.07836`), `phi_grav = +7.3933 deg` vs `phi_free = +6.3602 deg` (`+1.0331 deg`), `x_A(12->18->24) = -4.03929 -> -4.06351 -> -4.05709` (`dx_A(18->24) = +0.00642` turning inward; free `-4.06452 -> -4.09048 -> -4.10616`), `max_z_abs = 0.23786`, `norm_err = 6.44e-15`, `com_err(t<=12) = 0.004740`, `com_err(24) = 0.273409`, `U_max = 0.57873`.
  - `near_circular (ky0 = 0.16)`: `R_grav(24) = 8.54885 < R_free(24) = 8.75408` (`dR_vs_free = -0.20523`), `phi_grav = +15.4502 deg` vs `phi_free = +13.7275 deg` (`+1.7227 deg`), `x_A(12->18->24) = -4.11595 -> -4.12247 -> -4.12336` (with `R(18->24) = 8.59733 -> 8.54885` turning inward vs free `8.71549 -> 8.75408`), `max_z_abs = 0.51011`, `norm_err = 1.55e-14`, `com_err(t<=12) = 0.004657`, `com_err(24) = 0.275976`, `U_max = 0.57229`.
  - `fast_escape (ky0 = 0.28)`: `R_grav(24) = 8.76398 < R_free(24) = 9.18905` (`dR_vs_free = -0.42507`), `phi_grav = +19.5181 deg` vs `phi_free = +17.7100 deg` (`+1.8081 deg`), `x_A(12->18->24) = -4.16773 -> -4.13767 -> -4.13312` (vs free `-4.31909 -> -4.30038 -> -4.38145`), `max_z_abs = 0.63165`, `norm_err = 1.64e-14`, `com_err(t<=12) = 0.004468`, `com_err(24) = 0.257920`, `U_max = 0.62600`.

---

## 5. Verdict on Pre-Registered Predictions (Held vs Failed / Partial)

- **P1 (`32D E_{10}` algebra & tuple construction): HELD.** All 4 sub-claims matched (`order = 2048`, sole mixers `PF32 = [5]`, `ZP32 = [5,9]`, `Z32 = [9]`, canonical `P = Z32` tuple exact, `d = 1..7` `True` / `d = 8` `False`, double `D_s` splits `sin(E)` to `[0.2753, 0.3900]`).
- **P2 (Non-forcing of `r_split = 2` by `E_{10}`): HELD.** `E_{10}` does NOT force `r_split = 2`; `(Gs, Gm)` are algebraically symmetric single-generator dwells with `1` mixer each for `PF32` and `Z32`, so `r_split = 2` is strictly an irreducible put-in.
- **P3 (Dispersion & active-source scaling): MOSTLY HELD, WITH ONE MINOR BOUND MISS (`F_first` at `v = 0.8`).**
  - Dispersion held (`max err = 1.32e-14` across 1D, `3D A_3`, `7D`, `block_2d_iso_err = 0.0`).
  - As predicted, `r_split = 1` FAILED `(1 + v^2) gamma` (`1.67..1.71` vs `2.733` at `v = 0.8`; `1.0858` vs `1.980` at `mu = 0.02`).
  - `S_first (r = 2)` tracked `(1 + v^2) gamma` within `<= 0.51%` across `v = 0..0.8` (held), while **`F_first (r = 2)` reached `+3.43%` (`2.8272` vs `2.7333`) at `v = 0.8`**, slightly missing the pre-registered `<= 3%` tolerance due to the finite-`k` `cos(k)/cos(E)` lattice ordering factor (same factor makes `mu = 0.02, k = 0.5` yield `2.1702` vs `1.9803`, `+9.59%`).
- **P4 (`2D` wavepacket bending, `shape, not a result`): PARTIAL (`light_doubling` HELD; eikonal `L/S` ratio prediction FAILED).**
  - **Held:** `norm_err = 4.66e-15`, `Delta theta_light(r=2) / Delta theta_light(r=1) = 2.03415` (cleanly inside `2.00 +- 0.20`), and `Delta theta_light / Delta theta_slow < 1.0` (`0.561`, `0.652`).
  - **Failed:** P4 predicted `ratio_light_over_slow` would increase by `~ 1.5..1.8` from `r = 1` to `r = 2` and match the infinite-line eikonal formula within `~ 25%`. In fact `ratio_light_over_slow` rose by only `1.16x` (`0.5613 -> 0.6515`) and differed from the infinite-line eikonal (`0.2666 -> 0.4210`) by `+110.5%` (`r = 1`) and `+54.8%` (`r = 2`), because the localized well and finite `20..39` step transit (`dx_L = 12.04` vs `dx_S = 13.77`) with `sigma = 2.4` wavepacket spread differ strongly from the infinite-line point-particle eikonal limit.
- **P5 (`3D A_3` reduction, causality, & momentum budget): HELD.** `16D -> 8D` error `1.11e-16`, superluminal leaks strictly `0.0`, field telescoping `<= 6.11e-16`, `dP_body_K + dP_field` cancellation `1.85%` (`< 10%`).
- **P6 (`3D A_3` radial free fall, `shape, not a result`): PARTIAL (terminal closure HELD; monotonicity, late `com_err`, and `1e-4` onset separation FAILED).**
  - **Held:** `norm_err <= 2.51e-14`, `U_max = 0.778 < pi/2 - 0.45`, full-cycle closure `8.0000 -> 7.9833 (t=12) -> 7.9632 (t=24) -> 7.8315 (t=36)` (`dR_vs_free(36) = -0.07285 <= -0.07`, `R(36) = 7.8315 <= 7.92`), and causal onset delay at `|dR| > 1e-6` (`t_onset(8) = 4 < t_onset(12) = 9`).
  - **Failed:**
    1) `R(t)` is **not monotonic** across sub-cycle/half-cycle ticks (`t = 6: 8.00009`, `t = 18: 8.04489` overshoots `R_0 = 8.0`).
    2) **`com_err < 1e-12` FAILED after `t = 4`**: grows to `0.00475..0.00477` by `t = 12` (entirely in `com_z`) and `0.431` (`g = 120`) / `0.697` (`g = 0`) by `t = 36` because even-size periodic lattices `(-h//2 .. h//2 - 1)` leave the single plane `z = -h//2` (`z = -11`) unpaired under parity `z <-> -z`. Before wave tails reach `z = -11` (`t = 1..4`), `com_err <= 2.40e-14`.
    3) At threshold `|dR| > 1e-4`, **`t_onset` tied at `t = 9`** for `R_0 = 8` and `R_0 = 12` (because `R_0 = 8` perturbed `R` by `+7.5e-5..+8.7e-5` at `t = 4..8` before jumping to `-0.0155` at `t = 9`).
- **P7 (`3D A_3` 3-kick orbits, `shape, not a result`): PARTIAL (`dR_vs_free`, `dphi`, ordering, & `norm_err` HELD; late `com_err` FAILED and `near_circular` `dx_A` stayed slightly negative).**
  - **Held:** `norm_err <= 1.64e-14`, `R_grav(24) < R_free(24)` and `Delta phi_grav(24) > Delta phi_free(24)` for all 3 speeds, `R_sub (8.1712) < R_near (8.5488) < R_escape (8.7640)` with all `> 8.0`, expected `z_A` micromotion (`0.24..0.63` sites), and inward `x_A` turn `t = 18->24` in `sub_circular` (`+0.00642`) and `fast_escape` (`+0.00456`, also `12->24`).
  - **Failed / Missed:** `com_err < 1e-12` failed after `t = 4` (`0.0045..0.0047` at `t = 12`, `0.258..0.276` at `t = 24`) for the same `-hz//2` periodic parity reason as P6; in `near_circular`, `x_A(18->24)` still drifted by `-0.00089` outward even though `R(18->24)` shrank (`8.5973 -> 8.5488`) relative to `g = 0` (`8.7155 -> 8.7541`).

---

## 6. Slips

1. **Grid dimensions adjusted relative to Section 2/P6/P7:** Pre-registered grid sizes in `lab_notes.md` were `48 x 48 x 16` (`hz = 16`, half-depth `8`) and `40 x 40 x 16`. In `sims/run1585/run.py`, these were adjusted to `42 x 38 x 22` (free fall) and `36 x 34 x 22` (orbits) to push the periodic `z`-wrap (`z = +-11`) outward while keeping pure-Python `python3` runtime under `120s` (`actual = 119.74s`). That reduced `com_z` boundary drift at early times, but did not eliminate it after `t = 14` (`z = -11` remains unpaired on even `hz = 22`).
2. **Threshold dependence in `t_onset` and dispersion-zone tuning:** Trial #12's bare `mu = 0.25` was lowered to `mu = 0.11` here to avoid Floquet zone-boundary aliasing across `E = pi/2`; and as seen at `|dR| > 1e-4`, two bodies whose wavepacket tails spread slowly cross a coarse `1e-4` threshold at the same discrete cycle tick (`t = 9`) even though the `1e-6` causal onset separates (`t = 4` vs `t = 9`).

---

## 7. Honest Limits

1. **Open Debt #1 remains completely open:** Neither `One -> E_8` nor `One -> 3D A_3` is derived here.
2. **`r_split = 2` is NOT derived from `E_{10}`:** It is a clean, honest put-in choice on symmetric single-generator channels `(G_s, G_m)` inside `32D E_{10}`. Also note why naive doubling `D_{s1} D_{s2}` fails: anticommuting spatial dwells split the energy bands (`[0.275, 0.390]`).
3. **Free parameters remain put in:** Background dwell `theta_0 > 0` (needed for linear first-order response to `U`), coupling ratio `r_split = 2`, stub parameter `k_stub = 0.15`, coupling strength `g = 110..120`, and the `1`-hop cyclic axis order `[0..5, 5..0]` (which causes `O(0.2..0.6)` sub-cycle `z`-micromotion on `1:1` ticks).
4. **No closed multi-revolution `360 deg` orbit yet (Hostile Read AF correction):** `T = 24..36` covers `~ 7..20 deg` of bound-vs-free deflection at `1:1` lockstep, not a full closed orbit. Note that on the FCC grid `(ix + iy + iz) % 2 == 0`, odd periodic `hx, hy, hz` break parity on wrap and raise `KeyError`; eliminating unpaired `-h//2` `com_z` and `x/y` wrap drift (which accounts for `-0.09564` of `dR_vs_R0 = -0.16849`, leaving `-0.07285` true relative closure) requires **larger even periodic boxes (`h > 2*(r_cut + T_steps + |x_0|)`)**, open/absorbing walls, or primitive-basis FCC tori. Also note `13b` uses the `16D 3+5` single-channel `Gd8` walk (not `32D` `r_split = 2`), `t = 9` onset jump is locked to `seq[8] = 3` resuming `x`-hops, and `2D` `dx_light = 12.04` vs `dx_slow = 13.77` reflects `~18%` `-E` backward-mode projection from constant `(kx0, 0)` spinor initialization.
5. **No continuum `1/r` law or inverse-square convergence test was run in `3D A_3`:** The local Householder 2-step stub on `A_3` produces causal `1/r`-shaped static wake (`Trial #12`), and drives attractive radial free fall and transverse orbit deflection here (`shape, not a result`), but full static `1/r` exponent convergence on a multi-orbit timescale remains future work.

