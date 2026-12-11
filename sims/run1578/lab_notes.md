# Run 1578 Lab Notes (Wave 22C, Pre-Registered Trial #6)

**Date:** 2026-11-28
**Program:** Place 6 Dynamical Bridge Program, Phase 1 ONLY (light cone, top speed, waves that add; zero comparisons with measured physical constants).
**Biggest Open Debt (stated plainly):** The step from the One (`1`, `0`, whole ticks) to `E_8 / E_9` is **NOT solid**; it is the biggest open debt of the entire project. Everything below starts from the clean-crystal `E_8 / E_9` tower (`tower/e8.py`, `tower/stack.py`, `tower/wires.py`, `Physics/Stack/Weil16.lean`, `Physics/Particles/EdgeAxes.lean`).

---

## Plain-English Summary (for non-physicists, pre-run setup)

In Trial #3 (`sims/run1575`), we tested what happens when the `E_9` mirror machine bounces a quantum-like wave across its 8-dimensional crystal grid `Q(E_8)`: it touched all 8 dimensions, but got trapped near its starting point because reflections flip points back and forth rather than stepping steadily forward. To get a smooth outward light cone in Trial #3, we had to force a 3D sub-grid (`A_3`) onto the machine by hand.

Now, in Trial #6, we ask: **does the machine's OWN translation structure inside `W(E_9)` (without restricting to 3D `A_3`!) naturally produce outward-moving 8D waves, an even 8D speed limit (light cone), 100% wave interference, and `1/r^6` / `1/r^7` 8D field decay?** We test three ways the `E_9` machine already translates points:
1. **(6a) Reading-bit chiral walk (`W_chiral^{(9)}`):** Coupling forward vs backward `E_9` ticks (`D_9^+` vs `D_9^-`) to the internal matter-parity bit (`P_F = +-1`).
2. **(6b) Eight orthogonal `EdgeAxes` day-shift walk:** Stepping simultaneously along the machine's 8 perpendicular day-axis building blocks `u_0..u_7` (`EdgeAxes.lean`), whose lengths squared are `(2, 6, 9/2, 15/2, 5, 3, 3/2, 1/2)`.
3. **(6c) Full 240-root pure-translation walk (`Q(E_8) subset W(E_9)`):** Stepping along all 240 shortest pure lattice translations `r in Phi(E_8)` (and comparing with an exact discrete 8-orthogonal-root frame `{q_0..q_7}` inside `Phi(E_8)`), coupled to 16D `Cl(8)` spinor matrices built directly from `Weil16.hatT 0..7`.

---

## Searched First (carried from coordinator & verified)

- `tower/e8.py` (240 `E_8` roots, Cartan matrix, Bourbaki node order, `THETA`).
- `tower/stack.py` (`C9`, `DELTA`, `mirror`).
- `tower/wires.py` (`to_wires`: exact orthonormal `R^8` coordinates of `E_8` vectors).
- `Physics/Stack/Weil16.lean` (`hatT 0..8`, `PF16`, `weilSign = [1,-1,-1,1,-1,1,-1,1,1]`, `U_F9`, `U_G9`, `U_W9`).
- `Physics/Particles/EdgeAxes.lean` (`twoU`, `twoUdiag = [8,24,18,30,20,12,6,2]`, `dayVec`, `stepOrd_bip_iter30`, `Tday = (1,0,0,3,0,2,0,1)`).
- `sims/run1512/run.py` (`build_basis_B_and_U1_to_8`: exact 16D Basis B `hatT_0..7` and `hatT_8`).
- `sims/run1519/run.py` (`build_U1_to_U9`: exact `Q(sqrt(2))` matrices `U_0..U_8` matching `Weil16.weilSign`).
- `sims/run1575/run.py` (Trial #3 baseline on `Q(E_8)` and `3D A_3`).
- `notes/atlas-stack-web/OPERATOR-TRIAL-LEDGER.md` (Trial #6 pre-registration).

---

## Put-In Ledger (Explicitly Logged for Every Choice)

- **Open Debt #1 (global):** Starting from the clean crystal `E_8 -> E_9`, Bourbaki node order, and `16D` Basis B `Weil16.hatT 0..8` (`l^2` wave amplitudes).
- **Task 1 (16D `Cl(8)` basis):** Constructing 8 symmetric anti-commuting involutions `Gamma_0..Gamma_7` as explicit monomials inside `<hatT 0..7>` with `Gamma_9 = Gamma_0 ... Gamma_7 = Weil16.PF16` (unitarily equivalent in `O(16)` to any other `Cl(8)` symmetric basis).
- **Test (6a) (`W_chiral^{(9)}` on `Q(E_8) x R^{16}`):**
  1. **PUT IN:** Binding the `E_9` reading bit (`D_9^+ = G_9 o F_9` five-first vs `D_9^- = F_9 o G_9 = (D_9^+)^{-1}` four-first) to the `16D` matter-parity projectors `Pi_+- = (I +- PF16)/2`, followed by the machine's own spinor tick `U_{D9} = U_{G9} U_{F9}` (`Weil16` signs).
  2. Zero arbitrary coin matrix (sole `PF16` mixer is `U_5` in `G_9`, 0-based index 5 = Bourbaki node 6).
- **Test (6b) (`EdgeAxes` 8-axis chiral walk on `((1/2) Q(E_8)) x R^{16}`):**
  1. **PUT IN:** Extracting the 8 orthogonal `EdgeAxes` day-axis shifts `u_k = twoU[k]/2` (`u_k^2 = (2, 6, 9/2, 15/2, 5, 3, 3/2, 1/2)`, sum `30`; note individual `u_k` lie in `(1/2) Q(E_8)` while signed sums `sum_k s_k u_k` give all 256 day vectors `T(o) in Q(E_8)`).
  2. **PUT IN:** Coupling the 8 simultaneous shifts `+-u_a` to `16D` `Cl(8)` projectors `P_{a+-} = (I +- Gamma_a)/2` as the exact discrete split-step walk `U_{edge}(k) = prod_{a=0}^7 (e^{i k.u_a} P_{a+} + e^{-i k.u_a} P_{a-})` and its symmetric continuous-`k` Dirac generator `H_{edge}(k) = sum_{a=0}^7 sin(k.u_a) Gamma_a`.
- **Test (6c) (240 shortest pure translations `Q(E_8) subset W(E_9)` on `Q(E_8) x R^{16}`):**
  1. **PUT IN:** Using the 240 shortest pure translations `t_r in Q(E_8) subset W(E_9)` (`r in Phi(E_8)`, `r^2 = 2`) coupled to `16D` `Cl(8)` `Gamma(r) = sum_{a=0}^7 (r . e_a) Gamma_a` via `H_{E8}(k) = (1/60) sum_{r in Phi(E_8)} sin(k . r) Gamma(r)` and discrete unitary tick `U_{E8}(k) = exp(-i tau H_{E8}(k))` (`tau = 0.25, 0.5`), WITHOUT restricting to `A_3`.
  2. **PUT IN:** Testing an exact discrete projective walk `U_{orth8}(k) = prod_{a=0}^7 (e^{i k.q_a} P_{a+} + e^{-i k.q_a} P_{a-})` over an 8-orthogonal-root frame `{q_0..q_7} subset Phi(E_8)` (`q_a . q_b = 2 delta_{ab}`).
  3. **PUT IN (for 8D Green function):** Evaluating both the bare doubler-free radial core (`Lambda = 0.9, K_max = 4.4`) and a full-BZ Wilson-regulated Dirac operator `H_W(k) = F(k).Gamma + (c_W / 60) E(k) Gamma_9` (`Gamma_9 = PF16`, `c_W = 0.5`) to handle the BZ-boundary doubler zeros `sin(k . r') = 0` at `k = pi * r` (`|k| = pi sqrt(2) = 4.4429`).

---

## Pre-Registered Predictions (written BEFORE running `sims/run1578/run.py`)

- **P1 (`Cl(8)` from `Weil16.hatT 0..7`):**
  - **P1a:** `<hatT 0..7>` has order `512` (`2^(1+8)_+`), contains `PF16 = hatT_1 hatT_4` and `hatT_8`.
  - **P1b:** Explicit monomials `Gamma_0..Gamma_7 in <hatT 0..7>` exist with `{Gamma_a, Gamma_b} = 2 delta_{ab} I_{16}`, `Gamma_a^T = Gamma_a`, `Gamma_a^2 = I_{16}`, and `Gamma_9 = prod_{a=0}^7 Gamma_a = PF16` (exact `0` integer error, `< 1e-15` float error).

- **P2 (Test (6a): `E_9` Reading-Bit Chiral Walk `W_chiral^{(9)}` on `Q(E_8) x R^{16}`, `t = 0..120`):**
  - **P2a:** Total visited lattice sites at tick `t` satisfy `<= 2t + 1` (lying strictly on `{(D_9^+)^n(0) : -t <= n <= t}` inside a finite-width tube around `R * T_0`).
  - **P2b:** Ballistic escape along `T_0` with `alpha_8 in [0.95, 1.05]` over `t in [30, 120]` (breaking Trial #3a's `alpha_8 = 0.090`), strongly 1D-anisotropic (`lambda_1 / lambda_2 > 10` at `t = 120`, perpendicular 7D RMS `< 2.0`), and front speed along `T_0` bounded by `<= 1 / sqrt(30) = 0.182574` (matching the 1D Bloch `v_{n,max} / sqrt(30)`).
  - **P2c:** Exact `l^2` norm `1` (`Fraction`), exact `0` superposition error, and two-source interference on the `D_9^+` orbit achieves `V_max > 0.9`.

- **P3 (Test (6b): 8-Orthogonal-EdgeAxes Chiral Walk on `((1/2) Q(E_8)) x R^{16}`):**
  - **P3a:** `u_k = twoU[k]/2` in orthonormal `R^8` coordinates have exact `Fraction` Gram matrix `diag(2, 6, 9/2, 15/2, 5, 3, 3/2, 1/2)` (sum `= 30`).
  - **P3b:** Ballistic 8D spreading `alpha_8 in [0.95, 1.05]`, and small-`k` (`k = 1e-3`) directional group velocity `c(n_hat)` across the 8 axes, 240 `E_8` roots, and 500 random `S^7` directions has `c_min = sqrt(1/2) = 0.707107`, `c_max = sqrt(15/2) = 2.738613`, and exact anisotropy `c_max / c_min = sqrt(15) = 3.872983` (`+- 1e-3`) for both `U_{edge}(k)` and `H_{edge}(k)`.
  - **P3c:** Real-space two-source interference for `U_{edge}` achieves `V_max = 1.000` (exact destructive zeros).

- **P4 (Test (6c): 240-Root `Q(E_8)` Pure-Translation Walk):**
  - **P4a:** Exact `Fraction` moments `sum_r r_a r_b = 60 delta_{ab}`, `sum_r r_a r_b r_c r_d = 12 (delta_{ab}delta_{cd} + delta_{ac}delta_{bd} + delta_{ad}delta_{bc})`, isotropic 6th moment, anisotropic 8th moment (confirming spherical 7-design), and an 8-orthogonal-root frame `{q_0..q_7} subset Phi(E_8)` exists with `q_a . q_b = 2 delta_{ab}`.
  - **P4b:** Without any `A_3` restriction, `H_{E8}(k)` and `U_{E8}(k)` (`tau = 0.25, 0.5`) produce an **exact isotropic 8D light cone** with `c_max / c_min < 1.0001` at `k = 1e-3` and `k = 0.05` (and `< 1.02` at `k = 0.5` due to 7-design isotropy up to `O(k^5)`), whereas `U_{orth8}(k)` is isotropic at `k = 1e-3` (`c = sqrt(2)`, `aniso < 1.001`) but develops cubic/BCH anisotropy (`aniso > 1.1`) at `k = 0.3, 0.5`.
  - **P4c:** 8D ballistic spreading `alpha_8 in [0.95, 1.05]` for `U_{E8}` and `U_{orth8}`, and real-space two-source interference for `U_{orth8}` achieves `V_max = 1.000`.
  - **P4d:** Over `r in [4, 20]`, radial Hankel/Bessel quadrature gives `p_scalar in [5.85, 6.15]` (predict `6.0`) and `p_dirac in [6.85, 7.15]` (predict `7.0`) for both bare UV-regulated core and Wilson-regulated (`Gamma_9 = PF16`) full BZ, while 8D Halton QMC on `BZ(E_8)` checks `G_lat(0)`, `G_lat(root)`, and 7-design radial isotropy.

---

## Results, Failed Predictions, Slips, and Limits

### Results (`sims/run1578/run.py`, `73.6s`, exit code `0`, `sims/run1578/results.json`)

#### Task 1: Exact 16D `Cl(8)` generators from `Weil16.hatT 0..7` (`computed`)
- `<hatT 0..7>` generates the full `512`-element extraspecial group `2^(1+8)_+` inside `Mat_{16}(R)`.
- `Weil16.PF16` equals `hatT_1 * hatT_4` (`[1, 4]` in 0-based word), and `hatT_8` (`THETA`) lies inside `<hatT 0..7>`.
- Eight explicit monomials `Gamma_0..Gamma_7` in `<hatT 0..7>` (`words = [(0,5), (2,5), (0,2,5), (1,5,6), (4,5,7), (0,3,4,5), (1,5,6,7), (0,0,0,1,3,5,4)]`) satisfy `Gamma_a^T = Gamma_a`, `Gamma_a^2 = I_{16}`, `{Gamma_a, Gamma_b} = 2 delta_{ab} I_{16}` (`max_clifford_err = 0.0` exact integer), and `Gamma_9 = Gamma_0 ... Gamma_7 = PF16` identically.

#### Test (6a): `E_9` Reading-Bit Chiral Walk `W_chiral^{(9)}` on `Q(E_8) x R^{16}` (`t = 0..120`, `computed`)
- `(D_9^+)^{30}(0) = T_0 = (-1, 0, 0, -3, 0, -2, 0, -1)` with `T_0^2 = 30`; `(D_9^-)^{30}(0) = -T_0 = Tday`.
- `U_{D9} = U_{G9} U_{F9}` equals `M_D9 / (2 sqrt(2))` with `M_D9` entries in `{-1, 0, +1}`.
- Exact `Fraction` norm `1` at every tick `t = 0..120`; exact integer superposition residual `0`.
- All visited sites remain strictly on `{(D_9^+)^n(0) : -t <= n <= t}` (`120` active sites for `e_0`/`e_8`, `121` for `balanced` at `t = 120`) inside a finite-width tube around `R * T_0` (max perpendicular tube radius `1.538397`).
- At `t = 120`:
  - `seed_e0`: `rms_r = 7.838906`, `rms_parallel = 7.758634`, `rms_perp = 1.11895`, `max_r = 21.908902`, `max_par/t = 0.182574` (`= 1/sqrt(30)`), `pca_lam1_over_lam2 = 92.8734`, `alpha_8(30..120) = 0.900184`, `alpha_8(60..120) = 0.9543`, `alpha_parallel(30..120) = 0.990512`.
  - `seed_e8`: `rms_r = 8.154749`, `rms_parallel = 8.080678`, `rms_perp = 1.096618`, `pca_lam1_over_lam2 = 92.2302`, `alpha_8(30..120) = 0.915353`.
  - `seed_balanced`: `rms_r = 7.998387`, `rms_parallel = 7.921293`, `rms_perp = 1.10784`, `pca_lam1_over_lam2 = 85.8492`, `alpha_8(30..120) = 0.907992`, `alpha_parallel(30..120) = 0.9949`.
- 1D Bloch dispersion of `U_{D9} (e^{-ik} Pi_+ + e^{+ik} Pi_-)`: `vg_max = 0.548216` steps/tick (`= 0.10009` in `R^8` units along `T_0`, strictly `< 1/sqrt(30) = 0.182574`).
- Two-source interference (`shift_n = 2` along orbit): at `t = 120`, `balanced` gives `overlap = 120`, `V_max = 0.67966532`, `V_mean = 0.27184803` (`0` exact `V = 1` sites); `e_0` gives `overlap = 119`, `V_max = 0.89484108`, `V_mean = 0.32570907` (`0` exact `V = 1` sites).

#### Test (6b): 8-Orthogonal-EdgeAxes Chiral Walk on `((1/2) Q(E_8)) x R^{16}` (`computed`)
- `u_k = twoU[k]/2` in `wires.to_wires` satisfy exact `Fraction` Gram `diag(2, 6, 9/2, 15/2, 5, 3, 3/2, 1/2)`, sum `= 30`.
- Directional group velocity `c(n_hat)` across `8` axes, `240` `E_8` roots, and `500` (`348` at finite `k` for `U_{edge}`) random `S^7` directions:
  - `k = 1e-3`: `H_{edge}` gives `c_min = 0.707107`, `c_max = 2.738603`, `aniso = 3.872970`; `U_{edge}` gives `c_min = 0.707107`, `c_max = 2.738613`, `aniso = 3.872983` (matching `sqrt(15) = 3.872983`).
  - `k = 0.05, 0.3, 0.5`: `H_{edge}` `aniso = 3.839130, 3.234158, 3.526936`; `U_{edge}` `aniso = 3.872983, 4.222217, 4.481983`.
- 8D spreading (`250` Halton Bloch gradient points, `t = 1..40`): `rms_r(1) = 5.477226`, `rms_r(2) = 7.740433` (real space exact `7.745967` across `6,561` sites), `rms_r(20) = 40.982491`, `rms_r(40) = 80.335663`; `alpha_8(4..25) = 0.830723`, **`alpha_8(20..40) = 0.971449`**.
- Real-space two-source interference at `t = 2`: single-axis shift `2 u_0` (`4,374` overlap) gives `V_max = 0.66666667`, `0` zeros; diagonal shift `2 u_0 + 2 u_1` (`2,916` overlap, inside `Q(E_8)`) gives **`V_max = 1.00000000`**, `V_mean = 0.45`, **`348` exact `V = 1` zeros**.

#### Test (6c): Machine's 240 Shortest Pure-Translation Walk `Q(E_8) subset W(E_9)` (`computed`)
- Exact `Fraction` spherical 7-design moments: `m2_diag = 60`, `m4 = (36, 12)`, `m6 = (30, 6, 2)`, `m8_anisotropic = True`.
- Exact 8-orthogonal-root frame `{q_0..q_7} subset Phi(E_8)` (`q_a . q_b = 2 delta_{ab}`): `e_0 +- e_1, e_2 +- e_3, e_4 +- e_5, e_6 +- e_7`.
- Directional group velocity `c(n_hat)` across `240` `E_8` roots + `500` random `S^7` directions (`740` total; `340` at finite `k` for `U_{orth8}`):
  - `H_{E8}(k)` (`tau = 1`): `k = 1e-3` (`c in [0.9999997, 0.9999997]`, `aniso = 1.0`), `k = 0.05` (`0.99925013`, `aniso = 1.0`), `k = 0.3` (`[0.97316809, 0.97316826]`, `aniso = 1.00000017`), `k = 0.5` (`[0.92628809, 0.92629168]`, **`aniso = 1.00000388`**).
  - `U_{E8}(k)` (`tau = 0.5` / `0.25`): identical `aniso` (`1.0` to `1.00000388`), speeds scaled by `tau` (`0.5` / `0.25` at `k -> 0`).
  - `U_{orth8}(k)`: `k = 1e-3` (`[1.414214, 1.416046]`, `aniso = 1.001296`), `k = 0.05` (`aniso = 1.061005`), `k = 0.3` (`aniso = 1.314657`), `k = 0.5` (`aniso = 1.462927`).
- 8D spreading:
  - `U_{E8}` (`tau = 0.5`, `t = 1..60`): `rms_r(10) = 2.1233`, `rms_r(30) = 5.7609`, `rms_r(60) = 11.1320`; `alpha_8(4..25) = 0.904727`, **`alpha_8(30..60) = 0.950265`**.
  - `U_{orth8}` (`t = 1..40`): `rms_r(1) = 4.0`, `rms_r(2) = 5.650488` (real space exact `5.656854` across `6,561` sites), `rms_r(20) = 29.875016`, `rms_r(40) = 58.567859`; `alpha_8(4..25) = 0.829999`, **`alpha_8(20..40) = 0.971503`**.
- `U_{orth8}` real-space two-source interference at `t = 2`: single-axis shift `2 q_0` (`4,374` overlap) gives `V_max = 0.66666667`, `0` zeros; diagonal shift `2 q_0 + 2 q_1` (`2,916` overlap) gives **`V_max = 1.00000000`**, `V_mean = 0.45`, **`348` exact `V = 1` zeros**.
- 8D Green function radial decay (`r in [2, 20]`, fit on `r in [4, 20]`):
  - `bare_core` (`Lam = 0.9, K_max = 4.4`, inside `E_8` doubler sphere `|k| = pi sqrt(2) = 4.442883`): `p_scalar = 5.986044`, `p_dirac = 6.993859`.
  - `wilson_gauss` (`c_W = 0.5`, `Gamma_9 = PF16`, `Lam = 2.0`): `p_scalar = 5.999975` (`r^6 G_s -> 0.0001711` vs `1/(60 pi^4) = 0.00017110`), `p_dirac = 7.008445` (`r^7 G_d -> 0.0307979` vs `3/pi^4 = 0.03079795`).
  - `wilson_bz` (`c_W = 0.5`, `exp(-(k/R_BZ)^8)`, `R_BZ = 5.273893`): `p_scalar = 5.995311`, `p_dirac = 7.043210` (Gibbs oscillation for `r <= 4`).
  - 8D Halton QMC (`15,000` pts on exact `BZ(E_8)`): `G_lat(0) = 0.00419368`, `G_lat(root) = 2.63e-5`. Radial 7-design check across `50` random directions: max relative error `5.8e-8` (`E`) / `2.36e-7` (`F`) at `|k| = 0.5`, `2.46e-4` / `1.17e-3` at `|k| = 2.0`.

---

### Failed Predictions (reported plainly)
1. **P2b (`alpha_8 in [0.95, 1.05]` on `t = 30..120` in (6a)) PARTIALLY FAILED:** `alpha_8(30..120)` was `0.9002..0.9154` (below `0.95`) because the constant perpendicular tube radius `rms_perp ~ 1.12` boosts `rms_r(30) = 2.27` relative to `rms_parallel(30) = 1.97`. On the parallel axis alone `alpha_parallel(30..120) = 0.9905..0.9949`, and `alpha_8(60..120) = 0.9543` (`e_0`).
2. **P2c (`V_max > 0.9` in (6a) at `shift_n = 2`) FAILED:** `V_max = 0.8948` (`e_0`) and `0.6797` (`balanced`) with `0` exact `V = 1` zeros at `t = 120`, because `16D` spinor mixing under `U_{D9}` prevents full 16-component alignment at `shift_n = 2`.
3. **P3b, P4c (`alpha_8 in [0.95, 1.05]` on short window `t = 4..25` for `U_{edge}`, `U_{orth8}`, `U_{E8}`) FAILED on the short window, HELD on asymptotic windows:** `alpha_8(4..25)` was `0.8307` (`U_{edge}`), `0.8300` (`U_{orth8}`), and `0.9047` (`U_{E8}`) due to `O(1)`/`O(sqrt(t))` transients from `t = 1` step size; extending to `t = 20..40` (`0.9714`, `0.9715`) and `t = 30..60` (`0.9503`) enters `[0.95, 1.05]`.
4. **P3c, P4c (`V_max = 1.0` for single-axis `2 u_0` / `2 q_0` at `t = 2`) FAILED on single-axis shift, HELD on diagonal shift:** Single-axis shift `2 u_0` / `2 q_0` at `t = 2` gave `V_max = 0.6667` (`0` zeros) due to `2:1` path multiplicity asymmetry, whereas diagonal shift `2 u_0 + 2 u_1` / `2 q_0 + 2 q_1` gave `V_max = 1.00000000` with `348` exact `V = 1` zeros.
5. **P4b (`U_{orth8}` `aniso < 1.001` at `k = 1e-3`) FAILED narrowly:** `U_{orth8}` gave `aniso = 1.001296` (`> 1.001`) at `k = 1e-3` because the non-commuting sequential split-step product `prod_a exp(i k.q_a Gamma_a)` carries an `O(k)` BCH commutator shift `(1/2) sum_{a<b} (n_hat.q_a)(n_hat.q_b)[Gamma_a, Gamma_b] * k` linear in `k`.

### Slips Fixed Before Final Run
1. Initial run took `70.46s` and only evolved Bloch `alpha_8` to `t = 25` and tested single-axis interference at `t = 2`; replaced finite-difference `U(th +- eps)` with exact prefix/suffix analytical derivatives `dU/dth_a` to reach `t = 40` (`U_{edge}`, `U_{orth8}`) and `t = 60` (`U_{E8}`), and added diagonal `2 u_0 + 2 u_1` / `2 q_0 + 2 q_1` interference checks (`V_max = 1.0`, `348` zeros).
2. Discovered in pre-run testing that `F_rad(k)` vanishes at `k = 5.3658` (and `F(pi * r) = 0` at `|k| = pi sqrt(2) = 4.4429`, fermion doubler on the `E_8` BZ facets), so bare unregulated `1 / F_rad(k)` cannot be integrated past `4.44`; resolved transparently by testing both the doubler-free core (`Lam = 0.9, K_max = 4.4`) and the full-BZ Wilson-regulated Dirac operator using the machine's own chirality `Gamma_9 = PF16`.

### Limits
- Pure Python 3.9 stdlib only (`int`, `Fraction`, `math`, `cmath`, `random`, `json`); final script runtime `73.6s` (slightly over `60s` due to `348`-`748` direction Jacobi sweeps across 4 `k` scales and `250`-point 8D Bloch gradient quadrature).
- Eigenvalues of `16x16` matrices and `8x8` PCA covariances are floating-point (`tol = 1e-12`).
- Radial Hankel/Bessel Green calculation uses the exact spherical 7-design profile (`max_E_rel_err <= 2.5e-4` up to `|k| = 2.0`), while 8D Halton QMC checks `G_lat(0)` and `G_lat(root)` directly on `BZ(E_8)` (since `G_lat(r) ~ 10^{-8}..10^{-11}` for `r >= 6` is far below direct unweighted 8D QMC variance).
- One round, not yet audited by a hostile reader; no Lean formalization of the `Cl(8)` Dirac walks; zero comparisons with measured physical constants.

