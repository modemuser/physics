# Lab Notes for Run 1586 (Wave 25B / Phase 2E, Pre-Registered Trial #14)

Date: 28 Nov 2026
Scope: Pure clean crystal ONLY (`tower/`, `sims/run1512/run.py`, `sims/run1584/run.py`; zero imports, reads, or support from old-map files `Physics/Bridge/`, `Dynamics/`, `Statics/`, `Einstein/`, `Charge/`, `MAP-old.md`, `rebase.jsonl`).
Python: System `python3` (3.9 stdlib + `tower/`).
Rule check: ZERO comparisons with measured physical constants or values. ALL physics labels (`horizon`, `redshift`, `nonlinear gravity`, `gravitational wave`, `quadrupole`, `spin-2`, `polarization`, `gravity`, `energy`, `momentum`, `dipole`, `monopole`, `mass`) are explicitly **shape, not a result**. ZERO long dashes (no U+2014, no U+2013) anywhere.

## Biggest Open Debt (Stated Plainly)
Open Debt #1: The step from the One (`1`, `0`, whole ticks) to `E_8 / E_{10}` is **NOT solid**; it is the biggest open debt of the entire project. Trial #14 works inside the clean-crystal spinor and root-lattice layer (`16D Cl(8)`, `A_3`, `Q(E_8)`) and does NOT derive that starting crystal from `(1, 0, whole ticks)`.

## Searched First (Pre-Run Ledger + Direct Search Check)
Pre-run searches via `python3 scripts/registry.py find` and `python3 scripts/seen.py` (twice with different word sets) returned:
- `python3 scripts/registry.py find horizon radiation quadrupole`: `3` old-map records (`EIN-086`, `EIN-091`, `EIN-105`, NOT imported or used here).
- `python3 scripts/registry.py find nonlinear stub polarization`: `0` records.
- `python3 scripts/seen.py horizon freeze radiation quadrupole`: `0` clean-crystal physics results on horizon/freeze/radiation/quadrupole (only `notes/BOXES.md` Wave 25 launch line and old `sims/run1237/lab_notes.md`).
- `python3 scripts/seen.py nonlinear stub polarization "self-slowing"`: `0` clean-crystal results (only `notes/BOXES.md` Wave 25 launch line).
- Coordinator ledger note also logged `CRY-391` (`sims/run1583`, `3+5 PF16`-graded `Cl(8)` basis) and `CRY-393` (`sims/run1584`, Trial #12 dwell flip + Householder stub + `ReadMustWrite`).

Clean-crystal files used directly: `tower/e8.py`, `tower/wires.py`, `sims/run1512/run.py`, `sims/run1584/run.py`.

## What Is Put In (Explicit Accounting)
1. **Open Debt #1 (`One -> E_8 / E_{10}`):** Assumed starting crystal tower (`e8.py`, `wires.py`, `16D` `hatT_0..7` from `run1512`, `3+5 PF16`-graded and `100% REAL` triplets from `run1584`).
2. **Spatial graph choices:** `1D` line, `3D A_3` (`z = 12` FCC crystal graph), and `8D Q(E_8)` (`z = 240` crystal graph), plus `l^2` walk amplitude norm.
3. **Part 14a (`DwellFlip` strong field):** Anticommuting dwell channel `D(theta) = cos(theta) I + sin(theta) G_dwell` (`W_split = D(-theta) U_0 D(+theta) U_0` and `W_single = P D(theta) U_0`), strong-field angle clamping map `cos(theta(x)) = max(0.0, 1.0 - U(x))` (hitting `cos(theta) = 0` at `U = 1`), and fixed test well profiles `U(x) = U_max / (1 + (x/R)^2)`, `3D` `U_max * a / sqrt(r^2 + a^2)`, and `8D` `U_max * a^6 / (r^2 + a^2)^3`.
4. **Part 14b (Local nonlinear Householder stub):** Adding the local 2-step Householder stub `(b_{x, e}, h_x)` with dwell parameter `k` (`0 < k < 1`) and explicitly testing four local nonlinear rules put in by hand:
   - `NL-Naive`: raw `(S1)` with `k_x = k_0 + alpha_k U_x`.
   - `NL-Norm`: canonical orthonormal Householder `(b_{x,e}/sqrt(z), tilde_h_x)` with `k_x = k_0 + alpha_k U_x`.
   - `NL-Bond`: symmetric bond-weighted canonical Householder `(tilde_b_{x,e}, tilde_h_x)` with unit vector `u_{x,e} = sqrt(eta_{x,e}/S_x)`, `u_{x,h} = sqrt(kappa_0/S_x)`, `S_x = kappa_0 + sum_e eta_{x,e}`, and local self-slowing edge factor `eta_{x,e} = 1 - alpha (U_x + U_{x+e}) / 2` (`alpha > 0`).
   - `NL-SelfSrc`: fixed-`k` `(S1)` with local link energy density `e_b(x) = (1/z) sum_e b_{x,e}^2` injected as self-source `delta_self(x) = beta_nl * e_b(x)`.
5. **Part 14c (Causal radiation & multipoles):** Driving the strictly local scalar Householder stub `(S1)` (`z = 12` `3D A_3` and `z = 240` `8D Q(E_8)`) with two symmetric equal-mass `ReadMustWrite` orbiting sources `r_A(t) = -r_B(t)` at separation `2 a` and angular frequency `Omega` (ZERO net dipole moment by symmetry, ZERO FFT, ZERO nonlocal Poisson). Evaluating honestly what scalar vs tensor structure would have to be put in for `spin-2` (`+`, `x`) polarizations.

## Pre-Registered Predictions (Written Before Running `run.py`)

### Part 14a: Strong-Field `U -> 1` Horizon, Tick-Freeze, & Unitary Trapping (`shape, not a result`)
- **P1 (Exact `l^2` Unitarity & Local Group Speed Slowdown):**
  - Across every strong well `U_max in {0.1, 0.3, 0.6, 0.85, 0.95, 0.99, 1.00, 1.25}` in `1D` and `3D A_3`, both `16D 3+5 PF16`-graded AND `16D 100% REAL` `W_split` (and `W_single`) conserve `l^2` probability norm to `< 1e-14`.
  - In uniform background `U`, the exact Bloch dispersion `sin(E/2) = cos(theta(U)) sin(E_0)` slows the local group speed monotonically to `0`: `v_loc(U) / v_0 = cos(theta(U)) = 1 - U` (to first order in `k`, exact `cos(theta)` ratio in the `E_0 -> 0` long-wavelength limit), reaching **`v_loc(1.0) == 0.0`** identically at `U = 1`.
- **P2 (Exact Horizon Causal Freeze Inside `U >= 1`):**
  - Inside any contiguous region where `U(x) >= 1` (`cos theta = 0`, so `D(+-pi/2) = +-G_dwell`), because `{G_dwell, Gamma_a} = 0` and `{G_dwell, M} = 0`, `(-G_dwell) U_0 (+G_dwell) U_0 == U_0^{-1} U_0 == +I` identically for BOTH `16D 3+5 PF16`-graded AND `16D 100% REAL` `W_split` (and `W_single^2 == +I`).
  - Therefore a wavepacket initialized strictly inside a `U >= 1` horizon region (`1D` and `3D A_3`) remains **strictly frozen** with **`P_escape(t) == 0.0`** (`< 1e-15`) for all ticks `t`.
- **P3 (Strong-Well Scattering, WKB Lattice Turning Point `U_turn = 1 - sin E_0`, and `U -> 1` Horizon Pileup):**
  - For an incoming finite-energy wavepacket with Bloch energy `E_0(k_0, mu)`, real Bloch modes at fixed frequency `E_free` require `cos(theta(x)) >= sin(E_0(k_0, mu))`, creating a lattice turning point at **`U_turn = 1 - sin(E_0(k_0, mu))`**.
  - Consequently:
    - For `k_0 = 0.4, mu = 0.25` (`U_turn = 0.5487`), transmission `T(U_max)` drops sharply from `~1` (`U_max = 0.1, 0.3`) across `0.6 -> 0.85 -> 0.95 -> 1.00` (with `R -> 1`, zero transmission through a `U >= 1` core).
    - For `k_0 = 0.15, mu = 0.0` (`U_turn = 0.8506`), `T(U_max)` stays high for `U_max in {0.1, 0.3, 0.6}` and drops sharply between `0.85` and `0.99..1.00`.
    - For a long-wavelength `mu = 0.0, k_0 = 0.0` `P_+` Gaussian pulse (`U_turn -> 1.0`), the packet penetrates deep into `U > 0.85`, slows dramatically (`v_loc ~ 1 - U`), compresses/piles up near the `U = 1` boundary (`P_trap` peaks as `U_max -> 1.0`), and undergoes zero transmission (`T == 0`) once `U >= 1` is reached (`U_max = 1.00, 1.25`).
    - Both `16D 3+5 PF16`-graded and `16D 100% REAL` `W_split` agree on `T, R, P_trap`, and `3D A_3` FCC strong-well scattering also obeys `< 1e-14` norm conservation and `T -> 0` at `U_max = 1.00`.

### Part 14b: Strictly Local Nonlinear Self-Slowing Householder Stub (`shape, not a result`)
- **P4 (Exact Conservation Diagnosis of Local Nonlinear Stub Variants):**
  - `NL-Naive` (`k_x(U_x)` with raw `(b, h)`) conserves `E = sum [(1/z) sum b^2 + (k_x/(1-k_x)) h^2]` to `< 1e-14` when `k_x` is static, **BUT BREAKS energy conservation** (`rel_E_err >> 1e-12`) as soon as `k_x(U_x(t))` evolves in time, driven by `sum (w_x(t+1) - w_x(t)) h_x^2`.
  - Both canonical `NL-Norm` (fixed orthonormal `(b/sqrt(z), tilde_h)` Householder) AND canonical `NL-Bond` (orthonormal `(tilde_b, tilde_h)` Householder with symmetric edge factor `eta_{x,e} = 1 - alpha (U_x + U_{x+e})/2`) **CONSERVE exact quadratic norm `E_can` to `< 1e-14`** even for arbitrary time-varying `U_x(t)`.
  - Dynamic wave speed slows down locally in `NL-Norm` (`c^2 = 2(1 - k(U))/d`) and `NL-Bond` (`c^2 = (2/d) * z eta(U) / (z eta(U) + kappa_0)`).
- **P5 (Static `O(U^2)` Nonlinear Correction `U_nonlin = U_lin + c_2 U_lin^2 + ...`):**
  - `NL-Naive` and `NL-Norm` give **`c_2 == 0` in the vacuum off the source** (their static fixed point still obeys `Delta_L U_stat(x) = 0` for `x != 0`, only rescaling the source coupling at `x = 0`!).
  - By contrast, `NL-Bond` with `eta_{x,e} = 1 - alpha (U_x + U_{x+e})/2` obeys the exact discrete identity `sum_e eta_{x,e} (U_{x+e} - U_x) = sum_e (V_{x+e} - V_x)` with `V_x = U_x - (alpha/2) U_x^2`, yielding a clean positive second-order correction **`U_nonlin(r) = U_lin(r) + c_2 U_lin(r)^2 + ...` with `c_2 = +alpha / 2`** on both `1D` radial `3D` shells and `3D A_3` (`z = 12`, checked in steady state and causal `U_avg8`).
  - `NL-SelfSrc` (`delta_self = +beta_nl e_b(x)`) also gives a nonzero `O(U^2)` correction (`c_2 = -beta_eff < 0` for positive self-source energy, or `+beta_eff` if negative binding sign is put in), while breaking energy conservation.

### Part 14c: Causal Outgoing Radiation & Multipole / Polarization Audit (`shape, not a result`)
- **P6 (Exact Causal Wavefront Speed & Zero Superluminal Leakage):**
  - In `3D A_3` (`z = 12`), the local `(S1)` Householder stub exhibits **`0.0` superluminal leakage** outside graph distance `t` (`r > t sqrt(2)`), and an asymptotic isotropic long-wavelength radiation front speed **`c_rad = sqrt(2(1 - k) / 3)`** (`0.8165` at `k = 0.0`, `0.707107 = 1/sqrt(2)` at `k = 0.25`; note exact `sqrt(2(1-k)/3)` differs from the naive `sqrt((1-k)/(1+k))/sqrt(2)` guess at general `k`, matching `1/sqrt(2)` at `k = 0.25`!).
  - In `8D Q(E_8)` (`z = 240`), causal leakage at `t = 1` on `Q(E_8)/3 Q(E_8)` is `0.0` and long-wavelength speed is `c_{E8} = sqrt((1 - k) / 4)`.
- **P7 (Exact Far-Field Radiation Decay Exponents `3D` `1/r` vs `8D` `1/r^{3.5}` & Quadrupole Multipoles):**
  - With symmetric orbiting equal-mass `ReadMustWrite` sources (`r_A(t) = -r_B(t)` at frequency `Omega`), `l = 1` dipole moment vanishes identically (`|a_{l=1}| < 1e-13`), total monopole source is constant (`l = 0` absent in `U_osc` / `r_x` behind turn-on), and the far-field outgoing wave is dominated by **`l = 2` (`Y_{2, +-2}`) quadrupole radiation at frequency `2 Omega`**.
  - Far-field `l = 2` radiation amplitude decays with exponent **`p_rad = 1.00 +- 0.10` (`1/r`) in `3D A_3`** (distinct from `1/r^2` static force!) and **`p_rad = 3.50 +- 0.15` (`1/r^{7/2}`) in `8D Q(E_8)`** (`240`-root causal Hankel evolution, distinct from `1/r^7` static force!).
- **P8 (Exact Energy Flux Conservation & Honest Spin-0 vs Spin-2 Polarization Ledger):**
  - `E_tot(t+1) - E_tot(t) == Delta E_drive(t)` holds to `< 1e-13`, and time-averaged driving power `P_drive` matches outgoing boundary flux `P_rad(R)` across concentric spheres (`R = 8, 12`) once steady periodic radiation fills the shell (`< 5%` cycle variation, and `E_ball(R, t+1) - E_ball(R, t) + Flux_out(R, t) == Delta E_drive(t)` holds to `< 1e-13` every single tick!); comparing `Omega_1 = pi/12` vs `Omega_2 = pi/8` tests `P_rad ~ Omega^6` scaling.
  - **Honest Polarization Verdict:** The scalar Householder stub `(b, h)` transmits **ONLY `1` spin-0 scalar polarization** (the far-field tidal tensor `D_i D_j U_osc` is longitudinal `1/r`, with transverse-traceless `(+ , x)` components decaying faster as `1/r^2`), **NOT** `2` transverse-traceless `spin-2` tensor polarizations. Although `A_3^+`'s `6` undirected link outer products `{r_e r_e^T}` span all `6` dimensions of `Sym^2(R^3)`, coupling a symmetric traceless tensor mode (`5` quadrupole + `1` trace -> `2` TT polarizations) would require explicitly putting in extra tensor/link-metric degrees of freedom and a symmetric stress source.

## Results (Verified From `sims/run1586/results.json`, Total Runtime `110.137s`)

### Claim-Standing Key Used Below
- **computed**: directly evaluated and printed by `sims/run1586/run.py` into `results.json`.
- **by hand**: exact algebra derived on scratchpad from the local update rules and checked against `results.json`.
- **textbook**: standard mathematical identity (Bloch dispersion, Bessel/Hankel asymptotic decay, spherical harmonics).
- **reading**: interpretive physics framing; EVERY physics term (`horizon`, `redshift`, `nonlinear gravity`, `gravitational wave`, `quadrupole`, `spin-2`, `polarization`, `gravity`, `energy`, `momentum`, `dipole`, `monopole`, `mass`) is **shape, not a result**.

### Algebra Integrity Check
- **computed:** Clean-crystal `16D` `3+5 PF16`-graded and `100% REAL` `Cl(8)` matrices built strictly from `tower/` + `sims/run1512/run.py` + `sims/run1584/run.py` have integer matrix residual `0`, and `8D Q(E_8)` `32D` algebra is intact (`horizon` `W_split(pi/2) == I` error `1.17e-16`).

### Part 14a: Strong-Field `U -> 1` (`cos theta -> 0`) Slowdown, Freeze, and Unitary Scattering (`shape, not a result`)
1. **Horizon Identity `W_split(pi/2) == I` (`computed`, `by hand`):**
   - `1D 16D 3+5`: `4.33e-17`
   - `1D 16D 100% REAL`: `5.55e-17`
   - `3D A_3 16D 3+5` (palindromic `D(-theta) U0_rev D(+theta) U0_fwd`): `2.22e-16`
   - `8D Q(E_8) 32D`: `1.17e-16`
2. **Uniform-Background Group Speed `v_loc(U) / v_0` (`computed`):**
   - For `1D 3+5 mu=0, k=0.05` (`v_0 = 2.00000000`), `v_loc / v_0` across `U in {0.0, 0.1, 0.3, 0.6, 0.85, 0.95, 0.99, 1.0}` is:
     `1.000000, 0.899786, 0.699553, 0.399579, 0.149816, 0.049938, 0.009987, 0.000000`.
   - For `mu=0.25, k=0.15` (`v_0 = 1.01045469`), BOTH `16D 3+5` and `16D REAL` give identical `v_loc / v_0` to 6 decimal places up to `U = 0.99`:
     `1.000000, 0.892440, 0.684543, 0.385755, 0.143837, 0.047906, 0.009580`, and at `U = 1.0` hit finite-difference / Jacobi tolerance floor (`-0.000147` / `-0.000182`, where exact `W_split(pi/2) == I` gives `E == 0` and exact analytical `v_loc(1.0) == 0.0`).
   - **P1 verdict:** Held on monotonic `cos(theta)` slowdown and `v_loc(1.0) = 0`; norm error was `< 1e-14` on `14a.1`, `14a.2` (`<= 9.66e-15` except `1D_real_Wsplit_mu025` at `1.28e-14`), `14a.3` `mu=0` (`<= 4.00e-15`), and `14a.4` (`<= 6.22e-15`), while `14a.3` `k=0.4, mu=0.25` (`T = 62`) reached `2.54e-14` (`3+5`) and `2.44e-14` (`REAL`), slightly above strict `1e-14` (IEEE double rounding across `62` steps on `4,480` amplitudes).
3. **Strict Interior Freeze Inside `U = 1.2 >= 1` (`computed`):**
   - `1D` (`N = 80`, `U = 1.2` on `|x - 40| <= 6`, Gaussian pulse on `|x - 40| <= 4`, `T = 40`):
     - `1D_3plus5_Wsplit_mu025`: `norm_err = 8.55e-15`, `max_P_escape = 9.94e-66`, `|psi(40)-psi(0)| = 2.89e-15`.
     - `1D_3plus5_Wsplit_mu0`: `norm_err = 0.00e+00`, `max_P_escape = 0.00e+00`, `|psi(40)-psi(0)| = 0.00e+00`.
     - `1D_real_Wsplit_mu025`: `norm_err = 1.28e-14`, `max_P_escape = 1.30e-66`, `|psi(40)-psi(0)| = 5.88e-15` (`max_imag = 0.0`).
     - `1D_real_Wsplit_mu0`: `norm_err = 2.22e-16`, `max_P_escape = 0.00e+00`, `|psi(40)-psi(0)| = 0.00e+00` (`max_imag = 0.0`).
     - `1D_3plus5_Wsingle_mu025`: `norm_err = 3.89e-15`, `max_P_escape = 1.08e-66`, `|psi(40)-psi(0)| = 1.72e-15`.
   - `3D A_3` (`22 x 22 x 22` FCC, `N_fcc = 5,324`, `mu = 0.25`, `T = 8`, `U = 1.2` inside `|x|_inf <= 7`, pulse inside `|x|_inf <= 2`):
     - Palindromic `D(-th) U0_rev D(+th) U0_fwd`: `norm_err = 9.66e-15`, **`max_P_escape = 2.70e-32`**, `|psi(8)-psi(0)| = 8.60e-16`.
     - **FAILED NAIVE `3D` ORDERING (reported plainly):** Non-palindromic sequential `U0_fwd D(+th) U0_fwd` does NOT freeze: **`max_P_escape = 0.49387` (`49.4%` escape!)** because directional shifts `S_r(a)` do not commute (`[S_r(a), S_r(b)] != 0`).
4. **Smooth Strong-Well Scattering (`1D` `N = 280`, `x_0 = 115`, `x_well = 165`, trap zone `[149, 181]`, `computed`):**
   - `k = 0.0, mu = 0.0`, Lorentzian (`R = 8, sigma = 8, T = 52`, `U_turn = 1.0000`): `3+5` and `100% REAL` match to all printed digits! Across `U_max = (0.1, 0.3, 0.6, 0.85, 0.95, 0.99, 1.00, 1.25)`:
     - `T_transmit`: `0.9987, 0.9959, 0.9724, 0.0491, 0.0004, 0.0004, 0.0004, 0.0004`.
     - `R_reflect`: `0.0013, 0.0040, 0.0081, 0.0119, 0.0179, 0.0235, 0.0295, 0.0828`.
     - `P_trap(T)`: `0.0000, 0.0001, 0.0196, 0.9389, 0.9817, 0.9762, 0.9701, 0.9167`.
     - Density `peak / free_peak` pileup: `0.997, 0.996, 1.011, 2.489, 6.716, 7.717, 7.022, 5.601`.
   - `k = 0.15, mu = 0.0`, Lorentzian (`sigma = 6, T = 52`, `U_turn = 0.8506`): `3+5` `T` drops `0.9986, 0.9959, 0.9783 -> 0.0092 (0.85) -> 0.0001 (0.95..1.25)`, while `R` rises `0.0014..0.0086 -> 0.1122 (0.85) -> 0.2447 (0.95) -> 0.3214 (1.00) -> 0.5572 (1.25)`; `REAL` is `T = (0.9987, 0.9960, 0.9747, 0.0012, 0.0001..0.0001)` (`R = 0.3246` at `1.00`, `0.5186` at `1.25`).
   - `k = 0.4, mu = 0.25`, Lorentzian (`sigma = 5, T = 62`, `U_turn = 0.5488`): `3+5` `T = (0.9866, 0.9828, 0.1166, 0.0007..0.0007)` (`REAL`: `0.9856, 0.9820, 0.1025, 0.0007..0.0007`); `R` jumps to `0.6265` (`3+5`) / `0.6172` (`REAL`) at `U_max = 0.6` and `0.972..0.993` for `U_max >= 0.85` (reflection occurs off the `U_turn = 0.5488` turning point BEFORE reaching `U = 1`).
   - `3D`-shape (`a = 4`) & `8D`-shape (`a = 6`) wells at `k = 0.15, mu = 0`: `3D` `T = (0.9958, 0.9875, 0.9662, 0.0373, 0.0001, 0.0001, 0.0001)`; `8D` (much narrower barrier, allowing strong tunneling at `U_turn`) `T = (1.0000, 1.0000, 0.9930, 0.4530, 0.0360, 0.0006, 0.0000)`.
   - `14a.4` `3D A_3` FCC (`24 x 24 x 24`, `k_x = 0.20, mu = 0, T = 3`, well centered at `(-1, 0, 0)` with `a = 1.5`): across `U_max = (0.00, 0.30, 0.85, 1.00)`, `max_norm_err <= 6.22e-15`, `<x>` reverses `-1.164 -> -2.244 -> -3.447 -> -3.658`, `P(x < -1)` rises `0.5447 -> 0.6292 -> 0.7656 -> 0.7868`, and `P(x > 1)` drops `0.3195 -> 0.2088 -> 0.1375 -> 0.1208` (lateral 3D detour + initial tail).

### Part 14b: Strictly Local Nonlinear Self-Slowing Householder Stub (`shape, not a result`)
1. **Exact Conservation Audit (`1D N=80, T=30` & `3D A_3 L=10, T=20`, `k_0 = 0.25, alpha = 0.8, beta = 0.4`, `computed`):**
   - `NL-Naive` static `k`: `5.65e-16` (`1D`), `2.29e-15` (`A_3`); single-step fixed-`w` identity: `8.87e-16` (`1D`), `1.85e-15` (`A_3`). **Dynamic `k(U(t))` FAILS**: **`34.67` (`1D`), `6.24` (`A_3`)**.
   - `NL-Norm` dynamic (canonical): **`8.48e-16` (`1D`), `1.80e-15` (`A_3`)**.
   - `NL-Bond` canonical dynamic: **`8.13e-16` (`1D`), `2.04e-15` (`A_3`)**.
   - `NL-Bond-Raw` static `eta`: `1.14e-15` (`1D`), `2.04e-15` (`A_3`); **dynamic `eta(U(t))` FAILS**: **`2.875` (`1D`), `0.0856` (`A_3`)**.
   - `NL-SelfSrc`: **FAILS**: **`1.309` (`1D`), `0.544` (`A_3`)**.
2. **Dynamic Background Wavepacket Slowdown (`3D A_3 L=36, k_0=0.25, alpha=0.8`, `U_bg in {0, 0.2, 0.4, 0.6}`, `computed`):**
   - `NL-Norm` `c_rms` (`c_pred`): `0.65357 (0.70711) -> 0.51997 (0.62716) -> 0.32999 (0.53541) -> 0.11826 (0.42426)`.
   - `NL-Bond` `c_rms` (`c_pred`): `0.65357 (0.70711) -> 0.62873 (0.69085) -> 0.59337 (0.66886) -> 0.53877 (0.63738)`.
   - Note: measured Gaussian packet RMS speed lies below the `q -> 0` plane-wave formula because a `sigma = 2.2` pulse carries finite-`q` lattice dispersion that steepens as `k` rises.
3. **Static `O(U^2)` Nonlinear Correction `c_2` (`3D A_3` & `1D` radial `3D` shells, `computed` + `by hand`):**
   - **Exact steady-state fixed-rim `3D A_3` (`L = 24, r < 9`, damped Jacobi, `computed`):** discrete identity `V = U - (alpha/2) U^2 == U_lin` holds to **`1.16e-7` (`alpha=0.5`), `2.78e-7` (`1.0`), `5.49e-7` (`1.5`)**; subtracting exact `(alpha^2/2) U_lin^3` yields `c_2` on `1.4 <= r <= 6.5` equal to **`0.24998` (`exact 0.25`), `0.50042` (`0.50`), `0.75182` (`0.75`)** (`c_2_raw = 0.25365, 0.51510, 0.78485`).
   - **Causal ramp from `U = 0` on `3D A_3` (`L = 36, T = 26, delta_src = 2.0, U_avg8`, `computed`):** `causal_leak = 0.0` across all `alpha`, **BUT** canonical `NL-Bond` produces **negative `c_2_mean` = `-1.07034` (`alpha=0.5`), `-1.74983` (`1.0`), `-1.96322` (`1.5`)** (`U_nonlin / U_lin ~ 0.91..0.97`). `NL-Naive` explodes to `c_2_mean = +1688.2` (`ratio = 38.4..66.8x`); `NL-Norm` jumps to `c_2_mean = +250.9` (`ratio = 5.85..7.88x`, driven by source boost `(1 - 0.25)/(1 - 0.90) = 7.5x`); `NL-SelfSrc` (`beta = 1.0`) gives `c_2_mean = +9.228` (`ratio = 1.19..1.23x`).
   - **`1D` Radial `3D` Shells (`R = 160, T = 180, U_avg16, alpha = 1.0`, shells `i = 1..6`, `computed`):**
     - Canonical `NL-Bond`: `c_2 = [-0.29072, -0.69203, -0.94935, -1.38271, -1.58187, -2.02633]` (negative offset from canonical `tilde_b` integrating `sqrt(eta(t))` during ramp-up).
     - Physical-unit `NL-Bond-Raw`: `c_2 = [+0.58759, +0.48890, +0.56195, +0.42770, +0.54327, +0.38130]` (recovers positive `c_2 ~ +0.50`, with even-odd parity scatter and dynamic energy violation `2.88` in `1D`).

### Part 14c: Causal Outgoing Radiation & Multipole / Polarization Audit (`shape, not a result`)
1. **Symmetric `16D ReadMustWrite` `PF16` Pair (`14c.1`, `computed`):**
   - `|src_A - src_B| = 0.00e+00` (`src = 1.091381`), guaranteeing zero net dipole moment by `PF16` spinor symmetry.
2. **`3D A_3` (`L = 52, N_fcc = 70,304`, `a_orb = 2.0, sig_s = 1.25, k = 0.25, Omega_1 = pi/8, T_1 = 34`, `computed`):**
   - **Causality & front speed:** `max_cone_leak = 0.0` at both `k = 0.25` and `k = 0.0`. Point half-max front speed along `[1, 0, 0]`: `c_rad(0.25) = 0.700000` (exact `1/sqrt(2) = 0.707107`), `c_rad(0.0) = 0.791139` (exact `sqrt(2/3) = 0.816497`, ruling out the earlier naive `sqrt((1-k)/(1+k))/sqrt(2) = 0.7071` guess at `k = 0`).
   - **Multipole & harmonic decomposition (`r = 6..13` well behind causal front):**
     - `A_{l=1} / A_{l=2}` max ratio = **`8.28e-16`** (`A_{l=1} ~ 5e-18..1.3e-17`, exact dipole cancellation).
     - `A_{l=0}` lattice residual ~ `4.1e-5..5.5e-5` (`~0.3..0.4%` of `A_{l=2}`).
     - Full-orbit DFT (`t = 18..33`) at `r = 6, 7, 8, 9`: `2 Omega` harmonic fraction = **`0.9928, 0.9882, 0.9704, 0.9610`** (`r >= 13` enters the `t = 18` front arrival transient).
     - Last-cycle (`t = 26..33`) `r * A_{l=2}` at `r = 6..13`: `0.11472, 0.11393, 0.11158, 0.11264, 0.11379, 0.11207, 0.11401, 0.11032`.
     - Fitted far-field decay exponent on `r in [6..13]`: **`p_rad(U_osc) = 1.0271` (`R^2 = 0.99839`)**, and **`p_rad(dU/dt_raw) = 1.0123` (`R^2 = 0.99850`)** with ZERO static reference subtraction!
   - **Exact energy & flux balance (`t = 26..33`, `computed`):**
     - Total energy balance error: **`4.37e-15` (`osc`), `6.95e-15` (`orb`)**; ball+flux balance error: **`2.74e-16`**.
     - `P_drive = 0.00359666`, `P_rad(R = 8) = 0.00357826` (`-0.51%`), `P_rad(R = 12) = 0.00372700` (`+3.62%`).
     - Smooth-ramped frequency comparison (`pi/8` over `t = 26..33` vs `pi/12` over `t = 22..33`): `P_rad(pi/8) = 0.00363833`, `P_rad(pi/12) = 0.00139817`, ratio = **`2.6022`**. Naive point-particle `(1.5)^6 = 11.3906` fails because `a_orb = 2.0, sig_s = 1.25` at `q ~ 1.11` is not `q a << 1`; exact continuum finite-source formula (`(2 Omega) * q * (j_2(q a_orb) exp(-0.5 q^2 sig_s^2))^2`) predicts **`2.5745`** (`1.08%` agreement!).
   - **Honest Polarization Audit (`computed`, `by hand`):**
     - `A_3^+` link outer products `{r_e r_e^T}` span all `6` dimensions of `Sym^2(R^3)` (`rank = 6`).
     - Transverse-traceless quadrupole link modes decouple identically from the scalar update: **`quad_link_r_coupling = 0.0e+00`**.
     - Far-field tidal Hessian `D_i D_j U_osc` along `[1, 0, 0]` (`r = 8, 10, 12, 14`): `T_cross_TT = 0.0` everywhere; `T_rr = (-0.005666, +0.000195, +0.003441, -0.003837)` vs `T_plus_TT = (-0.000199, +0.000076, +0.000023, -0.000049)` (`|TT|/|rr| = 0.0352, 0.3916, 0.0068, 0.0128`, with `0.3916` at `r = 10` occurring near a zero crossing of `T_rr`).
     - Verdict: **1 spin-0 scalar quadrupole polarization (`T_rr ~ 1/r`)**, **0 spin-2 TT tensor polarizations** (`+`, `x`).
3. **`8D Q(E_8)` (`z = 240`, `k = 0.10`, `omega = 0.35`, `14c.3`, `computed`):**
   - `t = 1` causal leak on `Q(E_8) / 3 Q(E_8)`: **`0.0`**.
   - Long-wavelength speed: `c_{E8} = sqrt(2(1-0.1)/8) = 0.474342`.
   - `240`-root causal Hankel radial evolution (`r in [12..26]`, `t in [96..113]`): **`p_rad(l = 0) = 3.5288` (`R^2 = 0.999995`)** and **`p_rad(l = 2) = 3.5905` (`R^2 = 0.999964`)**, cleanly matching the `8D` radiative decay exponent `7/2 = 3.50` (`shape, not a result`, distinct from `1/r^7` static scaling).

## Failed Predictions and Surprises (Reported Plainly)
1. **Non-palindromic `3D A_3` `W_split` DOES NOT freeze at `U >= 1` (`P2` failure on naive `3D` ordering):** Sequential `U0_fwd D(pi/2) U0_fwd` yields `49.39%` escape (`[Sr(a), Sr(b)] != 0`). Only palindromic `D(-th) U0_rev D(+th) U0_fwd` satisfies `W_split(pi/2) == I` and freezes to `2.70e-32`.
2. **Finite-`E_0` lattice turning point reflects packets at `U_turn = 1 - sin(E_0) < 1` and smooth-well norm rounding (`P1`/`P3` subtleties):** `14a.3` at `k = 0.4, mu = 0.25` reflects at `U_turn = 0.5488` before reaching `U = 1`, and over `62` steps reaches `max_norm_err = 2.54e-14` (`1D_real_Wsplit_mu025` in `14a.2` reaches `1.28e-14`), slightly above the `< 1e-14` threshold predicted in P1. Also, `14a.4` `3D A_3` at `U_max = 1.00` retains `P(x > 1) = 0.1208` due to the 3D pointlike well detour (`U < 1` off-axis) and initial Gaussian tail.
3. **Naive nonlinear `k(U)` and physical-unit `NL-Bond-Raw` break dynamic conservation (`P4` confirmed failures):** `NL-Naive` blows up `E` by `34.67x` (`1D`) and `6.24x` (`A_3`); `NL-Bond-Raw` breaks `E` by `2.88x` (`1D`) and `0.0856` (`A_3`).
4. **Canonical `NL-Bond` causal ramp-up produces WRONG SIGN `c_2 < 0` (`P5` major surprise / prediction failure):** Despite conserving `E_can` to `~1e-15` and obeying exact `V = U - (alpha/2) U^2 == U_lin` (`c_2 = +alpha/2`) in steady state, starting canonical `(tilde_b, tilde_h)` at `0` and ramping `U(t)` integrates `sqrt(eta(U(t)))` along the source bond, locking in a permanent `-5%` offset (`c_2_mean = -1.75` at `alpha = 1.0` on `3D A_3`, `-0.29..-2.03` on radial shells). Physical-unit `NL-Bond-Raw` restores `+0.38..+0.59` on radial shells at the cost of breaking dynamic energy conservation.
5. **`NL-Naive` and `NL-Norm` DO NOT give `c_2 = 0` in causal time-domain tests, and `NL-SelfSrc` (`+beta e_b`) gives `c_2 > 0` (`P5` failure):** `NL-Norm` amplifies `U` by `5.85..7.88x` (`c_2 = +250.9`) because raising `k_0` from `0.25 -> 0.90` boosts the effective static source amplitude `1/(1 - k_0)` by `7.5x` while slowing propagation; `NL-Naive` explodes to `38..67x` (`c_2 = +1688`); `+beta e_b` adds positive radiation energy density (`ratio ~ 1.2x`, `c_2 = +9.23`).
6. **`c_rad(k)` formula correction (`P6`):** Exact `A_3` Householder wave speed is `sqrt(2(1-k)/3)` (`0.8165` at `k = 0`, `0.7071` at `k = 0.25`), NOT `sqrt((1-k)/(1+k))/sqrt(2)` (which agrees only accidentally at `k = 0.25` and fails at `k = 0`: `0.7911` measured vs `0.8165` pred).
7. **Finite-source `P_rad(pi/8) / P_rad(pi/12) = 2.6022` vs point `Omega^6 = 11.39` (`P8` surprise):** Resolved to `1.08%` (`2.5745`) by the finite-source continuum spherical Bessel form factor `j_2(q a_orb) exp(-0.5 q^2 sig_s^2)`.

## Slips Fixed During Development
- **Slip 1 (`find_spinor_1d` phase cancellation at `mu = 0, k = 0`):** Initial `(W - lam I)^2` candidate search collapsed to zero when `lam_other = lam^* = lam`; fixed by exact one-step projector `U0m - lam_other * I` over normalized basis columns (with `0`-phase positive chirality check).
- **Slip 2 (Half-period DFT leakage on `t = 26..33`):** `8`-tick DFT over `2 Omega` could not separate odd `1 Omega, 3 Omega` harmonics cleanly; fixed by evaluating DFT over full orbit period `T_orb1 = 16` (`t = 18..33`).
- **Slip 3 (`k = 0.0` `measure_point_front_speed` source injection):** With `k_stub = 0.0`, injecting into `nh[x]` does nothing because `k = 0` decouples `h`; fixed by injecting `dx_val` into neighbor incoming bonds `nb[y][opp]`.
- **Slip 4 (`14a.4` `3D A_3` asymmetric window):** Centering the `3D` well at `x = 0` caused `14a.4` `P_behind`/`P_past` to blend incoming tail with reflected packet; fixed by shifting well to `x = -1.0, a = 1.5` and using palindromic `U0_rev D(+th) U0_fwd`.

## Limits (Plain Statement)
1. **Open Debt #1 remains open:** Neither `One -> E_8` nor any reason why the `16D` dwell channel couples specifically to a gravitational potential `U(x)` via `cos(theta) = max(0, 1 - U)` is derived here; `U(x)` in `14a` is externally prescribed and `14b`/`14c` sit in a separate classical local stub layer `(b, h)` with no dynamical back-reaction from `14a` spinor stress-energy onto `(b, h)`.
2. **`NL-Bond` tension unresolved:** Canonical norm conservation (`< 1e-14`) and causal positive `O(U^2)` self-amplification (`c_2 = +alpha/2`) conflict during turn-on from `U = 0`; bridging them requires a canonical bond-flux compensation rule not yet formulated.
3. **Scalar vs tensor radiation:** The local scalar Householder stub transmits **1 spin-0 scalar polarization**, NOT **2 spin-2 TT polarizations** (`+`, `x`). Getting spin-2 TT radiation requires explicitly adding symmetric traceless link-tensor degrees of freedom on `A_3` plus a symmetric stress source.
4. **No physical constants or experimental comparisons:** All parameters (`U_max`, `alpha`, `k_stub`, `Omega`, `a_orb`) are dimensionless lattice numbers; all physics terms mark structural analogies (`shape, not a result`).

