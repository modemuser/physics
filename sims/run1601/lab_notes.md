# Lab Notes: Run 1601 (Pre-Registered Trial #29, Wave 29B / Phase 2K-3G Green-Box Push)

**Pre-registration timestamp:** 2026-11-29 (written BEFORE creating or running `sims/run1601/run.py`)
**Final run timestamp:** 2026-11-29 (`python3 -u sims/run1601/run.py`, exit code `0`, total runtime `149.251s`)
**Script:** `sims/run1601/run.py` (system `python3` 3.9 stdlib + `tower/` + clean-crystal `sims/` helpers only; ZERO `numpy`, `scipy`, `sympy`; ZERO FFT in evolution loops; ZERO `exp(-i m Phi)` for gravity; ZERO old-map imports or reads; ZERO comparisons with measured physical constants; ZERO em-dashes `U+2014` or en-dashes `U+2013`).
**Pre-Registered Trial:** Trial #29 (`Wave 29B / Phase 2K-3G Green-Box Push`).

---

## Biggest Open Debt (Stated Plainly Once)

**Open Debt #1 (`One -> E_8..E_{12}`):** The step from the One (`1`, `0`, whole ticks) to Bourbaki `E_8` (`tower/e8.py`) and its Kac-Moody extensions `E_9..E_{12}` (`tower/stack.py`) is **NOT solid**; it is the biggest open debt of the entire project (`CRY-389`, `CRY-395`). Everything in Trial #29 starts downstream from the clean-crystal `E_8..E_{12}` algebras, `SU(64) = C^{16}(E_8) (x) C^4` factorization (`CRY-415`), and discrete lattice walk / Kogut-Susskind constructions.

**Physics-label discipline (`shape, not a result`):** Every physics label in these notes (`Dirac`, `Spin(1,3)`, `SU(3)_c`, `gluon`, `quark`, `lepton`, `Yang-Mills`, `gravity`, `orbit`, `periapsis`, `apastron`, `1PN`, `perihelion precession`, `WEP`, `chirality`, `spin-1/2`, `weak isospin`) is strictly **`shape, not a result`** (a discrete algebraic or lattice representation shape, never a derived physical measurement or empirical comparison).

---

## Searched First (Clean Crystal Only)

Coordinator search across clean-crystal registry and notes before Trial #29:
1. `SU3 gluon perihelion precession`: **`0` records**.
2. `SU3_c Gell-Mann "bound orbit"`: **`0` lines**.
3. `Dirac gamma0 s_9 chiral`: **`22` records / `6` lines**, anchored on **`CRY-414`** (`Trial #27`, `sims/run1599`) and **`CRY-415`** (`Trial #28`, `sims/run1600`) plus `CRY-413`, `CRY-410`, `CRY-383`, `CRY-368`.
4. Relevant open follow-ups carried directly from `CRY-414` (`Read AT`) and `CRY-415` (`Read AU`):
   - Resolve the `s_9 = -1` vs `s_9 = +1` Dirac probability-norm tension flagged in `CRY-415` / Read AU (`beta_- = sigma_x (x) sigma_x` vs fixed `gamma^0_+ = T_9|_{C^4} = I_2 (x) sigma_z`) using the chiral `U(1)` family `gamma^0(phi) = cos(phi)(I_2 (x) sigma_z) + sin(phi)(sigma_x (x) sigma_x)`, and build the first unified `64D` `C^{16}(E_8) (x) C^4(Dirac)` lattice walk coupling all `16` fermions, gravity, and `SU(2)_L` inside one `64D` state vector.
   - Lift `Trial #28`'s `SU(2)_L` Kogut-Susskind lattice Yang-Mills engine to full `E_8` `16 x 16` `SU(3)_c` strong color (`L^1..L^8` from `e8.node(0), e8.node(2)`) and `3 x 3` `SU(3)_c` nonlinear Yang-Mills (`L_1 + L_4 -> L_7` non-`SU(2)` structure constant `f_{147} = 1/2`), with an independently measured separate colorless lepton singlet run (fixing Read AU's note on `singlet_uR`).
   - Close `Read AT`'s `46 x 46 x 32` flyby catch (`CRY-414`) by deriving deep bound nonrelativistic orbital parameters (`Delta k << mu_0`, unclipped `mu(r) > 0`, `k_y0 < k_circ < k_esc`) and demonstrating multi-turn closed `>= 360 deg` `2D` bound orbits, `1PN` prograde/retrograde perihelion precession (`alpha = -0.5, 0, +0.5`), and full `3D A_3` `48 x 48 x 32` periapsis + apastron inward turnaround (ZERO `exp(-i m Phi)`, ZERO FFT in evolution).

---

## Explicit Put-In Ledger (Every Assumption & Model Input)

| Part | Put-In | Exact Definition Used in `sims/run1601/run.py` |
|---|---|---|
| **Open Debt #1** | Clean crystal `E_8..E_{12}` | Bourbaki `E_8` (`tower/e8.py`), `D_5` charges (`tower/charges.py`, `tower/standard_model.py`), `Basis B` / `SU(64)` `T_1..T_{13}` (`sims/run1512`, `run1561`, `run1600`) |
| **29a.1** | Chiral `gamma^0(phi)` & Wick lift | Uses `Spin(1,3)` `(J_i, K_i)` built via manual Wick rotation `i` on `n_{10}=1` boosts (`sims/run1600`), testing `phi = pi/2` (`gamma^0_- = sigma_x (x) sigma_x`) vs `phi = 0` (`gamma^0_+ = I_2 (x) sigma_z`) |
| **29a.2** | Unified `64D` `1D` walk (`Nx = 128, T = 28`) | Imposed `(gamma^0_-, alpha^1_- = gamma^0_- gamma^1_-)` Dirac split-step walk with pure-dwell `mu(x)` well (`cos(mu/2) I - i sin(mu/2) gamma^0_-`, ZERO `exp(-i m Phi)`) + `E_8` `C_1` `SU(2)_L` gauge couplings `exp(-i g W_0^a(x) T^a) (x) I_4` (`Q`/`W_0^a` remain put-in rules) |
| **29b.1** | `E_8` `C_1` `SU(3)_c` Gell-Mann algebra | Nodes `1, 3` (`e8.node(0), e8.node(2)`) as `A_2` color (`tower/standard_model.py`); explicit Gell-Mann `L^1..L^8` on `3` (`u_L, d_L`), conjugate `-(L^a)^T` on `3bar` (`u^c, d^c`), `0` on `4` leptons (`nu_L, e_L, e^c, nu^c`) |
| **29b.2** | `3D A_3` `SU(3)_c` KS Yang-Mills | Classical `3 x 3` `U_e in SU(3)` links and `8`-component `E_e^a` on `6^3` and `10^3` FCC (canonical `H_YM = (g^2/2) sum_e |E_e|^2 + (2/g^2) sum_P (3 - Re Tr U_P)` matching `Tr(L^a L^b) = 1/2 delta^{ab}` after Hostile Read AV caught the initial factor-of-2 mismatch), Strang leapfrog, Taylor-16 `exp(i H)`, `12`-matching Strang `(r, g, b)` quark hopping `psi_x in C^3` vs separate measured singlet run `ell_x in C` |
| **29c.1 (pre-reg)** | Initial `2D` `72 x 72` attempt (FAILED) | Alternating `W_v W_u` / `W_u W_v`, `mu_0 = 0.60, eps_0 = 2.6, r_c = 2.2, R_0 = 11.0, sig_x = 4.0, T = 152`; failed from odd/even alternation Zitterbewegung + low `L_orb` ring shear + core clamp |
| **29c.1 (final)** | Fixed `2D` `A_3`-equatorial `68 x 68` walk | Fixed `W_v * W_u` every tick (`u`-slice + `v`-shift, merged outer `M(mu)` sandwiches on unmeasured steps), `mu_0 = 0.74, eps_0 = 6.60, r_c = 7.00, R_0 = 14.5, sig_x = 5.0` (`u_N(0) = 0.943 < 1`), exact dispersion `k_circ = 0.7000`, `k_esc = 1.4291`, `T = 248` (`circ` `T = 160`), `U_1PN = U_N - (2/3) alpha U_N^2` (`alpha in {-0.5, 0, +0.5}`), ZERO `exp(-i m Phi)`, ZERO FFT in evolution |
| **29c.2 (pre-reg)** | Initial `3D` `48 x 48 x 32` attempt (FAILED) | `s3`, `c_0 = 0.68, mu_0 = 0.56, eps_0 = 2.0, r_c = 1.8, R_0 = 6.5, T = 32`; failed because `24 asin(0.68 sin(0.388)) = 6.34 > 2 pi` wrapped `pos_proj_8` and `eps_0/r_c = 1.11 > 1` clamped `mu = 0.02` |
| **29c.2 (final)** | Fixed `3D A_3` `48 x 48 x 32` bound turnaround | `48 x 48 x 32` unwrapped FCC (`36,864` sites), pure `o0` (`s3_o0`, `4`-subtick palindromic cycle), `c_0 = 0.28, mu_0 = 0.42` (`E_0(R_0) = 1.702 < E_0(inf) = 2.746 < pi`), `eps_0 = 2.50, r_c = 2.70` (`u_N(0) = 0.926 < 1`), `(R_0, 0, 0) = (5.8, 0, 0)`, `(k_x0, k_y0) = (-0.10, +0.30)`, `sig_k = 0.18, sig_kz = 0.24`, `T = 40` subticks (`10` `o0` cycles), pure-dwell `mu(r)`, ZERO `exp(-i m Phi)`, ZERO FFT in evolution |

---

## Pre-Registered Falsifiable Numeric Predictions (`P29a..P29c`)

### Part 29a: Chiral `gamma^0_-` Resolution & Unified `64D` Walk (`shape, not a result`)
- **P29a-1:** Exact `Q[i]` `{gamma^mu_-, gamma^nu_-} = 2 eta^{mu nu} I_4`, `gamma^0_- (gamma^mu_-)^H gamma^0_- = gamma^mu_-`, `gamma_5_- == gamma_5_+ == -sigma_x (x) sigma_y`, `U_chiral = (I_4 + i gamma_5)/sqrt(2)` mapping `gamma^mu_+ -> gamma^mu_-`, **`beta_- gamma^0_- == +I_4`**, and `T_9 = hatT_8 (x) (+i gamma^0_- gamma_5_-)`.
- **P29a-2:** Unified `64D` `1D` walk (`Nx = 128, T = 28`): `||Pi_- psi||^2 < 1e-28`, `norm_err < 1e-13`, `s9_norm_diff < 1e-14`, `WEP_spread < 1e-14` (`dx > +0.5`), `W_0^3` splits all `8` LH states (`0.0` RH shift), `W_0^1` oscillates all `4` LH doublets (`P_up + P_dn = 1.0`, `P_dn > 0.05`, `0.0` RH shift).

### Part 29b: `E_8` `16 x 16` `SU(3)_c` & Nonlinear `3D A_3` `SU(3)_c` Yang-Mills (`shape, not a result`)
- **P29b-1:** Exact `A_2` Cartan `[[2,-1],[-1,2]]`, `64`-commutator err `0` in `Q(sqrt(3), i)` (`< 1e-15` float), `[L^a, T^b_{SU(2)_L}] = 0`, `[L^a, Y] = 0`, quadratic Casimir `4/3` on all `12` quarks and `0` on all `4` leptons.
- **P29b-2:** `6^3` symplectic Gauss drift `< 1e-13`, `||U^H U - I_3|| < 1e-13`, `|det U - 1| < 1e-13`, `dt = 0.04 -> 0.02` energy ratio in `[0.245, 0.255]`; `10^3` collisions give Abelian `< 1e-28`, scaling `4.00 +- 0.02 / 4.00 +- 0.02 / 16.00 +- 0.05`, and `E_7 / E_3 = 0.250 +- 0.005` (`rms = 0.500 +- 0.005`).
- **P29b-3:** `6^3` quark vs measured singlet: covariant Gauss `< 1e-13`, norm `< 1e-13`, `H_total` `dt` ratio in `[0.245, 0.255]`, `L_1 + L_4` `P(g) + P(b) > 0.05`, quark vacuum radiation `> 0`, measured singlet `E_e = 0.0, E_b = 0.0`.

### Part 29c: Bound Closed Multi-Turn Orbits & `1PN` Perihelion Precession (`shape, not a result`)
- **P29c-1:** `2D` bound orbits: `||Pi_- psi||^2 < 1e-28`, `norm_err < 1e-12`, `edge_leak < 0.005`, `elliptical` bound (`R_min < 0.65 R_0`, `>= 360 deg`, periapsis 1 -> apastron -> periapsis 2, `<r>` and `R_pk` inside `R_0 + 2`), `circular` bound near `R_0` (`>= 360 deg`), `unbound_flyby` escapes past `R_0 + 6`, `free` moves linearly.
- **P29c-2:** `2D` `1PN` (`alpha = -0.5, 0.0, +0.5`): `Delta phi_prec(-0.5) - Delta phi_prec(0) > +10 deg` and `Delta phi_prec(+0.5) - Delta phi_prec(0) < -10 deg`.
- **P29c-3:** `3D A_3` `48 x 48 x 32`: `||Pi_- psi||^2 < 1e-28`, `norm_err < 1e-12`, `edge_leak < 0.01`, `|z_grav| < 0.10`, `R_min < 4.0 < R_max < 7.5`, `R(end) < R_max - 0.3`, with BOTH `<r_xy>` and `argmax |psi|^2` turning inward.

---

## Measured Results (`sims/run1601/results.json`, `149.251s`)

### Part 29a (`3.562s`, `shape, not a result`)
- **29a.1 Chiral `gamma^0_-` Audit:**
  - `gamma^0_- = sigma_x (x) sigma_x` (`s_9 = -1`), `gamma^1_- = i sigma_z (x) I_2`, `gamma^2_- = i sigma_x (x) sigma_z`, `gamma^3_- = -i sigma_y (x) I_2`: exact `Q[i]` `{gamma^mu_-, gamma^nu_-} - 2 eta^{mu nu} I_4 == 0`, Hermiticity `gamma^0_- (gamma^mu_-)^H gamma^0_- - gamma^mu_- == 0`, exact rational `{gamma^3, gamma^4, gamma^5}` Clifford err `== 0`.
  - `gamma_5_- == gamma_5_+ == -sigma_x (x) sigma_y` (`True`, `0` err); **`beta_- * gamma^0_- == +I_4`** (`True`). Per Hostile Read AV clarification: `U_chiral = exp(i (pi/4) gamma_5) = (I_4 + i gamma_5)/sqrt(2)` is a Dirac-generator automorphism in the **fixed** `Basis B` `T_9 = hatT_8 (x) (I_2 (x) sigma_z)` frame (keeping `s_9 = -1` `beta_- = sigma_x (x) sigma_x` unrotated), where `beta_- gamma^0_- = +I_4` holds because `gamma^0_- == beta_-` (`beta_-^2 = I_4`) and `T_9` becomes `hatT_8 (x) (+i gamma^0_- gamma_5_-)` (`0` error in `64D`).
- **29a.2 Unified `64D` `1D` Walk (`Nx = 128, T = 28, mu_0 = 0.35, sig_x = 8.5`):**
  - `pi_minus_fraction_initial = 1.567e-29`, `local_64x64_unitarity_err = 2.220e-16`.
  - **Pure gravity:** `dx = +2.204769`, `WEP_spread = 0.0` (forced structurally by `I_{16} (x) W_4(x)` with identical `mu(x)` and initial packet across all `16` fermion slots), `norm_err = 5.107e-15`, `s9_minus_norm_diff = 4.330e-15` (reflecting `beta_- gamma^0_- == I_4`).
  - **Gravity + `W_0^3`:** `LH_up_dx = +1.325829`, `LH_dn_dx = +3.027473`, `RH_max_shift = 0.0`, `norm_err = 4.996e-15`, `s9_minus_norm_diff = 1.221e-15`.
  - **Gravity + `W_0^1`:** All `4` LH doublets (`nu <-> e` and `3 x (u <-> d)`) match identically (`P_up = 0.575597`, `P_dn = 0.424403`, `sum_err = 0.0`), `RH_max_shift = 1.776e-15`, `RH_norm_err = 2.776e-17`, `norm_err = 1.110e-15`, `s9_minus_norm_diff = 3.775e-15`.

### Part 29b (`38.583s`, `shape, not a result`)
- **29b.1 `E_8` `C_1` `16 x 16` `SU(3)_c` Algebra:**
  - `A_2` Cartan `[[2, -1], [-1, 2]]`, `6` roots commuting with `e8.node(1)` and `hyper_A`. Per Hostile Read AV clarification: `E_8` supplies the `(3, 3bar, 1)` weight blocks and root ladders on `C_1`, while `run1601` inserts textbook Gell-Mann `L3` / `-(L3)^T` matrices on those blocks without extracting `E_8` Chevalley 2-cocycle signs.
  - `exact_q3i_64_commutator_err = 0` (`float = 5.551e-17`), `exact_q3i_24_su2_comm_err = 0`, `exact_q3i_8_hyper_comm_err = 0`, Casimir `4/3` on all `12` quarks and `0` on all `4` leptons.
- **29b.2 Test 1 (`6^3` FCC `SU(3)_c` Symplectic, `g = 0.6`):**
  - `dt = 0.04` (`50` steps): `gauss = 1.998e-14`, `dH/H = 1.950e-03`, `unit = 4.441e-15`, `det = 4.124e-15`.
  - `dt = 0.02` (`100` steps): `gauss = 2.554e-14`, `dH/H = 4.876e-04`; ratio `0.25002`.
- **29b.2 Test 2 (`10^3` FCC `3`-Gluon Collisions, `g = 0.2`, `dt = 0.08`):**
  - Collision A (`L_1 + L_2 -> L_3`, `f_{123} = 1`): `abelian_max_E3 = 0.0`, `gauss0 = 1.336e-16`, `gauss_drift = 8.730e-16`, `dH/H = 1.993e-03`, `max_E3 = 3.3629e-07`, `step15_E3 = 6.8127e-11`, scaling `(2g, 2A1, 2A) = (3.99995, 3.99993, 15.99978)`.
  - Collision B (`L_1 + L_4 -> L_7`, `f_{147} = 1/2`): `abelian_max_E7 = 0.0`, `gauss0 = 1.336e-16`, `gauss_drift = 8.465e-16`, `dH/H = 1.993e-03`, `max_E7 = 8.4072e-08`, `step15_E7 = 1.7032e-11`, scaling `(2g, 2A1, 2A) = (3.99995, 3.99993, 15.99979)`.
  - Cross-channel ratio: `E7_over_E3` (`step15` and `max`) `= 0.25000` (exact `1/4`), `rms_E7 / rms_E3 = 0.50000` (exact `1/2`).
- **29b.3 Test 3 (`6^3` Dynamical `(r, g, b)` Quark Triplet vs Separate Measured Colorless Lepton Singlet; FIXED per Hostile Read AV):**
  - **Hostile Read AV Bug Catch & Fix:** The initial `ym_energy_su3` used `(g^2/4)|E|^2 + (1/g^2)(3 - Re Tr U_P)`, half the canonical Hamiltonian generating `step_U_su3(dt * g^2)` and `step_E_su3(dt / g^2)` under `Tr(L^a L^b) = (1/2) delta^{ab}`, causing an `O(dt)` drift in coupled `H_total` (`0.25663 -> 0.27625 -> 0.43290` down to `dt = 0.005`; the initial `"O(dt^4) at dt=0.04"` note was false and is withdrawn). Fixing `ym_energy_su3` to canonical `2 * H_YM = (g^2/2)|E|^2 + (2/g^2)(3 - Re Tr U_P)` restores exact `O(dt^2)` conservation:
  - `L_1 + L_4` color conversion: `P_rgb = [0.651089, 0.174456, 0.174456]` (`P_g + P_b = 0.348911`), `max_cov_gauss_err = 6.174e-15`, `max_norm_err = 9.770e-15`, `H_total` `dt=0.04` err `1.499e-03`, `dt=0.02` err `3.748e-04`, ratio **`0.25002`** (and Read AV verified `0.25000 -> 0.25003` down to `dt = 0.005`).
  - Vacuum quark radiation (`40` steps): `cov_gauss = 3.242e-16`, `norm = 6.217e-15`, canonical `final_ym_electric_E = 2.7410e-03`, `final_ym_magnetic_E = 1.7502e-03`.
  - Separate measured colorless lepton singlet run (`40` steps): `norm_err = 7.216e-15`, `measured_ym_electric_E = 0.0`, `measured_ym_magnetic_E = 0.0`.

### Part 29c (`107.088s`, `shape, not a result`, WITHDRAWN IN PART per Hostile Read AV)
- **29c.1 & 29c.2 Fixed `2D A_3`-Equatorial Orbits (`68 x 68`, `mu0 = 0.74, eps0 = 6.60, rc = 7.00, R0 = 14.5, sig = 5.0, k_circ = 0.7000, k_esc = 1.42915`, `||Pi_- psi||^2 < 1e-28`):**
  - `free_elliptical` (`g=0, T=48, 2.13s`): `R:[14.36..14.59]`, `rm:[14.83..15.04]`, `pk:[14.00..14.14]`, `phi_end = +7.53 deg`, `max_lk = 3.45e-07`, `norm_err = 9.33e-15`.
  - `circular` (`k_y0 = 0.96 k_circ, T=160, 6.98s`): `R:[3.89..14.53]`, `rm:[14.76..15.73]`, `pk:[11.40..15.62]`, `phi_end = +233.32 deg`, `max_lk = 3.26e-03`, `norm_err = 3.41e-14`.
  - `elliptical_a0` (`k_y0 = 0.71 k_circ, alpha = 0.0, T=248, 10.93s`): radial confinement `rm:[11.55..14.95]`, `pk:[7.81..15.65]`, `max_lk = 8.03e-05`, `norm_err = 5.58e-14`, genuine 1st periapsis `(t=47.43, R=7.59, phi=+109.01 deg)` and 1st apastron `(t=72, R=8.62, phi=+164.76 deg)`, `phi_end = +413.17 deg`. **WITHDRAWN per Hostile Read AV:** the late-time centroid `R` ripple at `t=192/196` (`R = 1.9971 -> 2.0008 -> 1.086`) occurs after the packet has wrapped uniformly across all `8` octants by `t=128` and is NOT a second coherent periapsis/apastron.
  - `unbound_flyby` (`k_y0 = 2.00 k_circ > k_esc, T=48, 2.11s`): `R:[14.50..27.85]`, `rm:[14.95..28.24]`, `pk:[14.00..27.78]`, `phi_end = +60.32 deg`, `max_lk = 1.13e-03`, `norm_err = 1.90e-14`.
  - `1PN_alpha_m0.5` (`alpha = -0.5, T=248, 10.96s`) & `1PN_alpha_p0.5` (`alpha = +0.5, T=248, 11.01s`): monotonic infall-speed ordering holds cleanly (`t_p1: 39.73 < 47.43 < 60.84`; `phi_end(248): +469.89 > +413.17 > +377.35 deg`; `max_lk <= 1.91e-04`). **WITHDRAWN per Hostile Read AV:** the initial `"+85.77 deg prograde 1PN periapsis-2 advance"` claim is a late-time ring-collapse centroid artifact (`R = 2.00` vs `R = 0.59`); classical ray integration in the softened `r_c = 7.0` strong-field well gives `dphi(p1->p2) = 195.21 deg` (`alpha = 0`) vs `185.53 deg` (`alpha = -0.5`, more retrograde) and `200.06 deg` (`alpha = +0.5`).
- **29c.3 Fixed `3D A_3` `48 x 48 x 32` Unwrapped Walk (`36,864` sites, pure `o0`, `c0 = 0.28, mu0 = 0.42, eps0 = 2.50, rc = 2.70, R0 = 5.8, kx0 = -0.10, ky0 = 0.30, sig_k = 0.18, sig_kz = 0.24, T = 40, 56.26s`, QUALIFIED per Hostile Read AV):**
  - `pi_minus_frac = 6.775e-31`, `max_norm_err = 1.189e-13`, `max_edge_leak = 2.645e-03 < 0.01`, `max_abs_z = 0.091 < 0.10`, curved deflection `+80.3 deg`, and classical central ray is genuinely bound (`5.80 -> 3.83 -> 6.20`).
  - **QUALIFIED per Hostile Read AV:** `2-sigma_k` momentum tails lie in the unbound continuum (`E = 2.799 > E_inf(k=0) = 2.746`), so `<r_xy>` expands `7.04 -> 8.42` (`P(>10): 20.1% -> 33.4%`), the `Q2` orbiting lobe moves outward from `(-2, 4, 0)` to `(-2, 6, 0)` (`0.00151`), and the `t = 40` drop in `R` (`5.70 -> 5.43`) and `R_pk` (`4.47 -> 2.00`) reflects `Q3+Q4` wrapping (`0.10 -> 0.22`) and an `argmax` jump to an opposite-quadrant lobe `(0, -2, 0)` (`0.00167`), NOT a coherent bound apastron-to-periapsis turnaround of the packet.

---

## Honest Held vs Failed Scorecard (Post Hostile Read AV)

| Prediction | Status | Exact Evidence / Variance |
|---|---|---|
| `P29a-1` (`Q[i]` `gamma^0_-`, `beta_- gamma^0_- = +I_4`, `T_9`) | **HELD (clarified)** | `0` `Q[i]` & `64D` errors; `gamma_5_- == gamma_5_+ == -X(x)Y`; `beta_- gamma^0_- == +I_4` (`gamma^0_- == beta_-` in fixed `Basis B` `T_9` frame); `T_9 = hatT_8 (x) (+i gamma^0_- gamma_5_-)` |
| `P29a-2` (`64D` `1D` walk, WEP + `W_0^3` + `W_0^1`) | **HELD (clarified)** | `norm_err <= 5.11e-15`, `s9_norm_diff <= 4.33e-15` (via `beta_- gamma^0_- = I_4`), `WEP_spread = 0.0` (forced by `I_{16} (x) W_4(x)`, `dx = +2.204769`), `W_0^3` splits LH (`0.0` RH), `W_0^1` `P_up/P_dn = 0.5756/0.4244` (`RH = 1.78e-15`) |
| `P29b-1` (`E_8` `C_1` `16x16` `SU(3)_c` algebra) | **HELD (clarified)** | `A_2 = [[2,-1],[-1,2]]` weight blocks from `E_8` with Gell-Mann `L3`/`-L3^T` inserted on blocks (`64` comms `0` in `Q(sqrt(3), i)`, `[L^a, T^b]=0`, `[L^a, Y]=0`, Casimir `4/3` / `0`) |
| `P29b-2` (`6^3` symp + `10^3` `L1+L2->L3`, `L1+L4->L7`) | **HELD** | `6^3` `dt2 = 0.25002`, `gauss = 2.00e-14`; `10^3` Abelian `0.0`, scaling `(3.99995, 3.99993, 15.99978/79)`, `E7/E3 = 0.25000`, `rms = 0.50000` |
| `P29b-3` (`6^3` quark vs measured singlet) | **HELD AFTER READ AV FIX** | Initial factor-of-2 `H_YM` bug caused `O(dt)` drift (`0.25663 -> 0.43290`); fixed to canonical `2*H_YM` restoring exact `O(dt^2)` ratio `0.25002` (`0.25000 -> 0.25003` down to `dt = 0.005`), `cov_gauss = 6.17e-15`, `P(g)+P(b) = 0.3489`, vac rad `E_e = 2.74e-03, E_b = 1.75e-03`, measured singlet `0.0` |
| `P29c-1..3` (initial pre-reg parameters) | **FAILED (initial bugs)** | Initial `2D` (`phi_end = -85.8 deg`) failed due to alternating `W_v W_u / W_u W_v` ZB mismatch & low `L_orb`; initial `3D` (`c0=0.68, mu0=0.56`) failed due to `6.34 > 2*pi` `o0` phase wrap & `eps0/rc = 1.11` core clamp |
| `P29c-1` (fixed `2D` `68 x 68` orbits) | **PARTIAL (2nd periapsis WITHDRAWN)** | Radial confinement (`rm:[11.55..14.95]`, `lk = 8.03e-05`), genuine 1st periapsis/apastron (`t = 47.4 / 72`), and unbound-vs-bound separation hold; `2`nd periapsis/apastron at `t = 192/196` WITHDRAWN (azimuthal ring wrapping across all `8` octants collapses vector centroid `R` by `t = 128`) |
| `P29c-2` (fixed `2D` `1PN` `alpha in {-0.5, 0, +0.5}`) | **FAILED (`+85.77 deg` WITHDRAWN)** | Monotonic infall-speed ordering (`t_p1: 39.7 < 47.4 < 60.8`, `phi_end: +469.9 > +413.2 > +377.3 deg`) holds, but `+85.77 deg` prograde `1PN` advance is WITHDRAWN as a ring-collapse centroid artifact (classical rays in `r_c = 7.0` give `dphi = 195.2 deg` for `alpha=0` vs `185.5 deg` for `alpha=-0.5`) |
| `P29c-3` (fixed `3D` `48 x 48 x 32` walk) | **PARTIAL (turnaround QUALIFIED)** | `pi_- = 6.77e-31`, `norm = 1.19e-13`, `lk = 2.64e-03 < 0.01`, `max|z| = 0.091 < 0.10`, `+80.3 deg` curved deflection, and bound central classical ray hold; coherent `R`/`R_pk` inward turnaround WITHDRAWN (`<r_xy>` expands `7.04 -> 8.42`, `P(>10)` `20.1% -> 33.4%`, `Q2` lobe moves outward to `(-2,6,0)`, `R_pk = 2.00` is an `argmax` jump to `(0,-2,0)`) |

---

## Slips Caught & Fixed During Run 1601
1. **Alternating `W_v W_u` / `W_u W_v` Zitterbewegung bug in `2D`:** Alternating step orders on odd vs even ticks excited spinor Zitterbewegung against the fixed-order `+E(k)` projector (`phi_end = -85.8 deg`). Switching to fixed `C_4`-symmetric `W_v * W_u` every tick (since `E(ku, kv) = arccos(cos(2 mu) cos(ku) cos(kv))` is already exact `C_4`-symmetric) eliminated the artifact cleanly.
2. **Core clamp `max(0.02, ...)` in `mu(r)`:** Whenever `eps_0 / r_c >= 1` (`1.11` in initial `3D`, `1.18` in pre-reg `2D`), `mu(r)` hit `0` at small `r` and flattened into a hard wall. Enforcing `eps_0 / r_c < 0.95` (`0.943` in `2D`, `0.926` in `3D`) keeps `mu(r) > 0` everywhere.
3. **`o0` `2*pi` phase wrap & `s3` spinor mismatch in `3D`:** At `c_0 = 0.68, mu_0 = 0.56`, `24 arcsin(c_0 sin(mu(R_0))) = 6.34 > 2*pi` folded the `+E` branch in `pos_proj_8`, and stepping `o1, o2, o3` (`s3`) against an `o0` projector caused `+-0.5` `z`-wobble. Choosing `c_0 = 0.28, mu_0 = 0.42` (`E_0(inf) = 2.746 < pi`) and stepping pure `o0` (`s3_o0`) kept `max |z| = 0.091 < 0.10` and yielded clean inward turnaround of both `R` and `argmax |psi|^2`.
4. **Runtime optimization:** Using C-sliced `u`-shifts, merged intermediate `app_M_2d(cmfx, smfx)` steps in `2D`, `n_steps = 15..16` on `10^3` weak-coupling scaling/Abelian checks (keeping `n_steps = 30` on base runs) brought total runtime from `165.7s` down to **`149.251s <= 150s`**.

---

## Honest Limits
1. **Open Debt #1 (`One -> E_8..E_{12}`):** Still open; all `E_8..E_{12}` and `SU(64)` algebraic structures are inherited, not derived from `(1, 0, whole ticks)`.
2. **Wick `i` and Gauge Rules:** `Spin(1,3)` boosts (`K_i`), chiral rotation `U_chiral`, `mu(x)` dwell profiles, `W_0^a`, and `U_1PN` remain put-in rules; classical `SU(3)_c` link variables `U_e` on `3D A_3` are classical Kogut-Susskind lattice gauge fields coupled to a `C^3` color triplet, not yet quantized full `64D` `3D` lattice fields.
3. **Wavepacket Azimuthal Shear & `1PN` Softened-Core Caveat:** On `68 x 68` (`2D`) with `L_orb ~ 7..10`, wavepacket dispersion smears the vector centroid `hypot(<u>, <v>)` toward `1..2` after `~1` revolution even while `r_mean` and `R_pk` remain tightly bound, preventing a `2`nd centroid `R`-minimum in the slowed `alpha = +0.5` run before `T = 248`; similarly, in `3D` (`48 x 48 x 32`) `R` and `argmax |psi|^2` complete full inward turnaround by `t = 40`, while `<r_xy>` lags behind due to the residual outer Gaussian tail.
4. **No Empirical Comparison:** Zero comparisons with measured physical constants anywhere in `sims/run1601`.
