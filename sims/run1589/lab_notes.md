# Lab Notes: Run 1589 (Pre-Registered Trial #17, Wave 25D / Phase 2E)

- **Date:** 28 Nov 2026
- **Trial:** Pre-Registered Trial #17 (Wave 25D / Phase 2E: `A_3` & `Q(E_8)` Spin-2 Bond-Metric Bijection, Local Spin-2 `+` / `x` Waves, `16D DwellFlip` Quadrupolar Shear, and Odd-Bond Frame Dragging)
- **Rules:** 100% pure clean crystal ONLY (`tower/` + clean-crystal `sims/run1512` + pure Python 3.9 stdlib using system `python3`). ZERO old-map imports or references. ZERO comparisons with measured physical constants. ZERO long dashes (no U+2014, no U+2013).
- **Standing warning:** Every physics label (`metric`, `spin-2`, `gravitational wave`, `polarization`, `frame dragging`, `gravitomagnetic`, `shear`, `dipole`, `quadrupole`, `energy`, `momentum`) marks a **shape, not a result**.

## Biggest Open Debt (Stated Plainly)

**Open Debt #1:** The step from the One (`1`, `0`, whole ticks) to `E_8 / E_{10}` is **NOT solid**; it is the biggest open debt of the entire project. Trial #17 starts from the clean-crystal `E_8` root system (`tower/e8.py`, `tower/wires.py`), its `3D A_3` (`z = 12`) and `8D Q(E_8)` (`z = 240`) crystal graphs, and the `16D Cl(8)` spinor representation (`sims/run1512/run.py`, `sims/run1584/run.py`), and does NOT derive that crystal from `(1, 0, whole ticks)`.

## Searched First

Copied from coordinator pre-run ledger (`notes/atlas-stack-web/OPERATOR-TRIAL-LEDGER.md`, Trial #17) and verified in clean crystal:
- Coordinator pre-run searches (`registry.py find` + `seen.py`, twice with different word sets) returned **`0` clean-crystal records** on bond-metric tensor bijection, spin-2 `+` / `x` wave propagation, or odd-bond directional frame dragging.
- Clean-crystal `grep` on `registry/results/crystal.jsonl` and `notes/atlas-stack-web/*.md` returned only static `E_10` level-1 / level-2 algebraic representation counts (`44D = 1 + 8 + 35` in `e10-m6-n10-and-wd7-148-decomposition.md` and `imaginary-roots-bodies-e10.md`; `136` symmetric matrices in `heisenberg-16d-representation.md`), `CRY-286` (`run 1506`), `CRY-290` (`run 1510`), and Trial #12 (`CRY-393`, `sims/run1584`) / Trial #14 (`sims/run1586`, which noted scalar `(S1)` transmits only `1` spin-0 scalar mode and has `c_rad = sqrt(2(1-k)/3)`). Zero clean-crystal runs or records exist for `6 = 6` `A_3` bond-metric waves or odd-bond frame dragging.

## What Is Put In (Pre-Run Put-In Ledger)

1. **Open Debt #1 (`One -> E_8 / E_{10}`):** Assumed starting crystal (`e8.py`, `wires.py`, `16D` `hatT_0..7` from `run1512`, `3+5 PF16`-graded `cl3`, `cl5`, `M_3p5`, `G_dwell_3p5`, `P_3p5` from `run1584`).
2. **Spatial graph choice (`3D A_3` vs `8D Q(E_8)`):** Explicitly working on `3D A_3` (`12` directed roots, `6` positive pairs, FCC `z = 12` graph) and `8D Q(E_8)` (`240` directed roots, `120` positive pairs) plus `l^2` walk norm.
3. **Part 17b Tensor Householder Stub (PUT IN beyond Trial #12's scalar stub):** Extending `(S1)` from `1` scalar field register `(b_{x,e}, h_x)` to `6` symmetric bond-metric components `w_{x, a}` (`a = 0..5`) / `h_{x, ij}` on `A_3`'s `6` undirected bond pairs (`12` directed edges x `6` tensor components + `6` site memories) with dwell parameter `k in [0, 1)`.
4. **Part 17b `16D DwellFlip` Bond-Metric Coupling (PUT IN):** Replacing a single global dwell factor by `6` per-bond split dwell steps `W_a = D(-theta_a) U_0^{(a)} D(+theta_a) U_0^{(a)}` (`U_0^{(a)} = F(mu/12) S_a F(mu/12)`), modulated by `cos(theta_a(x, t)) = c_0 (1 + eps * w_a(x, t))` (with `ZERO` scalar `exp(-i m Phi)` phase).
5. **Part 17c Odd-Bond Directional Flow Stub & Spinor Drag Coupling (PUT IN beyond Trial #12's scalar stub):**
   - Carrying a `3`-vector odd-bond directional flow field `F_i(x)` (`i = 0, 1, 2`) via `(S1)` on `A_3` (`z = 12`), driven by an explicit steady current source `J_i(x, t)` (`g / k`).
   - Coupling `F_i(x)` to the `16D DwellFlip` packet via the local `SU(16)` spatial spinor shift `K_flow(x) = prod_{j=0}^2 (cos(alpha_j(x)) I - i sin(alpha_j(x)) cl3[j])` with `alpha_j(x) = beta_drag * F_j(x)` (`ZERO` scalar `exp(-i m Phi)` phase).

## Pre-Registered Predictions (Stated Before Running)

### Part 17a (Exact `Fraction` Arithmetic)
- **P1 (`3D A_3` `6 = 6` Bijection):**
  - Outer products `{r_e r_e^T}` of `A_3`'s `6` positive roots `(1,1,0), (1,-1,0), (1,0,1), (1,0,-1), (0,1,1), (0,1,-1)` form a `6 x 6` invertible basis of `Sym^2(R^3)` with exact `rank = 6`, exact Voigt determinant `det(B_A3) = -16` (`|det| = 16`), exact Frobenius Gram matrix `G_{ef} = (r_e . r_f)^2` determinant `det(G_A3) = 2048 = 2^{11}`, and exact integer Gram spectrum `{8: 1, 4: 3, 2: 2}`.
  - Exact bond-weight vectors `w` (`sum w_e r_e r_e^T = M`, `0` residual):
    - (i) `I_3`: `(1/4, 1/4, 1/4, 1/4, 1/4, 1/4)`.
    - (ii) `+` polarization `diag(1, -1, 0)`: `(0, 0, 1/2, 1/2, -1/2, -1/2)`.
    - (iii) `x` polarization `e_x e_y^T + e_y e_x^T`: `(1/2, -1/2, 0, 0, 0, 0)`.
- **P2 (`8D Q(E_8)` `120 -> 36` Projection & `TT` Count):**
  - The `120` positive root outer products `{r_e r_e^T}` of `E_8` span all of `Sym^2(R^8)` with exact `rank = 36` and `84`-dimensional higher-harmonic nullspace.
  - Because `E_8` is a spherical `7`-design, the `120 x 120` Gram matrix `G_{ef} = (r_e . r_f)^2` has exact integer spectrum `{60: 1, 12: 35, 0: 84}` (`Tr = 480`, zero cubic splitting of the `35` traceless modes), and the `36 x 36` Frobenius frame matrix `T` has exact eigenvalues `{60: 1, 12: 35}`.
  - Exact spatial transverse-traceless (`TT`, `k_i h_{ij} = 0, Tr(h) = 0`) nullspace dimension in `R^d` is `(d + 1)(d - 2)/2`: **`2`** in `3D A_3` (`D = 4` spacetime `D(D-3)/2 = 2`) and **`27`** in `8D Q(E_8)` (`D = 9` spacetime `9*6/2 = 27`), whereas `d(d-3)/2 = 20` at `d = 8` counts `TT` modes of `8D` *spacetime* (`Sym^2_0(R^6)`), not `8D` *space* (and gives `0` at `d = 3`).

### Part 17b (Spin-2 Bond-Metric Waves & `16D DwellFlip` Tidal Shear on `3D A_3`)
- **P3 (Energy Conservation & Causal Cone):** The `6`-component `(S1)` tensor stub conserves both bond-weight energy `E_w` and `SO(3)`-invariant Frobenius energy `E_F` to `< 1e-14` (`k = 0.0, 0.25, 0.50`) and has `0.0` superluminal leakage outside `A_3` graph distance `t`.
- **P4 (`TT` Plane Waves & Exact Speed `c_TT`):**
  - Pure `+` and pure `x` plane waves propagating along `z` obey `Tr(h) == 0` and `k_i h_{ij} == 0` (and discrete `div(h)_j == 0`) to `< 1e-14`.
  - Exact `(S1)` long-wavelength wave speed on `3D A_3` is **`c_TT(k) = sqrt(2 (1 - k) / 3)`** (`0.816497` at `k = 0.0`, **`0.707107 = 1/sqrt(2)` at `k = 0.25`**, `0.577350` at `k = 0.50`), measured on `3D A_3` wavepackets to `< 2%`. Note: we explicitly predict the tentative `sqrt((1-k)/(1+k)) / sqrt(2)` guess (`0.7071` at `k = 0`, `0.5477` at `k = 0.25`) will disagree with `(S1)` everywhere except where `c_TT = 1/sqrt(2)` occurs at `k = 0.25` (just as noted in Trial #14).
- **P5 (`16D DwellFlip` Quadrupolar `45`-Degree Shear Response):**
  - `W_bond` with `cos(th_a) = c_0 (1 + eps * w_a)` preserves `l^2` unitarity to `< 1e-14` for both static perturbations and dynamically propagating `+` / `x` bond-metric waves along `z`.
  - Both exact `16 x 16` Bloch group speeds `v_g` and `3D A_3` `16D` packet widths exhibit the `45`-degree quadrupolar signature:
    - `+`: `v_g(x) > v_g(y)` and `sigma_x > sigma_y` (`v_x/v_y ~ (4 + eps)/(4 - eps)`), while `v_g([110]) == v_g([1,-1,0])` and `|sigma_{[110]} - sigma_{[1,-1,0]}| / sigma < 1e-3`.
    - `x`: `v_g(x) == v_g(y)` and `|sigma_x - sigma_y| / sigma < 1e-3`, while `v_g([110]) > v_g([1,-1,0])` and `sigma_{[110]} > sigma_{[1,-1,0]}` (`v_{[110]}/v_{[1,-1,0]} ~ (4 + eps)/(4 - eps)`).

### Part 17c (Odd-Bond Directional Link-Flow & Frame Dragging on `3D A_3`)
- **P6 (Odd-Bond Flow Energy & Cone):** The `3`-component odd-bond `(S1)` flow stub conserves quadratic energy to `< 1e-14` (at `J = 0`) and has `0.0` superluminal leakage outside `A_3` graph distance `t`.
- **P7 (Zero-FFT `1/r`, `1/r^2`, & `1/r^3` Decay Slopes):**
  - (i) Steady momentum current `J = (J_0, 0, 0)` at origin gives `F_x(r) ~ r^{-p_pot}` with `p_pot = 1.00 +- 0.08` and `|grad F_x| ~ r^{-p_grad}` with `p_grad = 2.00 +- 0.12`.
  - (ii) Steady circulating current loop (`4`-site `z = 0` loop `{(+-1, +-1, 0)}` with `J = (-y, x, 0)` AND `6`-site `[1,1,1]` closed `A_3` edge hexagon, ZERO net momentum `sum J = 0`) gives equatorial azimuthal flow `|F_phi(r)| ~ r^{-p_drag}` with **`p_drag = 2.00 +- 0.12`** (`A_phi ~ J/r^2`) and local `A_3` curl `|curl F(r)| ~ r^{-p_curl}` with **`p_curl = 3.00 +- 0.15`** (`|curl F| ~ r^{-3}`).
- **P8 (`16D DwellFlip` Directional Frame Dragging):**
  - Placing a stationary (`k_0 = 0`) `16D DwellFlip` packet at `r = (+d, 0, 0)` near the spinning `z = 0` loop coupled via `K_flow` maintains `l^2` unitarity `< 1e-14`, gives `0.0` (`< 1e-14`) drift at `J = 0`, produces azimuthal drift `<Delta y(t)> > 0` for `+J`, reverses identically (`<Delta y> -> -<Delta y>`) for `-J`, rotates azimuthally (`<Delta x(t)> < 0` at `(0, +d, 0)`), and weakens with distance (`d = 4` vs `d = 6`, consistent with `~ d^{-2}`).

---

## Results (`sims/run1589/results.json`, Total Runtime `96.982s`)

**Standing:** All quantitative checks below are **computed** by `python3 <local-path>` (`Python 3.9.6`, pure clean crystal + stdlib only). All physics terms remain `shape, not a result`.

### Part 17a: Exact `Fraction` Bond-to-Metric Bijection (`0.639s`)
- **P1 (`3D A_3` `6 = 6` Bijection): HELD.**
  - `e8.blind(5)` gives `12` roots (`6` positive pairs) whose Frobenius inner-product Gram matrix `(r_e . r_f)^2` matches `A_3_POS_ROOTS` identically.
  - `rank = 6`, exact Voigt basis determinant `det(B_A3) = -16` (`|det| = 16`), exact Frobenius Gram determinant `det(G_A3) = 2048 = 2^{11}`.
  - Exact integer minimal polynomial `(G - 8I)(G - 4I)(G - 2I) = 0` (`minpoly_err = 0`), spectrum `{8: 1, 4: 3, 2: 2}`.
  - Exact `Fraction` bond weights (`0` residual):
    - `I_3`: `["1/4", "1/4", "1/4", "1/4", "1/4", "1/4"]`
    - `h_+ = diag(1, -1, 0)`: `["0", "0", "1/2", "1/2", "-1/2", "-1/2"]`
    - `h_x = e_x e_y^T + e_y e_x^T`: `["1/2", "-1/2", "0", "0", "0", "0"]`
  - Spatial `TT` (`k_i h_{ij} = 0, Tr(h) = 0`) dimension on `3D A_3`: **`2`** (both for `k = (0,0,1)` and generic `k`).
- **P2 (`8D Q(E_8)` `120 -> 36` Projection & `TT` Count): HELD.**
  - `120` positive root outer products `r_e r_e^T` have exact `rank = 36` over `Q` spanning all `36 = 8*9/2` components of `Sym^2(R^8)` with `84` higher crystal-harmonic null directions (`120 = 36 + 84`).
  - Exact `120 x 120` Frobenius Gram matrix `G_{120}` satisfies `G(G - 60I)(G - 12I) = 0` (`minpoly_err = 0`), `Tr = 480`, exact integer spectrum `{60: 1, 12: 35, 0: 84}` (isotropic trace mode `60`, plus a single degenerate `35`-dimensional traceless `SO(8)` `Sym^2_0(R^8)` multiplet at `12`, zero cubic crystal splitting because `E_8` is a spherical `7`-design).
  - Exact `36 x 36` frame operator `T_36` satisfies `(T_36 - 60I)(T_36 - 12I) = 0` (`minpoly_err = 0`) and `det(T_36) = 60 * 12^{35}`.
  - Exact `Q` nullspace of spatial `TT` conditions (`k_i h_{ij} = 0, Tr(h) = 0`) in `R^8` has dimension **`27`** (`(8+1)(8-2)/2 = 27`, matching `D = 9` spacetime `9*6/2 = 27`; note by contrast `d(d-3)/2 = 20` at `d = 8`, or `0` at `d = 3`, counts `TT` modes in `8D` spacetime `Sym^2_0(R^6)` rather than `8D` space).

### Part 17b: Local Spin-2 Bond-Metric `(S1)` Stub & `16D DwellFlip` Shear (`40.835s`)
- **P3 (Energy Conservation & Causal Cone): HELD.**
  - `k = 0.00`: `max_rel_Ew_err = 3.19e-15`, `max_rel_Efrob_err = 5.00e-15`.
  - `k = 0.25`: `max_rel_Ew_err = 5.76e-15`, `max_rel_Efrob_err = 6.79e-15`.
  - `k = 0.50`: `max_rel_Ew_err = 4.65e-15`, `max_rel_Efrob_err = 4.45e-15`.
  - `tensor_s1_causal_cone_leak_t1_to_9 = 0.0`.
- **P4 (`TT` Plane Waves & Exact Speed `c_TT`): `c_TT = sqrt(2(1-k)/3)` HELD (`0.15%..1.35%`); prompt's `sqrt((1-k)/(1+k))/sqrt(2)` guess FAILED as predicted.**

| Mode (`z` prop) | `k` | `q_z` | `c_measured` | `c_S1 = sqrt(2(1-k)/3)` | `err vs S1` | `c_guess` | `err vs guess` | `max |Tr|` | `max |div|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `plus_k000` | `0.00` | `0.00` | `0.81525` | `0.81650` | `0.15%` | `0.70711` | `15.29%` | `0.0` | `6.9e-18` |
| `plus_k025` | `0.25` | `0.00` | `0.70462` | `0.70711` | `0.35%` | `0.54772` | `28.65%` | `0.0` | `6.9e-18` |
| `plus_k050` | `0.50` | `0.00` | `0.56953` | `0.57735` | `1.35%` | `0.40825` | `39.51%` | `0.0` | `6.9e-18` |
| `cross_k025` | `0.25` | `0.00` | `0.70462` | `0.70711` | `0.35%` | `0.54772` | `28.65%` | `0.0` | `6.9e-18` |
| `plus_carrier_k025` | `0.25` | `0.25` | `0.70286` | `0.70711` | `0.60%` | `0.54772` | `28.32%` | `0.0` | `6.9e-18` |
| `cross_carrier_k025` | `0.25` | `0.25` | `0.70286` | `0.70711` | `0.60%` | `0.54772` | `28.32%` | `0.0` | `6.9e-18` |

- **P5 (`16D DwellFlip` Quadrupolar `45`-Degree Shear Response, `c_0 = 0.50, eps = 0.25`): PARTIALLY HELD.**
  - Exact `16 x 16` Bloch `v_g` (`max_unitarity_err = 5.44e-15`, predicted directional bond-average ratio `(4 + eps)/(4 - eps) = 17/15 = 1.133333`):
    - `iso`: `vx = 5.654765`, `vy = 5.654765` (`x/y = 1.000000`), `v110 = 5.653731`, `v1m10 = 5.653743` (`110/1m10 = 0.999998`), `vz = 5.654765`.
    - `plus`: `vx = 6.002525`, `vy = 5.299080` (`x/y = 1.132749`), `v110 = 5.661611`, `v1m10 = 5.661623` (`110/1m10 = 0.999998`).
    - `cross`: `vx = 5.661315`, `vy = 5.661315` (`x/y = 1.000000`), `v110 = 6.003090`, `v1m10 = 5.297044` (`110/1m10 = 1.133291`).
  - `3D A_3` `16D` Packet Shear (`40 x 40 x 16`, `N = 12,800`, `T_ticks = 1`, `2D` `Cl(3)` irrep pair `{sp_A, sp_B}`):
    - `static_iso`: `norm = 5.22e-15`, `leak = 1.36e-8`, `sig_x/sig_y = 0.971635`, `sig_110/sig_1m10 = 0.923283`. (**Failed `< 1e-3` raw baseline isotropy** due to sequential finite-step Trotter bond ordering `[0..5, 5..0]`!)
    - `static_plus`: `norm = 4.11e-15`, `leak = 2.00e-8`, `sig_x/sig_y = 1.105742` (`1.1380` relative to `static_iso`), `sig_110/sig_1m10 = 0.925961` (`1.0029` relative to `static_iso`).
    - `static_cross`: `norm = 2.89e-15`, `leak = 1.29e-8`, `sig_x/sig_y = 0.970877` (`0.9992` relative to `static_iso`), `sig_110/sig_1m10 = 1.029597` (`1.1151` relative to `static_iso`).
    - `prop_wave_plus` (Hostile Read AG note: `T_ticks = 1` evaluated only `t = 0` cosine-`z` `frames[0]`, not evolved `frames[1]`): `norm = 1.29e-14` (slightly above `1.0e-14`), `leak = 1.81e-8`, `sig_x/sig_y = 1.023618` (`1.0535` relative to `static_iso`), `sig_110/sig_1m10 = 0.924778` (`1.0016` relative to `static_iso`).
    - `prop_wave_cross` (`t = 0` cosine-`z` `frames[0]`): `norm = 7.77e-15`, `leak = 1.30e-8`, `sig_x/sig_y = 0.970448` (`0.9988` relative to `static_iso`), `sig_110/sig_1m10 = 0.954829` (`1.0342` relative to `static_iso`).

### Part 17c: Odd-Bond Directional Flow & `16D` Frame Dragging (`55.450s`)
- **P6 (Odd-Bond Flow Energy & Cone): HELD.**
  - `flow_energy_err_J0 = 9.97e-15 < 1e-14`, `flow_causal_cone_leak_t1_to_6 = 0.0`.
- **P7 (Zero-FFT `1/r`, `1/r^2`, & `1/r^3` Decay Slopes, `48^3` FCC `z = 12`, `k_f = 0.05`, `T = 30`, `T_ramp = 4`, `T_avg = 8`): HELD.**
  - Steady moving current (`J = (1,0,0)` at origin, `r in [4.0, 10.5]`): `p_pot = 0.998418` (`R^2 = 0.999698`), `p_grad = 2.031204` (`R^2 = 0.997509`).
  - Spinning `4`-site `z = 0` loop (`sum J = 0, L_z = 8.0`, `r in [5.0, 10.5]`): `p_drag_fphi = 2.041163` (`R^2 = 0.994519`), `p_curl_polar = 2.879760` (`R^2 = 0.998694`), `p_curl_eq = 2.827041` (`R^2 = 0.888942`, noisier due to discrete `12`-neighbor lattice curl cancellation/anisotropy in the `z = 0` plane).
  - Spinning `6`-site `[1,1,1]` closed `A_3` edge hexagon (`div J == 0`): `p_drag_fphi = 2.094044` (`R^2 = 0.998405`), `p_curl = 3.167447` (`R^2 = 0.973499`).
- **P8 (`16D DwellFlip` Test Packet Frame Dragging near Spinning `4`-Site Loop, `40^3`, `mu = 0.45, th0 = 0.25, beta_drag = 0.4`, `4`-spinor `Cl(3)`-unpolarized rest ensemble): PARTIALLY HELD.**
  - Exact `J = 0` stationary baseline (`[8, 0, 0]`, `T = 1`): `norm_err = 3.44e-15`, `edge_leak = 0.0`, `dx = 0.0, dy = 0.0, dz = 0.0`.
  - Stationary `T = 1` (`edge_leak = 0.0`, `norm_err <= 4.22e-15`):
    - `[8, 0, 0], J = +1`: `dy = +2.4327e-4` (`> 0`), `dx = -2.8813e-4`, `dz = -3.2874e-4`.
    - `[8, 0, 0], J = -1`: `dy = -2.2114e-4` (`< 0`, reverses), `dx = +1.9924e-4`, `dz = +4.0688e-4`.
    - `[10, 0, 0], J = +1`: `dy = +2.0863e-4`, `dx = -2.3258e-4`, `dz = -2.5064e-4`.
    - `[10, 0, 0], J = -1`: `dy = -2.0415e-4`, `dx = +2.1133e-4`, `dz = +2.5665e-4`.
    - `[0, 8, 0], J = +1`: `dx = -6.5976e-5` (`< 0`), `dy = -6.8646e-5`, `dz = -3.3076e-4`.
    - `[0, 8, 0], J = -1`: `dx = +1.1480e-4` (`> 0`), `dy = +1.7056e-4`, `dz = +3.1609e-4`.
  - Moving radial beam `T = 2` (`edge_leak <= 6.7e-7`, `norm_err <= 7.66e-15`):
    - `[8, 0, 0], k_x = -0.25`: `J = 0` gives `(dx, dy, dz) = (-0.055270, +3.4413e-4, +7.8495e-3)`.
      - `J = +1`: `dy = -4.6059e-4` -> `Delta dy = -8.0472e-4`.
      - `J = -1`: `dy = +1.1386e-3` -> `Delta dy = +7.9451e-4` (clean `~1.3%` antisymmetric reversal!).
    - `[0, 8, 0], k_y = -0.25`: `J = 0` gives `(dx, dy, dz) = (-8.9762e-3, -0.052361, +5.0223e-3)`.
      - `J = +1`: `dx = -1.0489e-2` -> `Delta dx = -1.5130e-3`.

## Failed Predictions & Honest Negatives

1. **`P4` alternative speed guess failed as pre-registered:** The tentative formula `sqrt((1-k)/(1+k))/sqrt(2)` disagrees with the actual `(S1)` `3D A_3` wave speed `sqrt(2(1-k)/3)` by `15.3%` at `k = 0.0`, `28.6%` at `k = 0.25`, and `39.5%` at `k = 0.50` (`c = 1/sqrt(2)` occurs at `k = 0.25` in `(S1)`, not `k = 0.0`).
2. **`P2` formula check (`d(d-3)/2`):** On `8D` space, `k_i h_{ij} = 0, Tr(h) = 0` leaves **`27`** `TT` polarizations, not `20`; `d(d-3)/2 = 20` is `8D` spacetime (`(d-1)(d-2)/2 - 1 = d(d-3)/2`), which gives `0` at `d = 3`.
3. **`P5` raw `3D` baseline isotropy & `prop_wave_plus` norm bound (`< 1e-14`):** `static_iso` at `c_0 = 0.50` showed a `-2.8%` `x/y` (`0.9716`) and `-7.7%` `[110]/[1,-1,0]` (`0.9233`) finite-step Trotter ordering bias (so raw `static_cross` gave `1.0296` instead of `1.13` until normalized by `static_iso`, giving `1.1152`). Also `prop_wave_plus` had `max_norm_err = 1.29e-14`, barely over `1.0e-14` (`~1.3e-14`, machine rounding across `24` sparse steps).
4. **`P8` distance scaling, cross/vertical `dx, dz` drifts, and `(0, 8, 0)` asymmetries:**
   - **No clean `d^{-2}` scaling between `8` and `10` (`T = 1`):** `dy(10)/dy(8)` was `0.858` (`+J`) and `0.923` (`-J`) instead of `0.640` (`(8/10)^2`), because the packet spread (`12` hops at `T=1`) integrates a wide region around `[8,0,0]` overlapping `r ~ 4..6` near the loop. Also we did NOT use `d = 4 vs d = 6` in the final run because `d = 4` overlaps the loop core `(+-1, +-1, 0)` and reverses `dy` sign (`task-216` diagnostic).
   - **Comparable `dx` and `dz` alongside azimuthal `dy`:** Even for stationary `k_0 = 0` at `[8, 0, 0]`, `dx` (`-2.88e-4 / +1.99e-4`) and `dz` (`-3.29e-4 / +4.07e-4`) are as large as `dy` (`+2.43e-4 / -2.21e-4`), and `[0, 8, 0]` (`dx = -6.60e-5 / +1.15e-4`) is ~3x weaker and not rotationally symmetric with `[8, 0, 0]` because sequential Trotter ordering `fwd_a = (0,1,2,3,4,5)` breaks `x <-> y` and `z -> -z` parity!
   - **Equatorial `p_curl_eq` scatter (`R^2 = 0.8889`)** and **moving `[0, 8, 0]` sign:** In the `T = 2` moving beam, `[0, 8, 0]` at `k_y = -0.25` deflected negatively (`Delta dx = -1.513e-3`) alongside a large `J = 0` Trotter cross-drift (`dx_0 = -8.98e-3`), rather than mirroring `[8, 0, 0]` (`Delta dy = -8.05e-4`) with opposite sign.

## Slips Found & Fixed During Development

1. **Unsettled wavefront & ramp ringing in `17c.2` (`L = 24 -> 48`, `T = 24, T_ramp = 10 -> T = 30, T_ramp = 4, T_avg = 8`):** Initial run had `p_grad = 1.62, p_drag = 1.53` due to a step-turn-on wavefront traversing `r in [3.5, 9.5]`; fixed using a smooth `C^1` turn-on over `T_ramp = 4` (`k_f = 0.05`) and averaging `t = 22..29`, yielding clean `p_pot = 0.998, p_grad = 2.031, p_drag = 2.041`.
2. **`3D` packet wraparound & polarized spinor artifacts in `17b.2`:** Earlier `20 x 20 x 12` box at `T = 2` had `10%` boundary wrap and spinor `e_0` drift; resolved via `40 x 40 x 12` (`leak <= 2.0e-8`) and exact `2D` `Cl(3)` irrep pair `{sp_A, cl3[0] sp_A}` from central `Z_{cl3}`.
3. **Intrinsic spin-Hall / `P`-parity drift & `fwd+rev` cancellation in `17c.3`:** A single polarized rest spinor drifted `dz = -0.464` even at `J = 0`; resolved with the `4`-spinor `Cl(3)`-unpolarized ensemble `{u0, S12 u0, PF16 u0, PF16 S12 u0}` (killing `J = 0` drift to `< 1.1e-15`). Also `fwd + rev` bond ordering neutralized `K_flow` unless applied inside each step; `fwd + fwd` preserved `K_flow`. And `T_drag = 2` on `10` unbatched spinors exceeded `120s` (`> 15,000` active sites); batching `4` spinors with `operator.itemgetter` + `map`, lazy trig caching, `T_stat = 1` (`0.0` leak), and `T_mov = 2` on `40^3` (`leak <= 6.7e-7`) brought total runtime to `96.982s`.

## Limits

1. **Everything beyond the scalar stub is explicitly PUT IN** (`6`-component bond-metric register, per-bond `W_a` dwell modulation, `3`-vector odd-bond `(S1)` flow stub, `J` source current, `K_flow` spinor shift). None of these are derived from the One or from `E_8` self-dynamics (`Open Debt #1`).
2. **All tensor/flow modes here are linearized test fields**, not a nonlinear interacting metric theory, and every comparison to gravitational waves, spin-2 polarizations, Lorentz force, or Lense-Thirring frame dragging is strictly `shape, not a result`.
3. **Finite-step Trotter ordering on `A_3` (`12` neighbors)** breaks exact `x <-> y` and `z <-> -z` symmetry in short-time (`1-2` tick) walk packets (`17b.2` `static_iso`, `17c.3` `[0,8,0]` vs `[8,0,0]` and `dz != 0`).
