# Trial #27 (Wave 28D / Phase 2I-3E Unified Bridge, sims/run1599): Pre-Registered Lab Notes

**Pre-registration date:** 2026-11-29 (written BEFORE creating or running `sims/run1599/run.py`)
**Clean-crystal status:** 100% pure clean crystal only (`tower/`, `sims/run1589/1592/1595/1596/1597`). Zero imports or borrowing from old-map files (`Physics/Bridge/`, `Dynamics/`, `Statics/`, `Einstein/`, `Charge/`, `MAP-old.md`, `rebase.jsonl`). Zero comparisons with measured physical constants.

**Open Debt #1 (`One -> E_8`) notice:** The crystal assumes `E_8` (slab 6, `240` roots) at the start of the `E_8 -> E_9 -> E_{10} -> E_{11} -> E_{12}` Kac-Moody climb (`tower/e8.py` -> `tower/stack.py`); the forcing step `One -> E_8` itself remains open debt and is not proved here.

**Physics-label discipline (`shape, not a result`):** Every physics word in these notes (`gravity`, `Weyl`, `spin-2`, `orbit`, `periapsis`, `Zitterbewegung`, `weak isospin`, `SU(2)_L`, `gauge`, `plaquette`, `holonomy`, `chirality`, `ghost`, `WEP`, `energy`, `momentum`) labels a discrete lattice or Kac-Moody representation shape (`shape, not a result`), never a derived physical measurement or continuum Einstein proof.

---

## Searched First

1. `python3 scripts/registry.py find "staggered" "duality" "Zitterbewegung" "SU(2)_L" "tau"` -> returned `0` records (`registry/results/` clean-crystal ledger has no prior trial unifying all four).
2. `python3 scripts/seen.py "E_12" "A_3" "DwellFlip"` -> returned `31` matching records/paths (`MAP.md`, `notes/BOXES.md`, `registry/results/crystal.jsonl` including `CRY-393..410`, and clean-crystal runs `sims/run1585`, `1587`, `1589`, `1590`, `1591`, `1596`, `1597`).
3. Checked prior trials directly relevant to Trial #27:
   - Trial #23 (`CRY-409`, Read AO, `sims/run1595/run.py`): `23a.1` unwrapped orbits used asymmetric `seq12` and constant-spinor initialization (`~18%` `-E` backward Zitterbewegung mode), causing `g = 0` radial breathing (`8.0 -> 9.05 -> 8.54 -> 9.44 -> 9.30`) and `R_grav > R_free` inversions; `23b.1` found `FixA` (`o0..o3`) gives `1.00010` raw isotropy.
   - Trial #24 (`CRY-407`, Read AM, `sims/run1596/run.py`): centered FCC `curl_{A3}` on `3D A_3` had a zone-boundary zero at `X = (pi, 0, 0)`, causing point-source driven `(E, B, v)` to alternate sign `[-83.6, +62.8, -11.3, +2.37]` (`p = 3.877`).
   - Trial #25 (`CRY-410`, `sims/run1597/run.py`): computed `E_{12}` `l = 1..3` irreps (`1,300,532` states at `l = 3`), `s_9 = -1` temporal ghost signs at `l = 1`, and `32D -> 8D` universal gravity + U(1) phase vs pure `DwellFlip`.

---

## Explicit Put-In Ledger

### Part 27a: Staggered & Wilson-Stabilized `3D A_3` `(E_{ij}, B_{ij}, V_i, W_{e,ij})` First-Order Duality (Zero FFT)
- **Clean-crystal structure:** `3D A_3` FCC spatial lattice (`12` root neighbors `+-r_e`), `5D` traceless symmetric spin-2 `(E_{ij}, B_{ij})` representations, constraint `V_i = div(E)_i`.
- **Put in by hand:**
  - Comparison of `4` discrete first-order derivative stencils (`centered_FCC`, `BCC_8nbr`, `TET_4nbr` FCC-to-dual-tetrahedral staggered, `A3_pos_fwd`) plus minimal `A_3` link `Wilson` auxiliary field `W_e` (`6` positive `A_3` link differences coupled via `sqrt(eps_w/2)`).
  - Symplectic leapfrog step (`dt = 0.25`) for vacuum `+` and `x` `TT` wave packets; damped first-order local relaxation (`dt = 0.22..0.25`, light damping `g_B` or `g_E`, zero damping on `V` so zero Yukawa screening) driven by an explicit point density `rho = delta_0` (`S_V = D(rho)`) and an explicit `4`-site equatorial current loop (`J_x, J_y` on `(h+-1, h+-1, h)`, `S_E = sym_grad_tl(J)`).

### Part 27b: Positive-Energy (`+E(k)`) `C_4`-Symmetrized `16D -> 8D` Orbits (`ZERO exp(-i m Phi)`, Zero FFT)
- **Clean-crystal structure:** Exact `16D -> 8D` invariant Clifford-walk block (`M_8`, `G_unit`, `Gd_8` from `sims/run1595/run.py`) on `3D A_3` FCC, plus `C_4`+`z`-symmetric `48`-bond palindromic `FixA` sequence (`o0 + o1 + o2 + o3`) partitioned into `3`-bond sub-ticks `s3` (`16` ticks = `1` full `C_4` cycle; every `4` ticks completes an exact `12`-bond palindrome `o_r`) with `c_0 = 0.18, mu_0 = 0.22`.
- **Put in by hand:**
  - Exact `+E(k)` eigenspace projection `Pi_+(k)` computed at every lattice momentum `k` in a smooth 3D Gaussian packet (`sig_k = 0.44, sig_kz = 0.28`) centered at `(x_0, y_0, z_0) = (5.0, -3.5, 0.0)` on a `34 x 34 x 24` box (`N = 13,872`), choosing three tangential momentum modes `nky = 1` (`sub_circular`), `nky = 2` (`near_circular`), `nky = 4` (`escape`).
  - Central `(S1)` scalar mass-dwell well `mu(x) = max(0.01, mu_0 * (1 - g_m / sqrt(r^2 + 2.0)))` with `g_m = 6.8` (pure `U_0(mu(x)/2)` modulation; zero `exp(-i m Phi)` phase put in). Exact algebraic fusion of interior `Um(x) D(+-th) Um(x)` layers verified to `< 1e-14` against full `U_fixA` Bloch matrices.

### Part 27c: Non-Abelian `E_8` `SU(2)_L` Weak Holonomy & `E_{12}` `l = 3` `tau` Ghost Audit
- **Clean-crystal structure:** Copy `C_1` (`(1, 0, 0)` in `tower/standard_model.py`, `16` roots in `e8.ROOTS`), `alpha_2 = e8.node(1)` raising/lowering ladders (`tower/e8.py`), `charges.weak` (`T_{3L}`), `charges.hyper_A` (`Y`), `32D -> 8D` `E_{10}` `DwellFlip` block (`sims/run1597/run.py`), and `E_{12}` Kac-Moody Cartan matrix and exact level `l = 3` (`n_9 = 3`) Peterson irreps (`1,300,532` states).
- **Put in by hand:**
  - External non-Abelian `SU(2)_L` gauge fields `W_{x,e}^a` (`W_x^1, W_y^2` constant/profile with `W^3 == 0`) on `3`-step `A_3` triangles and `4`-step squares via link unitary `U = exp(-i g W . dr^a T^a)`; temporal `W_0^3` and `W_0^1` profiles in `1D` `Nx = 160` simultaneous `16`-species evolution alongside `(S1)` static `(h_{00}, h_{sp})` gravity (`DwellFlip` only, zero `exp(-i m Phi)`).
  - Standard `SL(2, R)` Chevalley-Weyl involution sign choice `s_9 = +1` vs `s_9 = -1` (`tau(e_9) = s_9 f_9`) evaluated across `A_2 = {11, 12}` spatial/temporal weights (`n_{10} = 0..3`) of all `l = 3` irreps.

---

## Pre-Registered Falsifiable Predictions (`P1..P6`)

1. **P1 (Part 27a BZ Zeros & Vacuum Symplectic Conservation):**
   - On a `16^3` FCC Brillouin zone scan and high-symmetry points `(Gamma, X, W, L, K)`: `centered_FCC` has `>= 50` nonzero-`k` zero modes (`0.000` at `X, W, L`), `TET_4nbr` eliminates `X` and `L` zeros (`min eig >= 2.0`) leaving only `12` `W`-point zeros, `BCC_8nbr` has `(pi, pi, 0)` line zero and maps out of FCC, `A3_pos_fwd` has `0` zeros but breaks `x <-> -x` symmetry, and BOTH `TET_4nbr + Wilson(0.25)` and `centered + Wilson(0.25)` achieve **`0` nonzero-`k` zeros across the entire FCC BZ**.
   - First-order `(E, B, V, W)` symplectic leapfrog (`Centered + Wilson`, `eps_w = 0.35`, `dt = 0.25`, `L = 24`) conserves discrete symplectic energy to `< 1e-13`, preserves `max|Tr(E)| < 1e-13`, and gives identical `+` and `x` `TT` wave propagation speeds to `< 1e-4`.

2. **P2 (Part 27a Zero-FFT Static Point-Mass Weyl `E_{ij}` & Spinning-Loop `B_{ij}`):**
   - Point-source driven (`rho = delta_0`) `Centered + Wilson(0.35)` (`L = 26`, zero FFT) cures Trial #24's sign flip completely: `E_{xx}(x)` keeps **uniform negative sign** across `x = 2..10`, satisfies exact `E_{xx} / E_{yy} == -2.000` (`err < 1e-10`), and yields power-law slope **`p = 3.00 +- 0.20` with `R^2 > 0.99`** across `r = 4..10`.
   - Spinning `4`-site equatorial loop (`J_x, J_y` on `(h+-1, h+-1, h)`, zero FFT) drives magnetic Weyl `B_{zz}(z)` with **uniform negative sign** along `z = 4..10`, exact `B_{zz}/B_{xx} == -2.000` (`err < 1e-10`), and power-law slope **`p in [3.2, 4.1]` with `R^2 > 0.99`** (steepening toward the exact `k`-space dipole-gradient `~1/r^4` behavior).

3. **P3 (Part 27b `+E(k)` Zitterbewegung-Free Free Flight):**
   - The `8D` `+E(k)` projected Gaussian packet (`c_0 = 0.18, mu_0 = 0.22`, `sig_k = 0.44, sig_kz = 0.28`) satisfies `||Pi_- psi||^2 / ||psi||^2 < 1e-26` at initialization.
   - At `g_m = 0` over `T = 24` ticks (`s3`, `72` bonds on `34 x 34 x 24`), free flight travels monotonically in `+y` with zero radial ZB breathing (`|x(t) - x(0)| < 0.25`, `|z(t)| < 0.08`, norm error `< 1e-12`, boundary leak `< 0.025`).

4. **P4 (Part 27b `(S1)` Orbits Across `3` Velocities Without `exp(-i m Phi)`):**
   - Under `g_m = 6.8` central `mu(x)` dwell well (`ZERO exp(-i m Phi)`):
     - `sub_circular` (`nky = 1`) falls strictly inside `R_0` (`R_grav(24) < R_0 - 2.0`), with `R_grav(t) < R_free_sub(t)` and `phi_grav(t) > phi_free_sub(t)` at every logged tick `t > 0`.
     - `near_circular` (`nky = 2`) executes a bound inward-curved turning arc (`R_grav(t) < R_0` at all `t > 0`, `R_grav(t) < R_free_near(t)` and `phi_grav(t) > phi_free_near(t)` at every logged tick `t > 0`, norm error `< 1e-12`).
     - `escape` (`nky = 4`) passes periapsis (`min R < R_0`) and turns outward (`R(24) > min R`), keeping `R_grav(t) < R_free_esc(t)` and `phi_grav(t) > phi_free_esc(t)` at every logged tick `t > 0`.

5. **P5 (Part 27c Non-Abelian `E_8` `SU(2)_L` Holonomy & `16`-Species Dynamics):**
   - Exact `16 x 16` `(T^1, T^2, T^3)` from `e8.node(1)` on `C_1` satisfy `[T^a, T^b] = i eps^{abc} T^c` (`< 1e-15`), `[T^a, h_Y] == 0` (`< 1e-15`), `T^a |RH> == 0` on all `8` right-handed roots (`0.0`).
   - `3`-step `A_3` triangles and `4`-step squares with `W_x^1, W_y^2 != 0` and `W^3 == 0` stay unitary (`< 1e-14`), match `RH == I_8` (`0.0`), and generate pure `T^3` curvature matching analytical `-Area * g W_1^1 W_2^2` to `< 1e-9` at `g = 1e-4`.
   - Simultaneous `32D -> 8D` evolution of all `16` roots gives `WEP spread == 0.0` under pure gravity (`ZERO exp(-i m Phi)`), symmetric `T_{3L}` splitting (`+-`) on the `8` LH states vs `0.0` shift on all `8` RH singlets under `W_0^3`, and exact unitary `u_L <-> d_L` / `nu_L <-> e_L` flavor oscillation (`P_up + P_down = 1.0`, err `< 1e-14`) vs `0.0` oscillation on all `8` RH singlets under `W_0^1`.

6. **P6 (Part 27c `E_{12}` `l = 3` `tau` Ghost Audit):**
   - Across all `1,300,532` states at `E_{12}` `l = 3` (`n_9 = 3`), flipping `s_9 = +1 -> s_9 = -1` reverses every state's `tau` sign. Under `A_2 = {11, 12}` spatial/temporal weights, `(147250, 4bar)` (`605,492` states total across `126 + 126bar`) splits into `3` spatial `[1, 0]` components (`n_{10} = 2`, `454,119` states) and `1` temporal `[0, 0]` component (`n_{10} = 3`, `151,373` states); `s_9 = -1` assigns `-1` to the `3` `n_{10}=2` (`3`-form `C_{0ij}`) components and `+1` to the `1` `n_{10}=3` (`C_{123}`) component, consistent with `(-1)^{#(0-indices)}` across `l = 0..3` as a `3`-form (`Lambda^3(4)`), while dualizing `4bar` to a `1`-form `\tilde{A}_i` would invert its spatial sign relative to `l = 1` `(248, 4)`.

---

## Results (`sims/run1599/results.json`, `230.55s` total)

Every number below was computed directly by `python3 -u sims/run1599/run.py` (`exit code 0`) and read from `sims/run1599/results.json`. Every physics label remains **`shape, not a result`**.

### Part 27a (`125.34s`): `3D A_3` `(E_{ij}, B_{ij}, V_i, W_{e,ij})` First-Order Duality (`ZERO FFT`)

1. **FCC Brillouin-zone `5 x 5` `eig(Curl^H Curl + Div^H Div + Wilson)` scan (`16^3` grid + high-symmetry points; note `Curl^H Curl` alone always has a longitudinal scalar zero at every `k`):**
   - `centered_FCC` (`Trial #24` baseline): `59` nonzero-`k` zeros; `Gamma=0.0, X=0.0, W=0.0, L=0.0, K=0.057191, (pi,pi,0)=0.0`.
   - `BCC_8nbr` (FCC to dual `Z^3` half-shifts): `0` interior FCC BZ zeros, `X=2.666667, W=1.333333, L=1.0, K=0.666667`, but **`(pi,pi,0) = 0.0`** and leaves the FCC site set (`Z^3` vs FCC).
   - `TET_4nbr` (FCC to dual tetrahedral `4`-neighbor staggered): `12` zeros; cures `X=2.666667` and `L=2.0`, leaving only `W=0.0` zeros (`K=0.363137, (pi,pi,0)=2.666667`).
   - `A3_pos_fwd` (`6` positive edges): `0` zeros (`X=2.666667, W=1.666667, L=2.0, K=1.638071, (pi,pi,0)=1.333333`), but breaks inversion `x <-> -x` symmetry (giving adjoint `curl_K(grad_tl(K_d)) != 0` mixing).
   - `TET_4nbr + Wilson(0.25)`: `0` zeros (`X=3.666667, W=1.0, L=2.75, K=1.34169, (pi,pi,0)=3.666667`), has `T_d` cubic `O(k_y k_z)` parity asymmetry.
   - `centered + Wilson(0.25)`: **`0` zeros** (`X=1.0, W=1.0, L=0.75, K=1.035744, (pi,pi,0)=1.0`); `centered_FCC` preserves exact `curl(grad_tl(D(phi))) == 0` for scalar-gradient `V = D(phi)` (failing for general `V`, `max = 0.2345`), while `W_e` shifts all `5` eigenvalues at `O(k^2)`.
2. **Vacuum `TT` symplectic wave propagation (`L = 24`, `Centered + Wilson`, `eps_w = 0.35`, `dt = 0.25`):**
   - Both `+` and `x` polarizations match identically: `symplectic_H_err = 4.243575e-15`, `max_trace = 0.0`, `c_meas = 0.81670`, `edge_energy = 4.659074e-11` (`0` wrap leak past causal cone to `O(1e-11)` floating tail from smooth Gaussian). Read AT disclosure: `36` auxiliary `W_e` fields carry `37.1%` of wave energy and shift `c(k->0)` from `1.0` to `sqrt(1 + 2 * 0.35) = 1.30384`.
3. **Zero-FFT driven static point-mass Weyl (`L = 28`, `h_s = 14`, `rho = delta_0`, `r_x = [2, 4, 6, 8, 10]`):**
   - `no-W (Trial #24 baseline, eps_w=0.0, 120 steps, dt=0.25)`: `E_xx = [-0.1626459, -0.0400028, -0.0107692, -0.030661, -0.0084815]`; suffers severe checkerboard spike at `x=8` (`slope_4_10 = 1.1957, R^2 = 0.383435`).
   - `Centered + Wilson (eps_w=0.35, 120 steps, dt=0.25, t=30.0, pre-registered)`: `E_xx = [-0.1353918, -0.0197911, -0.0068403, -0.0016741, -0.0006057]`, uniform negative sign on-axis, monotonic decay, on-axis `E_xx / E_yy = [-2.0]*5` (on-axis `y <-> z` symmetry tautology only), `max_trace = 8.33e-17`, **`slope_4_10 = 3.838 (R^2 = 0.978301)`**, `slope_2_10 = 3.2951 (R^2 = 0.980522)` (under-relaxed at `r = 8, 10` at `t = 30.0`).
   - `Centered + Wilson follow-up (eps_w=0.30, 160 steps, dt=0.28, t=44.8, post-pre-registration)`: `E_xx = [-0.1342907, -0.0271089, -0.0110321, -0.0037492, -0.0015543]`, uniform negative sign on-axis, on-axis `E_xx / E_yy = [-2.0]*5`, `max_trace = 1.25e-16`, **`slope_4_10 = 3.1223 (R^2 = 0.980248)`** (enters `[2.80, 3.20]` `1/r^3` band; `R^2 < 0.99` due to `L = 28` periodic image effects near `r = 10` vs half-box `14`). Read AT disclosures: `run_static_e` includes `0.08 * grad(div E - S_V)` parabolic damping leaving `9.43%` residual `||div E - S_V||/||S_V||` at `t = 44.8`, and **off-axis along `(d, d, 0)` (`d = 2..7`)** `E_tt1, E_tt2` alternate sign with `E_rr / E_tt1` in `-12.83..+8.35`.
4. **Zero-FFT spinning `4`-site equatorial current loop (`L = 28`, `125` steps, `dt = 0.22`, `eps_w = 0.25`):**
   - `B_zz(4, 6, 8, 10) = [-0.0072974, -0.0022354, -0.0008161, -0.000323]`, uniform negative sign, on-axis `B_zz / B_xx = [-2.0]*4`, **`slope(4..10) = 3.3760 (R^2 = 0.993823)`**, **`slope(6..10) = 3.7738 (R^2 = 0.997624)`** (steepening cleanly toward dipole-gradient `1/r^4` shape).

### Part 27b (`97.57s`): `+E(k)` `C_4`-Symmetrized `16D -> 8D` Orbits (`ZERO exp(-i m Phi)`)

- Exact `Bloch vs Lattice` `4`-tick `o_0` check: max error `1.418406e-15`.
- Initial `-E(k)` contamination (`||Pi_- psi||^2 / ||psi||^2`): `4.70e-31` (`sub_circular`), `4.88e-31` (`near_circular`), `5.30e-31` (`escape`).
- Trajectories on `34 x 34 x 24` (`(x_0, y_0, z_0) ~ (5.03, -3.50, -0.004)`, `R_0 ~ 6.12..6.13`, `phi_0 ~ -34.8 deg`):
  - **`sub_circular` (`ky0 = 0.1848`):**
    - `free` (`g_m=0`): `t=0: R=6.125, phi=-34.8, z=-0.003, lk=2.4e-4` -> `t=8: 5.623 (-25.8)` -> `t=16: 5.267 (-16.2)` -> `t=24: R=4.766, phi=-6.9, z=-0.067, lk=3.62e-2` (`|x(24)-x(0)| = 0.298`, `norm_err = 9.68e-14`).
    - `grav` (`g_m=6.8`): `t=4: R=5.603 (dR=-0.235, dphi=-0.026)` -> `t=8: 5.078 (-0.545, -0.465)` -> `t=12: 4.612 (-0.793, +1.739)` -> `t=16: 3.976 (-1.291, +4.307)` -> `t=20: 3.242 (-1.824, +11.393)` -> `t=24: R=2.560, phi=+17.39, z=-0.261, lk=0.107` (`dR=-2.207, dphi=+24.28 deg`, `norm_err = 9.39e-14`).
  - **`near_circular` (`ky0 = 0.369599`):**
    - `free` (`g_m=0`): `t=0: R=6.132, phi=-34.7, z=-0.004, lk=1.9e-4` -> `t=8: 5.348 (-17.2)` -> `t=16: 5.137 (+2.1)` -> `t=24: R=5.228, phi=+20.0, z=-0.037, lk=2.61e-2` (`|x(24)-x(0)| = 0.126`, `norm_err = 8.26e-14`).
    - `grav` (`g_m=6.8`): `t=4: R=5.339 (dR=-0.293, dphi=+0.812)` -> `t=8: 4.792 (-0.556, +2.747)` -> `t=12: 4.499 (-0.595, +7.842)` -> `t=16: 4.318 (-0.819, +12.729)` -> `t=20: 4.297 (-0.799, +20.211)` -> `t=24: R=4.497, phi=+46.64, z=-0.175, lk=7.53e-2` (`dR=-0.732, dphi=+26.65 deg`, `norm_err = 8.08e-14`). **Hostile Read AT revision:** curved periapsis passage of an unbound/diffracting flyby, NOT a proven bound orbit! In `34 x 34 x 24`, `lx = 0.0244` periodic `x`-wrap depressed `<x>` by `0.688` at `t = 24`; in Read AT's clean `46 x 46 x 32` box (`lk = 0.0070` at `t = 24`), `R` hits `4.4410` at `t = 16` and climbs monotonically outward (`4.5856 -> 4.9416 -> 5.3152 -> 5.8298` at `t = 32`, `P(x < 0) = 0.3268`).
  - **`escape` (`ky0 = 0.739198`):**
    - `free` (`g_m=0`): `t=0: R=6.114, phi=-34.8` -> `t=8: 5.248 (-8.8)` -> `t=16: 5.462 (+17.2)` -> `t=24: R=6.482, phi=+36.8, z=+0.028, lk=8.27e-3` (`|x(24)-x(0)| = 0.170`, `norm_err = 9.39e-14`).
    - `grav` (`g_m=6.8`): `t=4: R=5.235 (dR=-0.199, dphi=+1.885)` -> `t=8: 4.957 (-0.292, +5.638)` -> `t=12: 4.989 (-0.103, +9.359)` -> `t=16: 5.515 (dR=+0.053, dphi=+11.771)` -> `t=20: 6.143 (dR=+0.346, dphi=+12.582)` -> `t=24: R=7.015, phi=+50.05, z=-0.004, lk=2.44e-2` (`dR=+0.533, dphi=+13.22 deg`, `norm_err = 9.33e-14`). Note `R_grav > R_free` after periapsis (`t=16..24`) because lowering `mu(x)` near the core increases relativistic walk speed `p / sqrt(p^2 + mu^2)`, launching the unbound flyby ahead of `free_escape` along its deflected outbound ray (`x_grav=4.50, y_grav=5.38` vs `x_free=5.19, y_free=3.89`).

### Part 27c (`7.62s`): Non-Abelian `E_8` `SU(2)_L` Holonomy (`16` Fermions) & `E_{12}` `l = 3` `tau` Audit

1. **Exact `16 x 16` `E_8` `SU(2)_L` algebra & lattice plaquettes (`W_x^1 = 0.7, W_y^2 = -1.1, W^3 = 0, g = 1e-4`; corrected from typo `0.55, 1.40` per Hostile Read AT):**
   - `[T^a, T^b] - i eps^{abc} T^c`: `0.0`; `[T^a, Y]`: `0.0`; `T^a |RH>`: `0.0`.
   - `triangle_3step` (`area_xy = -0.5`): `unitarity_err = 1.71e-44`, `RH_identity_err = 0.0`, `meas F3/g = -0.3849999991`, `pred = -0.385`, `rel_err = 2.23e-9` (`T1_leak = 1.41e-13, T2_leak = 1.80e-13`).
   - `square_4step` (`area_xy = +2.0`): `unitarity_err = 0.0`, `RH_identity_err = 0.0`, `meas F3/g = 1.5399999885`, `pred = 1.54`, `rel_err = 7.47e-9` (`T1_leak = 1.69e-12, T2_leak = 2.71e-20`).
2. **Simultaneous `32D -> 8D` `16`-species evolution:**
   - Pure gravity (`ZERO exp(-i m Phi)`): `dx = +0.401130` for all `16` roots, `WEP_spread = 0.0`, `norm_err = 7.44e-15`.
   - Gravity + `W_0^3` (`0.12`): `8` LH states split asymmetrically around gravity (`LH_up dx = -0.706306`, `LH_dn dx = +1.418522`), while all `8` RH singlets stay at `RH_max_shift = 0.0` identically.
   - Gravity + `W_0^1` (`0.65`): all `4` LH doublets (`nu<->e` and `3` `u<->d` colors) oscillate unitarily (`P_up = 0.515916, P_dn = 0.484084`, `sum_err = 7.66e-15`), while all `8` RH singlets have `RH_max_shift = 0.0`, `RH_norm_err = 7.44e-15`.
3. **`E_{12}` `l = 3` (`n_9 = 3`) `1,300,532`-state `tau` kinetic/ghost audit (`A_2 = {11, 12}` spatial vs `n_{10}` time-bridge):**
   - Exact totals across all `1,300,532` states: `s_9 = +1` gives `{+1: 766,391, -1: 534,141}`; `s_9 = -1` gives `{+1: 534,141, -1: 766,391}`.
   - All `8` irreps satisfy `tau(s_9 = -1) = (-1)^{3 + n_{10}} = (-1)^{#(0-indices)}`:
     - `(248, [3, 0, 0])` (`4,960`): `n10=0 (1 st, 248)` -> `-1`; `n10=1 (3 st, 744)` -> `+1`; `n10=2 (6 st, 1,488)` -> `-1`; `n10=3 (10 st, 2,480)` -> `+1`.
     - `(30380 + 3875 + 248 + 1, [1, 1, 0])` (`607,600 + 77,500 + 4,960 + 20 = 690,080`): `n10=1 (3 st, 103,512)` -> `+1`; `n10=2 (9 st, 310,536)` -> `-1`; `n10=3 (8 st, 276,032)` -> `+1`.
     - `(147250 + 3875 + 248, [0, 0, 1])` (`589,000 + 15,500 + 992 = 605,492` total): `n10=2` (`3` `A_3` states, `441,750 + 11,625 + 744 = 454,119`, `[1, 0]` spatial of `A_2` = `C_{0ij}`) gets `s9_minus_tau = -1` (`s9_plus = +1`), while `n10=3` (`1` `A_3` state, `147,250 + 3,875 + 248 = 151,373`, `[0, 0]` singlet of `A_2` = `C_{123}`) gets `s9_minus_tau = +1` (`s9_plus = -1`).

---

## Held vs Failed Predictions Scorecard (`P1..P6`)

| ID | Pre-Registered Prediction | Outcome | Exact Finding & Notes |
| :--- | :--- | :--- | :--- |
| **P1** | BZ zero counts across `6` stencils (`0` for Wilson-stabilized) + `TT` symplectic `< 1e-13`, identical `+`/`x` speeds | **HELD** | `centered_FCC=59`, `TET_4nbr=12`, `TET+W=0`, `centered+W=0`; `symp_H_err = 4.24e-15`, `max_tr = 0.0`, `c_meas = 0.81670` identical for `+` and `x`. |
| **P2** | Static `Centered+W0.35` (`1/r^3` `p=3.00+-0.20, R^2>0.99`) & spinning loop `B_{zz}` (`p in [3.2, 4.1], R^2>0.99`) | **PARTIAL (Static FAIL on pre-reg, Spin HELD)** | Uniform sign & exact `-2.0` ratio held for both; spinning `B_zz` HELD (`slope=3.3760, R^2=0.993823`; `6..10: 3.7738, R^2=0.997624`). Pre-reg `t=30` (`eps_w=0.35`) static Weyl FAILED (`slope=3.838, R^2=0.978301` due to short relaxation time); post-reg `t=44.8` (`eps_w=0.30`) recovered `slope=3.1223`, still `R^2=0.980248 < 0.99` on periodic `L=28`. |
| **P3** | `+E(k)` `Pi_- < 1e-26` + `g_m=0` straight free flight (`|dx| < 0.25, |z| < 0.08, leak < 0.025`) | **PARTIAL** | `Pi_- = 4.7e-31..5.3e-31`, `|z| <= 0.067 < 0.08`, `norm_err < 1e-13` all HELD. `free_escape` HELD all thresholds (`|dx|=0.170, leak=0.0083`); `free_near` (`leak=0.0261`) and `free_sub` (`|dx|=0.298, leak=0.0362` at `t=24`) exceeded box-edge `leak < 0.025` at `t=24`. |
| **P4** | `(S1)` orbits across `sub_circular`, `near_circular`, `escape` (`R_grav < R_free, phi_grav > phi_free` at all `t > 0`) | **PARTIAL (`near_circular` periapsis flyby; bound closure unestablished)** | **`near_circular` shows curved periapsis passage (`6.13 -> 4.30 -> 4.50`, zero ZB inversions, `dphi = +26.65 deg`), NOT proven bound closure** (Read AT showed `7.5%` periodic `x`-wrap `lx = 0.0244` depressed `<x>` by `0.688`, and a clean `46 x 46 x 32` box climbs monotonically outward `4.441 -> 5.830` at `t = 32`, `P(x<0) = 0.327`). `sub_circular` HELD `R_grav < R_free` everywhere (`6.13 -> 2.56`), failed `dphi > 0` only at early `t=4, 8` (`-0.026, -0.465 deg`, before overtaking to `+24.28 deg`). `escape` HELD periapsis (`4.957`) + outward turn (`7.015`) + `dphi > 0` everywhere (`+13.22 deg`), **FAILED `R_grav < R_free` at `t=16, 20, 24` (`dR = +0.053, +0.346, +0.533`)** because reduced `mu(x)` speeds up the relativistic walk after periapsis. |
| **P5** | Exact `E_8 SU(2)_L` algebra, plaquette `F3/g` (`< 1e-9` rel at `g=1e-4`), WEP `0.0`, chiral `W_0^3`/`W_0^1` on `16` roots | **PARTIAL (threshold miss on `O(g)` BCH error)** | Algebra, `Y` commutation, `RH` decoupling, unitarity (`<= 1.7e-44`), WEP (`0.0`), `W_0^3` chiral split, and `W_0^1` doublet oscillation (`sum_err = 7.7e-15`) ALL HELD to machine precision. Plaquette `F3/g` matched analytical to `8+` digits (`rel_err = 2.23e-9` triangle, `7.47e-9` square), exceeding the overly tight `< 1e-9` relative estimate because the `O(g)` next-to-leading BCH term for `g=1e-4, Area=2` is `~ 1e-8`. |
| **P6** | `E_{12} l=3` `s_9=-1` reverses all `1,300,532` signs; `[0, 0, 1]` splits `n_{10}=2` (`3` spatial, `-1`) + `n_{10}=3` (`1` temporal, `+1`) | **HELD on `[0,0,1]` `3+1` structure & signs (E_8 content nuance noted)** | Exact audit gives `n10=2: 3 states (454,119, s9_minus=-1)` and `n10=3: 1 state (151,373, s9_minus=+1)`, matching `(-1)^{#(0-indices)}` across all `8` irreps (`1,300,532` total). Clarification: the actual `E_8` content of `[0, 0, 1]` at `l=3` is `147,250 + 3,875 + 248 = 151,373` (giving `605,492` total), rather than the `126 + 126bar` shorthand mentioned in the pre-run prompt. |

---

## Coding Slips Caught and Fixed

1. **`L = 26` odd-sum FCC site slip (`Part 27a`):** `L = 26` gives center `h_s = 13`, where `(13, 13, 13)` has odd coordinate sum `39` and is not on the `3D A_3` FCC sublattice; changed static/spin lattice size to `L_s = 28` (`h_s = 14`, even sum) and renamed JSON result keys from `_L26` to `_L28`.
2. **Duplicate `rem_l3` loop (`Part 27c`):** An earlier draft left an unused `rem_l3` dictionary keyed by `c_tup` alongside the `pa_exact`-keyed `rem_l3_fix` dictionary; removed the stale loop cleanly.
3. **`A_3` highest-weight vs lowest-weight `n_{10}` reversal bug (`Part 27c` lines 1541-1551):** During post-run verification of `results.json`, `[0, 0, 1]` unexpectedly printed `{n10=2: 1, n10=3: 3}` and `[3, 0, 0]` printed `{n10=0: 10, ..., n10=3: 1}`. Checking explicit `E_{12}` Cartan vectors by hand proved why: for anti-dominant positive root `beta in g_{+3}`, `pa = -(C12*beta)[9..11]` is the highest weight of `-beta`, so raising `beta -> beta + sum dn_i alpha_{10+i}` shifts `w(-b) = pa - C_{A3} dn`, giving `dn = C_{A3}^{-1} (pa - w)` rather than `C_{A3}^{-1} (w - w_low)`. Fixed lines 1541-1551 and re-ran `run.py` in full (`230.55s`); re-verified explicit roots match `[0, 0, 1] -> {n10=2: 3, n10=3: 1}` and `[3, 0, 0] -> {n10=0: 1, 1: 3, 2: 6, 3: 10}` identically.

---

## Honest Limits

1. **Open Debt #1 (`One -> E_8`):** Assumed as crystal starting slab; not derived here.
2. **No measured-constant comparisons:** All lattice spacings, masses `mu_0`, couplings `g_m, g, W`, and velocities are dimensionless model inputs (`shape, not a result`).
3. **Finite periodic box & relaxation time limits (`Part 27a & 27b`):** On `L = 28` periodic FCC, `r = 10` feels periodic wraparound (`R^2(4..10) = 0.9802 < 0.99` even after relaxing to `t = 44.8`). On `34 x 34 x 24` in `Part 27b`, `sub_circular` and `near_circular` reach `edge_leak = 0.08..0.11` by `t = 24`, preventing clean multi-orbit `360`-deg closure within this box and tick count.
4. **Effective single-particle potentials vs dynamical matter-sourced gravity:** `Part 27b` and `27c` test wavepacket propagation on fixed external `(S1)` `mu(x)` and external gauge `W^a` fields; coupled dynamical two-body `3D` `(E, B)` + Dirac spinor backreaction remains open for follow-up runs.
