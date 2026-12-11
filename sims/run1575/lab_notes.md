# Run 1575 Lab Notes (Wave 21C, Pre-Registered Trial #3)

**Date:** 2026-11-28
**Program:** Place 6 Dynamical Bridge Program, Phase 1 ONLY (light cone, top speed, waves that add; zero comparisons with measured physical constants).
**Biggest Open Debt (stated plainly):** The step from the One (`1`, `0`, whole ticks) to `E_8` is **NOT solid**; it is the project's biggest open debt. Everything below starts from the clean-crystal `E_8 / E_9 / E_{10}` tower (`CRY-026`, `CRY-207`, `CRY-257`, `CRY-259`, `CRY-319`, `CRY-367`).

---

## Plain-English Summary (for non-physicists, pre-run setup)

We have a mathematical crystal called `E_8` (an 8-dimensional pattern of 240 points) and its extensions `E_9` (which adds a 9th closing mirror that steps along an infinite ladder or infinite 8-dimensional lattice) and `E_{10}` (which adds a 10th mirror).
In this trial (Trial #3), we test two things side by side:
1. **Part 3a (What the machine does on its own, without forcing 3D space):** We run the machine's own two half-step mirror moves (`F` then `G`) on `E_8` (240 points), on `E_9` (240 points times an infinite 1D stack of frames), and on the infinite 8-dimensional `E_8` lattice `Q(E_8)` (where the 9th mirror reflects and shifts points across all 8 dimensions). We ask: does the unrestricted machine spread evenly in 8D, or stick to 1D along the stack, and does it form a sharp speed limit (light cone) and adding waves (interference)?
2. **Part 3b (What happens when we explicitly put in a 3D or 4D space lattice):** We restrict the machine's moves to a 3D crystal subgroup (`A_3`, the face-centered cubic lattice, inside 32D `E_6 x A_3`) and a 4D subgroup (`A_4`, inside 32D `D_5 x A_4`), and couple each move to a spatial step on that lattice. We compare what happens using only the 3 basic mirrors vs using all 6 positive `A_3` root directions, and test whether an even, direction-independent 3D speed limit (isotropic 3D light cone), wave interference, and `1/r` or `1/r^2` radial decay appear.

---

## Searched First (carried from coordinator)

Pre-run searches and foundational files verified by coordinator:
- `tower/e8.py` (240 `E_8` roots, Cartan matrix, Bourbaki node order, `THETA`).
- `tower/stack.py` (`C9`, `C10`, `DELTA`, `of_pair`, `w_of`, `frame_of`, `shift_by`, `mirror`).
- `tower/wires.py` (`to_wires`: exact orthonormal `R^8` coordinates of `E_8` vectors).
- `tower/standard_model.py` (`LAB`: four matter copies `(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)`).
- `sims/run1512/run.py` (`build_basis_B_and_U1_to_8`: exact `16D` `hatT_1..hatT_9`, `U_1..U_9` in `SO(16)`).
- `sims/run1556/run.py` (exact `32D` `T_1..T_{10}`, `U_1..U_{10}` in `SO(32)`, `E_6 x A_3` 3D Dirac dispersion, `D_5 x A_4` 4D Dirac dispersion).
- `notes/atlas-stack-web/OPERATOR-TRIAL-LEDGER.md` (Pre-Registered Trial #3 specification).

---

## Put-In Ledger (What Is Put In)

### Part 3a (Unrestricted `E_8` & `E_9` coherent Weil half-steps)
- **Open debt #1:** `E_8 -> E_9` and its Bourbaki node order.
- **Half-step order:** Five-first bipartite reading `F_8 = {1, 2, 4, 6}`, `G_8 = {0, 3, 5, 7}` (`E_8`), and `F_9 = {1, 2, 4, 6, 8}`, `G_9 = {0, 3, 5, 7}` (`E_9`) in 0-based indexing (we also check reverse four-first order).
- **Coherent lift (PUT IN):** Elevating the classical reflection `s_k` to the real orthogonal `50/50` stay-or-reflect superposition `W_k = (I tensor I + s_k tensor T_k) / sqrt(2)` on `l^2(states) tensor R^{16}` with `l^2` amplitude norm, where `T_k = hatT_16[k]` (`k = 0..7` simple roots, `k = 8` closing root `THETA`).
- **NO subgroup restriction and NO spatial lattice translation coupling** in Part 3a.

### Part 3b (Subgroup restriction to `3D` `A_3` and `4D` `A_4` inside `32D` `E_6 x A_3` and `D_5 x A_4`)
- **All items from 3a** (open debt `E_8 -> E_{10}`, coherent `l^2` wave amplitudes), PLUS:
- **PUT IN (explicit subgroup restriction):** Restricting to the `A_3` (`{8, 9, 10}`, `3D` FCC lattice) subdiagram inside `32D` `E_6 x A_3`, and to the `A_4` (`{7, 8, 9, 10}`, `4D` lattice) subdiagram inside `32D` `D_5 x A_4`.
- **PUT IN (lattice translation shift coupling):** Coupling each `A_3` / `A_4` generator `T_r` to spatial lattice shifts along root vector `r` via `S_r(k) = cos(k . r) I_{32} + sin(k . r) T_r = exp(-i (k . r) (i T_r))` (real-space shift `+r` on `i T_r = +1` and `-r` on `i T_r = -1`). Tested in two forms:
  1. **3b-simple:** Using only the simple-node mirrors `U_{F,A3}(k) = S_8(k) U_8 S_{10}(k) U_{10}` and `U_{G,A3}(k) = S_9(k) U_9` (and analogously `U_{F,A4}(k) = S_7(k) U_7 S_9(k) U_9`, `U_{G,A4}(k) = S_8(k) U_8 S_{10}(k) U_{10}`).
  2. **3b-full-roots:** Using all `6` positive `A_3` root shifts `U_{split6}(k) = prod_{r in A_3^+} S_r(k . r)` (grouped by commuting pairs `{r_1, r_3}`, `{r_2, r_6}`, `{r_4, r_5}`) and the `E_6 x A_3` Hermitian Dirac operator `D_{E6xA3}(k)` (plus `D_{D5xA4}(k)` in `4D`).

---

## Pre-Registered Predictions (written BEFORE running `sims/run1575/run.py`)

- **P1 (`E_8` `240 x 16D` `W_{G8} W_{F8}`, `t = 1..40`):**
  - **P1a (Norm & linearity):** Exact `l^2` norm conservation (`1` exact in `Fraction`; float error `< 1e-13`) and exact linear superposition (`0` exact; float error `< 1e-13`).
  - **P1b (8D root-shell isotropy):** Starting from `r_0 = THETA`, a matter root, or a simple root, the `R^8` covariance tensor `<x_i x_j>(t)` spreads across the `240`-root shell and becomes nearly isotropic by `t = 40` (`lambda_max / lambda_min < 1.5` averaged over `t = 20..40`, with `Tr(<x_i x_j>) = 2` identically).
  - **P1c (No 15/30-tick full revival):** Unlike `U_W` in `16D` (order `15`) and `W_8` in `W(E_8)` (order `30`), `W_{G8} W_{F8}` on `240 x 16D` will NOT have an exact full revival (`|<psi(0)|psi(t)>|^2 = 1`) at `t = 15` or `t = 30`.

- **P2 (`E_9` `240 x Z x 16D` `W_{G9} W_{F9}`, `t = 1..25`):**
  - **P2a (1D causal cone + bounded 8D internal shell):** Along the stack frame `n in Z`, propagation has strict outer bound `max |n(t)| / t <= 2` and ballistic spreading exponent `alpha_n` near `1.0` (`0.9 <= alpha_n <= 1.05`), while the `E_8` root coordinate stays strictly bounded (`||x|| = sqrt(2)`, `alpha_x = 0`).

- **P3 (Unrestricted `E_9` affine lattice walk `W_{G9} W_{F9}` on `Q(E_8)` from `x = 0`, `t = 1..15`):**
  - **P3a (8D causal bound):** Strict causal bound `max ||x(t)|| <= t * sqrt(2)` holds at every tick `t = 1..15`, with the actual front lying strictly inside `t * sqrt(2)` (`max ||x(15)|| = sqrt(8) = 2 * sqrt(2)`).
  - **P3b (8D full-rank spread with directional anisotropy):** By `t = 8..15`, the walk populates all `8` dimensions (`rank(<x_i x_j>) = 8`), and directional front speed `c(n_hat)` across the `240` `E_8` root directions exhibits discrete anisotropy (`1.1 <= c_max / c_min <= 2.5`) rather than an isotropic `8D` sphere (`1.0`).
  - **P3c (Sub-ballistic / transient spreading exponent):** Over `t = 7..15`, `sqrt(<||x||^2>)` grows with effective exponent `alpha_8 < 0.9` (bounded away from `1` on this horizon because `s_0..s_7` only reflect and `s_8` reflects inward when `<x, theta> > 0`).
  - **P3d (8D two-source interference):** Two coherent sources (`x_A = 0`, `x_B = theta`) interfere cleanly on `Q(E_8)` with peak visibility `V_max > 0.9` (`<= 1.0`).

- **P4 (PUT-IN `3D` `A_3` and `4D` `A_4` inside `32D` `E_6 x A_3` and `D_5 x A_4`):**
  - **P4a (Simple-root 3D walk `U_{G,A3}(k) U_{F,A3}(k)`):** Using only the `3` simple nodes `{8, 9, 10}`, `[T_8, T_{10}] = 0` forces `T_{10} = +-T_8` on the two `T_8 T_{10} = +-1` sectors, collapsing each sector to `2` anticommuting generators; thus the simple-root walk produces anisotropic `2D` cones (`v_g` vanishes in one direction per sector) rather than an isotropic `3D` light cone.
  - **P4b (Full `6`-root `A_3` split-step walk `U_{split6}(k)` and `D_{E6xA3}(k)`):** Near `k = 0` (long wavelengths), `U_{split6}(k)` and `D_{E6xA3}(k)` produce an **exact isotropic `3D` light cone** with `v_g = 2.0` (`v_max / v_min = 1.000` across `[100]`, `[110]`, `[111]` as `k -> 0`), while finite-`k` lattice anisotropy emerges at larger `|k|`. Similarly, `D_{D5xA4}(k)` gives an isotropic `4D` cone (`v_g = sqrt(5)`) near `k = 0` while simple-root `4`-node `A_4` is anisotropic.
  - **P4c (`3D` two-source interference & `1/r` vs `1/r^2` Green decay):** On the `3D` `FCC` lattice under `U_{split6}`, two-source interference achieves `V_max = 1.0` (exact destructive fringes). On the `N = 64` `3D` Brillouin zone of `E_6 x A_3`, the scalar Green function decays with exponent `0.85 <= p_s <= 1.15` (`~ 1/r`) and the Dirac Green function decays with exponent `1.85 <= p_d <= 2.15` (`~ 1/r^2`).

---

## Results, Failed Predictions, Slips, and Limits

## Results (`sims/run1575/run.py`, `15.674s`, exit code `0`, `sims/run1575/results.json`)

### Part 3a.1: Unrestricted `E_8` (`240 roots x 16D = 3,840 states`) under `W_{G8} W_{F8}`, `t = 0..40`
- **Norm & linearity (`computed`):** Exact `Fraction` norm `1` at every tick `t = 0..40`; exact integer superposition diff `0` (`3 * psi_theta + 4 * psi_matter`); float norm error `5.70e-14` (`< 1e-13`) and float superposition error `1.32e-16` (`< 1e-13`).
- **8D root-shell mixing & anisotropy (`computed`):** All `240/240` roots are active by `t = 10` (`matter_copy100`, `simple_node1`) or `t = 15` (`theta`). Uncentered `R^8` covariance anisotropy `lambda_max / lambda_min`:
  - `matter_copy100 = (0,0,0,0,0,1,0,0)`: `avg(t=20..40) = 1.4355`, `t=40: 1.2465` (`lambda in [0.2191, 0.2731]`, `||<x>|| = 0.0607`).
  - `simple_node1 = (1,0,0,0,0,0,0,0)`: `avg(t=20..40) = 1.5625`, `t=40: 1.2824` (`lambda in [0.2127, 0.2728]`, `||<x>|| = 0.0380`).
  - `theta = (2,3,4,6,5,4,3,2)`: `avg(t=20..40) = 2.7699`, `t=40: 1.9415` (`lambda in [0.2007, 0.3897]`, `||<x>|| = 0.4541`); reverse `GF` order gives `avg(t=20..40) = 2.8341`, `t=40: 2.0526`.
- **No 15/30-tick revivals (`computed`):** Overlap `|<psi(0)|psi(t)>|^2` at `(t=15, t=30)` is `(0.001771, 0.000135)` for `theta`, `(0.004167, 0.000146)` for `matter_copy100`, and `(0.000025, 0.001042)` for `simple_node1` (max over `t=1..40` is `0.0625` at `t=1` for `matter`/`simple`, `0.0241` at `t=10` for `theta`).

### Part 3a.2: Unrestricted `E_9` stack (`240 roots x Z frames x 16D`) under `W_{G9} W_{F9}`, `t = 0..25`
- **Bounded 8D root shell (`computed`):** `sigma_x = sqrt(2) = 1.41421356` identically at every tick (`alpha_x = 0`), while internal root anisotropy drops to `1.15..1.21` at `t = 25`.
- **Sub-ballistic localization along stack frame `n` (`computed`):** `max |n(25)| = 5` (`c_outer = 0.200`) for all three seeds (`active_frames = 9..11`). Standard deviation `sigma_n(25)` stays near `0.63` (`0.6336` for `theta`, `0.6272` for `matter`, `0.6377` for `simple`; `0.6267` for reverse `GF` `theta`), with effective log-log slope `alpha_n(t=5..25) = 0.1175` (`theta`), `0.1706` (`matter`), `0.4273` (`simple`), `0.1634` (`GF` `theta`).

### Part 3a.3: Unrestricted `E_9` affine lattice walk `W_{G9} W_{F9}` on `Q(E_8)` (`x = 0`, `t = 0..15`)
- **Strict 8D causal bound & exact destructive zeros (`computed`):** `max ||x(t)|| <= t * sqrt(2)` holds at every tick (`max ||x(15)|| = sqrt(8) = 2.828427` vs bound `21.213203`). Reachable vs active sites at `t = 15`: `11,865 / 11,906` (`41` exact destructive-interference zero sites; earlier zeros: `5` at `t=10`, `45` at `t=13`, `33` at `t=14`).
- **8D rank, anisotropy, and confinement (`computed`):** Covariance `<x_i x_j>` has full `rank = 8` for all `t >= 4` (`aniso_cov_uncent = 8.3783`, `aniso_cov_cent = 1.8739` at `t=15`). Across all `240` `E_8` root directions at `t = 15`, `c_dir in [0.094281, 0.141421]` (`c_max / c_min = 1.500`, vs `3.000` at `t = 11..14`), and `rms_dir_ratio = 2.4479`. RMS radius stays near `sqrt(2)` (`rms_r(15) = 1.4293`), giving `alpha_8(7..15) = 0.0900` (`alpha_8(10..15) = 0.0891`). Time-discounted Green function `G_{eta=0.2}` decays super-exponentially: `2.8411` (`||x||^2=0`) -> `0.05125` (`||x||^2=2`) -> `0.000559` (`||x||^2=4`) -> `2.17e-6` (`||x||^2=6`) -> `0.0` mean / `7.2e-7` max (`||x||^2=8`).
- **8D two-source interference (`x_A = 0`, `x_B = THETA`, `t = 0..12`):** Overlap grows from `3` (`t=1`) to `2,768` (`t=12`). Peak visibility reaches `V_max = 0.9162` at `t = 11` and `0.8050` at `t = 12` (`V_mean = 0.1602`, `0` exact `V = 1` sites).

### Part 3b (PUT IN): `3D` `A_3` (`E_6 x A_3`) & `4D` `A_4` (`D_5 x A_4`) in `32D`
- **3b-simple (`{8, 9, 10}` only, `computed`):** Around `k_* = (-pi/4, 0, 0)`, the cone branch (`omega = 0`) has `v_g = 0.0` along `[110]`, `1.0000` along `[100]` and `[010]`, `2.0000` along `[001]`, and `1.1547` along `[111]` (anisotropic `2D`-collapsed cones).
- **3b-full (`6`-root `U_{split6}(k)`, `U_{sym6}(k)`, `D_{E6xA3}(k)`, `computed`):**
  - At `|k| = 0.002`: `vg_split6([100], [110], [111]) = [2.000000, 1.999996, 1.996914]` (`aniso = 1.001546`); `aniso_sym6 = 1.00000267`; `aniso_dirac = 1.00000067` (exact isotropic `3D` light cone `v_g = 2` as `k -> 0`).
  - At `|k| = 0.5`: `aniso_split6 = 2.8542`, `aniso_sym6 = 1.2183`, `aniso_dirac = 1.0473`.
- **3D `FCC` real-space evolution & interference (`t = 0..6`, `computed`):** 2x2 `SU(2)` real-space step cross-checks against `32D` Bloch trace at `t = 2` to `2.22e-16`. Two sources on the `(4Z)^3` sublattice (`(0,0,0)` and `(4,0,0)`) overlap at `236` sites at `t = 6` with **`V_max = 1.000000`**, `V_mean = 0.541204`, and `4` exact destructive `V = 1` zeros.
- **3D Green-function radial decay (`N = 64` BZ, `computed`):**
  - Scalar `[100]` at `r = 4, 8, 12, 16, 20, 24`: `r * G = 0.2718, 0.2460, 0.2126, 0.1775, 0.1406, 0.1006`, giving `p_scalar(4..8) = 1.1439` and `p_scalar(4..12) = 1.2150` (periodic torus image wrap steepens larger `r`).
  - Dirac `(rx, 0, 1)`: `r^2 * G_D = 0.3333, 0.3478, 0.3432, 0.3392` on `rx = 1, 5, 9, 13` (`p_dirac = 1.9814`) and `0.1912, 0.2613, 0.2845, 0.2975` on `rx = 3, 7, 11, 15` (`p_dirac = 1.6738`).
- **4D `A_4` comparison (`|k| = 0.005`, `computed`):** Full `10`-root `D_{D5xA4}(k)` gives `v_g = [2.23603723, 2.23603723, 2.23603715, 2.23603751]` (`sqrt(5) = 2.236068`, `aniso = 1.00000016`), whereas simple `4`-node `U_{G,A4}(k) U_{F,A4}(k)` gives anisotropic `max_vg = [0.77326, 0.58480, 0.26641, 0.57417]` (`aniso = 2.9025`).

---

## Failed Predictions, Slips, and Limits

### Failed Predictions (reported plainly)
1. **P2a (`0.9 <= alpha_n <= 1.05` ballistic spreading on `E_9` stack) FAILED:** `alpha_n(5..25)` was only `0.1175..0.4273`, and `sigma_n(25)` stayed localized near `0.63` (`max|n|/t = 0.20`). Because `s_8` is an involution (`s_8^2 = I`), `W_8 = (I + s_8 T_8)/sqrt(2)` traps probability near `n = 0, 1` rather than propagating ballistically along `Z`.
2. **P1b (`avg_aniso < 1.5` on `E_8` `240` roots) PARTIALLY FAILED:** Held for `matter_copy100` (`1.4355`), but failed for `simple_node1` (`1.5625`, though `1.2824` at `t=40`) and `theta` (`2.7699`, `1.9415` at `t=40`) because `theta` is fixed by `7/8` simple mirrors.
3. **P3b (`c_max/c_min <= 2.5` at `t >= 8`) & P3d (`V_max > 0.9` at `t = 12`) PARTIALLY FAILED:** `c_max/c_min = 1.500` at `t = 15` (held), but transiently hit `3.000` at `t = 11..14` due to discrete shell jumps; two-source `V_max = 0.9162` at `t = 11` (held) dipped to `0.8050` at `t = 12` (`< 0.9`).
4. **P4c (`p_scalar <= 1.15` on `r = 4..12`) PARTIALLY FAILED:** `p_scalar(4..8) = 1.1439` (held), while `p_scalar(4..12) = 1.2150` exceeded `1.15` due to periodic image wrap on the `N = 64` torus (`r = 12` vs `N/2 = 32`).

### Slips Fixed Before Final Run
1. Unused `Q2_MAT_TYPE` conditional and `P_plus` variable cleaned up in `run.py`.
2. Fixed sign and shift direction in the `2x2` `SU(2)` real-space FCC check (`S_r = exp(-i (k.r)(i T_r))` shifts `P_+` to `x - r` and `P_-` to `x + r`), and matched `tr_2_over_2` against the `T_8 T_{10} = +1` sector projector trace (`2.22e-16` agreement).
3. In `3D` `FCC` two-source interference under `U_{split6}`, changed source B from `(2,0,0)` / `(2,2,0)` to `(4,0,0)` because `U_{split6}` moves on the `(4Z)^3` sublattice at even ticks.
4. Factored `f(ix, iy, iz)` outside the `r`-loop in the `N = 64` Green function calculation (runtime `15.674s`).

### Limits
- Pure Python 3.9 stdlib only (`int`, `Fraction`, `math`, `collections`, `json`); Jacobi `8x8` and `32x32` eigenvalues are floating-point (`tol = 1e-12`).
- `Q(E_8)` walk runs up to `t = 15` (`11,906` sites, exact finite causal cone); larger `t` would require truncation or parallel/compiled code.
- One round, not yet read by a hostile reader; no Lean proof; zero comparisons with measured physical constants.
