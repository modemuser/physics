# Run 1579 Lab Notes: Wave 23A (Pre-Registered Trial #7, Phase 2: Gravity)

**Date:** 2026-11-28
**Program:** Place 6 Dynamical Bridge Program, Phase 2 (Gravity: Geodesic Deviation, Billiard Tidal Shear, Kasner Exponents, and Dynamical Scattering).
**Zero comparisons with measured physical constants or values anywhere.**

---

## Biggest Open Debt (Stated Plainly)

The step from the One (`1`, `0`, whole ticks) to `E_8 / E_{10}` is **NOT solid**; it is the biggest open debt of the entire project. Everything in this run starts from the clean-crystal `E_8 / E_9 / E_{10}` tower (`tower/e8.py`, `tower/stack.py`, `tower/wires.py`) and prior clean-crystal billiard / half-step runs (`sims/run1500`, `sims/run1528`, `sims/run1552`, `sims/run1555`, `sims/run1560`, `sims/run1574`).

---

## Plain-English Summary (for non-physicists, pre-run setup)

In Phase 1 (Trials #1 to #6), we checked how the machine's two half-step mirror moves (`D_{10} = G_{10} o F_{10}`) create a strict top speed (`v < 1 -> 1` for bodies, `v = 1` for light) and wave-like interference when coupled to spinors.
Now, in Phase 2 (Trial #7), we test whether **gravity-like behavior** (bending trajectories, tidal stretching or focusing of nearby paths, cosmological billiard Kasner scaling, and Shapiro-like time delay or `1/r` bending past a localized scatterer) appears from the `E_{10}` geometry itself:
1. **(7a) Bare `D_{10}` on nearby bodies:** We launch pairs of nearby bodies under the bare machine tick `D_{10}` alone (no extra operator) and check whether they drift apart or focus together in the machine's native `H^9` curved geometry.
2. **(7b) Chamber-folded `K_{10}` billiard:** We fold continuous paths inside the `E_{10}` fundamental chamber `K_{10}` (so rays bounce off the ten mirror walls) and measure how nearby paths separate, what angle they deflect by, and whether any wall ever focuses rays together.
3. **(7c) Exact Kasner exponents:** Using the textbook `E_{10}` cosmological billiard dictionary (`shape, not a result`), we compute the Kasner expansion exponents both along the machine's special Lehmer eigenvector and across `200` billiard epochs.
4. **(7d) Scattering past a localized mirror:** We shoot test bodies and light-like rays at distance `r = sqrt(d)` past a localized mirror (`s_{p(0)}` or `B_body`) sitting at the origin, applying `D_{10}` before and after, and measure whether the bending angle or clock-rate shift falls off like `1/r` or behaves differently.

---

## Searched First

Searched via `python3 scripts/registry.py find geodesic billiard kasner`, `python3 scripts/registry.py find Lehmer tidal scattering`, `python3 scripts/seen.py geodesic tidal`, and `python3 scripts/seen.py Kasner billiard` (plus direct reads of `tower/`, `sims/run1500/run.py`, `sims/run1552/run.py`, `sims/run1555/run.py`, `sims/run1560/run.py`, `sims/run1574/lab_notes.md`, `sims/run1577/lab_notes.md`):
1. `CRY-280` (`sims/run1500`): static single mirrors (`s_{p(0)}`, `B_body`, `E_{11}` `s_b`) gave NO `1/r` pull or clock slowing (only `s_{p(0)}` gave a `2/r` tilt magnitude).
2. `CRY-341` (`sims/run1552`) and `CRY-361` (`sims/run1555`): `E_{10}` is the unique eternal-bouncing finite-volume chaotic `H^9` billiard (`<l_geo> = 0.015969`, `16D` Lyapunov spectrum `[+0.99978 (x8), -0.99978 (x8)]` per unit hyperbolic length, `9D` Klein-chart Jacobian `[2*ln(mu)/10, ln(mu)/10 (x8)]` for `W_{10}` with `mu = lambda_Lehmer = 1.176280818...`).
3. `CRY-365` (`sims/run1560`): ShortLex and trace-monoid commutation structure on the `H^9` geodesic billiard.
4. Phase 1 Trials #2 and #5 (`sims/run1574`, `sims/run1577`): bare `D_{10} = G_{10} o F_{10}` preserves `M^2 = 2 L f - x^2` exactly, gives constant hyperbolic step `Delta d_{H9}`, and drives coordinate speed `v(t) -> 1` with rapidity step `Delta eta -> ln(lambda_Lehmer)`.
5. Confirmed `sims/run1579` and `notes/atlas-stack-web/e10-geodesic-deviation-tidal-kasner-and-scattering.md` are free (`ls`).

---

## What Is Put In (Explicit Put-In Ledger)

1. **Open Debt #1 (global):** `E_8 -> E_9 -> E_{10}` Cartan matrix `C_{10}` in Bourbaki node order (`tower/e8.py`, `tower/stack.py`), web coordinates `(x, L, f)`, and `E_8` orthonormal wire coordinates (`tower/wires.py`).
2. **Test (7a) (Zero extra operator):** Uses ONLY the bare `E_{10}` machine half-steps `D_{10} = G_{10} o F_{10}` (`F_{10} = {1,2,4,6,8}`, `G_{10} = {0,3,5,7,9}` in 0-based indexing). Readings (`shape, not a result`): `H^9` hyperbolic distance `cosh d_{H9}`, coordinate separation `|x_1/L_1 - x_2/L_2|`, and clock ratio `(L_1+f_1)/(L_2+f_2)`.
3. **Test (7b) (Chamber folding PUT IN):** Adds `K_{10}` fundamental-chamber billiard folding (continuous `H^9` geodesics `(x, v)` reflected at the ten totally geodesic chamber walls `(x, alpha_i) = 0`), reusing the exact `H^9` billiard geometry of `sims/run1555` / `sims/run1560`.
4. **Test (7c) (Textbook BKL dictionary PUT IN as reading, `shape, not a result`):** Orthogonalizes `C_{10}` into `(beta^0; beta^1..beta^9)` via `E_8 (+) U` AND maps `C_{10}` via exact rational isometry `Phi` to the `10+1` DeWitt metric `G_{AB} = delta_{AB} - 1` (nine `A_9` symmetry walls `e_{k+1} - e_k` plus electric wall `w_{10} = e_1 + e_2 + e_3` on Bourbaki node 2), labeling Kasner exponents and BKL transitions strictly as `shape, not a result`.
5. **Test (7d) (Localized scatterer PUT IN):** Inserts a single localized mirror `s_{p(0)}` (`p(0) = (0, 1, -1)`) or `B_body = s_{a1} s_{a2}` (`a_1 = (r_0, 0, 1)`, `a_2 = (-r_0, 1, 0)`) at the origin along a `D_{10}` trajectory shifted by `T_x` to impact parameter `r = sqrt(d)` (`d in {2, 4, 6, 8, 10, 12, 16, 20, 24, 30, 36}`).

---

## Pre-Registered Predictions (Written BEFORE Running `sims/run1579/run.py`)

### P1 (Test 7a: Bare `D_{10}` geodesic deviation)
- **P1a:** Because `D_{10}` is an exact `O(9, 1; Z)` isometry of `C_{10}`, for every pair `(v_1, v_2)` (`M^2 = 2, 4, 6` distinct `K_{10}` bodies AND `w_9` vs `w_9 + eps * delta_v` with `eps in {1/100, 1/1000}`), `M_1^2(t)`, `M_2^2(t)`, `-B_{10}(v_1(t), v_2(t))`, and `cosh^2 d_{H9}(t) = (-B_{10}(v_1(t), v_2(t)))^2 / (M_1^2 M_2^2)` will be **strictly constant** across `t = 0..60` (`err == 0` in exact `Fraction` arithmetic), proving zero intrinsic tidal divergence and zero gravitational focusing from bare `D_{10}` alone.
- **P1b:** In projective coordinates, because all future-timelike vectors are drawn toward the unique Perron eigenvector `v_Lehmer` (`lambda_Lehmer = 1.176280818...`) while the remaining 8 Salem eigenvalues lie on the unit circle, `|x_1(t)/L_1(t) - x_2(t)/L_2(t)|` will shrink exponentially as `~ lambda_Lehmer^{-t}` (with bounded oscillations), and the clock ratio `(L_1(t)+f_1(t))/(L_2(t)+f_2(t))` will converge to the constant Perron-projection ratio `c(v_1)/c(v_2)` (near `1 + O(eps)` for nearby pairs, and a constant != 1 for distinct bodies like `w_9` vs `w_9 + w_{10}`).

### P2 (Test 7b: Chamber-folded `W(E_{10})` `H^9` billiard tidal shear & deflection)
- **P2a:** Before rays separate to `O(1)` (`d(L) < 0.05` and same wall word `w_1 == w_2`), parallel nearby geodesics (`b in {1e-6, 1e-5, 1e-4, 1e-3, 1e-2}`) in `H^9` diverge exponentially with `lambda_tidal = (1/L) ln(d(L)/b)` approaching the exact `H^9` curvature `-1` Lyapunov rate `1.0` per unit hyperbolic length (specifically `d(L) = arccosh(cosh(b) + (cosh(b)-1) sinh^2(L))`, so `(1/L) ln(d(L)/b) -> 1 - ln(2)/L` from below during the linear regime). For larger `b >= 1e-3` over `500` bounces (`L_500 ~ 8`), `d(L)` saturates at the finite chamber diameter `O(1)`, pulling `(1/L_500) ln(d(L_500)/b)` below `1.0`.
- **P2b:** Because each chamber wall `H_i` is a totally geodesic hyperplane in `H^9` (reflection `s_i` is an exact global isometry), **no wall focuses rays**: while `w_1 == w_2`, `d_{H9}(L)` is strictly increasing (`d_next > d_prev`) at every bounce (`0` focusing events). Only after `w_1 != w_2` (when rays straddle a chamber ridge/corner or fold back across distinct reflections) can the folded chamber distance `d_chamber(L)` fluctuate downward or the unfolded velocity angle `Delta theta_unfolded(b)` jump by a non-trivial Weyl rotation.
- **P2c:** Because `b` grows exponentially as `b e^L`, rays with larger `b` split onto distinct wall sequences (`w_1 != w_2`) at smaller bounce count `k_split(b) ~ ln(c/b) / <l_geo>`. Once split, `Delta theta(b)` jumps to `O(1)` radians rather than scaling smoothly as `1/b`.

### P3 (Test 7c: Exact `E_{10}` Cartan Kasner exponents, `shape, not a result`)
- **P3a:** Under the exact rational DeWitt embedding `Phi: R^{10} -> R^{10}` (`Phi^T G_{DeWitt} Phi == C_{10}` with `0` Fraction error), ANY future null vector satisfies `sum_{A=1}^{10} p_A == 1` and `sum_{A=1}^{10} p_A^2 == 1` identically, while in `E_8 (+) U` orthonormal coordinates `(beta^0; beta^1..beta^9)`, `sum_{i=1}^9 u_i^2 == 1` identically (and `sum_{i=1}^9 u_i != 1` in general).
- **P3b:** Because `D_{10} = G_{10} o F_{10}` consists of `9` `A_9` symmetry permutations plus the single electric wall `s_1` (`w_{10}`), its Perron eigenvector `v_Lehmer` gives an **exact algebraic Kasner tuple** `(p_1..p_{10})` in `Q(lambda_Lehmer)` (each `p_A` an exact degree-9 polynomial in `lambda_Lehmer` satisfying `sum p_A = 1` and `sum p_A^2 = 1` identically mod `P_Lehmer(t)`).
- **P3c:** Across `200` `E_{10}` billiard epochs (both `s_1`-delimited Kasner epochs and `s_{10}`-delimited `E_9` epochs), `sum p_A = 1` and `sum p_A^2 = 1` hold to `< 1e-12`, all `A_9` bounces (`i != 1`) strictly preserve the sorted Kasner tuple (pure permutations), and every `s_1` (electric wall) bounce obeys the exact `D = 11` BKL transition law `p'_A = (p_A - 2/3 s_{123})/(1 + s_{123}/3)` (`A in {1,2,3}`), `(p_A + 1/3 s_{123})/(1 + s_{123}/3)` (`A in {4..10}`), rather than the `D = 4` single-parameter `u -> u - 1` / `1/(u - 1)` law (though analogous inversion happens when `s_{123} < 0`).

### P4 (Test 7d: Dynamical scattering past `s_{p(0)}` or `B_body`)
- **P4a:** For `v_0(x) = T_x(w_9) = (x, 1, 1 + d/2)` (`M^2 = 2`, `r = sqrt(d)`) scattered at `t_in = 0` by `s_{p(0)}`:
  - `s_{p(0)}(v_0(x)) = (x, 1 + d/2, 1)`, so the exact invariant hyperbolic deflection obeys `cosh d_{H9}(v_ctrl, v_scat) = 1 + d^2/8 = 1 + r^4/8` (`err == 0` Fraction) for all `t_out = 0..60`, growing asymptotically as `d_{H9}(r) ~ 4 ln(r) - ln(4)` (NOT falling off as `1/r`!).
  - At `t_out = 0` (immediate post-scatter), the `E_8` tilt `|x'/L'|` equals `r / (1 + r^2/2) ~ 2/r` (`run1500`), while the angle between `x_ctrl(0)` and `x_scat(0)` in `E_8` is `0`! Under `D_{10}^{t_out}` (`t_out = 60`), both `v_ctrl` and `v_scat` converge to `v_Lehmer`, so the asymptotic `E_8` coordinate angle `Delta theta(60)` decays exponentially in `t_out` (`~ lambda_Lehmer^{-60}`) rather than giving a finite `1/r` bending angle!
  - The asymptotic clock ratio `(L_{scat}(60) + f_{scat}(60)) / (L_{ctrl}(60) + f_{ctrl}(60))` converges to the **nonzero constant `u_L / u_f`** (ratio of left Perron eigenvector components of `D_{10}`) as `r -> infinity`, with `O(1/r)` (when `u_x . x != 0`) or `O(1/r^2)` (when `u_x . x = 0`) approach to that constant, rather than a `1/r` Shapiro delay vanishing at infinity!
- **P4b:** For `B_body = s_{a1} s_{a2}`, both `L` and `f` gain `O(d) = O(r^2)` shifts proportional to `r_0`, so `cosh d_{H9}` grows as `O(r^4)`, immediate `E_8` tilt approaches `2 r_0` (`Delta theta_0` approaches the angle between `x` and `r_0`), and the asymptotic clock ratio at `t_out = 60` also approaches a nonzero `O(1)` constant (dependent on `g/d` and `r_0` projection) rather than `1 + c/r`.
- **P4c:** The `L = 0` null ray `delta_9 = (0, 0, 1)` is strictly invariant under `T_x` (`T_x(delta_9) == delta_9`), whereas the `L = 1` shifted null ray `q_0(x) = T_x((r_0, 1, 1))` (`M^2 = 0`) reproduces the same `O(r^2)` boost and constant asymptotic clock-ratio limit (no `1/r` Shapiro delay or `1/r` bending).

---

## Results (`python3 sims/run1579/run.py`, `1.476 s`, exit code `0`)

All outputs saved in `sims/run1579/results.json`.

### Part (7a): Bare `D_{10}` Geodesic Deviation (`0` extra operator, `computed`)
- Verified `M_{D10}^T C_{10} M_{D10} == C_{10}` identically in exact integer arithmetic, and `charpoly(M_{D10}) == [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]` (Lehmer polynomial).
- Across all `10` pairs (`4` integer `K_{10}` body pairs + `6` rational `w_9` vs `w_9 + eps * delta_v` pairs with `eps in {1/100, 1/1000}`) over `t = 0..60`:
  - `M_1^2(t)`, `M_2^2(t)`, `-B_{10}(v_1(t), v_2(t))`, and `cosh^2 d_{H9}(t)` are **strictly constant** (`max_cosh2_err_exact == 0` in exact `Fraction` arithmetic).
  - Sample exact invariants: `cosh^2 d_{H9}(w_9, w_9+w_{10}) = 9/8` (`d_{H9} = 0.346574`), `cosh^2 d_{H9}(w_9, w_9+2w_{10}) = 4/3` (`0.549306`), `cosh^2 d_{H9}(w_9, T_{r0}(w_9)) = 9/4` (`0.962424`), `cosh^2 d_{H9}(w_9, w_9 + (1/1000) r_0) = 1000000/999999` (`0.001000000333`).
  - Coordinate separation `|x_1(t)/L_1(t) - x_2(t)/L_2(t)|` shrinks exponentially over `t = 20..60` at rate `0.16176..0.16241` per tick (matching `ln(lambda_Lehmer) = 0.16235761`), while clock ratio `(L_1(t)+f_1(t))/(L_2(t)+f_2(t))` converges to the constant Perron ratio (`13386/19537 = 0.68516149` for `w_9` vs `w_9+w_{10}`, `6693000/6694321 = 0.99980267` for `eps=1/1000` `e_8` root perturbation).

### Part (7b): Chamber-Folded `K_{10}` `H^9` Billiard Tidal Shear & Deflection (`computed`)
- Evolved `5` random unit-tangent seeds from interior `x_0 = sum_{c=0}^9 (-C_{10}^{-1})_{:,c}` (normalized) across `b in {1e-6, 1e-5, 1e-4, 1e-3, 1e-2}` over `500` wall bounces (`mean L_500 = 7.97571`):
  - `b = 1e-6`: `lam_lin = 0.995216` (`99.52%` of exact `H^9` rate `1.0`), `lam_500 = 0.913068` (matching `(1/L_500) ln(cosh(L_500)) = 0.91309`), `d_500 = 0.001469`, `k_split = 381.4` (`L_split = 6.131`), `theta_folded = 0.561942` rad, `theta_unfolded = 0.001469` rad.
  - `b = 1e-5`: `lam_lin = 0.946280`, `lam_500 = 0.901584`, `d_500 = 0.013252`, `k_split = 257.4` (`L_split = 4.128`), `theta_folded = 0.573651` rad, `theta_unfolded = 0.014688` rad.
  - `b = 1e-4`: `lam_lin = 0.775096`, `lam_500 = 0.857487`, `d_500 = 0.093510`, `k_split = 120.6` (`L_split = 2.037`), `theta_folded = 1.637652` rad, `theta_unfolded = 0.146605` rad.
  - `b = 1e-3`: `lam_lin = 0.404320`, `lam_500 = 0.652334`, `d_500 = 0.258939`, `k_split = 23.4` (`L_split = 0.381`), `theta_folded = 1.724623` rad, `theta_unfolded = 1.259894` rad.
  - `b = 1e-2`: `lam_lin = 0.359177`, `lam_500 = 0.423551`, `d_500 = 0.345135`, `k_split = 5.6` (`L_split = 0.105`), `theta_folded = 1.671691` rad, `theta_unfolded = 2.866086` rad.
- **Focusing check:** `0` focusing events whenever `w_1 == w_2`. Across `3,988` same-prefix steps (`w_1[:m] == w_2[:m]` and `|len(w_1)-len(w_2)| <= 1`), `1` transient wall-straddling step (`seed=2, step=364, b=1e-6`, where `len(w_1)=365, len(w_2)=366`) dipped by `-9.67e-6` before ray 1 crossed the same wall; after `w_1 != w_2`, `2,154` folded contractions occur solely from chamber re-folding. Inward-tilted rays (`alpha = 0.5, 1.0, 2.0`, `150` bounces, `L = 2.482234`) match free `H^9` Jacobi `b_0 |cosh(L) - alpha sinh(L)|` (`0.00030547, 0.00000836, 0.00058587`) to `< 1e-8`, confirming walls have zero focal power.

### Part (7c): Exact `E_{10}` Cartan Kasner Exponents (`shape, not a result`, `computed`)
- **DeWitt exact embedding:** `Phi^T G_{DeWitt} Phi == C_{10}` verified identically (`0` Fraction error).
- **Lehmer eigenvector `v_Lehmer`:** Computed as an exact degree-9 polynomial vector over `Q(lambda_Lehmer)` (`M_{D10} v_alg = t v_alg` and `B_{10}(v_alg, v_alg) = 0` mod `P_Lehmer(t)`). Normalized `10`-component Kasner tuple `p_1..p_{10}` satisfies `sum_{A=1}^{10} p_A == 1` and `sum_{A=1}^{10} p_A^2 == 1` **identically mod `P_Lehmer(t)`**! Sorted numerical values (`lambda_Lehmer = 1.176280818260`): `[-0.440859, -0.224928, -0.166013, -0.041357, 0.114704, 0.157284, 0.247377, 0.360167, 0.456054, 0.537572]` (9-component truncation `sum_{i=1}^9 p_i = 0.885296`, `sum_{i=1}^9 p_i^2 = 0.986843`). In `9+1` `E_8 (+) U` orthonormal coordinates, `sum_{i=1}^9 u_i^2 = 1.000000000000006` (`sum u_i = -1.292189`).
- **`200` `E_{10}` billiard epochs (`9,520` total bounces):** Max constraint errors `|sum_{A=1}^{10} p_A - 1| = 4.44e-16`, `|sum_{A=1}^{10} p_A^2 - 1| = 3.80e-14`, `|sum_{i=1}^9 u_i^2 - 1| = 4.40e-14`. All `A_9` bounces (`i != 1`) preserve the sorted Kasner tuple to `1.49e-14` (mean `9.865` `A_9` bounces per `s_1` epoch; mean `44.24` `E_9` bounces per `s_{10}` epoch). All `200/200` `s_1` electric bounces have `s_{123} < 0` and match the exact `D = 11` BKL bounce transition law to `6.99e-15`.

### Part (7d): Dynamical Scattering Past `s_{p(0)}` and `B_body` (`computed`)
- Proved `D_{10}(e_f) == e_L` identically, which forces left-Perron ratio `u_L / u_f == lambda_Lehmer = 1.176280818260` (`1.176231507` at `t=60`).
- **`s_{p(0)}` (`t_in = 0`, `d = 2..36`):** Exact `cosh d_{H9} = 1 + d^2/8` (`3/2` at `d=2` to `163` at `d=36`, `d_{H9} = 0.9624 -> 5.7869`, log-log slope `0.8428`); immediate `E_8` tilt `|x'/L'|` decays (`0.7071 -> 0.3158`, tail slope `-0.8195` for `M^2=2`, `-0.9097` for null `q_0`, approaching `-1`); `theta_{E8}(t=60)` is suppressed to `6.8e-5 .. 1.5e-4` rad; asymptotic clock ratio `(L+f)_{scat}/(L+f)_{ctrl}` at `t = 60` rises toward constant `lambda_Lehmer` (`1.0793 -> 1.1852` for `M^2=2` orth, `1.0489 -> 1.1825` non-orth, `1.0665 -> 1.1807` null `q_0`), i.e. a constant `+17.6%` offset with no `1/r` Shapiro delay.
- **`B_body` (`t_in = 0` and `t_in = 10, 14`):** `d_{H9}` grows (`2.559 -> 6.043` at `t_in=0`, `4.290 -> 8.527` at `t_in=10`), immediate tilt approaches `2 r_0` (`2.404 -> 2.774`), and asymptotic clock ratio stays `O(1)` constant (`~5.3..7.8` at `t_in=0`, `~4.0..4.4` at `t_in=10`, `~3.4..3.6` at `t_in=14`) with zero `1/r` bending or `1/r` delay.
- **`s_{p(0)}` at `t_in = 10` vs `t_in = 14`:** At `t_in = 10` for `x` built on `ortho[1..4]`, `d_{H9} = 0.0` and `clock_ratio = 1.0` identically because `D_{10}^{-10}(p(0)) = ((-1,-1,-2,-2,-2,-2,-1,0), 0, 0)` is orthogonal to `w_9` and `ortho[1..4]`; at `t_in = 14`, deflection reappears (`d_{H9} = 1.763 -> 5.553`, `clock_ratio ~ 0.983`).

---

## Failed Predictions, Surprises, Slips, and Limits

### Failed Predictions / Surprises (Reported Plainly)
1. **Partial surprise (`t_in = 10` for `s_{p(0)}`):** We did not anticipate that `D_{10}^{-10}(p(0))` collapses to a pure `E_8` root `((-1,-1,-2,-2,-2,-2,-1,0), 0, 0)` with `L = 0, f = 0`, causing `M2_orth_sp0_tin10` to have exact `0.0` deflection for all `d` on `ortho[1..4]`. Adding `t_in = 14` confirmed generic `t_in` yields nonzero `O(ln r)` deflection and constant clock-ratio offset.
2. **Noisy finite-`r` slope on `(L+f)` deviation from `lambda_Lehmer` (`d = 12..36`):** The `d = 12..36` fit of `|clock_ratio_t60 - u_L/u_f|` gave `-1.31` (`M^2=2` orth) and `-3.04` (non-orth) rather than clean `-1` or `-2` because unit-circle Salem modes at `t = 60` (`O(1) / lambda_Lehmer^{60} ~ 5e-5`) and `O(sqrt(d))` / `O(1)` terms cross over around `d ~ 20`.
3. **Clarification on `(p_1..p_9)` vs `(p_1..p_{10})`:** `C_{10}` embeds into `10` DeWitt spatial dimensions `(p_1..p_{10})` (`D = 11` BKL) satisfying `sum_{A=1}^{10} p_A = 1, sum_{A=1}^{10} p_A^2 = 1`, while `9`-component `E_8 (+) U` velocity `(u_1..u_9)` satisfies `sum_{i=1}^9 u_i^2 = 1` without `sum u_i = 1`.

### Slips Fixed Before Final Run
1. Lowered interior-point pairing assertion in `(7b)` from `p < -0.05` to `p < -0.02` (exact symmetric incenter `sum_{c=0}^9 w_c` has pairing `-1/sqrt(1240) = -0.028398`, corresponding to hyperbolic wall distance `0.02008 > 1e-2`).
2. Fixed `(7b)` wall-divergence detection to compare common prefix `w_1[:m] == w_2[:m]` (`|len(w_1)-len(w_2)| <= 1`) instead of `w_1 == w_2` (which had triggered falsely at `k = 3.4` due to `O(b)` arrival lag on the same wall), and removed a duplicate `same_focus_b = 0` reset inside the seed loop.
3. Removed an aborted `while` loop stub in `(7c)` before the clean billiard epoch loop.

### Limits
- Pure Python 3.9 stdlib only (`int`, `Fraction`, `math`, `random`, `json`).
- `(7b)` billiard integration and `(7c)` 200-epoch tracking use IEEE 754 `float` (with cancellation-free `asinh`/`asin` distance/angle formulas and periodic re-orthonormalization every 25 bounces; constraint drift `< 4.4e-14`); `(7a)`, `(7c)` Lehmer eigenvector, and `(7d)` dynamics are exact (`int` / `Fraction` / `Q(lambda_Lehmer)`).
- One round, not yet read by a hostile reader; no Lean proof; zero comparisons with measured physical values.

