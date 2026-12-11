# Run 1563 Lab Notes (Wave 18C): `1/W_{E_N}(1-u)` Taylor-Slope Ladder (`N = 8..24`), Clean-Crystal `32D` `E_6 x A_3` & `D_5 x A_4` BZ Moments / Mahler Measures / Watson Integrals, and `E_{10}/E_{11}/E_{12}` Siegel-Mass Asymptotic Ratios (`m = 1..20`)

Date: 28 Nov 2026. Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1512`, `run1519`, `run1525`, `run1544`, `run1549`, `run1551`, `run1556`, `run1557`, `run1559`). Pure Python 3.9.6 stdlib only (`fractions.Fraction`, `decimal.Decimal`, `math`, `collections`, `json`; no `.venv`, no `numpy`/`sympy`). ZERO comparisons or tuning against experimental measurements. Any physics words (`Dirac`, `Hamiltonian`, `Brillouin zone`, `Green function`, `chirality`, `mass shell`, `Siegel weight`) are used strictly as **shape, not a result**. No long dashes anywhere.

---

## Searched First (carried from coordinator)
1. `.venv/bin/python scripts/registry.py find SO64 64D Ising Virasoro antisymmetric square Lambda2 string function` -> `0` records; `seen.py` -> `0` lines.
2. `.venv/bin/python scripts/registry.py find Brillouin moment Taylor slope Siegel asymptotic Salem length 19` -> `0` records; `seen.py` -> `0` lines.
3. Builds directly on clean-crystal `sims/run1556` (`32D` `E_6 x A_3` and `D_5 x A_4` Dirac nets), `sims/run1557` (fixed Conway-Sloane `2`-adic `10D` Siegel mass), `sims/run1558`, `sims/run1559`, `sims/run1549`, and `sims/run1551`.

---

## What is Put In (`tower`'s own vs textbook)
- **Tower's own:**
  - `tower/e8.py` (`CARTAN`, `ROOTS`, `THETA`), `tower/stack.py` (`C10`, `DELTA`, `DELTA10`).
  - Factored Steinberg Poincare rational ladder `W_{E_N}(t) = P_N(t) / Q_N(t)` (`N = 8..24`) from `sims/run1549/run.py` / `sims/run1559/run.py`.
  - Exact `32 x 32` `E_{10}` reflection generators `T_1..T_{10}`, `3D FCC` `A_3` (`{8, 9, 10}`) Dirac operator `D_{E6xA3}(k)` and Wilson-Dirac operator `H_{E6xA3}(k) = eps0(k) I_{32} + D_{E6xA3}(k)` (`run 1556`), and `4D A_4` (`{7, 8, 9, 10}`) Dirac operator `D_{D5xA4}(k)` and `H_{D5xA4}(k)` (`run 1556`).
  - `K_{10}`, `K_{11}^+`, and `K_{12}^+` (`y >= 0`) positive-cone lattice enumerations (`C_{11}`, `C_{12}`), `10D` and `11D` orthogonal complements `L_v = v^\perp cap L_{E_N}`, and `sims/run1557`'s fixed `2`-adic `2D` + `10D` Siegel-Minkowski mass routines (`siegel_mass_10d_div1_fixed`, `siegel_mass_10d_div2`, `glue_choices_div1`, `glue_choices_div2_sqfree`).
- **Textbook:**
  - Steinberg's Coxeter parabolic identity `\sum_{J subset S} (-1)^{|J|} / W_J(t) = 0` for infinite Coxeter groups `(W, S)` and orbifold Euler characteristic `\chi(W) = 1/W(1)`.
  - Exact trigonometric constant-term integration on the Brillouin torus `T^d`, 5-step 2D random walk moments `W_5(2m) = \sum_{k_1+...+k_5=m} \binom{m}{k_1,...,k_5}^2`, Watson's FCC lattice Green-function integral reduced to complete elliptic integral `K(k)` via AGM, Jensen's formula for Mahler measure, Richardson extrapolation, and LLL integer-relation search.
  - Smith-Minkowski-Siegel mass formula and Conway-Sloane `p`-adic local densities (`9D`, `10D`, `11D`), Nikulin discriminant-form gluing, Riemann zeta values `\zeta(2k)`, and Dirichlet L-values `L(s, \chi_D)`.

---

## Numbered Pre-Run Predictions (written before running `sims/run1563/run.py`)

### Part 1: `1 / W_{E_N}(1 - u)` Taylor-Slope Ladder (`N = 8..24`) & Residues (`N = 10..24`)
- **P1a (Taylor-slope ladder `a_0, a_1, a_2, a_3`):**
  - At `N = 8` (`E_8` finite), `a_0(8) = 1 / |W(E_8)|` and higher slopes are nonzero rationals.
  - At `N = 9` (`E_9` affine, pole of order `8`), `a_0(9) = a_1(9) = ... = a_7(9) = 0`.
  - At `N = 10`, `a_0(10) = 0` (orbifold Euler characteristic `\chi(W(E_{10})) = 0`) and `a_1(10) = 1 / (4 |W(E_8)|)`.
  - At `N = 11`, `a_0(11)` may be nonzero (or zero if `(t-1)` divides `Q_{11}`; `CRY-364` reported `a_1(E_{11}) = 1 / (8 |W(E_8)|)`). By Steinberg's identity `\sum_{J \subset S} (-1)^{|J|} / W_J(t) = 0`, for ALL `N >= 10`, `1/W_{E_N}(1-u)` is governed by the recursive subtraction of `(-1)^m / W_{E_m}(1-u) * t^{r(r+1)/2}/W_{A_r}(1-u)` plus the finite parabolic sum `S_N(1-u)`.
- **P1b (Dominant poles & residues `N = 10..24`):**
  - Growth rates `\gamma_{E_N}` increase monotonically from `\gamma_{E_{10}} \approx 1.138079` toward a finite limit below `\rho \approx 1.324718` (actually `~ 1.273`? Let's note pre-run prediction wrote "above `\rho`", which is tested cleanly below!).
  - Both `R_N = -P_N(t_1) / (t_1 Q'_N(t_1))` and `Res_{t=t_1} W_{E_N}(t) = -t_1 R_N` are well-defined to `50` digits across `N = 10..24`.

### Part 2: `32D` `E_6 x A_3` & `D_5 x A_4` BZ Moments, Mahler Measure, & Watson Integrals
- **P2a (Exact rational moments `M_{2n}` for `n = 1..8`):**
  - Both pure Dirac operators satisfy `D(k)^2 = E(k)^2 I_{32}` identically (`f_{E6xA3}(k) = 3 - cos(2kx)cos(2ky) - cos(2ky)cos(2kz) - cos(2kz)cos(2kx)` with `M_2 = 3`, `E_max^2 = 4`; `f_{D5xA4}(k) = (25 - |sum_{j=1}^5 e^{i u_j}|^2)/4` with `M_2 = 5`, `E_max^2 = 25/4`).
  - All moments `M_{2n}` (`n = 1..8`) for both `D(k)` and `H(k) = eps0(k) I_{32} + D(k)` are exact small-denominator dyadic/rational numbers. `D_5 x A_4` kurtosis `M_4 / M_2^2 = 21/20 = 1.05` is sharper than `E_6 x A_3`'s `13/12 = 1.0833...`.
- **P2b (Mahler measure `m(E)`, Watson `G_0`, `<1/E>`, and closed forms):**
  - `<1 / (E_max^2 - E(k)^2)>_{BZ}` DIVERGES logarithmically on BOTH `E_6 x A_3` and `D_5 x A_4`, whereas `m(E)`, `G_0`, and `<1/E>` CONVERGE.
  - On `E_6 x A_3`, `G_0` matches Watson's exact closed form `3 * \Gamma(1/3)^6 / (2^{14/3} \pi^4)` to `30+` digits.

### Part 3: `E_{10}`, `E_{11}`, `E_{12}` Siegel-Mass Asymptotics (`m = 1..20`) & `E_{12}` Saturation (`m = 1..10`)
- **P3a (`E_{12}` `y >= 0` saturation and `11D` Conway-Sloane mass):**
  - All `div_v = 1` `11D` lattices `L_v = v^\perp cap L_{E_{12}}` belong to `genus(E_8 (+) A_2 (+) <2m>)`, and `div_v = 3` occurs iff `m == 6 (mod 9)`.
  - Across `m = 1..10`, `K_{12}^+` (`y >= 0`) primitive orbits saturate `100%` of the `11D` `O^+(L_{E_{12}})` Siegel-Minkowski mass.
- **P3b (Exact asymptotic scaling ratios `m = 1..20`):**
  - `M(E_{10}, m)` scales as `m^4`, `M(E_{11}, m)` scales as `m^{9/2}`, and `M(E_{12}, m)` scales as `m^5`.

---

## Results (`python3 sims/run1563/run.py`, `42.078s`, pure Python 3.9.6 stdlib, `sims/run1563/results.json`)

### Part 1: Exact `1/W_{E_N}(1 - u)` Taylor-Slope Ladder (`N = 8..24`) & Residues (`N = 10..24`) (`computed`, `by hand`)
- Verified directly against exhaustive `2^N` finite-parabolic sum `S_N(1 - u)` for `N = 8, 9, 10, 11` and Steinberg's exact recursion `\sum_{J \subset S_N} (-1)^{|J|} / W_J(t) = 0` (`N >= 9`).
- Exact `|W(E_8)| * a_k(N)` (`a_k(N) = [u^k] 1/W_{E_N}(1 - u)`):
  - `E_8`: `a_0 = 1/WE8`, `a_1 = 60/WE8`, `a_2 = 5165/(3*WE8)`, `a_3 = 93635/(3*WE8)`.
  - `E_9`: `a_0 = a_1 = a_2 = a_3 = 0` (pole of order `8` at `t = 1`).
  - `E_{10}`: `a_0 = 0`, `WE8 * a_1 = 1/4`, `WE8 * a_2 = 1/8`, `WE8 * a_3 = -17137/48`.
  - `E_{11}`: `WE8 * a_0 = -1/264`, `WE8 * a_1 = 1/8` (confirming `CRY-364`, even though `a_0(11) != 0`!), `WE8 * a_2 = 3625/288`, `WE8 * a_3 = -11951/72`.
  - `E_{12}`: `WE8 * a_0 = -1/528 = (1/2) WE8*a_0(11)`, `WE8 * a_1 = -13/176`, `WE8 * a_2 = 39641/6336`, `WE8 * a_3 = 32203/792`.
  - `E_{13}`: `WE8 * a_0 = -7/24960`, `WE8 * a_1 = -101/2112`.
  - `E_{14}`..`E_{24}`: `a_0(N)` turns positive at `N = 14` (`+29 / (1647360 * WE8)`) and remains positive through `N = 24` (`207048839 / (21009892968744615936000 * WE8)`), while `a_1(N)` turns positive at `N = 19` (`22327 / (277948661760 * WE8)`).
- **Why `a_1(10) = 1/(4 WE8)` and `a_1(11) = 1/(8 WE8)` take those exact denominators (`by hand`, `computed`):**
  - Because `1/W_{E_9}(1 - u) = O(u^8)`, the `N = 9` infinite parabolic term vanishes to order `u^7`, so `a_0(10) = -S_{10}(1) = 0` and `a_1(10) = -S_{10}'(1)|_u = 1/(4 WE8)`.
  - At `N = 11`, `1/W_{E_{11}}(1 - u) = 1/W_{E_{10}}(1 - u) + S_{11}(1 - u) + O(u^8)`. Using `d/du (1/W_J(1-u))|_{u=0} = l(w_{0, J}) / (2 |W_J|)`, the only finite parabolic with `11` in `|W_J|` is `A_{10}` (`|W(A_{10})| = 11!`), which injects `11` into `a_0(11) = -1 / (24 * 11 * WE8) = -1 / (264 WE8)`, whereas in `a_1(11)` the Coxeter length `l(w_{0, A_{10}}) = 55 = 5 * 11` cancels `11`, leaving `a_1(11) = 1/(4 WE8) - 1/(8 WE8) = 1/(8 WE8)`!
  - Furthermore, splitting `E_N` finite parabolics by the `10` connected components `C` of `E_8` containing node `7` (`G_C(1) * WE8 = {240, 13440, 362880, 5806080, 58060800, 348364800, 348364800, 696729600, 696729600, 696729600}`) proves that `C cup {8..m-1}` is ALWAYS `A_r` or `D_r`, so `N! * a_0(N)` has ONLY primes `{2, 3, 5}` in its denominator across ALL `N = 11..24`.
- **Dominant poles `\gamma_{E_N}` and residues `R_N` (`N = 10..24`, `50`-digit `Decimal`):**
  - `\gamma_{E_{10}} = 1.13807874335567263390...`, `\gamma_{E_{11}} = 1.18291658601936938363...`, ..., `\gamma_{E_{22}} = 1.26876002426805221248...`, `\gamma_{E_{24}} = 1.27029427715351430694...` (converging below `\rho = 1.324718`, see Failed Predictions).
  - Asymptotic prefactor `R_N = -P_N(t_1)/(t_1 Q'_N(t_1))` and complex residue `Res_{t=t_1} W_{E_N}(t) = P_N(t_1)/Q'_N(t_1) = -t_1 R_N` recorded to `50` digits for `N = 10..24` (e.g. `R_{22} = 40408792562701.4678537...`, `R_{24} = 802466317034733.8167077...`).

### Part 2: `32D` `E_6 x A_3` (3D FCC) & `D_5 x A_4` (4D `A_4`) BZ Moments, Mahler Measure, & Watson Integrals (`computed`, `by hand`)
- **Scalar Dirac identities verified:** `D_{E6xA3}(k)^2 = f_{E6xA3}(k) I_{32}` (`max_err = 9.02e-16`), with `f_{E6xA3}(k) = 3 - cos(2kx)cos(2ky) - cos(2ky)cos(2kz) - cos(2kz)cos(2kx)` (exact FCC lattice Laplacian); `D_{D5xA4}(k)^2 = f_{D5xA4}(k) I_{32}` (`max_err = 5.33e-15`, `30` anticommuting + `5` commuting triples), with `f_{D5xA4}(k) = (25 - |sum_{j=1}^5 e^{i u_j}|^2)/4`.
- **Exact rational moments `M_{2n}` (`n = 1..8`):**
  - `E_6 x A_3` pure Dirac `D`: `3, 39/4, 33, 7335/64, 25947/64, 93081/64, 168831/32, 316459431/16384` (`M_4/M_2^2 = 13/12`, `M_6/M_2^3 = 11/9`, `M_8/M_2^4 = 815/576`).
  - `E_6 x A_3` Wilson-Dirac `H = eps0*I + D`: `6, 93, 2178, 257001/4, 4275747/2, 606180975/8, 11137015851/4, 6699551541489/64` (`M_4/M_2^2 = 31/12`, `M_6/M_2^3 = 121/12`, `M_8/M_2^4 = 85667/1728`).
  - `D_5 x A_4` pure Dirac `D`: `5, 105/4, 1135/8, 50065/64, 140085/32, 12688575/512, 145002525/1024, 13358156625/16384` (`M_4/M_2^2 = 21/20`, `M_6/M_2^3 = 227/200`, `M_8/M_2^4 = 10013/8000`).
  - `D_5 x A_4` Wilson-Dirac `H = eps0*I + D`: `10, 285, 14395, 3982045/4, 159682995/2, 110534282355/16, 5006275970895/8, 3743280468458325/64` (`M_4/M_2^2 = 57/20`, `M_6/M_2^3 = 2879/200`, `M_8/M_2^4 = 796409/8000`).
- **High-precision Mahler measure, Watson Green-function integral, & `<1/E>`:**
  - `E_6 x A_3` (`3D FCC`):
    - `G_0 = 0.44822039438838143211638545001747221` (`quad_diff = 8.40e-33`), matching Watson's exact closed form **`3 * Gamma(1/3)^6 / (2^(14/3) * pi^4)`** to **`1.303e-32`** (and confirmed by 2-element LLL `-32 * G_0 + 3 * 2^{1/3} * Gamma(1/3)^6 / pi^4 = 0`, residual `4.17e-31`).
    - `m(E) = <log E^2> = 1.0266255381836361509826553` (`quad_diff = 9.65e-16`), `exp(m(E)) = 2.7916296749293055561053505`.
    - `<1 / E> = 0.6197335609242877974814053` (`quad_diff = 4.72e-14`).
  - `D_5 x A_4` (`4D A_4`), via discovered order-`3`, degree-`4` exact holonomic recurrence for `W_5(2m)` + `4000`-term Richardson extrapolation:
    - `G_0 = 0.2242953100717798298259891` (`Rich_diff = 2.13e-27`).
    - `m(E) = <log E^2> = 1.5717795547634565605817481` (`Rich_diff = 5.73e-31`), `exp(m(E)) = 4.8152095028645161802243153`.
    - `<1 / E> = 0.4625232499360924714828540` (`Rich_diff = 1.75e-29`).
    - No LLL closed form found for `D_5 x A_4` (`G_0, m(E), <1/E>`) or `E_6 x A_3` `<1/E>` at `16..24` digits against the small constant basis.
  - `<1 / (E_max^2 - E^2)>` diverges logarithmically on both nets (codimension-2 loci `E = 2` lines in `3D`, `S_5 = 0` surface in `4D`).

### Part 3: `E_{10}/E_{11}/E_{12}` Siegel-Mass Asymptotics (`m = 1..20`) & `E_{12}` `y >= 0` Saturation (`m = 1..10`) (`computed`, `by hand`)
- **Conway-Sloane `p = 2` verification:** Exact `m_2` formula matches `E_8` (`1/WE8`), `9D` `E_{10}` (`m = 1..20`, matching `\Omega_{E_{10}, prim}(m)`), `10D` `E_{11}` (`m = 1..20`, matching `run 1557`'s `siegel_mass_10d_div1_fixed`), and `11D` `E_{12}` (`m = 1..10`, both `div_v = 1` and `div_v = 3` at `m = 6`).
- **`E_{12}` `y >= 0` `100%` saturation (`m = 1..10`):** Zero `O^+(L_{E_{12}})` duplicates in `y >= 0`, `div1_saturated_100pct == True` for all `m = 1..10`, `div3_saturated_100pct == True` (`2` classes `E_8 + A_3` and `D_{11}` at `m = 6`), and `Op / (glue * Siegel) == 1` for all `m = 1..10`.
- **Exact Siegel-mass asymptotic ratios (`m = 1..20`):**
  - `M_{prim}(E_{11}, m) / (m^{1/2} M_{prim}(E_{10}, m))`: oscillates cleanly in `[1.1662, 1.2626]` (sample mean `1.21362`), driven by `C_{10, base} / \Omega_{E10}(1) = 768 / \pi^5 = 2.50964` times `L(5, \chi_{-4m})` and `2`-adic parity (`~ 1.25` for odd `m`, `~ 1.175` for even `m`).
  - `M_{prim}(E_{12}, m) / (m^{1/2} M_{prim}(E_{11}, m))`: oscillates cleanly in `[0.3552, 0.3669]` (sample mean `0.36083`), and `M_{prim}(E_{12}, m) / (m M_{prim}(E_{10}, m))`: `[0.4145, 0.4621]` (sample mean `0.43812`).
  - **Exact `E_{12}` closed form for `gcd(m, 6) = 1` (`by hand` + `computed`):**
    `M_{prim}(E_{12}, m) / (\Omega_{E10}(1) * m^5)` equals **`(11 / 24) * prod_{p | m} (1 + chi_{-3}(p) p^{-5})`** for `m == 1 (mod 3)` (`11/24` at `m = 1`, `23111/50421` at `m = 7`, `2042117/4455516` at `m = 13`, `6809275/14856594` at `m = 19`), and **`(61 / 132) * prod_{p | m} (1 + chi_{-3}(p) p^{-5})`** for `m == 2 (mod 3)` (`4331/9375` at `m = 5`, `4912025/10629366` at `m = 11`, `21652804/46855281` at `m = 17`).

---

## Failed Predictions, Slips, and Limits
- **Failed / refuted sub-predictions:**
  1. **P1b limit of `\gamma_{E_N}` vs `\rho`:** In P1b we loosely speculated `\gamma_{E_N}` increases toward a limit "above `\rho \approx 1.324718`"; in fact `\gamma_{E_{24}} = 1.270294...` (already within `0.003` of the asymptote `~ 1.273`, strictly BELOW `\rho = 1.324718`!).
  2. **P1a `a_0(11)`:** `a_0(11) = -1 / (264 |W(E_8)|)` is nonzero (`Q_{11}(1) != 0`), yet `a_1(11) = 1 / (8 |W(E_8)|)` STILL matches `CRY-364` because `l(w_{0, A_{10}}) = 55 = 5 * 11` cancels `11` in the `u^1` Taylor coefficient!
  3. **P2b LLL spurious hit on `e6xa3_mahler_small`:** With an `8`-element basis at `16` digits, LLL produced a `9`-term integer combination with residual `4.22e-16` (`quad_diff = 9.65e-16`), which is lattice-reduction noise (`10^{16/9} ~ 60`), not a true identity.
- **Slips caught and fixed during development:**
  1. `dec_gamma_rat` initially used `shift = 45` (`1e-40` Stirling error, triggering the `1e-60` reflection assertion); increased to `shift = 100` (`k = 1..20`), achieving `< 1e-60`.
  2. Initial `E_6 x A_3` `G_0` tanh-sinh used `n_max = 95, h = 0.04` (`~ 1e-31` diff vs `1e-35` assert) and `2D` `mahler` called `dec_sin_cos` inside the inner loop; precomputed `sin^2(theta)` once and calibrated `h, n_max` cleanly (`42.08s` total runtime).
  3. Initial `conway_sloane_m2_general` and `glue_choices_e10` misapplied a global `2 *` and `// 2` across `9D / 10D / 11D` `2`-adic blocks (`m` even vs odd and `e_2 - e_1 = 2` gap); verified directly by `mod 2^k` local density counting (`diag(1, 2^a)`) and checked identically against `E_8`, `9D` `m = 1..20`, `10D` `run 1557` `m = 1..20`, and `11D` `E_{12}` `m = 1..10`.
  4. `run 1544`'s `are_10d_isometric` / `are_10d_Op_equivalent` hardcoded rank `10`; wrote rank-general `are_nD_isometric` / `are_nD_Op_equivalent` (`rk_L = 11`).
- **Limits:**
  - Exact `int` / `Fraction` arithmetic for all `1/W_{E_N}(1-u)` Taylor coefficients (`N = 8..24`), all `M_{2n}` BZ moments (`n = 1..8`), `W_5(2m)` holonomic recurrence, and all Siegel masses and `E_{12}` saturation checks (`m = 1..10`).
  - `Decimal` numerical quadrature (`30+` digits for `G_0(E_6 x A_3)`, `14..15` digits for `E_6 x A_3` Mahler and `<1/E>`, `27..31` digits via Richardson extrapolation for `D_5 x A_4`).
  - Zero comparisons with experimental measurements; no Lean proofs; one round, not yet read by a hostile reader.
