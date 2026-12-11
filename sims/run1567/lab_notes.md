# Run 1567 Lab Notes (Wave 19C): Exact EGF for `chi(W(E_N))`, Modular Limit `F_inf(t) = 0`, `E_{13}` (`det = -4`) Saturation & 12D Siegel-Mass Closed Form, and 30-Digit Mahler-Measure / Elliptic L-Value LLL Checks

Date: 28 Nov 2026. Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1525`, `run1540`, `run1544`, `run1549`, `run1551`, `run1557`, `run1559`, `run1563`). Pure Python 3.9.6 stdlib only (`fractions.Fraction`, `decimal.Decimal`, `math`, `collections`, `json`; no `.venv`, no `numpy`/`sympy`). ZERO comparisons or tuning against experimental measurements. Any physics words (`Dirac`, `Brillouin zone`, `Green function`, `Siegel weight`, `elliptic conductor`) are used strictly as **shape, not a result**. No long dashes anywhere.

---

## Searched First (carried from coordinator)
1. `python3 scripts/registry.py find Bott periodicity Arf invariant 128D O-minus Potts L=3 Lambda3` -> `0` records; `seen.py` -> `0` lines.
2. `python3 scripts/registry.py find Mahler conductor elliptic curve Euler generating function Salem length 21 23` -> `0` records; `seen.py` -> `0` lines.
3. Builds directly on clean-crystal `sims/run1549`, `sims/run1557`, `sims/run1559`, and `sims/run1563`.

---

## What is Put In (`tower`'s own vs textbook)
- **Tower's own:**
  - `tower/e8.py` (`CARTAN`, `ROOTS`, `THETA`), `tower/stack.py` (`C10`, `DELTA`, `DELTA10`).
  - `E_N` Cartan matrices `build_cN(N)` (`N >= 8`), factored Steinberg Poincare rational series `W_{E_N}(t) = P_N(t)/Q_N(t)` (`run 1549`, `run 1559`, `run 1563`), and the 10 connected `E_8`-node-7 components `C` (`G_C(t)`).
  - Clean-crystal `32D` `E_6 x A_3` (`3D FCC`) and `D_5 x A_4` (`4D A_4`) Dirac dispersions (`run 1556`, `run 1563`).
  - `K_{10}`, `K_{11}^+`, `K_{12}^+`, and `K_{13}` / `K_{13}^+` (`C_{13}` of determinant `-4`), and `12D` orthogonal complements `L_v = v^perp cap L_{E_{13}}`.
- **Textbook:**
  - Steinberg's parabolic identity `\sum_{J \subset S} (-1)^{|J|} / W_J(t) = 0`, Euler's `q`-binomial theorem (`(-(1-t)z; t)_inf`), Euler's function `\phi(t) = (t; t)_inf`, and Hurwitz's theorem.
  - Smith-Minkowski-Siegel mass formula, Conway-Sloane (1988) `p`-adic local densities, Nikulin discriminant-form gluing, Riemann zeta `\zeta(2k)`, and real even Dirichlet L-values `L(6, \chi_{D_0})`.
  - Holonomic D-finite recurrences for FCC moments (Joyce 1994), Richardson extrapolation, weight-2 eta-products (`11a, 14a, 15a, 20a, 24a, 32a, 36a`), twist `48a`, weight-3 CM eta-products (`7, 8, 12, 16`), Fricke functional equation, and LLL integer-relation search.

---

## Numbered Pre-Run Predictions (written before running `sims/run1567/run.py`)

### Part 1: Exact Closed-Form EGF for `chi(W(E_N)) = a_0(N)` and Exact Limit Equation `F_inf(t) = 0`
- **P1a (Non-recursive Steinberg closed form and exact EGF `E(z)`):**
  - `1 / W_{E_N}(t) = t^{120} / (W_{E_8}(t) W_{A_{N-9}}(t)) - \sum_C (-1)^{|C|} G_C(t) / W_{C \cup \{8..N-1\}}(t)` for all `N >= 9`.
  - `E(z) := \sum_{N >= 8} a_0(N) z^N = P_E(z) e^z + 2 z e^{z/2} + Q_8(z)` (while `E(-z)` uses `e^{-z}` and `e^{-z/2}`), matching `build_poincare_rational_ladder` (`N = 8..38`) and direct evaluation (`N = 8..50`) identically.
- **P1b (Asymptotic sign flips up to `N = 200`):**
  - Predicted flips at `N = 11 (-), 14 (+), 30 (-)` and NO flip back to `+` before `N = 200` (expecting the flip back to `+` near `N ~ 248..270`).
- **P1c (Exact limit equation `F_inf(t) = 0` and 50-digit `\gamma_inf`):**
  - `(1 - t)^{-N} / W_{E_N}(t) -> F_inf(t)` as `N -> inf` for `|t| < 1`, with unique smallest positive root `t_inf in (0.78, 0.79)`, `\gamma_inf = 1/t_inf ~ 1.273 < \rho`, and exponential convergence `t_1(E_N) - t_inf = O(t_inf^N)`.

### Part 2: `E_{13}` (`det = -4`) `y >= 0` Saturation & `12D` Siegel-Mass Closed Form
- **P2a (`div_v` taxonomy and `y >= 0` saturation):**
  - `div_v in {1, 2, 4}` (`1` always, `2` iff `m == 2 mod 4`, `4` iff `m == 10 mod 16`).
  - Predicted `K_{13}^+` (`y >= 0`) would have `0` `O^+`-duplicates and saturate `100%` of the 12D Siegel mass across `m = 1..6`.
- **P2b (`12D` Siegel mass and `zeta(6)` / `L(6, chi_{D_0})` scaling):**
  - Governed by `C_{11} * 120 * L(6, chi_{D_0}) / pi^6`, scaling as `m^{11/2}`, so `M(E_{13}, m)/(m^{1/2} M(E_{12}, m))` and `M(E_{13}, m)/(m^{3/2} M(E_{10}, m))` stay `O(1)`.

### Part 3: 30-Digit Mahler Measure & Elliptic-Curve `L'(E_C, 0)` LLL / PSLQ Checks
- **P3a:** FCC moments `<P^n>` satisfy an exact order `<= 4` holonomic recurrence, yielding `30+` digits of `m(E_{E6xA3})`.
- **P3b:** Split-point checks `A = 1.0` vs `1.3` for `L'(E_C, 0)` agree to `>= 35` digits; 30-digit LLL cleanly tests for exact rational relations.

---

## Results (`python3 sims/run1567/run.py`, `77.963s`, pure Python 3.9.6 stdlib, `sims/run1567/results.json`)

### Part 1: Exact EGF for `chi(W(E_N))` & Limit Equation `F_inf(t) = 0` (`computed`, `by hand`)
- **P1a HELD 100%:** The 11-term non-recursive closed form matches Steinberg's recursion identically for ALL `N = 8..38`, and the EGF closed form `E(z) = P_E(z) e^z + 2 z e^{z/2} + Q_8(z)` matches `1/W_{E_N}(1)` identically for ALL `N = 8..50`.
  - `P_E(z) = 1 - (3/2) z + (1/2) z^2 - (1/12) z^3 + (1/120) z^4 - (1/1920) z^5 + (1/51840) z^6 - (240 / |W(E_8)|) z^7 + (1 / |W(E_8)|) z^8`.
  - `Q_8(z) = -1 - (3/2) z - (1/2) z^2 - (1/12) z^3 - (1/120) z^4 - (1/1920) z^5 - (1/51840) z^6 - (1 / |W(E_7)|) z^7`.
- **P1b PARTIALLY FAILED:** Flips occurred at `N = 11 (-), 14 (+), 30 (-)` as predicted, **AND** an additional flip back to `+` occurred at **`N = 181 (+)`** (inside `N <= 200`, contrary to our prediction of `N ~ 248..270`). Reason: the positive `z^6 / 51840 = 13440 z^6 / |W(E_8)|` term shifts the upper root of `(N-6)(N-7) - 240(N-6) + 13440 - ... = 0` down to `~ 180.5`. No further flips occur in `182..300`.
- **P1c HELD 100% (after fixing a script exponent slip):**
  - `F_inf(1/2) = 1.31641333813495128645197163404604441931636042122223` agrees with `2^{50} / W_{E_{50}}(1/2)` to `5.128e-15`.
  - `t_inf     = 0.78575966231363763800299956361128817526671931928783` (`50` digits)
  - `gamma_inf = 1.27265377438126605716170932229761866684618479351496` (`50` digits)
  - `rho - gamma_inf = 0.05206418286347996880` (`gamma_inf < rho`).
  - `gamma_{E_N}` converges monotonically from below (`E_{50}: 1.27264947061683327852284888781492361682518303513400`, gap `4.303764e-6`), with `(t_1(E_N) - t_inf) / t_inf^N -> 0.4570...`.

### Part 2: `E_{13}` (`det = -4`) Saturation & `12D` Siegel Mass (`computed`, `by hand`)
- **P2a FAILED FOR `y >= 0` (`K_{13}^+`), HELD FOR `K_{13} = {a >= 0}`:**
  - In `K_{13}^+` (`y >= 0`, `m = 1..6`), there are `0` `O^+`-duplicates, **BUT** `K_{13}^+` captures only part of the 12D mass (`220/361` at `m=1`, `34910/63519` at `m=2`, `13082/25361` at `m=3`, `10879/22382` at `m=4`, `594814/1264807` at `m=5`, `1508888/3336785` at `m=6`; at `m=2`, `div_v=2` saw `D_{12}` (`1/2816`) and missed `E_8 + D_4` (`1/1152`)).
  - **Root cause (discovered and proved):** `L_{E_{13}} = II_{9,1} (+) A_3` is **non-reflective** (`[O^+(L_{E_{13}}) : W(E_{13})] = inf`). The fundamental chamber `K_{13} = {a_{13} >= 0}` contains time-like vectors with negative tail coordinates `y_{10}, y_{11}, y_{12} < 0`, including an infinite family `y^{(n)} = (2n^2+n+2)\Delta_9 + e_9 - n e_{10} - 2n e_{11} - n e_{12}` (`a^{(n)} = (0^8, 1, 2n^2, 1, 2n, 0)`) at `m = 1` for all `n >= 0`.
  - Scanning `K_{13}` (`a >= 0` with negative tail `k`, `q <= 16` at `m=1`, `q <= 36` at `m=2`) achieves **100% exact 12D Siegel-mass saturation**:
    - `m = 1`: `4` `div_v=1` classes (`E_8+A_3+A_1`, `D_{10}+A_1`, `E_7+D_5`, `D_{11}+A_1`) giving `361 / 2112` (`* 1/WE8`), exact match.
    - `m = 2`: `7` `div_v=1` classes (`E_8+A_3`, `D_9+A_3`, `E_7+A_1+A_3`, `D_8+A_3`, `A_{11}`, `D_5+D_7`, `D_{11}`) giving `124 / 33` (`* 1/WE8`), and `2` `div_v=2` classes (`E_8+D_4`, `D_{12}`) giving `31 / 25344` (`* 1/WE8`), exact match.
- **P2b HELD:**
  - `12D` mass prefactor `C_{11} * 120 / Omega_{E10}(1) = 320 / 11` multiplies `L(6, chi_{D_0}) / pi^6 = R_6(D_0) sqrt(D_0)` (e.g. `zeta(6) = pi^6 / 945` at `D_0 = 1`, `m = 2, 8`).
  - For `div_v = 2` (`m = 2k`, `k` odd), `k == 1 (mod 4)` has 2-part `II_{10}^{(0)} (+) II_2^{(1)}` (`3`-fold 2-adic glue), while `k == 3 (mod 4)` (`m=6`) has `II_{10}^{(0)} (+) I_2^{(1)}(det=5, od=2)` (`1`-fold 2-adic glue).
  - Across `m = 1..12`, `M_{prim}(E_{13}, m) / (m^{1/2} M_{prim}(E_{12}, m))` lies in `[0.74179, 0.74724]` and `M_{prim}(E_{13}, m) / (m^{3/2} M_{prim}(E_{10}, m))` lies in `[0.30835, 0.34277]`.

### Part 3: 30+ Digit Mahler Measures & Elliptic L-Value LLL Checks (`computed`)
- **P3a HELD:** Exact order-`3`, degree-`3` holonomic recurrence for FCC `<P^n>` gives `m(E_{E6xA3}) = 1.026625538183635352917959206265794063` (`Rich_diff = 4.37e-32`, vs tanh-sinh `1.51e-19`, refining `run 1563`'s 15-digit value). `D_5 x A_4` gives `m(E_{D5xA4}) = 1.5717795547634565605817481348609114` (`Rich_diff = 9.67e-30`).
- **P3b HELD (and NULL LLL result):** Split-point checks `A = 1.0` vs `1.3` agree to `< 1e-54` for all 8 weight-2 elliptic curves (`C in {11, 14, 15, 20, 24, 32, 36, 48}`) and `< 1e-53` for all 4 weight-3 CM forms (`C in {7, 8, 12, 16}`). 30-digit LLL finds **0** integer relations (`full`, `single_C`, `pair_C`, `classical`, `weight3`) for both `m(E_{E6xA3})` and `m(E_{D5xA4})`.

---

## Slips & Limits
- **Slips caught and fixed before final run:**
  1. Initial `eval_F_inf_and_deriv` used exponent `pw = 8 - lenC` instead of `pw = 7 - lenC` (`W_{A_r}` has `r + 1 = N - 7 + |C|` powers of `(1-t)`), causing `t_inf = 0.480` on run 1; fixing `pw = 7 - lenC` immediately gave `5.128e-15` match to `E_{50}` at `t = 1/2`.
  2. Initial `conway_sloane_m2_e13_and_all` used `p2_mult = 1` instead of `1/2` for `[0: II_{10}, 2: I_2]` (`E_{13}` `div_v=1`, `v_2(m)=1`), and used an ad-hoc `4 x 4` matrix for `div_v = 2` that missed the `k == 3 (mod 4)` 2-adic split (`II_{10} + I_2`) and `1`-fold glue multiplier; replacing it with the exact `U (+) A_3` kernel model and unified `p2_mult` restored 100% saturation (`124/33` and `31/25344` at `m=2`) and tight `[0.7418, 0.7472]` scaling across `m = 1..12`.
  3. Initial `eval_wt3` used `exp(-xb)/xn` instead of `E_1(xb)` in the `s = 3` Fricke split.
- **Limits:**
  - Full `K_{13}` (`a >= 0`, negative tail `k`) saturation was checked explicitly at `m = 1, 2` (with cheap `(div_v, R_dynkin, det_M)` pre-filtering at `m = 2`); `m = 3..12` masses rest on our verified `2D` genus cross-checks and Conway-Sloane local factors.
  - Null LLL results at 30 digits rule out relations with max coefficient `<= 400..1000` in our tested basis, not all possible higher-conductor curves or higher-weight polylogarithmic combinations.
