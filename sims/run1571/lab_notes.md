# Run 1571 Lab Notes (Wave 20C): Higher-Order Euler EGFs (`a_1, a_2`), Universal Residue `R_inf`, `E_{13}` (`m=3`) & `E_{14}` (`det = -5`, 13D) Siegel Mass, and Expanded 30-Digit Mahler / BZ Constant Census

Date: 28 Nov 2026. Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1525`, `run1540`, `run1544`, `run1549`, `run1551`, `run1559`, `run1563`, `run1567`). Pure Python 3.9.6 stdlib only (`fractions.Fraction`, `decimal.Decimal`, `math`, `collections`, `json`; no `.venv`, no `numpy`/`sympy`). ZERO comparisons or tuning against experimental measurements. Any physics words (`Dirac`, `Brillouin zone`, `Green function`, `Siegel weight`, `elliptic conductor`) are strictly **shape, not a result**. No long dashes anywhere.

**Plain-English TL;DR:**
1. **Exact higher-order EGFs (`a_1, a_2`), `50`-digit `R_inf`, and `F_inf(t)` zeros/modularity (`computed`, `by hand`):** Expanding `1 / W_{E_N}(1 - u)` symbolically gives exact closed-form EGFs `E_1(z) = P_{E_1}(z) e^z + R_{E_1}(z) e^{z/2} + Q_{8,1}(z)` (degrees `(10, 3, 7)`) and `E_2(z)` (degrees `(12, 5, 7)`), matching `N = 8..30` identically; sign flips occur at `(12-, 19+, 35-, 184+)` for `a_1` and `(15-, 23+, 39-, 187+)` for `a_2`. The universal `N -> inf` residue limit is `R_inf = -1/(t_inf F_inf'(t_inf)) = 0.0583206219...`, approached by `R_N (1 - t_inf)^N` (`4.34e-5` gap at `N = 50`). `50`-digit exact-Gram-Schmidt LLL finds `0` small-integer algebraic relations (`d = 2..10`) for `t_inf`, `gamma_inf`, and `R_inf`. Using Dedekind-eta `S`-duality, `F_inf(t)` exhibits `7` additional positive zeros in `(0.79, 0.998)` before `t^{120} -> 1` drives `F_inf(t) > 0` for `t > 0.996`.
2. **`E_{13}` (`m = 3`) & `E_{14}` (`II_{9,1} (+) A_4`, `det = -5`, `13D`) Siegel mass and non-reflectivity (`computed`, `by hand`):** Full `K_{13}` (`a >= 0`, up to `q = 64` for `D_{11}`) saturates `100%` of `12D` mass at `m = 3` (`25361/704` across `12` classes). For `E_{14}` (`13D`, odd rank `2k+1 = 13`, purely rational mass via `B_2..B_{12}` with `C_{13} = 691 / (270270 |W(E_8)|)`), `div_v = 5` occurs iff `m == 10, 15 (mod 25)` (`m = 10` in `1..12`, `det = 4` genus of `E_8+D_5`, `D_{13}`, and `(D_{12}+<4>)^+`). `K_{14}^+` (`y >= 0`) captures only `4576/21421` (`m = 1`) and `67446/415291` (`m = 2`), whereas full `K_{14}` (`a >= 0` with negative `A_4`-tail `k`) saturates `100%` at both `m = 1` (`5` classes) and `m = 2` (`12` classes, including two distinct `D_{12}` glue classes `2816 |W(E_8)|` and `5632 |W(E_8)|`).
3. **Exact `42`-digit LLL discovery for `3D FCC` `E_6 x A_3` & `A_2` / `D_4` BZ census (`shape, not a result`, `computed`):** Fixing `round(float(mu))` in `run 1549`'s LLL immediately uncovered the exact identity **`m(E_{E6xA3}) = 8 Lambda(f_{12}, 3) - 2 ln 2 = (48 sqrt(3) / pi^3) L(f_{12}, 3) - 2 ln 2`** (`f_{12} = eta(2t)^3 eta(6t)^3`), verified to **`42` digits** (`4.108e-42`)! Meanwhile `m(E_{D5xA4})`, `m(D_{A2}^2)`, `m(D_4)`, and `G_0(D_4)` remain independent of all tested weight-`2`/`3` CM forms; `E_7 x A_2` (`2D`, honeycomb check `(2/pi) Cl_2(pi/3)` to `8.90e-40`) and `D_4` (`4D`, order-`5` degree-`6` recurrence) moments and `35`-digit constants are tabulated.

---

## Searched First (carried from coordinator)
1. `scripts/registry.py find` and `scripts/seen.py` returned `0` hits on `E14`, `non-reflective`, `gamma_inf`, `Mahler`, `Watson`.
2. Direct predecessor: Wave 19C (`sims/run1567/run.py`, `notes/atlas-stack-web/euler-egf-e13-siegel-and-mahler-lvalues.md`).

---

## What is Put In (`tower`'s own vs textbook)
- **Tower's own:**
  - `tower/e8.py` (`CARTAN`, `ROOTS`), `tower/stack.py` (`C10`, `DELTA`, `DELTA10`).
  - `E_N` Cartan matrices `build_cN(N)` (`N >= 8`), non-recursive `11`-term Steinberg Poincare closed form `1/W_{E_N}(t)` (`run 1567`), and `E_8` node-`7` components `C` (`G_C(t)`).
  - Clean-crystal `K_{13}` (`det = -4`) and `K_{14}` / `K_{14}^+` (`L_{E_{14}} = II_{9,1} (+) A_4`, `det = -5`) cones and orthogonal complements `L_v = v^\perp cap L_{E_N}`.
  - Clean-crystal maximal root-lattice BZ Dirac dispersions (`32D` `E_6 x A_3` FCC and `D_5 x A_4` `4D A_4` from `run 1563`/`1567`, plus `E_7 x A_2` `2D` and `D_4` `4D` from `E_8 -> D_4 x D_4`).
- **Textbook:**
  - Steinberg's parabolic identity, Euler's `q`-binomial theorem, Dedekind eta modular `S`-transformation (`q' = exp(-2 pi / tau)`), LLL lattice reduction.
  - Smith-Minkowski-Siegel mass formula for odd rank (`13D`: `zeta(2)...zeta(12)` via `B_2...B_{12}`), Conway-Sloane local `p`-adic densities, Nikulin discriminant gluing.
  - Holonomic recurrences, Richardson extrapolation, Dirichlet `L(2, chi_{-3})`, `L(3, chi_{-3})`, `L(3, chi_{-4})`, weight-`2` elliptic eta-products, weight-`3` CM Hecke forms, Fricke functional equation.

---

## Numbered Pre-Run Predictions (written before running `sims/run1571/run.py`)

### Part 1: Higher-Order EGFs (`a_1(N)`, `a_2(N)`), `R_inf`, & `50`-Digit `gamma_inf` Algebraicity
- **P1a (Exact closed-form EGFs `E_1(z)` and `E_2(z)`):**
  Symbolic expansion of `1/W_{E_N}(1 - u) = a_0(N) + a_1(N) u + a_2(N) u^2 + O(u^3)` produces exact EGFs `E_k(z) = P_{E_k}(z) e^z + R_{E_k}(z) e^{z/2} + Q_{8,k}(z)` (`k = 1, 2`) with `deg P_{E_1} = 10`, `deg R_{E_1} = 3`, `deg P_{E_2} = 12`, `deg R_{E_2} = 5`, `deg Q_{8,k} <= 8`, matching direct `1/W_{E_N}(1 - u)` identically for `N = 8..30`. Asymptotically `a_1(N) ~ N^{10} / (4 |W(E_8)| N!)` and `a_2(N) ~ N^{12} / (32 |W(E_8)| N!)`; sign flips in `N = 8..300` settle to strictly `+` before `N = 300`.
- **P1b (Universal `N -> inf` residue `R_inf`, `50`-digit LLL, & modular `t -> 1^-` behavior):**
  `R_N * (1 - t_inf)^N -> R_inf := -1 / (t_inf * F_inf'(t_inf))` exponentially with error `O(N t_inf^N)`, reaching `~ 1e-4` at `N = 50`. `50`-digit LLL on `{1, x, ..., x^d}` (`d = 2..10`) finds `0` small-integer algebraic relations (`max|c_i| <= 10^4`) for `t_inf`, `gamma_inf`, and `R_inf`. Using `t = exp(-2 pi tau)`, `F_inf(t)` satisfies the Dedekind-eta modular transformation (`q' = exp(-2 pi / tau)`), growing like `tau^{1/2} exp(pi / (12 tau)) / (|W(E_8)| (2 pi tau)^8)` as `tau -> 0^+`, and possesses a second positive zero `t_2 in (t_inf, 1)`.

### Part 2: `E_{13}` (`m = 3`) & `E_{14}` (`det = -5`, `13D`) Siegel Mass and Saturation
- **P2a (`E_{13}` `m = 3` saturation):**
  Scanning `K_{13}` (`a_{13} >= 0`, including negative tail `k` up to `q <= 60`) recovers all missing `12D` classes at `m = 3` and saturates `100%` of the exact `12D` Siegel mass `M(E_{13}, 3, div_v=1)`.
- **P2b (`E_{14}` `13D` odd-rank Siegel mass and `K_{14}^+` vs `K_{14}`):**
  - `div_v in {1, 5}`: `div_v = 1` always (`det = 10m`); `div_v = 5` occurs if and only if `m == 10 or 15 (mod 25)` (so only `m = 10` in `m = 1..12`, with `det = 4`).
  - Exact `13D` Tamagawa prefactor is `C_{13} = 691 / (270270 * |W(E_8)|)` (from `B_{12} = -691/2730`), giving purely rational `M_{prim}(E_{14}, m)` across `m = 1..12`.
  - `L_{E_{14}}` is non-reflective: `K_{14}^+` (`y >= 0`) misses part of the `13D` mass at `m = 1` (and `m = 2`), while full `K_{14}` (`a_{14} >= 0` with negative `A_4`-tail `k`) saturates `100%` of the exact `13D` mass at `m = 1` (and `m = 2`). Across `m = 1..12`, `M_{prim}(E_{14}, m) / (m^{1/2} M_{prim}(E_{13}, m))` and `M_{prim}(E_{14}, m) / (m^2 M_{prim}(E_{10}, m))` stay `O(1)`.

### Part 3: Expanded `30`-Digit Mahler / BZ Constant Census (`shape, not a result`)
- **P3a (Expanded LLL with higher weight-`3` CM forms and Dirichlet `L(3, chi)`):**
  Weight-`3` CM forms at levels `C in {24 (both signs), 27, 36, 48}` pass Fricke split `A = 1.0` vs `1.3` to `< 1e-40`; `L(3, chi_{-4}) = pi^3 / 32` and `L(3, chi_{-3}) = 4 pi^3 sqrt(3) / 243` hold to `>= 60` digits; `30`-digit LLL finds `0` nontrivial integer relations (`max_coef_norm <= 400..500`) for `m(E_{E6xA3})` and `m(E_{D5xA4})`.
- **P3b (`E_7 x A_2` and `D_4` BZ moments, Watson `G_0`, and Mahler measure):**
  - `A_2` honeycomb `3 + 2(cos x + cos y + cos(x+y))` gives `m(E) = (2/pi) Cl_2(pi/3) = (3 sqrt(3)/(2 pi)) L(2, chi_{-3})` to `30` digits; clean-crystal `D_{A_2}^2 = (3 - (cos x + cos y + cos(x+y)))/2` has `M_2 = 3/2`, divergent `<1/E^2>` (`2D`), and `30`-digit `m(E)` and `<1/E>`.
  - `4D` `D_4` (`D_{D_4}^2 = 6 - P_4`) satisfies an exact order-`5`, degree-`6` holonomic recurrence, yielding exact `M_{2n}` (`n = 1..8`, `M_2 = 6`) and `30+`-digit `G_0(D_4)`, `m(D_4)`, and `<1/D>`.

---

## Results (`python3 sims/run1571/run.py`, `144.078s`, pure Python 3.9.6 stdlib, `sims/run1571/results.json`)

### Part 1: Higher-Order EGFs, `R_inf`, `50`-Digit LLL & Modularity (`computed`, `by hand`)
- **P1a HELD 100%:**
  - `E_0(z)`: `deg P_E = 8`, `deg R_E = 1`, `deg Q_8 = 7`; lead `N^8 / (|W(E_8)| N!)`; flips `(11-, 14+, 30-, 181+)`.
  - `E_1(z)`: `deg P_{E_1} = 10`, `deg R_{E_1} = 3` (`R_{E_1}(z) = z^3 / 4`), `deg Q_{8,1} = 7`; lead `1/4 * N^{10} / (|W(E_8)| N!)`; flips `(12-, 19+, 35-, 184+)`.
  - `E_2(z)`: `deg P_{E_2} = 12`, `deg R_{E_2} = 5` (`R_{E_2}(z) = (3/16) z^3 + (1/9) z^4 + (1/64) z^5`), `deg Q_{8,2} = 7`; lead `1/32 * N^{12} / (|W(E_8)| N!)`; flips `(15-, 23+, 39-, 187+)`.
  - Verified identically against direct `1/W_{E_N}(1 - u)` for all `N = 8..30` and series `[z^N]` for `N = 0..20`.
- **P1b HELD 100% (with refinement on `t -> 1^-` onset):**
  - `F_inf'(t_inf) = -21.82167700536107816057238469119958133375824891531545`.
  - `R_inf = -1 / (t_inf * F_inf'(t_inf)) = 0.05832062192418138370634766058815270137350111346546` (`50` digits).
  - `R_N (1 - t_inf)^N` converges monotonically to `R_inf`: `11.1765` (`N=10`), `0.193678` (`N=15`), `0.088495` (`N=20`), `0.070155` (`N=24`), `0.060436` (`N=32`), `0.058704` (`N=40`), `0.05836406` (`N=50`, gap `+4.344e-5`, `diff / (N t_inf^N) -> 0.1494`).
  - `50`-digit LLL across `d = 2..10`: `0` small-integer algebraic relations (`max|c_i| <= 10^4`) for `t_inf`, `gamma_inf`, and `R_inf` (shortest vector L2 norms match Minkowski pigeonhole `~ 10^{50/(d+1)}`: `d=2 -> 7.16e15` (`t_inf, gamma_inf`), `2.65e16` (`R_inf`); `d=10 -> 34884.25` (`t_inf, gamma_inf`), `26902.75` (`R_inf`)).
  - Modular `t = exp(-2 pi tau)` check: `\phi(t)` via `S`-transform (`q' = exp(-2 pi / tau)`) matches Euler pentagonal to `< 2e-95` (`tau = 0.2, 0.3`). Because `t^{120}` stays `< 1` until `1 - t << 1/120`, `F_inf(t)` oscillates through `7` additional zeros on `(0.79, 0.998)` (`0.8172733070, 0.8493645600, 0.8818423081, 0.9143055697, 0.9459085381, 0.9746379504, 0.9951475115`) before turning positive (`F_inf / asymp = 0.2636` at `tau = 0.0005`, `0.6608` at `tau = 0.0002`).

### Part 2: `E_{13}` (`m = 3`) & `E_{14}` (`det = -5`, `13D`) Siegel Mass (`computed`, `by hand`)
- **P2a HELD (after expanding cutoff from `q <= 60` to `q <= 70`):**
  Scanning `K_{13}` at `m = 3` finds all `12` `12D` isomorphism classes (`E_8+A_3`, `E_7+A_3+A_2`, `E_8+A_2+A_1`, `D_8+A_1+A_1`, `E_7+A_3+A_1`, `A_9+A_1+A_1`, `E_6+A_5`, `D_{10}`, `A_{11}+A_1`, `D_6+D_5`, `A_2+D_9+A_1`, and `D_{11}` at `q = 64, k = [4, 0, -4]`), matching `25361 / 704 / |W(E_8)|` (`100%`).
- **P2b HELD (and `det = 4` genus subtlety discovered at `m = 10, div_v = 5`):**
  - `C_{13} = 691 / (270270 * |W(E_8)|)`; `div_v = 5` occurs iff `m == 10 or 15 (mod 25)` (`m = 10` in `1..12`, `g5 = 2`).
  - At `m = 10, div_v = 5` (`det = 4`), `M_{13D} = 691 / (1098240 * |W(E_8)|)` equals `1/|O(E_8+D_5)| + 1/|O(D_{13})| + 1/|O((D_{12}+<4>)^+)|` (with `(D_{12}+<4>)^+` glued by `(s_{12}, v/2)` having `|O| = 2816 |W(E_8)|`), whereas `E_8+D_5` and `D_{13}` alone only gave `43 / (156864 * |W(E_8)|)`.
  - `K_{14}^+` (`y >= 0`) captures only `4576/21421` (`2` classes, `1/30` vs `21421/137280`) at `m = 1` and `67446/415291` (`5` classes, `11241/14080` vs `415291/84480`) at `m = 2`.
  - Full `K_{14}` (`a >= 0`, negative tail `k`) saturates `100%` of the `13D` mass at `m = 1` (`5` classes: `E_8+A_4+A_1`, `D_{10}+A_2`, `E_7+D_5`, `A_{12}`, `D_{11}+A_1`) and `m = 2` (`12` classes, including two distinct `D_{12}` glue classes `2816 |W(E_8)|` and `5632 |W(E_8)|` sharing the same `zkey`, distinguished by `(a mod 2)` and Dynkin glue signature). Infinite `m = 1` family witnessed at `k = (-n, -2n, -2n, -n)`.
  - Across `m = 1..12`: `M_{prim}(E_{14}, m) / (m^{1/2} M_{prim}(E_{13}, m)) in [0.91039, 0.92762]` and `M_{prim}(E_{14}, m) / (m^2 M_{prim}(E_{10}, m)) in [0.28521, 0.31208]`.

### Part 3: Expanded `30`-Digit LLL Discovery & `E_7 x A_2`, `D_4` BZ Census (`computed`, `shape, not a result`)
- **P3a FAILED (OVERTURNED BY EXACT IDENTITY DISCOVERY):**
  - Weight-`3` CM forms for `C in {7, 8, 12, 16, 24+, 24-, 27, 36, 48}` all passed Fricke split `A = 1.0` vs `1.3` to `<= 2.4e-54` (`w_C = +1`). `L(3, chi_{-3}) = 4 pi^3 sqrt(3)/243` (`err = 6.39e-66`) and `L(3, chi_{-4}) = pi^3/32` (`err = 4.05e-66`) verified.
  - Exact-Decimal LLL (`lll_reduce_exact_frac`) discovered:
    `m(E_{E6xA3}) = 8 Lambda(f_{12}, 3) - 2 ln 2 = (48 sqrt(3) / pi^3) L(f_{12}, 3) - 2 ln 2`
    (`m(E_{E6xA3}) = 1.026625538183635352917959206265794062932031352` at `M_max = 30000`, `Rich_diff = 5.701e-35`, matching `8 Lambda(f_{12}, 3) - 2 ln 2` to **`4.108e-42`**!).
  - `m(E_{D5xA4}) = 1.57177955476345656058174813486091109`, `m(D_{A_2}^2)`, `m(D_4)`, and `G_0(D_4)` had `0` relations against all single weight-`3` CM forms and gamma bases (`lll_G0_D4 = []`). (Large `13`- to `24`-element bases at `32` digits produce random pigeonhole hits at `~5e-32` with `max|c| ~ 200..283`, `> 1000x` above numerical precision `2.8e-35`.)
- **P3b HELD 100%:**
  - `E_7 x A_2` (`2D`): `D_{A_2}^2` moments `M_2..M_{16} = [3/2, 21/8, 39/8, 1197/128, 4689/256, 9321/256, 9369/128, 4864941/32768]`, kurtosis `7/6`; `m(D_{A_2}^2) = 0.22903537497736195163371831070268` (`diff = 2.82e-35`), `<1/D_{A_2}> = 1.01092403943465201210400810645428` (`diff = 2.01e-34`), `G_0` divergent (`2D` log); honeycomb calibration `m = 0.64613189443890102818727302144761279` matches `(2/pi) Cl_2(pi/3)` to `8.902e-40`.
  - `D_4` (`4D`): `M_2..M_{16} = [6, 75/2, 240, 49959/32, 164511/16, 4377219/64, 29363445/64, 25399886535/8192]`, kurtosis `25/24`; order-`5` degree-`6` recurrence gives `G_0(D_4) = 0.18430729965353412669716591181431` (`diff = 3.19e-31`), `m(D_4) = 1.75949985432638259786633523728260` (`diff = 4.55e-32`), `<1/D_4> = 0.420316812726988060801584756492` (`diff = 6.96e-31`).

---

## Slips & Limits
- **Slips caught and fixed:**
  1. `_lll_reduce` in `sims/run1549/run.py` used `round(float(mu[k][j]))`, which broke `50`-digit LLL (`min_l2 = 6.12e24`) and caused `run 1567` to miss the `8 Lambda(f_{12}, 3) - 2 ln 2` identity; replacing it with `130`-digit Decimal Gram-Schmidt + exact integer updates fixed both `50`-digit algebraicity tests and `30+`-digit LLL.
  2. Initial `E_{13}` `m = 3` cutoff `q <= 60` missed `D_{11}` at `q = 64`; extending to `q <= 70` reached `100%`.
  3. Initial `E_{14}` `m = 10, div_v = 5` check expected only `E_8+D_5` and `D_{13}`, missing the third class `(D_{12}+<4>)^+`; initial `E_{14}` `m = 2` `(div_v, zkey)` deduplication missed the second `D_{12}` glue class (`5632 |W(E_8)|`) sharing the same `zkey`, fixed by a second pass on `(div_v, zkey, a mod 2)`.
  4. Minor assertions fixed: `\underline` in docstring, `P2_moms[3] == 3/2` (not `3/4`), `dec_tetragamma_shift` `shift = 150`, and honeycomb `h = 0.035`.
- **Limits:**
  - Full `K_{14}` saturation was verified directly at `m = 1, 2`; `m = 3..12` `13D` Siegel masses rest on the verified `U (+) A_4` kernel construction and Conway-Sloane local factors.
  - `32`-digit LLL on large (`13`- to `24`-element) bases hits the Minkowski pigeonhole floor at `~ 5e-32`; ruling out high-coefficient relations among `20+` constants requires `40+`-digit Mahler measures (`m(E_{D5xA4})` and `m(D_4)` currently have `32..35` digits).
