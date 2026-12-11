# Run 1559 Lab Notes (Wave 17B): `E_{10..24}` Poincare Residues, Modular Evaluations at Canonical Crystal Nomes, Exponential Koide Scan, and `E_{10}` Spectral Ratio Ledger

28 Nov 2026. Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1549/run.py`, `sims/run1554/run.py`, `sims/run1555/run.py`, `sims/run1556/run.py`, `sims/run1550/run.py`, `sims/run1547/run.py`). Pure Python 3.9.6 stdlib only (`python3`, no `numpy`/`sympy`, no `.venv`). ZERO comparisons or tuning against experimental measurements. Any physics words (`Koide`, `billiard`, `Pesin`, `Dirac`, `orbit`) are **shape, not a result**.

---

## Searched First (carried from coordinator)
1. `registry.py find SO32 finite order 31 Clifford Salem ShortLex geodesic` -> `1` record (`CRY-341`), `seen.py` -> `0` lines.
2. `registry.py find exponential Koide modular residue Poincare pole Selberg` -> `0` records, `seen.py` -> `0` lines.
3. Builds on Wave 16A (`sims/run1554`, `notes/atlas-stack-web/clean-crystal-dimensionless-invariants-and-euler-ladder.md`), Wave 16B (`sims/run1555`), Wave 16C (`sims/run1556`), and Place 6 `"names: physical constants"` (`CRY-152, CRY-344..358`).

---

## What is Put In (`tower`'s own vs textbook)
- **Tower's own:**
  - `build_cN(N)` and the factored `O(N^2)` Steinberg Poincare rational function `W_{E_N}(t) = P_N(t) / Q_N(t)` (`N = 8..24`) from `sims/run1549/run.py`, plus `E_8` root parity `P_F(v) = (-1)^{v[5]}`.
  - Clean-crystal canonical constants: `h(E_8) = 30`, `32D` spinor Coxeter order `31` (`U_{W10}` from `run 1556`), `gamma_{E10}`, `lambda_{Lehmer}` (from `W_{10}` of length `10`), length-`15` minimal odd hyperbolic Salem word (`word_1based = [1,3,6,4,5,9,1,6,10,3,4,2,7,8,5]`, `mu_{15}` from `run 1555`), `8 * <l_geo>` and Lyapunov rates (`run 1555`), and `E_{10}` level-dimension sequences for `A_9` (`l = 0..9`, `run 1550`), `D_5 x A_4` (`l = 0..8`, `run 1556`), `E_6 x A_3` (`l = 0..6`, `run 1547`), `D_9` (`l = 0..4`, `run 1547`), and `E_7 x A_2` (`l = 0..4`, `run 1550`).
  - Clean-crystal spectral triples for the exponential Koide scan: irreducible cubic eigenvalues of `(G_0^+)^T G_0^+` and `(G_0^-)^T G_0^-` (from `run 1554`, raw, `/ 32`, and `/ Tr`), plus turning-pocket copy norms from `E_{13}` (`V_8`), `E_{18}` (`V_{12}`), `E_{25}` (`V_{18}`), and `E_{38}` (`V_{30}`).
- **Textbook:**
  - Dedekind eta `eta(tau) = q^{1/24} phi(q)`, Euler function `phi(q) = prod_{n>=1} (1 - q^n)`, Eisenstein series `E_4(q)`, `E_6(q)`, modular discriminant `Delta(q) = q phi(q)^{24} = (E_4^3 - E_6^2)/1728`, Klein invariant `j(q) = E_4^3 / Delta`, Jacobi `theta_4` identity, and modular `S`-duality `tau -> -1/tau` (`eta(-1/tau) = sqrt(-i tau) eta(tau)`).
  - Plastic number `rho` (`x^3 - x - 1 = 0`), Koide functional `Q(a, b, c) = (a + b + c) / (sqrt(a) + sqrt(b) + sqrt(c))^2`, and Aberth-Ehrlich root finding for `Q_{10}(t)`.

---

## Pre-Run Predictions
- **P2a (Poincare values, residues, and `t = 1` Taylor expansion):**
  - `d/dt (1 / W_{E_{10}}(t)) |_{t=1}` is a small-denominator nonzero exact rational number (proving `t = 1` is a simple pole of `W_{E_{10}}(t)`).
  - `1 / W_{E_N}(-1)` is exact `0` for `E_8` (`|W(E_8)|` even) and a clean rational for `E_{10..20}` (note: we will check both `W_{E_N}(-1)` and `1 / W_{E_N}(-1)` explicitly, since `W_{E_8}(-1) = sum (-1)^{l(w)} = 0` would make `1 / W_{E_8}(-1)` a pole rather than `0`, so we test P2a strictly as stated and record any inversion plainly).
  - For `N = 10..20`, the dominant-pole residue `R_N = -P_N(t_N) / (t_N * Q'_N(t_N))` (`t_N = 1 / gamma_{E_N}`) gives the exact asymptotic prefactor `c_n ~ R_N * gamma_{E_N}^n`, and `c_{300} / (R_{10} * gamma_{E10}^{300})` matches `1` to `> 20` digits.
- **P2b (Modular values, `S`-duality, and Kac-Moody level ratios):**
  - Modular `S`-duality `tau -> -1/tau` maps `q_5 = 1 / gamma_{E10}` (`tau = i * ln(gamma_{E10}) / (2 pi)`) to the tiny-nome dual `q_dual = exp(-4 pi^2 / ln(gamma_{E10})) ~ 10^{-132}`, confirming `eta(-1/tau) = sqrt(-i tau) eta(tau)` to `>= 35` digits.
  - `A_9` (`l = 0..9`) and `D_5 x A_4` (`l = 0..8`) level-dimension ratios `dim(l) / dim(l-1)` grow steadily (`~4x` per level for `A_9`, `~2.3x` for `D_5 x A_4`) without stabilizing yet at `l <= 9`.
- **P2c (Nonlinear exponential Koide scan):**
  - Exponential scaling `m_i = exp(c * x_i)` sweeps `Q` monotonically from `1/3` (`c = 0`) to `1` (`c -> infinity`), crossing `2/3` at a unique positive `c^*` for every non-degenerate triple with distinct maximum (`x_1 <= x_2 < x_3`).
  - We expect NO canonical scale `c in {1, 2, pi, 2*pi, 30, 31, 1/gamma_{E10}, ln(gamma_{E10}), ln(lambda_{Lehmer})}` hits `2/3` and NO simple rational/algebraic relation for `c^*` unless forced by exact symmetry.
- **P2d (`E_{10}` spectral and billiard ratios):**
  - The exact length-`15` Salem rate `ln(mu_{15}) / 15` is slightly above the Lehmer rate `ln(mu_{10}) / 10` (`~1.0157x`), and `8 * <l_geo> / ln(gamma_{E10}) ~ 0.9877` (shape, not a result).

---

## Results (`python3 sims/run1559/run.py`, `3.29s`, pure Python 3.9.6 stdlib)

1. **Part 1 (`W_{E_N}(-1)`, `W_{E_N}(1/2)`, `R_N`, `E_{10}` subdominant poles, `t = 1` Taylor):**
   - `W_{E_N}(-1) = 0` identically for all `N = 8..24`; `1 / W_{E_N}(-1)` has a pole of order `8, 8, 9, 10, 10, 12, 12, 14, 14, ..., 18, ..., 22`.
   - `W_{E_N}(1/2)` (`N = 8..20`) computed exactly as `Fraction` and `50`-digit `Decimal`, and cross-checked against partial sums `sum_{n=0}^{320} c_n / 2^n` for `N = 8..16` (max abs diff `< 1e-45`). Values double toward `2x` per step: `E_8 = 191.1907147356897...`, `E_9 = 385.6313766742068...`, `E_{10} = 774.5532464789860...`, ..., `E_{16} = 49780.4241350511958...`.
   - Dominant-pole residues `R_N` (`N = 10..20`) computed to `50` digits: e.g. `R_{10} = 54864738.44919940617311993312871095501846380258061151690266`, `R_{11} = 42557798.11224526374341614107119938266282022197782732009664`, ..., `R_{20} = 2132529164059.69183150404444704520922264448941881781977490113991`.
   - `E_{10}` `Q_{10}(t)` has degree `128`, `P_{10}(t)` has degree `129` (`P_{10}` is palindromic, `Q_{10}` is not palindromic). Factoring `(t - 1)` leaves `Q_{10,red}` of degree `127` with `70` roots strictly inside `|t| < 1` (`0` on `|t| = 1`, `57` strictly outside `|t| > 1`). Inside `(0, 1)`, there are `4` real poles: `0.878673822736956055` (`1/gamma_{E10}`), `0.907887968142190657` (`1/t = 1.1014574871460164`), `0.937829973632445415`, and `0.968518028983995266`, plus `66` complex poles in `|t| < 1` and `t = 1` (`71` total in `|t| <= 1`).
   - Because of the second real pole at `0.907888`, `c_{300} / (R_{10} gamma_{E10}^{300})` has relative error `3.922870e-4` (`2.149382e-8` at `n = 600`), reaching `1.342e-22` (`> 21` digits) at `n = 1600`.
   - Exact `1 / W_{E_{10}}(1 - u) = (1/2786918400) u + (1/5573836800) u^2 - (17137/33443020800) u^3 - (5713/7431782400) u^4 + O(u^5)`, so `d/dt (1 / W_{E_{10}}(t)) |_{t=1} = -1 / 2786918400 = -1 / (4 |W(E_8)|)`. (By contrast, `(1/W_{E_9})'(1) = 0`.)

2. **Part 2 (Modular evaluations & Kac-Moody growth):**
   - Verified directly on `tower/e8.py` (`240` roots + `2160` norm-`4` vectors) that `Theta_{E_8}^{(P_F)}(q) = 1 - 16 q + 112 q^2 + ... = theta_4(2 tau)^8` (`q = e^{2 pi i tau}`).
   - Evaluated `phi, eta, E_4, E_6, Delta, j, Theta_{E_8}^{(P_F)}, p_8` to `40` digits at `q_1..q_{10}` (and both `q_2 = -e^{-pi sqrt(3)}` where `j = 0` and `q_{2+} = +e^{-pi sqrt(3)}`). Verified `|(E_4^3 - E_6^2)/1728 - Delta| < 10^{-60}` everywhere, `E_4(e^{-2 pi / 30}) = 30^4 = 810000`, `E_4(e^{-2 pi / 31}) = 31^4 = 923521`, and `q_5 = 1/gamma_{E10}` `S`-duality at `prec = 200` (`q_dual = 2.766711390269e-133`, `eta` identity relative error `7.856e-189`).
   - Kac-Moody level-dimension ratios: `A_9` (`l = 0..9`) ends at `6520/1623 = 4.0172520025`, `D_5 x A_4` (`l = 0..8`) ends at `145/62 = 2.3387096774`, `E_6 x A_3` (`l = 0..6`) ends at `79/27 = 2.9259259259`, `D_9` (`l = 0..4`) ends at `111/16 = 6.9375`, `E_7 x A_2` (`l = 0..4`) ends at `729/170 = 4.2882352941`. None have stabilized.

3. **Part 3 (Exponential Koide scan):**
   - All `13` triples sweep monotonically from `1/3` to `1` and cross `2/3` at a unique `c^* > 0`.
   - Zero canonical scales hit `2/3`; closest is `c = pi` on `(G_0^+)^T G_0^+ / 32`, giving `Q = 0.676681024471` (`c^* = 3.057440618128... = 0.97321358 * pi`). No `c^*` shows a simple rational or algebraic relation.

4. **Part 4 (`E_{10}` periodic-orbit & billiard ratios, shape, not a result):**
   - `mu_{15} = 1.2806381562677576...`, `ln(mu_{15}) / ln(mu_{10}) = 1.5235412138507230...`, `(ln(mu_{15})/15) / (ln(mu_{10})/10) = 1.0156941425671487...`, `ln(mu_{15}) / (15 * ln(gamma_{E10}) / 8) = 1.0199704815168690...`, `8 * <l_geo> / ln(gamma_{E10}) = 0.987712316`.

---

## Failed Predictions, Slips, and Limits
- **Failed part of P2a (`1 / W_{E_N}(-1)`):** Inverted. `W_{E_N}(-1) = 0` identically for all `N = 8..24`, so `1 / W_{E_N}(-1)` has a pole of order `>= 8` rather than being `0` or a finite rational.
- **Failed part of P2a (`c_{300}` vs `R_{10} gamma_{E10}^{300}` to `> 20` digits):** Refuted at `n = 300`. The subdominant real pole `t_{10,2} = 0.907887968142...` gives a `3.923e-4` relative error at `n = 300`; `> 20` digits of agreement holds only at large `n` (`1.342e-22` at `n = 1600`).
- **Slips caught and fixed during run:** `compute_pi_dec` initially returned `+pi_val` outside the `localcontext(prec=220)` block, truncating `PI_220` to `85` digits and triggering the `1e-170` `S`-duality assertion at `2.76e-85`. Moving `return +pi_val` inside the `with` block resolved this (`rel_err = 7.856e-189`).
- **Limits:** Exact `int` / `Fraction` arithmetic for all Poincare evaluations, `1/W_{E_{10}}` Taylor series, and Kac-Moody ratios; `85`-digit `Decimal` (`200`-digit for `q_5` `S`-duality) for residues, modular values, and Koide roots; `64`-bit `complex` Aberth-Ehrlich followed by `85`-digit complex `Decimal` Newton refinement for `E_{10}` poles inside `|t| <= 1`; `run 1555` billiard averages are `525,000`-bounce Monte Carlo estimates (`shape, not a result`). Zero comparisons with experimental measurements.

