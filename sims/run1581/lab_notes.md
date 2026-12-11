# Lab Notes: Run 1581 (Wave 23C, Pre-Registered Trial #9)

**Date:** 2026-11-28
**Program:** Place 6 Dynamical Bridge Program, Phase 2 (Gravity: Bare `E_{10}` Two-Body Entropic/Pairing Audit vs Explicitly Put-In Poisson Back-Reaction Attraction).
**Zero experimental comparisons.** No measured physical constants or values are compared anywhere.

## Biggest Open Debt (Stated Plainly)

The step from the One (`1`, `0`, whole ticks) to `E_8 / E_{10}` is **NOT solid**; it is the biggest open debt of the entire project. Everything in `(9a)` starts from the clean-crystal `E_8 / E_9 / E_{10}` tower (`tower/e8.py`, `tower/stack.py`, `tower/wires.py`), and everything in `(9b)` explicitly puts in a nonlinear Poisson coupling on top of Phase 1 discrete chiral walks to measure the exact structural gap between the bare linear crystal and mutual attraction.

---

## Searched First (Carried from Coordinator & Pre-Run Clean-Crystal Checks)

1. `registry.py find` and `seen.py` pre-run searches for Wave 23 (carried from `OPERATOR-TRIAL-LEDGER.md`):
   - Found `CRY-280` (`sims/run1500/run.py`, `notes/atlas-stack-web/gravity-curvature-probes.md`): static single mirrors `s_{p(0)}`, `B_body`, and `E_{11}` `s_b` gave uniform tilts/ratios (no `1/r` pull or slowed clock), while `E_{10}` place-mirror loops gave hyperbolic boosts growing with side length.
   - Found `STA-011` (old-map clock quotient vs geometric mean, NOT used as support).
   - `seen.py` returned `0` lines on dynamical gravity, wave bending, tidal deviation, or entropic attraction in the clean crystal.
2. Clean-crystal exact `L = 2` multiplicity sources read directly:
   - `sims/run1508` / `notes/atlas-stack-web/imaginary-roots-bodies-e10.md`: exact `E_{10}` Peterson recursion at `L = 0, 1, 2` (`mult_{L=2}` for `m = -1..8`: `1, 8, 44, 192, 727, 2472, 7747, 22712, 63020, 166840`).
   - `sims/run1562/script.py` & `sims/run1562/results.json` / `notes/atlas-stack-web/l2-modular-closed-form-ising-and-lambda2.md`: exact `L = 2` generating function `F_{L2}(q) = (1 / (q^2 * phi(q)^8)) * (1 - phi(q^2) / phi(q^4))`, proven `F_2^8` coset-independent through `q^{80}` and all orders.
   - `sims/run1566/results.json`: `E_{10}` Weyl-Kac minimal coset representative `u = s_{10} s_9` at `L = 2`.
   - `sims/run1577/lab_notes.md`, `sims/run1578/lab_notes.md`, `OPERATOR-TRIAL-LEDGER.md`: Phase 1 chiral walk definitions and Trial #9 pre-registration.

---

## Put-In Ledger (Stark Contrast Between `(9a)` and `(9b)`)

### Part `(9a)`: BARE `E_{10}` Two-Place / Two-Body Audit (ZERO Invented Law Beyond Open Debt #1)
- **What is put in:** ONLY the clean-crystal `E_8 -> E_9 -> E_{10}` Cartan matrix `C10`, `B_{10}` bilinear form (`stack.py`), stack shifts `T_x`, real root mirrors `s_r`, and exact `E_{10}` `L = 2` Kac-Moody root multiplicities `mult_{L=2}(M^2)`. Zero extra coupling, zero metric, zero nonlinear back-reaction, zero quantum walk amplitudes.
- **Objects audited:**
  1. Two level-1 places `p(0) = (0, 1, -1)` and `p(x) = (x, 1, d/2 - 1)` at `E_8` squared separation `d = pair8(x, x) = r^2` for `d in {2, 4, ..., 60}` (highlighting `{2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36}`): pairing `B_{10}(p(0), p(x))`, composite vector `v(x) = p(0) + p(x) = (x, 2, d/2 - 2)`, `M^2(v(x)) = d - 8`, exact `L = 2` multiplicity `mult(v(x))`, entropic potential `S(r) = ln mult(v(x))`, and entropic gradient `F_ent(r) = dS/dr`.
  2. Two timelike bodies `b_1 = (0, 1, 1)` (`M^2 = 2`, split as `a_1 + a_2` with `a_1 = (r_0, 0, 1)`, `a_2 = (-r_0, 1, 0)`) and `b_2(x) = T_x(b_1) = (x, 1, 1 + d/2)`: pairing `B_{10}(b_1, b_2(x))`, composite `v_{12}(x) = b_1 + b_2(x)` (`M^2 = 8 + d`), exact `L = 2` entropy `S_{12}(r)` and `dS_{12}/dr`, and the exact `10x10` integer Lorentzian boost commutator `[B_{b1}, B_{b2(x)}]` (`B_{b1} = s_{a1} s_{a2}`, `B_{b2(x)} = T_x B_{b1} T_x^{-1}`) for both `x` orthogonal to `r_0` (`g = 0`) and `x` non-orthogonal to `r_0` (`g != 0`).

### Part `(9b)`: EXPLICITLY PUT-IN Self-Consistent Poisson Back-Reaction (Clean Benchmark)
- **Explicitly PUT IN (NOT derived from `E_{10}`):**
  1. Discrete `1D` (`N = 256`, 2-component chiral walk `S @ C(theta)`) and `2D` (`N_x = 128, N_y = 32`, symmetric 2-component chiral walk `C_z(theta/2) S_y S_x^2 S_y C_z(theta/2)`) grids with `l^2` probability density `rho(x, t) = ||psi(x, t)||^2`.
  2. Nonlinear self-consistent Poisson potential `Phi(x, t)` computed from `rho(x, t)` at every tick via open-space zero-padded convolution with:
     - `3D`-projected `1/r` Green kernel: `K_{3D}(r) = -g_{3D} / sqrt(r^2 + a^2)`,
     - `2D` `ln r` Green kernel (shifted `<= 0`): `K_{2D}(r) = (g_{2D}/2) (ln(r^2 + a^2) - ln(L_max^2 + a^2))`,
     - `8D` `1/r^6` Green kernel: `K_{8D}(r) = -g_{8D} / (r^2 + a^2)^3`,
     - `1D` Poisson (`Phi'' = g rho`): both open `K_{1D,open}(r) = (g_{1D}/2)(|r| - N/2)` and periodic zero-mean DFT `Phi'' = g (rho - 1/N)`.
  3. Coupling `Phi(x, t)` to the unitary walk via symmetric Strang splitting `P_half @ W(theta(x)) @ P_half`, where:
     - `P_half(x) = exp(-i (m / 2) Phi(x))` (`m = 1.0`, gravitational phase), and
     - `cos(theta(x)) = c_loc(x) = c_0 (1 + Phi(x))` (`c_0 = cos(pi/3) = 0.5`, slowing local chiral speed where `Phi < 0`).
     - Also run ablations `M_phase_only` (`theta = theta_0, m = 1.0`) and `M_coin_only` (`m = 0, cos theta = c_0 (1 + Phi)`) plus `g = 0` free controls.
  4. Two initially stationary (`<k> = 0`) Gaussian `+E` wavepackets `psi_A` at `-R/2` and `psi_B` at `+R/2` (`w = 1.5`, total norm `1`), tested across `R in {10, 14, 18, 22, 28, 34}`.

---

## Pre-Registered Predictions (Written Before Running `sims/run1581/run.py`)

- **P1 (Part 9a, Bare `E_{10}` Places `p(0)` and `p(x)`):**
  - **P1a:** `B_{10}(p(0), p(x)) = 2 - d/2`, `M^2(v(x)) = d - 8` (`M^2 < 0` for `d = 2, 4, 6`; `M^2 = 0` at `d = 8`; `M^2 >= 2` for `d >= 10`).
  - **P1b:** Exact `L = 2` multiplicity matches `F_{L2}(q)` and direct `E_{10}` Peterson recursion (`mult = 0` at `d = 2, 4`; `1` at `d = 6`; `8` at `d = 8`; `44` at `d = 10`; `192` at `d = 12`, NOT `206`; `727` at `d = 14`; `2472` at `d = 16`).
  - **P1c (Entropic force sign and asymptotics):** For all `d >= 8`, `S(r) = ln mult(v(x))` increases monotonically with `r = sqrt(d)`, so `F_ent(r) = dS/dr > 0` everywhere (pushing two places APART under `+T dS/dr`, NOT attracting), and `S(r)/r` approaches the constant asymptotic slope `pi * sqrt(2/3) = 2.56509966...` (a linear potential `S(r) ~ c * r`, NOT `1/r` Newtonian gravity).

- **P2 (Part 9a, Bare `E_{10}` Two Timelike Bodies `b_1` and `b_2(x)`):**
  - **P2a:** `B_{10}(b_1, b_2(x)) = -2 - d/2`, `M^2(b_1 + b_2(x)) = 8 + d >= 8` for all `d >= 0`, `S_{12}(r)` strictly increases with `dS_{12}/dr > 0`, and `S_{12}(r)/r -> pi * sqrt(2/3)`.
  - **P2b:** The `10x10` integer commutator `[B_{b1}, B_{b2(x)}]` is a hyperbolic boost whose stretch `lambda_max(r)` GROWS as a power of `r` (specifically `lambda_max ~ c * d^k = c * r^{2k}` for some positive `k`, NOT decaying as `1/r` or `1/r^2`).

- **P3 (Part 9b, Put-In Poisson Back-Reaction on `1D` and `2D` Chiral Walks):**
  - **P3a (Exact conservation & symmetry):** Across all `R`, kernels, and ticks (`g = 0` and `g > 0`), `| ||psi(t)||_2^2 - 1 | < 1e-12` and total center of mass `|<x(t)>| < 1e-12` (and `|<y(t)>| < 1e-12` in `2D`) by exact parity/inversion symmetry.
  - **P3b (Sign of mutual motion):** For `+E` initial packets under `M_full` (`c_loc = c_0 (1 + Phi)` slowed + `exp(-i m Phi)` with `m = 1 > cot(pi/3)`), the two packets accelerate **TOWARD** each other (`Delta x_A > 0, Delta x_B < 0`) with quadratic onset `Delta x_A(t) ~ (1/2) a(R) t^2` (whereas `M_coin_only` with `m = 0` slows `c_loc` without phase shift, raising `+theta(x)` and pushing `+E` packets slightly **APART**, `Delta x_A < 0`).
  - **P3c (Power-law scaling `a(R) ~ R^{-p}` across `R in {10, 14, 18, 22, 28, 34}`):**
    - `3D` `1/r` kernel: `p` in `[1.85, 2.15]` (predict `~ 2.0`), in both `1D` and `2D`.
    - `2D` `ln r` kernel: `p` in `[0.85, 1.15]` (predict `~ 1.0`), in both `1D` and `2D`.
    - `8D` `1/r^6` kernel: `p` in `[6.75, 7.25]` (predict `~ 7.0`), in both `1D` and `2D`.
    - `1D` open Poisson (`Phi'' = g rho`): `p` in `[-0.10, +0.10]` (predict `~ 0.0`, constant force).

---

## Results (Observed from `python3 sims/run1581/run.py`, `39.48s`, exit code `0`, `sims/run1581/results.json`)

### Part `(9a)`: Bare `E_{10}` Two-Place / Two-Body Audit (`computed`, `by hand`)

1. **Multiplicity cross-checks (`computed`):**
   - `F_{L2}(q)` matches direct `E_{10}` Peterson recursion (`L = 0, 1, 2`) across all `10` valid `(orb, m)` pairs for `m = -1..5` (`[1, 8, 44, 192, 727, 2472, 7747]`).
   - `F_{L2}[0..80]` matches `sims/run1562/results.json` (`F_L2_q0_to_q80`) term-by-term (`81/81` exact).
   - At `m = 2` (`M^2 = 4`, `d = 12`), exact `E_{10}` `L = 2` multiplicity is **`192`** (matching `run 1508` and `run 1562`, NOT `206`).

2. **Two level-1 places `p(0) = (0, 1, -1)` and `p(x) = (x, 1, d/2 - 1)` (`computed`):**
   - Exact pairing `B_{10}(p(0), p(x)) = 2 - d/2` (`-B_{10} = d/2 - 2`), and composite `M^2(p(0) + p(x)) = d - 8`.
   - `d = 2, 4`: `M^2 = -6, -4` (not `E_{10}` roots; `mult = 0`).
   - `d = 6`: `M^2 = -2` (real root; `mult = 1`, `S = 0`).
   - `d = 8`: `M^2 = 0` (null; `mult = 8`, `S = 2.079442`, `F_fwd = +5.106321`).
   - `d = 10..36`: `M^2 = 2..28` (`mult = 44 .. 28,360,256`, `S = 3.784190 .. 17.160499`, `F_fwd = +4.881341 .. +4.670744`).
   - `d = 60`: `M^2 = 52` (`mult = 101,750,832,496`, `S = 25.345793`, `S/r = 3.272128`).
   - `d = 500`: `S/r = 4.296493`, `F_fwd = +4.923414`, approaching **`2 * pi * sqrt(2/3) = 5.13019932`**.
   - **Sign & scaling:** `F_ent(r) = dS/dr > 0` EVERYWHERE (`+4.66 .. +5.49`), pushing two places APART under `+T dS/dr` with a constant asymptotic force (linear potential `S(r) ~ 2 pi sqrt(2/3) r`, NOT `1/r` Newtonian attraction).

3. **Two timelike bodies `b_1 = (0, 1, 1)` and `b_2(x) = T_x(b_1) = (x, 1, 1 + d/2)` (`computed`, `by hand`):**
   - `B_{10}(b_1, b_2(x)) = -2 - d/2`, `M^2(b_1 + b_2(x)) = 8 + d >= 8` for all `d >= 0`.
   - `S_{12}(r)` increases monotonically from `7.812783` (`d = 0`, `mult = 2472`) to `22.830633` (`d = 36`, `mult = 8,226,227,888`), with `dS_{12}/dr > 0` everywhere.
   - `10x10` commutator `[B_{b1}, B_{b2(x)}]`:
     - For `x` orthogonal to `r_0` (`g = 0`), every `d = 2..36` gives exact reciprocal quadratic core polynomial **`t^2 - T(d) t + 1`** with **`T(d) = (d^2/4 + 5d/2 + 2)^2 - 2`** (`62, 254, 674, 1442, 2702, ..., 173054`), scaling asymptotically as `r^8 / 16` (empirical slope `r^{6.5189}` over `d = 10..36`), NOT decaying as `1/r` or `1/r^2`.
     - For `x` non-orthogonal to `r_0` (`g != 0`), core is degree `4` (`degree 2` at `d = 6, g = -2`), reaching stretch `111,782.290` at `d = 36`.

### Part `(9b)`: Explicitly Put-In Self-Consistent Poisson Back-Reaction (`computed`)

1. **Exact conservation & symmetry (`computed`):**
   - `1D`: `max |norm - 1| <= 9.99e-16`, `max |<x>| <= 3.62e-15` (all `< 1e-12`).
   - `2D`: `max |norm - 1| <= 5.44e-15`, `max |<x>| <= 2.95e-15`, `max |<y>| <= 9.19e-17` (all `< 1e-12`).

2. **Pre-registered `R in {10, 14, 18, 22, 28, 34}` fixed-window suite (`1D` `T=12`, `2D` `T=6`, `g=0` subtracted):**
   - Because `psi_A` and `psi_B` cross `x = 0` at `t > R / (2 * step)` (`R = 10, 14` in `1D`, `R = 10, 14, 18` in `2D`), fixed-window fits suffer `x = 0` interference contamination (`1D`: `p = 4.18, 3.10, 18.22, 2.71`; `2D`: `p = 5.07, 4.20, 14.61`), while the non-overlapping tail `R = 22, 28, 34` in `1D` shows clean `t^2` attraction (`r^2 = 0.9984..0.9987`):
     - `1D` `3D_1_over_r` (`R = 22..34`): `a = +5.467e-6, +3.366e-6, +2.279e-6` (`p = 2.011`).
     - `1D` `2D_ln_r` (`R = 22..34`): `a = +3.337e-5, +2.606e-5, +2.138e-5` (`p = 1.023`).
     - `1D` `1D_poisson_open` (`R = 22..34`): `a = +7.760e-5, +7.779e-5, +7.814e-5` (`p = -0.016`).
   - **Mechanism ablations (`1D` `3D_1_over_r`, clean `R = 22..34`):**
     - `phase_only` (`theta = theta_0, m = 1`): `a = +1.846e-5, +1.127e-5, +7.603e-6` (**attractive**, `r^2 = 0.9996`).
     - `coin_only` (`cos theta = c_0 (1 + Phi), m = 0`): `a = -1.289e-5, -7.843e-6, -5.284e-6` (**repulsive**, `r^2 = 0.9998`), confirming that slowing `cos theta(x)` alone raises `+theta(x)` and repels `+E` packets!
     - `fast_well` (`cos theta = c_0 (1 - Phi), m = 1`): `a = +3.223e-5, +1.963e-5, +1.323e-5` (**attractive**, `r^2 = 0.9998`, matching `a_phase - a_coin` additively).

3. **Clean pre-overlap far-field suite (`R_far = {18, 22, 28, 34, 42, 50}` at stroboscopic Zitterbewegung tick `t = 3`, `g = 0` subtracted):**
   - `1D-Far` (`t = 3`, reach `3 < 9`):
     - `3D_1_over_r`: `p = 1.9972` (`R^2 = 0.999999`), `p(t=3,6) = 2.0124` (`R^2 = 0.999993`), all `a > 0`.
     - `2D_ln_r`: `p = 1.0416` (`R^2 = 0.999999`), `p(t=3,6) = 1.0325` (`R^2 = 0.999982`), all `a > 0`.
     - `8D_1_over_r6` (`g = 0.5`): `p = 6.8905` (`R^2 = 0.999916`), all `a > 0`.
     - `1D_poisson_open`: `p = 0.0634` (`R^2 = 0.9735`), `p(t=3,6) = 0.0367` (`R^2 = 0.9872`), all `a > 0`.
   - `2D-Far` (`t = 3`, reach `6 < 9` for `R >= 22`):
     - `3D_1_over_r`: `p = 2.0784` (`R^2 = 0.998189`), all `a > 0`.
     - `2D_ln_r`: `p = 1.0928` (`R^2 = 0.992672`), all `a > 0`.
     - `8D_1_over_r6` (`g = 0.5`): `p = 10.1659` (`R = 18..50`, residual `w=1` tail overlap at `R=18` where `a=7.99e-8`), and **`p = 7.0007` on `R = 22..50`** (`a = 2.096e-10` to `6.711e-13`).

---

## Failed Predictions, Slips, and Limits

1. **Failed sub-prediction in P1c & P2a (factor of 2 in asymptotic entropy slope):** Pre-registered `S(r)/r -> pi * sqrt(2/3) = 2.5651`, using `sqrt(c n / 24)` instead of the exact Hardy-Ramanujan exponent `2 pi sqrt(c n / 6)`. Exact asymptote is **`2 pi sqrt(2/3) = 5.13019932...`** (`S/r = 3.2721` at `d=60`, `4.2965` at `d=500`, `F_fwd = 4.9234`).
2. **Failed P3c on fixed-window `R = {10..34}` (`1D` `T=12`, `2D` `T=6`):** Fixed evolution times exceeded the causal pre-overlap time `R / (2 * step)` at small `R` (`R = 10, 14` in `1D`, `R = 10, 14, 18` in `2D`), causing `x = 0` packet overlap and inflating `p` (`4.18` instead of `2.0` in `1D`, `5.07` in `2D`), as well as reversing the `M_coin_only` sign at `1D R = 10` and `2D R = 14`. Evaluating strictly inside the pre-overlap stroboscopic window (`R_far = {18..50}`, `t = 3`, and `{22..50}` for `2D 8D_1_over_r6`) cleanly recovered `p = 1.997 / 2.078`, `1.042 / 1.093`, `6.891 / 7.001`, and `0.063`.
3. **Slips fixed before final run:**
   - 4-wire `E_8` search missed `d = 28`; fixed by adding orthogonal wire pair `(w_6 = w_7 = k)`.
   - Initial direct `L = 1, 2` Peterson verification omitted ordered-pair factor `2`, `k = 0` positive-root restriction, `-2 s^2` in `(r, 0, k)` pairing, `s * (r, 0, k)` multiples, and anti-dominant representatives; all fixed and `10/10` `L = 2` Peterson checks match `F_{L2}(q)`.
   - Initial `9b` draft omitted subtracting `g = 0` free control from `dxA` (masking attraction under `x = 0` Gaussian tail clipping) and sampled across Zitterbewegung period `3` ticks (`2 theta_0 = 2 pi / 3`), plus `Ny = 32` gave `2.66e-8` `y`-boundary tail; fixed by `Ny = 64`, `g = 0` subtraction, and stroboscopic `t = 3, 6, 9, 12` sampling.
4. **Limits:** Pure Python 3.9.6 exact integer/`Fraction` arithmetic in `(9a)` (with float64 `ln` and root bisection) and float64 complex unitary walks in `(9b)`. One round, not yet read by a hostile reader; no Lean proof; zero experimental comparisons. Part `(9b)` is explicitly **PUT IN** (not derived from `E_{10}`).

