# Run 1573 Lab Notes: Wave 21A (Pre-Registered Trial #1, E9 Half-Steps Light Cone, Top Speed, and Waves)

## Open Debt Notice (Mandatory)
The step from the One (`1`, `0`, whole ticks) to `E_8` is **NOT solid**; it is the biggest open debt of the entire project. This run starts from the clean-crystal `E_8 / E_9` tower (`tower/e8.py`, `tower/stack.py`, `Physics/Stack/HalfSteps.lean`, `Physics/SpaceTime/TitsShift.lean`, `sims/run1512/run.py`).

## Searched first (carried from coordinator)
1. `registry.py find`: found `CRY-266` (static cone) and `CRY-075` (open).
2. `seen.py`: returned `0` lines on half-step wave / interference / causal front.
3. Read `sims/run1512/run.py`, `Physics/Stack/HalfSteps.lean`, `Physics/SpaceTime/TitsShift.lean`, `notes/atlas-stack-web/OPERATOR-TRIAL-LEDGER.md`, and `notes/atlas-stack-web/double-cover-stack-web.md` for verified `E_9` two-half-step, Tits `C_9` vs loop-gauge sign, and `16D` `U_0..U_8` conventions.

## What is put in (Explicit Ledger)
1. `E_8` Cartan matrix, Bourbaki node order `1..8` (0-based `0..7`), closing node `9` (0-based `8`, root `-theta`), and `E_9` stack coordinates `(r, n)` (`of_pair(r, n) = r + n * delta`). (Open debt: One -> `E_8`.)
2. The machine's own two bipartite half-steps on `E_9`: `F_9 = {1, 2, 4, 6, 8}` (0-based; Bourbaki `{2, 3, 5, 7, closing 9}`) and `G_9 = {0, 3, 5, 7}` (0-based; Bourbaki `{1, 4, 6, 8}`), with five-first tick `D_9 = G_9 o F_9` (also testing four-first `F_9 o G_9`).
3. In **Part 1a**: ZERO extra operator put in beyond the bare Tits double-cover signs `N_k` on `C_9` (`TitsShift.lean`), plus the known diagonal loop-algebra gauge `sigma(r, n) = (-1)^(n * B_9(delta, r))` relating the `C_9` Chevalley basis to the `n`-translation-invariant loop basis (`double-cover-stack-web.md`).
4. In **Part 1b ONLY (explicitly logged as PUT IN)**: the coherent stay-or-reflect coupling `W_k = (I x I + s_k x T_k) / sqrt(2)` on `l^2(240 roots x Z frames) x R^16`, where `s_k` is the geometric mirror on `(r, n)` and `T_k = U_k^2` is the order-4 skew-symmetric `16D` spinor generator from `sims/run1512/run.py` Basis B (`U_k = (+-I + hat{T}_k)/sqrt(2)` in `SO(16)`), together with the `l^2` amplitude norm `sum |psi|^2`.
5. Zero comparisons with measured physical constants or values.

## Pre-run Predictions (written BEFORE running `run.py`)
* **P1a (Part 1a Tits signs & periodicity):** In the `C_9` Chevalley basis, `N_{F9}` is `n`-independent while `N_{G9}` flips sign between even and odd `n` on `112` roots, and `(N_{G9} N_{F9})^30` returns `(r, n)` to `(r, n + f(r))` with `176 (+1)` and `64 (-1)` signs. In the loop-algebra gauge `sigma(r, n)`, `N_{D9}` is strictly `n -> n + 1` translation-invariant and `(N_{G9} N_{F9})^30` gives `+1` on all `240` roots.
* **P1b (Part 1a light cone & front speed):** `N_{D9}` has strict single-tick outer cone `c_outer(t=1) = 2` frames/tick (attained by `+-theta`), while the asymptotic front speed across all `240` roots is `c_front = max |f(r)| / 30 = 6 / 30 = 1/5 = 0.2` frames/tick.
* **P1c (Part 1a Bloch dispersion):** In the loop-algebra gauge, every eigenvalue `exp(-i * omega_a(k))` of the `240 x 240` Bloch transfer matrix `M_{D9}(k)` has strictly linear dispersion `omega_a(k)` with constant group velocity `v_g = f_orbit / L_orbit` in `[-1/5, +1/5]`.
* **P1d (Part 1a waves that add):** Because `N_{D9}` is a signed permutation, a single-root delta packet stays on a single deterministic path (`sigma_n(t) = 0`), and two packets from distinct roots `(r_1, -d)` and `(r_2, +d)` remain disjoint (`V = 0`) unless manually launched onto the same orbit/site (`V = 1` at exact collision).
* **P2a (Part 1b exact orthogonality & symmetry):** Every `W_k` satisfies `W_k^T W_k = I` identically in exact `Q(sqrt(2))`, mirrors commute inside `F_9` and inside `G_9` (order-independent), and `W_{D9} = W_{G9} W_{F9}` breaks `30`-tick periodicity into continuous branching along `Z` (`sigma_n(t)` continues growing for `t > 30`).
* **P2b (Part 1b causal light cone):** `W_{D9}` has strict causal bound `c_outer <= 2` frames/tick (`0` amplitude identically outside `|n| <= 2t`), with `c_outer(t=1) = 2` for `r_0 = theta` and delayed entry (`0` at `t=1`) for `r_0 = ROOTS[0]`.
* **P2c (Part 1b spreading & front speed):** `W_{D9}` produces ballistic wave propagation (`alpha >= 0.85` in `sigma_n(t) ~ A * t^alpha`), neither localized (`alpha = 0`) nor diffusive (`alpha = 0.5`), with asymptotic front speed `c_front < sqrt(2) < 2`.
* **P2d (Part 1b dispersion & two-packet interference):** The Bloch group velocity satisfies the exact upper bound `|v_g,max| <= sqrt(2) = 1.41421356...`; linear superposition and `l^2` norm hold to `< 1e-13`; and two coherent overlapping packets from `n = -d` and `n = +d` produce real interference fringes with contrast visibility `V > 0.5`.
* **P2e (Part 1b order reversal `F_9 o G_9`):** Reversing tick order from `G_9 o F_9` to `F_9 o G_9` reverses the sign of `<n>` drift (for symmetric/paired excitations) while keeping `c_outer`, `|v_g,max|`, and `alpha` unchanged.

## Results
Executed `python3 sims/run1573/run.py` (exit code 0, total runtime `43.184 s`; Part 1a `0.185 s`, Part 1b `42.998 s`). All outputs saved in `sims/run1573/results.json`.

### Part 1a: Bare Tits signed `E_9` half-steps `N_{G9} N_{F9}` (ZERO extra operator put in)
1. **Tits signs & periodicity (`P1a` HELD):**
   * Pairwise commutation inside `F_9 = {1, 2, 4, 6, 8}` and inside `G_9 = {0, 3, 5, 7}` holds on all `240` roots at `n = 0, 1`.
   * `N_{F9}^2`: `128 (+1), 112 (-1)` at both `n = 0` and `n = 1`. `N_{G9}^2`: `112 (+1), 128 (-1)` at both `n = 0` and `n = 1`.
   * In the `C_9` Chevalley basis `X_{r + n*delta}`, `N_{F9}` has `0/240` `n`-dependence while `N_{G9}` flips sign between `n = 0` and `n = 1` on `112/240` roots. `(N_{G9} N_{F9})^30` gives `(r, n + f(r))` with `176 (+1), 64 (-1)` signs (same for `N_{F9} N_{G9}` with `n - f(r)`).
   * In the diagonal loop-algebra gauge `sigma(r, n) = (-1)^(n * B_9(delta, r))`, `N_{F9}` and `N_{G9}` are both strictly `n`-independent (`0/240` diffs), and `(N_{G9} N_{F9})^30` gives `+1` on all `240/240` roots.
2. **Causal light cone & front speed (`P1b` HELD):**
   * `f(r) = <r, T_day>` spans `-6..+6` (`-6: 5, -5: 6, -4: 15, -3: 20, -2: 30, -1: 30, 0: 28, +1: 30, +2: 30, +3: 20, +4: 15, +5: 6, +6: 5`), so `max |f(r)| = 6`.
   * Across `t = 1..120`, `c_outer(t = 1) = 2` (attained by `+-theta`), `sup_t c_outer = 2`, and `max |n_t| / t` settles to exact asymptotic `c_front = 6 / 30 = 1/5 = 0.2` frames/tick (`max |n| = 24` at `t = 120`, identical for `F_9 o G_9`).
3. **Bloch dispersion `omega_a(k)` (`P1c` HELD):**
   * `D_9` partitions the `240` roots into `22` cycles of lengths `L in {2, 3, 5, 6, 10, 15, 30}` (`240` total) with exact linear eigenphases `omega_{a,m}(k) = (2*pi*m + pi*(1 - S_a)/2 + k*F_a) / L_a` and `13` constant group velocities `v_g = F_a / L_a` in `{-1/5, -1/6, -2/15, -1/10, -1/15, -1/30, 0, 1/30, 1/15, 1/10, 2/15, 1/6, 1/5}` (`v_g,max = 1/5`).
   * `240 x 240` matrix `M_{D9}(k)` unitarity error `<= 1.11e-16`, trace errors `<= 7.85e-13`, `M(k)^30 = diag(exp(-i k f(r)))` to `<= 1.55e-15`, and folded `480 x 480` Chevalley `Tr(M^2)` matches `M_{240}(k)` + `M_{240}(k + pi)` to `2.23e-14`.
4. **Waves that add (`P1d` HELD):**
   * Linearity error `0.0`, `l^2` norm error `2.22e-16`. Because `N_{D9}` is a signed bijection on `240 x Z`, any two disjoint initial delta packets stay disjoint for all `t` (`sigma_n(t) = 0`, `V = 0.0` across `t = 1..60`).

### Part 1b: Coherent coupled `16D` Weil half-steps `W_{G9} W_{F9}` (`W_k = (I x I + s_k x T_k)/sqrt(2)` PUT IN)
1. **Exact orthogonality, order-independence, breaking `30`-tick periodicity (`P2a` HELD):**
   * `T_k = U_k^2` verified exact integer skew-symmetric signed permutation on `16` states (`T_k^T = -T_k`, `T_k^2 = -I_{16}`).
   * Order-independence error inside `F_9` and inside `G_9`: `1.39e-17`. `l^2` norm error: `1.78e-15` (`W_{F9}`), `2.66e-15` (`W_{G9}`), `<= 9.57e-14` over `60` ticks, `8.01e-17` (`k`-space unitarity).
   * `30`-tick periodicity is broken: initial-state overlap at `t = 30` is `0.0373` (`theta`), `0.0032` (`ROOTS[0]`), `0.0203` (`max_f`), and `0.0104`, `0.0099`, `0.0069` at `t = 60`.
2. **Causal light cone (`P2b` HELD):**
   * Zero amplitude outside `|n| <= 2t`. `r_0 = theta` starts at `c_outer(1) = 2.0` (`n in [0, 2]`), settling to `max |n| = 9` (`c_outer(60) = 0.15`). `ROOTS[0]` and `max_f` start at `0.0` (`t = 1, 2`), reaching `max |n| = 8` (`c_outer(60) = 0.1333`).
3. **Spreading exponent `alpha` & front speed (`P2c` FAILED):**
   * `W_{D9}` is **sub-diffusive / quasi-localized**, NOT ballistic (`alpha >= 0.85` failed):
     * `theta` (`five_first`): `sigma_30 = 0.6537`, `sigma_60 = 0.8295`, `alpha(30..60) = 0.3448`, `r_99(60) = 3` (`v_99 = 0.05`), `v_peak(60) = 0.0167`.
     * `ROOTS[0]` (`five_first`): `sigma_30 = 0.6517`, `sigma_60 = 0.8362`, `alpha(30..60) = 0.3488`, `r_99(60) = 2` (`v_99 = 0.0333`), `v_peak(60) = 0.0`. (Note: in a separate `t = 1..120` diagnostic check on `ROOTS[0]`, `sigma_120 = 1.1182`, `r_99(120) = 3` (`v_99 = 0.025`), `alpha(60..120) = 0.4197`.)
     * `max_f` (`f = 6`, `five_first`): `sigma_30 = 0.6697`, `sigma_60 = 0.8478`, `alpha(30..60) = 0.3532`, `r_99(60) = 2` (`v_99 = 0.0333`), `v_peak(60) = 0.0`.
     * `theta` (`four_first`): `sigma_30 = 0.6730`, `sigma_60 = 0.8312`, `alpha(30..60) = 0.3456`, `r_99(60) = 3` (`v_99 = 0.05`).
4. **Bloch group velocity & two-packet interference (`P2d` PARTIALLY HELD / FAILED):**
   * Exact analytical bound `|v_g,max| <= sqrt(2) = 1.414214` HELD. Lanczos on time-averaged velocity `bar{D}_T(k)` gives `max |v_g| <= 0.0968` at `T_avg = 16` (`k = 0, pi/2, pi`) and drops to `0.0581` at `T_avg = 28` (`k = pi/4`), indicating almost all bands are nearly flat / very slow (`|v_g| < 0.06`, consistent with `0.0446` at `T_avg = 40` in diagnostic).
   * Linear superposition (`max err = 7.35e-17`) and `l^2` norm conservation (`max err = 6.31e-14`) HELD.
   * Two-packet interference contrast `V > 0.5` FAILED:
     * Separated `d = 3` (`n = -3` and `n = +3`, `theta`): `peak V_max = 8.7e-5` (`V_int = 1.0e-6` at `t = 40`), because slow sub-diffusive spreading keeps tails tiny where they meet.
     * Adjacent `n = 0` vs `n = 1` (`theta`): `peak V_max = 0.0155` (`V_int = 0.0055` at `t = 30`).
     * Orthogonal spinors `e_0` vs `e_1` at the same site `(theta, n = 0)`: `peak V_max = 0.4512` at `t = 25` (`0.3424` at `t = 30`, `V_int = 0.011..0.045`), genuine coherent interference below `0.5`.
5. **Order reversal `W_{F9} W_{G9}` (`P2e` FAILED):**
   * For `r_0 = theta`, reversing five-first (`W_{G9} W_{F9}`) to four-first (`W_{F9} W_{G9}`) does NOT flip the sign of `<n>` drift: `mean_n(t = 60) = +1.0110` (five-first) vs `+0.9737` (four-first), because both `theta` (`<theta, theta> = +2`) and `s_7(theta) = theta - alpha_8` (`<theta - alpha_8, theta> = +1`) step positively under `W_8`, and the `I x I` stay-put branch keeps half the weight on `theta`.

## Failed predictions
1. **P2c (`alpha >= 0.85` ballistic spreading) FAILED:** Coherent `W_{D9}` gives `alpha ~ 0.345..0.353` over `t = 30..60` (`0.420` over `t = 60..120` in diagnostic), sub-diffusive / quasi-localized with `99%` probability inside `|n| <= 3` at `t = 60` (`r_99 = 3` even at `t = 120`!).
2. **P2d (`V > 0.5` two-packet interference) FAILED:** Separated spatial packets (`d = 3`) give `V_max = 8.7e-5`; adjacent (`n = 0, 1`) give `V_max = 0.0155`; same-site orthogonal spinors (`e_0, e_1`) give `V_max = 0.4512 < 0.5`.
3. **P2e (order reversal negates `<n>` drift) FAILED:** `mean_n(60)` stays positive (`+1.0110` vs `+0.9737`) for `r_0 = theta` under both `W_{G9} W_{F9}` and `W_{F9} W_{G9}`.

## Slips
* Initial draft of `run.py` had `T_avg = 25, m_lanczos = 14` across 10 Lanczos calls and did not skip zero spinor blocks in `W_8`, pushing runtime past 60s; fixed by skipping zero 16-spinor blocks in `W_8` (`~12x` speedup) and tightening Lanczos grid (`T_avg = 16, 28`, `m_lanczos = 10`) so the full script completes cleanly in `43.184 s`.
* Diagnostic one-liner had a Python 3.9 f-string backslash syntax error before correction.

## Limits
Pure Python 3.9.6 stdlib only (exact `int`/`Fraction`/`Q(sqrt(2))` for algebraic identities and Part 1a, `float`/`complex` for Part 1b time evolution and Lanczos `bar{D}_T(k)`). Finite horizon `t <= 120` (Part 1a) and `t <= 60` (Part 1b, plus `t <= 120` diagnostic on `ROOTS[0]`). Lanczos gives upper/lower extremal bounds on time-averaged `bar{D}_T(k)` (`T <= 28`, `40` in diagnostic) rather than full `3840 x 3840` exact diagonalization. No Lean proof for Part 1b wave dynamics. No comparison with experimental measurements.
