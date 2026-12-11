# H4 Lab Notes (`ManyDays`) — Predictions BEFORE Running

**Date:** 2026-12-06
**Scope:** Tick's-frame labels (`physics.labels.tick_frame_label`), standard order `W`, `run 1937` dictionary `gN_matrix` (`sims/run1937/results.json`), `30`-tick day vector `b` (`<b, theta> = +1` / `tick.day_sum`), `C_4 = tick.turn_of_four()`. Exact arithmetic (`integers`, `Fraction`s) plus `math` / `numpy` eigenvalues/SVDs where exponentials or non-rational factors enter.

## 1. Hypotheses & Exact Definitions of the Four Candidates

From `H1` and `H2` (`CRY-1575`, `CRY-1578`), for every off-diagonal pair of generations `(g_L, g_R)` (`g_L != g_R`, `g_L, g_R in {1, 2, 3, 4}`), every left/right join `a + b + h = 0` uses a neutral Higgs-type root `h` (`kind in {'L', 'Lbar'}`, `|Y| = 1/2`, `Q = 0`, `|f(h)| = 3`, `(E, Q) = (15, 15)`). Inside one day `t = 0..29`, a root's dots are `g_t(r) = <W^t r, theta>` and its stack level evolves as `L_{t+1}(r) = L_t(r) - g_{t+1}(r)` (so `L_{30}(r) - L_0(r) = -f(r)`, and after `n` days `L_{30n}(r) - L_0(r) = -n f(r)`).

We test the four named candidates over `n` days (`n = 1, 2, ..., 10`, and asymptotic `n -> inf`), checking for each: (A) whether it differs across off-diagonal generation pairs `(g_L, g_R)` (making the `4 x 4` zero-diagonal matrix have non-degenerate singular values), (B) whether it grows geometrically in `n` with a ratio that is a number of the structure, and (C) how singular-value / eigenvalue ratios compare to PDG charged-fermion mass ratios (`sims/run1926/pdg/`, used as a **guide only**, e.g. leptons `1 : 206.77 : 3477`, down `1 : 19.77 : 890.6`, up `1 : 589.3 : 79909`):

1. **Candidate (i) — Stack level of `h` after `n` days:**
   `M^(i)_n(a, b, h) = |L_{30n}(h)|` (and signed `L_{30n}(h) = -n f(h)`), also checking intermediate tick-resolved mean level over day `n`.
2. **Candidate (ii) — Product of clock factors along `h`'s path through the wall:**
   In `CORE-PAPER-v3.md` sections 6 & 8, "heights add, so factors multiply" with `N(level) = exp(-2 kappa * level)` (`phi = kappa * level`):
   - **(ii-a) Day-end / steady clock product:** `prod_{d=1..n} N_day(h)` using `N_day(h) = E/Q = 15/15 = 1`, AND `prod_{d=1..n} exp(-2 kappa * L_{30d}(h))` (`L_{30d}(h) = -d f(h)`).
   - **(ii-b) Tick-by-tick path clock product:** over `n` days (`t = 1..30n`), `prod_{t=1..30n} exp(-2 kappa * L_t(h)) = exp(-2 kappa * sum_{t=1..30n} L_t(h))`. Writing `L_t(h) = -(f(h)/30) t + R_t(h)` where `R_t(h)` is the zero-drift periodic ripple of period `30` (from the rings of `2` and `5`, dependent on `h`'s initial phase relative to `theta`), the total exponent splits into a universal quadratic drift `-f(h) * 30n(30n+1)/60` plus `n * sum_{t=1..30} R_t(h)`, giving a per-day geometric ripple factor `exp(-2 kappa * sum_{t=1..30} R_t(h))` that depends on `h`! We also test the variant resetting level each day `sum_{t=1..30} R_t(h)` and normalized without universal drift `exp(-2 kappa * n * C_ripple(h))`.
3. **Candidate (iii) — Level resonance count over `n` days:**
   Over `t = 1..30n`, count of ticks on which `L_t(h)` equals:
   - `(iii+)` `L_t(a) + L_t(b)` (sum),
   - `(iii-)` `-(L_t(a) + L_t(b))` (signed sum),
   - `(iii_diff1)` `L_t(a) - L_t(b)`, `(iii_diff2)` `L_t(b) - L_t(a)` (difference).
4. **Candidate (iv) — With the turn of four (`C_4`) between days (`+1, -1, 0, 0` level steps, `CRY-1576`) over one body (`4` frames):**
   Over a 4-day body whose frames are stepped by `C_4` (both on the fermion pair and/or on the Higgs-type root `h`), using the exact `C_4` level steps (`step(x) = <theta, s_8 s_7 x>`, `CRY-1576` gave `+1, -1, 0, 0`), evaluate the accumulated level, step product/sum, and 4-frame body matrix across `(g_L, g_R)`.

## 2. Falsifiable Predictions (Written BEFORE Coding or Running `many_days.py`)

- **P-H4.1 (Candidate (i)):** Fails requirement (A) and (B). Every neutral Higgs-type root has `|f(h)| = 3` (`f = +3` for `.L` joining `e, d`; `f = -3` for `.Lbar` joining `u, nu`), so `|L_{30n}(h)| = 3n` is identical across ALL 12 off-diagonal generation pairs (`(g_L, g_R)`). The mass matrix is `3n (J - I)` with singular values `3n (3, 1, 1, 1)` (max/min ratio `3` forever), linear not geometric in `n`, missing `1 : 206.77 : 3477` by >3 orders of magnitude.
- **P-H4.2 (Candidate (ii-a)):** Also blind to generation: `E/Q = 15/15 = 1` gives `1^n = 1` everywhere, and `prod_{d=1..n} exp(-2 kappa (-d f(h))) = exp(kappa * n(n+1) * f(h))` depends ONLY on `f(h) = ±3`, not on the generation pair `{p, q}`.
- **P-H4.3 (Candidate (ii-b)):** Unlike (i) and (ii-a), the ripple integral `sum_{t=1..30} R_t(h)` (equivalently `sum_{t=1..30} (L_t(h) + f(h)*t/30)`) DOES depend on which pair of places `{p, q}` `h` sits on (relative to the reader `theta` at place 4 / X), because `R_t(h)` comes from the rings of `2` and `5` which carry the place phases. Because this sum is proportional to `n` (`n * C(h)`), the factor `exp(-2 kappa * n * C(h))` grows **geometrically** with `n` with base `exp(-2 kappa C(h))`. **However**:
  - `kappa` is not fixed by the structure (`B62` in `CORE-PAPER-v3.md`), so any numeric base `exp(-2 kappa C(h))` is a free continuous function of `kappa * n` rather than a fixed number of the structure (unless some discrete `2 kappa` such as `1` or `ln(...)` hits it).
  - Furthermore, the six pairs inside `{1, 2, 3, 4}` have small rational ripple sums `C(h)` (likely a few distinct values, half-integers or tenths) so the sorted singular value log-ratios for any single `(kappa * n)` will NOT reproduce `1 : 206.77 : 3477` across three generations simultaneously (remembering we have 4 generations, and we will inspect the best 3-subset as well as the 4x4 spectrum).
- **P-H4.4 (Candidate (iii)):** Because `a + b + h = 0` implies `L_t(a) + L_t(b) + L_t(h) = 0` on EVERY tick `t`:
  - `L_t(h) = -(L_t(a) + L_t(b))` on ALL `30n` ticks (`30n` everywhere: blind to generation, singular ratio `3`).
  - `L_t(h) = +(L_t(a) + L_t(b))` holds iff `L_t(h) = 0`. Since `|f(h)| = 3`, `L_t(h)` climbs out of `{-1, 0, +1}` within day 1 (never returns to `0` for `n >= 2`), giving an `O(1)` small constant count (`<= ~10`) that saturates by day 1–2 and does NOT grow geometrically with `n`.
  - `L_t(h) = L_t(a) - L_t(b)` holds iff `L_t(a) = 0` (since `L_t(h) = -L_t(a) - L_t(b)`), and `L_t(b) - L_t(a)` iff `L_t(b) = 0`. Because all charged fermions (`e, e^c, d, d^c, u, u^c`) have nonzero day sums (`|f| >= 1`), `L_t(a) = 0` and `L_t(b) = 0` ALSO saturate in early days (`O(1)`, no geometric growth). Even worse: `L_t(a) = 0` depends ONLY on `g_L` (constant along rows!) and `L_t(b) = 0` depends ONLY on `g_R` (constant along columns!), and in fact since `W` only permutes within a kind, let's check whether different generations of `e, d, u` even have different `L_t` ripple offsets relative to `theta`! They CAN differ by place, giving rank <= 2? Wait: on `(J - I)` masked entries it won't be rank 1, it'll still saturate at `O(1)` integers (`0..15`), NOT a geometric ladder. (For `nu`, `f(nu^c) = 0` means `L_t(nu^c) = 0` recurs periodically every day, growing linearly in `n`!)
- **P-H4.5 (Candidate (iv)):** Over one body (`4` frames stepped by `C_4`), `C_4` cycles the 4 generations (`sum` of the `+1, -1, 0, 0` level steps is `0`), so summing symmetrically over a 4-frame `C_4`-orbit collapses generation dependence (removing all 4 generations into 1 body, matching `CRY-1576`); keeping the step-order (`+1, -1, 0, 0`) adds at most shifts of `±1` in level (`O(1)` factors), giving no geometric mass hierarchy (`<< 207 : 3477`).

*(Simulation code and results will be appended below after writing and running `sims/batch27/H4/many_days.py`.)*

---

## 3. Observed Results (`many_days.py` -> `sims/batch27/H4/out.txt`)

All predictions P-H4.1 through P-H4.5 were confirmed cleanly, with an exact structural theorem uncovered for Candidate (ii-b):

1. **Candidate (i) — Stack level after `n` days:**
   - Every off-diagonal join `a + b + h = 0` uses `h` with `day_sum(h) = +3` (`e, d`) or `-3` (`u, nu`).
   - Thus `|L_{30n}(h)| = 3n` is identical for all `12` off-diagonal `(g_L, g_R)` entries; the `4 x 4` mass matrix is `3n (J - I)` with singular values `3n (3, 1, 1, 1)` (max/min ratio `3` for all `n`), linear in `n` (not geometric), blind to generation.

2. **Candidate (ii) — Clock factor product along `h`'s path through the wall:**
   - **(ii-a) Day-end/steady:** Since every Higgs-type root lies in count class `(E, Q) = (15, 15)` (`N_day = E/Q = 1`), `prod_{d=1..n} N_day(h) = 1` uniformly; `prod_{d=1..n} exp(-2 kappa * L_{30d}(h)) = exp(kappa * n(n+1) * f(h))` depends only on `f(h) = ±3`, blind to generation.
   - **(ii-b) Tick-by-tick path product `exp(-2 kappa * sum_{t=1..30n} L_t(h))`:**
     Verified identically on `n = 1, 2, 3, 5`:
     `sum_{t=1..30n} L_t(h) = -f(h) * 30n(30n + 1)/60 + n * C(h)`,
     where `C(h) = sum_{t=1..30} R_t(h)` is the 1-day periodic ripple integral.
     Across `0`-indexed generations `i, j in {0, 1, 2, 3}` (`i != j`):
     - `e, d`: `sum_L (1 day) = -(30 + 6*(i + j))` (`-36, -42, -48, -54, -60`) and `C_ij = 33/2 - 6*(i + j)` (`21/2, 9/2, -3/2, -15/2, -27/2`).
     - `u, nu`: `sum_L (1 day) = +(66 - 6*(i + j))` (`60, 54, 48, 42, 36`) and `C_ij = 39/2 - 6*(i + j)` (`27/2, 15/2, 3/2, -9/2, -21/2`).
     Because `C_ij` depends linearly on `n` and differs by pair, `M^(ii-b)_ij = exp(a * C_ij) (1 - delta_ij)` (`a = -2 kappa n`) **sees generations and grows geometrically with `n`**. However:
     - `a` is an unfixed continuous parameter (`kappa` is not fixed, `B62`).
     - Because `C_ij = c_0 - 6*(i + j)` is **exact additive**, `M^(ii-b)_ij = A_0 * u_i u_j (1 - delta_ij)` is a symmetric rank-1 matrix with zeroed diagonal (`u_k = exp(-6 a k)`). For any `a > 0` large enough to separate generations, its top two singular values are **nearly equal** (`sigma_3 approx sigma_4 approx u_0 u_1`): e.g. at `a = 0.2`, ratios `1 : 14.01 : 282.8 : 297.8`; at `a = 0.5`, ratios `1 : 537.2 : 2.183e6 : 2.184e6`; at `a = ln 2`, `1 : 5461 : 7.16e8 : 7.16e8`; at `a = 1`, `1 : 2.17e5 : 7.12e12 : 7.12e12`. Neither any 3-subset nor the full 4-spectrum reproduces the PDG lepton ratios `1 : 206.77 : 3477.4` (guide), down `1 : 19.77 : 890.6`, or up `1 : 589.3 : 79909`.

3. **Candidate (iii) — Level resonance counts over `n` days (`n = 1, 2, 5, 10`):**
   - `L_t(h) == -(L_t(a) + L_t(b))`: **`30n` of `30n` ticks identically** for all kinds and all pairs (pure consequence of `a + b + h = 0`), blind to generation.
   - `L_t(h) == +(L_t(a) + L_t(b))` (`L_t(h) = 0`): saturates already at `n = 1` with matrices `[[0,7,6,4],[7,0,4,2],[6,4,0,1],[4,2,1,0]]` (`e, d`) and `[[0,1,2,4],[1,0,4,6],[2,4,0,7],[4,6,7,0]]` (`u, nu`), unchanged at `n = 10` (no growth).
   - `L_t(h) == L_t(a) - L_t(b)` (`L_t(a) = 0`) and `L_t(b) - L_t(a)` (`L_t(b) = 0`): for charged fermions `e, d, u`, saturates at `O(1)` integers (`<= 28`) because `f != 0`; for `nu`, `f(nu^c) = 0` makes `L_t(b) = 0` periodic, growing linearly with `n` (`6n * [4, 3, 2, 1]` on `L_t(b) - L_t(a)`, column-constant). No geometric growth in any kind.

4. **Candidate (iv) — `C_4` over one body (`4` frames, level steps `+1, -1, 0, 0`):**
   - Every matter root's `C_4`-orbit has exact steps `[+1, -1, 0, 0]` (`sum = 0`) and consecutive day sums `(F, F+1, F+2, F+3)`.
   - On the `12` generation-crossing neutral Higgs roots, `C_4` forms two `4`-orbits (`{1,2}->{1,4}->...` and `{1,3}<->{2,4}`? specifically `('{2,3}'->'{1,2}'->'{1,4}'->'{3,4}')` and period-2 `('{1,3}'<->'{2,4}')` twice!).
   - Summing the ripple integral `C(h)` over the `4`-frame `C_4`-orbit of `h` gives the **identical integer `-6`** (`e, d`) and **`+6`** (`u, nu`) for ALL 12 off-diagonal `(g_L, g_R)` entries (collapsing all 4 generations to a single scalar).

## 4. Plain Statement of Misfits

No candidate in `H4` produces the observed charged-lepton mass hierarchy `1 : 206.77 : 3477` (or the quark hierarchies `1 : 19.8 : 891` and `1 : 589 : 79909`): Candidates `(i)`, `(ii-a)`, `(iii)` (via `-(L_a + L_b)`), and symmetric `(iv)` are blind (`3n (J - I)` or `const * (J - I)`); `(iii)` resonance differences saturate in day 1–2 for all charged fermions (`O(1)`); and `(ii-b)` grows geometrically with an arbitrary scale `a = -2 kappa n` but forces a degenerate heavy pair `sigma_3 approx sigma_4` rather than a spaced ladder.
