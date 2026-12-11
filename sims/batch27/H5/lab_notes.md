# H5 Lab Notes (`TheFourthIsHeavy`) — Predictions BEFORE Running

**Date:** 2026-12-06
**Scope:** Neutral weak couplings (`Z` pairing), `C_3` (`tick.turn_of_three()`), `C_4` (`tick.turn_of_four()`), stack level steps (`<theta, s_8 s_7 x>`), and `H4` candidate evaluation on the fourth generation (`g = 4`), using `src/python/physics/` and `sims/run1937/results.json`. PDG values in `sims/run1926/pdg/` (`N_nu = 2.9963 +- 0.0074`, `M_Z ~ 91.19 GeV`, `nubar < 0.45 eV`) used as a **guide only**.

## 1. Hypotheses

From `CRY-1576` (`sims/run1950/run.py`):
1. In the tick's frame, `Z`'s direction `z = (5/8) t_3 + b/16` (equivalently `t_3 - (3/8)(t_3 + Y)`, `|z|^2 = 5/16`) is perpendicular to the photon `q = t_3 + Y` at `sin^2 theta_W = 3/8` and to all 20 neutral singlet roots `nu^c/singlet` that move places (`5 * 4`).
2. All four generations' left-handed neutrinos (`nu_1, nu_2, nu_3, nu_4`, sitting on doublets `{k, X}` in the tick's frame) have identical pairing `<a, z> = 1/2` (and their charged leptons `e_k` have `<e_k, z> = -1/8`), and in addition all 10 neutral weak-doublet members in the tick's frame pair at `1/2`.
3. Structurally, what separates generation `4` from `{1, 2, 3}` is:
   - `C_3` (`turn_of_three` = `s_7 s_8`?) fixes generation `4` root-by-root in the older labels (`act(P, x) == x` for all `copy 4` roots), and on the five places `g_N^{-1} P g_N` cycles `{1, 2, 3}` while fixing place `4` and place `X` (so `{4, X}` is the unique fixed lepton doublet out of `10`, splitting the `10` pairs into `3 + 3 + 3 + 1`).
   - `C_4` (`turn_of_four`) cycles the 4 generations (`C_4^4 = 1`) and induces stack level steps `+1, -1, 0, 0` — specifically **step `+1` into generation `4` and `-1` out of generation `4`**, and `0` on the other two transitions!
   - Across the `256` Coxeter orders of `E_9`, generation `4` sits at an extreme end (`position 0 or 3`) of the 4-daySum ladder in `64` of `256` orders (wait: let's check the exact `pos` distribution in `run1950`, where `64` each or `128` at ends? Wait: check!)

## 2. Falsifiable Predictions (Written BEFORE Writing/Running `fourth_heavy.py`)

- **P-H5.1:** All four generation neutrinos (`nu_1..nu_4`) give identical `<nu_k, z> = 1/2` (`<e_k, z> = -1/8`), and in the tick's frame `10` neutral doublet members pair with `z` at `1/2`. No decoupling of the 4th neutrino occurs in `Z` couplings.
- **P-H5.2:** Under `C_3`, generation `4` (`+4, -4` = `32` roots) is fixed root-by-root, and in the tick's frame `C_3` acts as a `3`-cycle on `{1, 2, 3}` leaving `4` and `X` fixed, hence fixing `{4, X}` uniquely among all `10` pairs.
- **P-H5.3:** Under `C_4`, across all 4 transitions `(g -> C_4 g)` of matter roots, the stack level steps are `(0, 0)` on two transitions, `+1` ONLY entering generation `4`, and `-1` ONLY leaving generation `4`. (We will verify which `g` maps to `4` in `tick.turn_of_four()` vs inverse.)
- **P-H5.4 (H4 best candidate on 4th generation):** Predicting from `P-H4.1..P-H4.5`, NONE of the four `H4` candidates (without fitting an enormous external exponent `kappa * n` or `> 10^11` factor by hand) separates the 4th generation neutrino (or 4th charged lepton) by a large factor (`> 45.6 GeV / < 0.45 eV > 10^{11}`). Specifically:
  - `(i)`, `(ii-a)` are blind to `g = 4`;
  - `(ii-b)` has small `O(1)` ripple sum difference at `{4, g}` (at most `O(1)` in the exponent `C(h)`, so at fixed modest `kappa * n` it does not jump `10^{11}` while keeping `1, 2, 3` light/small, AND `S2`-type neutrino matrix is rank `3` or misses `10^{11}` unless `kappa * n` is arbitrarily huge!);
  - `(iii)` for `nu`, since `f(nu^c) = 0`, `L_t(nu^c)` stays near `0` so differences saturate or match linearly across all `g = 1..4` without `10^{11}` separation;
  - `(iv)` averages `4` frames to one body, giving no 4th-generation separation at all (`1` body).
  If any misfit or surprising separation occurs, we will report it plainly.

*(Simulation code and results will be appended below after writing and running `sims/batch27/H5/fourth_heavy.py`.)*

---

## 3. Observed Results (`fourth_heavy.py` -> `sims/batch27/H5/out.txt`)

All predictions P-H5.1 through P-H5.4 held cleanly:

1. **Equal `Z`-pairing across all four generations (`CRY-1576`):**
   - `yv == -b / 6`, `b = (3, 6, 8, 15, 10, 6, 3, 1)`.
   - `z = t_3 - (3/8)(t_3 + Y)`: `|z|^2 = 5/16`, `<z, q> = 0` uniquely at `sin^2 theta_W = |t_3|^2/|q|^2 = 3/8`.
   - For **all four generations** `g = 1, 2, 3, 4`: `<nu_g, z> = 1/2` (and `<e_g, z> = -1/8`), with `nu_g` sitting on doublet `{g, X}` in the tick's frame.
   - All `20` colourless neutral weak-doublet members (`L, Lbar` with `Q = 0`) pair with `z` as `{'1/2': 10, '-1/2': 10}`.
   - Therefore a light-coupling exclusion of a 4th neutrino fails identically at the level of charges/Z couplings against PDG `N_nu = 2.9963 +- 0.0074` (guide).

2. **Exact structural asymmetry separating generation `4` (`P` and `C_4`):**
   - **Turn of three (`P = tick.turn_of_three()`):** Fixes **`72` of `240`** roots (`0`-cycles), including **all `32` generation `+-4` roots root-by-root**. In the tick's frame (`P_tick = g_N^{-1} P g_N`), `P_tick` acts as `{1 -> 2 -> 3 -> 1, 4 -> 4, X -> X}`, fixing places `4` and `X` and uniquely fixing the doublet `{4, X}` out of `10` (`3 + 3 + 3 + 1`).
   - **Turn of four (`C_4 = tick.turn_of_four()`):** Acts on places as `{1 -> 4 -> 3 -> 2 -> 1, X -> X}`. On the stack (`<theta, s_8 s_7 r>`), over all `16` positive matter roots per generation, `C_4` gives:
     - `1 -> 4`: **`+1`** (all `16` roots)
     - `4 -> 3`: **`-1`** (all `16` roots)
     - `3 -> 2`: **`0`** (all `16` roots)
     - `2 -> 1`: **`0`** (all `16` roots)
     Thus generation `4` is uniquely entered by step `+1` and exited by step `-1`.

3. **Testing `H4` candidates on the fourth-generation neutrino (`m_{nu_4} > M_Z/2 approx 45.6 GeV` vs `nubar < 0.45 eV`, factor `> 1.013e11`):**
   - Using the only geometric candidate `(ii-b)` (`M_ij = exp(a * C_ij) (1 - delta_ij)`, where `C_ij = 39/2 - 6*(i + j)` for `nu`), even if the unfixed free parameter `a = -2 kappa n` is pushed to `a = 1` (`kappa n = -1/2`), giving overall `max/min = 7.12e12 > 1e11`, the **sorted singular values are `[0.0000..., 0.0222, 729418.5996, 729418.6218]`**: TWO neutrinos sit at nearly the same top scale (`729418.6` vs `729418.6`, ratio `1.00000003`) while two sit near zero — NOT one heavy fourth neutrino above three light ones!
   - Candidates `(i)`, `(ii-a)`, `(iv)` collapse all 4 generations (`3n(J-I)`, `1`, or `6`), and `(iii)`'s `L_t(b) - L_t(a)` grows linearly (`6n * [4,3,2,1]`), nowhere near `10^{11}` even at large `n`.

## 4. Plain Statement of Misfits

No candidate from `H4` explains `N_nu approx 3` by making ONLY the 4th generation neutrino heavy (`> M_Z/2`, `> 10^{11} x` light neutrinos): the `Z`-pairing `1/2` is identical across all four generations, and `(ii-b)` produces a degenerate heavy pair rather than a `3 light + 1 heavy` split. What sets the fourth generation apart structurally (`C_3` fixing it and `{4, X}`, and `C_4` stepping `+1` into it and `-1` out) is exact, while the `> 10^{11}` mass gap remains open (`B46`).
