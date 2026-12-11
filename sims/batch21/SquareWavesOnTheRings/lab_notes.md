# G2 — SquareWavesOnTheRings (pre-run prediction)

## Hypothesis & Prediction (written BEFORE running)
For each of the 23 certified `W`-rings (`seeds23`, lengths `L in {2, 3, 5, 6, 10, 15, 30}` covering all 240 E8 roots) with exact tick-bit sequence `g_t = pair(W^{t+1} s, theta)` (`t = 0..L-1`):
1. **Cyclotomic DFT decomposition:** Since `W^L s = s`, the exact discrete Fourier spectrum `G_k = (1/L) sum_{t=0}^{L-1} g_t exp(-2 pi i k t / L)` splits strictly into cyclotomic divisors of `30` (`L / gcd(L, k) in {1, 2, 3, 5, 6, 10, 15, 30}`), matching `EmptyTicksOfARing.ms_formula_on_all_rings`:
   - `d = 1` (`k = 0`): DC mode `<g> = f(s) / 30` (invariant `|k=0|^2 = f^2 / 900`).
   - `d = 2` (`W^15` clock of 2): Nyquist alternating mode `|P_2 s|^2 / 2`.
   - `d = 3` (`W^10` clock of 3): period-3 harmonic pair `|P_3 s|^2 / 3`.
   - `d = 5` (`W^6` clock of 5): period-5 harmonic modes `|P_5 s|^2 / 5` (first and second harmonics on `L divisible by 5`).
   - Mixed cyclotomic denominators `d in {6, 10, 15, 30}` MUST have **zero** Fourier amplitude (`|G_k| < 10^-13`) because `g_t = pair(W^{t+1} s, theta)` and `W` only acts with eigenvalues `1, -1, zeta_3^+-1, zeta_5^+-1,+-2`!
2. **Observer quantities:**
   - The observer's **share** `(alpha, omega)` on `Hinge` depends ONLY on `emptyCount` / mean square `<g^2> = sum_k |G_k|^2`, which combines `f^2/900`, clock-of-2 (`|P_2|^2/2`), clock-of-3 (`|P_3|^2/3`), and clock-of-5 (`|P_5|^2/5`) cleanly by Parseval's theorem (`sum |G_k|^2 = msQ s`). Wait: **no phase information** survives in `<g^2>`.
3. **Gibbs overshoot at a step & whether anything singles out `3`:**
   - If you truncate the harmonic expansion of a sharp binary/three-level step or compare continuous Fourier partial sums vs exact discrete finite-ring DFT of `g_t`, discrete partial sums around jump discontinuities exhibit standard ~9%–18% overshoot (for finite `L = 30`), while exact full DFT has 0 overshoot.
   - Check honestly whether **3** (`d = 3` harmonic / `3`-ring / `3`-generation structure) is singled out in `g_t`: **Prediction:** Period `3` appears on the `d = 3` clock (supporting `|P_3 s|^2 / 3` on `6` roots of `P_3` and rings divisible by 3), **no** special magic distinguishes `3` over `5` (`20` roots on `P_5`, rings of `5, 10, 15, 30`) inside the bit DFT alone — `5` actually carries more total spectral energy across the 240 roots (`tr(P_5) = 4` vs `tr(P_3) = 2`)!
