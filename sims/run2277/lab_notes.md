# Run 2277: alpha as a meeting rate, one exploratory round

Explore mode, one round. Question: can the fine-structure constant `alpha` be expressed as a meeting rate between an electron's chronon and an arriving light end over the 30-tick day, using only the structure's own counts, `physics.light` weights, frames of four, and E12's stretch `lambda_12`?

## Searched first
- `python3 scripts/registry.py find fine structure alpha 137`
- `python3 scripts/registry.py find coupling meeting rate alpha`
- `python3 scripts/seen.py fine structure alpha 137`
- `python3 scripts/seen.py coupling meeting rate alpha`

On file:
- `CRY-NEW-23` (run 2261, `physics.hydrogen.scale_ratio_audit`): powers of `Lambda` and `Sigma` eigenvalues checked against `alpha^-1` and `m_p/m_e` with look-elsewhere rates; no unique match.
- `run 1938` (`sims/run1938/lab_notes.md`): machine-side meeting counts over a day noted as a guide, with no coupling constant derived.
- `run 2273`: E12's Coxeter stretch `lambda_12 = 1.2612309611` and the lead `m_e / m_P = lambda_12^{-(240 - 18)}` (0.43% with `c = G = hbar = 1`).
- `run 2275` (`physics.light`): exact root-pair charge weights `1/6` on the five chronons `chi_i` and `1/2` on `u2`, giving `sin^2 theta_W = 3/8`.

New here: three pre-committed candidate definitions of `alpha` written in exact `Fraction` arithmetic (and `lambda_12` from E12's 12x12 Coxeter matrix) before running, evaluated on both left electrons (`e_L`, 10 roots) and right electrons (`-chi`, 5 roots), with zero fitting and no post-hoc factors.

## Three candidate definitions (fixed before running)
Let `W` be the 30-tick matrix (`tick.tick_matrix()`), `chis = screen.five_chi()` (5 roots), `u2 = screen.U2`, and `1_{<W^t e, c> == -1}` indicate a meeting on tick `t in 0..29`.

1. **C1 (One-day two-end meeting rate weighted by `physics.light`):**
   - Positive-end weighted share per day:
     `p_+(e) = (1/30) * sum_{t=0}^{29} [ (1/6) * sum_{i=1}^5 1_{<W^t e, chi_i> = -1} + (1/2) * 1_{<W^t e, u2> = -1} ]`
   - Negative-end weighted share per day:
     `p_-(e) = (1/30) * sum_{t=0}^{29} [ (1/6) * sum_{i=1}^5 1_{<W^t e, -chi_i> = -1} + (1/2) * 1_{<W^t e, -u2> = -1} ]`
   - `C1(e) = p_+(e) * p_-(e)` (exact `Fraction`).

2. **C2 (Per-frame-of-four two-end meeting rate):**
   - Unweighted single-chronon meeting share per day:
     `f_chi^+(e) = (1/150) * sum_{t=0}^{29} sum_{i=1}^5 1_{<W^t e, chi_i> = -1}`
     `f_chi^-(e) = (1/150) * sum_{t=0}^{29} sum_{i=1}^5 1_{<W^t e, -chi_i> = -1}`
   - Dividing each end's rate across a body's 4 frames:
     `C2(e) = (f_chi^+(e) / 4) * (f_chi^-(e) / 4)` (exact `Fraction`).

3. **C3 (E12 stretch with one-day non-meeting count as exponent):**
   - `lambda_12`: largest eigenvalue modulus of E12's 12x12 Coxeter element (`T(2, 3, 9)`).
   - `k_meet(e, chi_0) = #{t in 0..29 : <W^t e, chi_0> = -1}` (reporting variation across `chi_0..chi_4` if any), `k_miss = 30 - k_meet`.
   - `C3(e) = lambda_12^{-(30 - k_meet(e, chi_0))}` (paralleling Run 2273's `lambda_12^{-(240 - 18)}`).

Comparison target: `alpha_guide = 1 / 137.035999084 = 0.0072973526`, used **ONLY as a guide**, never fitted.

## Predictions (written before running)
1. **C1:** Will be order `0.01` to `0.3` (roughly 5x to 40x too large relative to `1/137.036`), because single-E8 day meeting shares are order one (consistent with Run 2271).
2. **C2:** Dividing by `4 x 4 = 16` brings the unweighted two-end rate into `0.002` to `0.02` (same rough decade as `1/137`), likely still off by a factor of 2–5.
3. **C3:** Since `lambda_12^30 ~ 1055`, if `k_meet` lies around 6–12, `lambda_12^{-(30 - k_meet)}` will sit in `1/60 .. 1/260`. Reaching `1/137.036` requires exponent `21.21`; an integer exponent `30 - k_meet` cannot match to better than ~5–15% (`21` gives `1/130.6`, 5% off), so no exact match is expected without a derived mechanism.

## Results (exact Fraction arithmetic + E12 Coxeter eigenvalue; `out.txt`, `results.json`, < 1 s)
`lambda_12 = 1.2612309611`. Guide (not fitted): `alpha_em = 0.0072973526` (`1/alpha_em = 137.035999`).

| Group | `cnt(+chi_i)` | `cnt(-chi_i)` | `cnt(+u2,-u2)` | `C1` | `1/C1` | `C2` | `1/C2` | `k_meet(chi_0)` | `C3 = lambda_12^-(30-k)` | `1/C3` |
|---|---|---|---|---|---|---|---|---|---|---|
| `e_L` (10 roots) | `[18]*5` | `[0]*5` | `15, 15` | `3/16 = 0.1875` | `5.3333` | `0` | `—` | `18` | `0.061725` | `16.2008` |
| `-chi` (5 roots) | `[24]*5` | `[0]*5` | `0, 0` | `0` | `—` | `0` | `—` | `24` | `0.248446` | `4.0250` |

Why `-chi_i` meets on `0` ticks:
- For `e_L`: `Y(e_L) = -1/2`, so `sum_i <W^t e_L, chi_i> = -3`, achieved with three `-1`s and two `0`s; `<W^t e_L, chi_i>` is never `+1`, so `<W^t e_L, -chi_i>` is never `-1`. Only `u2` and `-u2` contribute to `p_-(e_L) = 1/4`, giving `C1(e_L) = (3/4)*(1/4) = 3/16` (`25.7x` guide).
- For `-chi` (`e_R`): `<chi_i, -chi_j> = -1` for `i != j` (`24` ticks per `chi_i`) and `-2` for `i = j` (`6` ticks), so `<-chi_i, -chi_j> >= +1` always (`0` meetings with `-chi_i`), and `<u2, -chi_j> = 0` (`u2` is dark to `-chi_j`), killing both `C1(-chi) = 0` and `C2(-chi) = 0`.

## Verdicts
1. **C1:** Held in range for `e_L` (`3/16 = 0.1875`, within predicted `0.01..0.3`), `25.7x` larger than `1/137.036`; zero for `-chi`. **Fails as `alpha`.**
2. **C2:** **Failed** prediction (`0.002..0.02`): identically **`0`** for both `e_L` and `-chi`, because `<e, -chi_i> = -1` never occurs on any tick. **Fails as `alpha`.**
3. **C3:** **Failed** prediction (`1/60..1/260`): `k_meet = 18` (`e_L`) and `24` (`-chi`) are much larger than predicted `6..12`, leaving `k_miss = 12` (`1/16.20`) and `6` (`1/4.025`), `8.5x` and `34x` larger than `1/137.036`. **Fails as `alpha`.**

## Summary, slips, and limits
- **One round, not chased:** all three pre-declared one-E8 day-meeting candidates fail to produce `1/137` (yielding `0`, `1/5.33`, `1/16.20`, `1/4.03`). Paralleling Run 2271/2272 (where one E8 gave order-one mass shares instead of `10^-22`), one E8's day-meeting counts cannot reach `1/137` without a multi-place / multi-frame mechanism (not searched here).
- **Exact vs reading:** all counts, `Fraction` values, and `lambda_12` are exact; interpreting a day-meeting rate as `alpha` is a reading (rejected for these three candidates).
- **Slips / limits:** none in execution; restricted to standard reflection order, meeting rule `<W^t e, c> == -1`, and the three pre-committed formulas.
