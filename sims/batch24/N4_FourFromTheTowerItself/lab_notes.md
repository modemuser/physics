# N4: Four From the Tower Itself (Machine side, E8 + E9 level)

- **Searched first:** `registry.py find "complex structure"`, `"clock of four"`; `seen.py "complex structure"`, `"clock of four"`; `CRY-830`; `HalfSteps.lean`.
- **Tested:** Four consecutive 30-tick days of the same `χ` by the same un-turned tower `W` (`W^30 = 1`):
  1. Distinct values and distribution of `(f, f, f, f)` over all `240` roots.
  2. E9 stack-level advance `(n, n+f, n+2f, n+3f, n+4f)` (`T^30(α + n δ) = α + (n+f) δ`) and level-independence of the E8 calculation.
  3. Mod-4 day-index sign patterns `(s₀, s₁, s₂, s₃) ∈ {±1}⁴` applied to `(f, f, f, f)`: which patterns have `∑ s_k = 0` (close back to start level `n` after one frame), and exact `e2` values for every pattern class.
- **Predictions (before running):**
  1. Since `W^30 = 1`, all 4 un-turned days give `(f, f, f, f)` (only `13` distinct values across `-6..6`), rank `1`.
  2. At E9, `T^30` shifts level `n ↦ n + f` independently of `n`, so all 4 levels yield the same `f`.
  3. Of the `16` sign patterns `(±1)⁴` (`8` mod overall sign), exactly `6` (`3` mod overall sign: `(1,1,-1,-1)`, `(1,-1,1,-1)`, `(1,-1,-1,1)`) close `n + (∑ s_k) f = n` for all `χ` (`e2 = -2 f²`); `(1,1,1,1)` has `e2 = 6 f²` (`sum = 4 f`), and `(1,1,1,-1)` / permutations have `e2 = 0` (`sum = 2 f`).
- **Results:** All three predictions confirmed (`out.txt`): `W^30 = 1` gives `(f, f, f, f)` (`13` distinct values `-6..6`, rank `1`); at E9 `n ↦ n + f` with E8 part independent of `n`; of `16` sign patterns, `6` (`3` mod global sign: `(1,1,-1,-1)`, `(1,-1,1,-1)`, `(1,-1,-1,1)`) close after one frame (`∑ s_k = 0`, `e2 = -2 f²`), while `2` give `±(1,1,1,1)` (`e2 = 6 f²`) and `8` give `3+1` (`e2 = 0`).
- **Slips & limits:** Both the day counter (`0..3`) and any sign pattern require choosing a rule external to `E8` and `W`.
