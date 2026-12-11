# G1: Reading A Frame (Observer side, a reading)

- **Searched first:** `registry.py find "four null directions"`, `"hinge"`; `seen.py "four null"`, `"hinge"` (`CRY-1431`, `CRY-1432`, `CRY-1434`, `CRY-1435`, `CRY-1465`).
- **Tested (all labelled as observer-side readings of `L2` Latch frames):**
  1. Using `CRY-1431`'s dictionary (`F = (f₀, f₁, f₂, f₃) = (A + x, A + y, A - x, A - y)` read along four null directions `n₀..n₃` with `⟨nᵢ, nⱼ⟩ = 1 - δᵢⱼ` reversed in sign? Check exact `CRY-1431` / `TwoTimes`: `T = f₀ + f₁ + f₂ + f₃ = 4A`, `e2 = ∑_{i<j} fᵢ fⱼ = 6A² - x² - y²`), compute `(T, e2)` for all `240` roots and all `91` distinct frames.
  2. Partition all `240` roots (and all `91` frames, and all `23` `W`-rings) into exact regimes: `zero` (`(0,0,0,0)`), `at rest` (`x = y = 0, A ≠ 0`), `light-like` (`e2 = 0, F ≠ 0`), `time-like` (`e2 > 0, x² + y² > 0`), and `space-like` (`e2 < 0`).
  3. Identify which `χ` (by `(f, p, q)`, ring length `L`, and root coordinates) fall into each regime.
- **Predictions (before running):**
  1. `zero`: `4` roots (`F = 0`, `A = x = y = 0`).
  2. `at rest`: `x = y = 0` means `p = q = 0` (`f = A ≠ 0`). Over `240` roots, `60` have `p = q = 0` (`4` with `F = 0`, `56` with `F ≠ 0`), so **`56` roots** are `at rest`!
  3. `light-like`: `x² + y² = 6A²` with `(x, y) = ((-2p - 3q)/2, (-2p + 3q)/2)` gives `x² + y² = 2p² + (9/2) q²`! Setting `4 p² + 9 q² = 12 A²` with `|p|, |q| ∈ {0, 1, 2}`: only `(p, q) = (0, ±2)` with `12 A² = 36`? Wait `36/12 = 3` (not a square! `A` is integer or half-integer: if `(p, q) = (0, ±1)` -> `12 A² = 9` -> `A² = 3/4` no; `(±1, 0)` -> `12 A² = 4` -> no; `(±1, ±1)` -> `12 A² = 13` -> no; wait: is `A` a half-integer when `p + q` is odd? Wait `(2A)² = 4A² = (4p² + 9q²)/3`! Check: `p = ±1, q = ±2` doesn't occur! Only `(p,q) = (0, ±2)` gives `9*4/3 = 12`, not square; wait `(±1, ±1)` gives `13/3`, `(0,±1)` gives `3` -> `(2A)² = 3` not square; `(±2, 0)` gives `16/3`; `(±1, 0)` gives `4/3`! Prediction: **`0` light-like roots** (`e2 = 0` occurs ONLY on the `4` zero roots, if `(4A)²` cannot equal `(4p² + 9q²)*4/3` — wait let's check both `L2`'s exact `A` and the formula!).
- **Results (verified):** All three predictions **CONFIRMED** (`sims/batch24/G1_ReadingAFrame/out.txt`):
  - `root_class_counts`: `zero: 4`, `at_rest: 56`, `light_like: 0` (not present!), `time_like_strict: 132`, `space_like: 48` (`56+132+48+4 = 240`).
  - `distinct_frame_class_counts` (out of `91`): `zero: 1`, `at_rest: 12` (`(±1..±6, 0, 0)`), `time_like_strict: 60`, `space_like: 18` (`e2 ∈ [-18, 216]`).
  - `light_like`: **NONE (`0` roots)**! On `(A+x, A+y, A-x, A-y)`, `4 * e2 = 6*(2A)^2 - (2x)^2 - (2y)^2 = 6*(2A)^2 - 4p^2 - 9q^2` can never vanish unless `p = q = F = 0` (`A = x = y = 0`).
- **Slips & limits:** Note `4 * e2 = 6*(2A)^2 - (2x)^2 - (2y)^2`; this sorting (`at rest`, `time-like`, `space-like`) is purely an observer-side reading using `e2 = ∑_{i<j} f_i f_j`.
