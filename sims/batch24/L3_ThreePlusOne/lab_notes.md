# L3: Three Plus One (Machine side, E8 only)

- **Searched first:** `run 1908`, `run 1909` (`lab_notes.md`).
- **Tested:** Candidate machine-side "own time" counts (`30/120` ticks, bit-carrying tick count `n_bit`, `∑ g²`, ring length `L`) for independence from `(A, x, y)`, and derived the exact quadratic form on `(A, x, y)` from the Gram matrix of `(b₀, b₁, b₂, b₃)`.
- **Predictions (before running):**
  1. Tick count (`30` a day, `120` a frame) is constant; `n_bit`, `∑ g²`, and `L` vary across the 4 latch settings and are NOT functions of `(A, x, y)` (having rank `4` together with `(A, x, y)`).
  2. The natural Gram projection form onto `span(v_A, v_x, v_y)` is `(2/47) A² + (13 x² - 10 x y + 13 y²)/72`, diagonal in `(A, p, q)` (`(2/47) A² + (p² + q²)/2`) and lopsided in `(x, y)` because `|c₁| = 2 ≠ 3 = |c₂|`.
  3. The `60` perpendicular roots (`p = q = 0`) have `x = y = 0, A = F ∈ {-6..6}`.
- **Results:** All three held identically: `5` of `91` `(A, x, y)` fibers split on `n_bit` (`9` on 4-day `frame_nbit`), `rank(A, x, y, n_bit) = 4`; `4` roots (`±(α₁ + 2α₂ + 2α₃ + 3α₄ + 2α₅ + α₆)`? No, `0` norm in `(A, x, y)`!) have minimum `|(A,x,y)| = 0` (`4` roots with `A = x = y = 0`); maximum Euclidean `A² + x² + y² = 36` on `±(1,2,2,4,3,2,1,0)` (`A = ±6, x = y = 0`), while maximum Gram projection norm `2.0` occurs on `±α₁, ±α₂` (roots inside `E2`!).
- **Slips & limits:** Only candidate integer counts tested; none is singled out by E8 as "the chi's own time". Lean verification in `ThreePlusOne.lean`.
