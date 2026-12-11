import Mathlib

/-!
# Without nodes: stuffing against meetings (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-073
**Shows:**
- Formalises top-down statements including wander_inside, wander_near_end, wander_far_end, stuffing_ruler, meetings_ruler.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.Stuffing

/-- Inside the row: one step, then the mean of the two neighbours. -/
theorem wander_inside (n k : ℝ) :
    n ^ 2 - k ^ 2 = 1 + ((n ^ 2 - (k - 1) ^ 2) + (n ^ 2 - (k + 1) ^ 2)) / 2 := by ring

/-- At the near end the thing is turned back. -/
theorem wander_near_end (n : ℝ) : n ^ 2 - 0 ^ 2 = 1 + (n ^ 2 - 1 ^ 2) := by ring

/-- At the far end it is through. -/
theorem wander_far_end (n : ℝ) : n ^ 2 - n ^ 2 = 0 := by ring

/-- **The ruler from stuffing, with whole numbers.** -/
theorem stuffing_ruler (m x : ℝ) (hm : m + 1 ≠ 0) (hm0 : m ≠ 0) :
    (m * (m - 1) * ((1 + x) / 2) ^ 2 + m * ((1 + x) / 2)) / (m * (m - 1) * (1 / 2) ^ 2 + m * (1 / 2))
      = 1 + x * (2 * m / (m + 1)) + x ^ 2 * ((m - 1) / (m + 1)) := by
  have hd : m * (m - 1) * (1 / 2) ^ 2 + m * (1 / 2) = m * (m + 1) / 4 := by ring
  rw [hd]
  field_simp
  ring

/-- **The ruler from meetings, exact.** -/
theorem meetings_ruler (m ω : ℝ) (hm : m * (m - 1) ≠ 0) :
    (m * (m - 1) * ω ^ 2) / (m * (m - 1) * (1 / 2) ^ 2) = (2 * ω) ^ 2 := by
  rw [mul_div_mul_left _ _ hm]
  ring

end TopDown.Chi.Stuffing
