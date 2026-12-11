import TopDown.Rule.FourLinks
import TopDown.Einstein.OneRuleForTen

/-!
# The ten numbers on the wires of a place (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-055, BOT-087, BOT-094, EIN-034
**Shows:**
- Formalises top-down statements including rounds_are_the_lines, tick_is_time_keeps_space_flips, ten_are_pairs_of_wires, squares_are_on_the_diagonal, flow_of_squares_is_time_space.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- 25 Nov: since BOT-103 the word χ is kept for a quaternion, one half of a pair. The χ of this record is the older one, the static four numbers (t; x); it is not the square of one χ (always light-like), and how it comes from a pair of χ is.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.TenOnWires

open Finset TopDown.Rule.FourLinks TopDown.Einstein.OneRuleForTen

/-- The amount along time (`μ = 0`) and along the three directions of space. -/
def p (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ := ∑ a, n a μ * x a

/-- **The two rounds are the four lines.** -/
theorem rounds_are_the_lines (x : Fin 4 → ℝ) :
    round2 (round1 ((x 0, x 1, x 2, x 3) : Four ℝ)) = (p 0 x, p 2 x, p 1 x, p 3 x) := by
  simp only [round1, round2, meet, p, n, Fin.sum_univ_four, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- **The tick: time keeps its sign, space flips.** -/
theorem tick_is_time_keeps_space_flips (a b : Fin 4) :
    n a 0 * n b 0 - (n a 1 * n b 1 + n a 2 * n b 2 + n a 3 * n b 3) =
      2 - if a = b then 4 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [n] <;> norm_num

/-- **The ten are the products of two wires.** -/
theorem ten_are_pairs_of_wires (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    ∑ a, ∑ b, n a μ * n b ν * (x a * x b) = p μ x * p ν x := by
  simp only [p]
  rw [sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- **The squares at the place**: on the diagonal of the ten. -/
theorem squares_are_on_the_diagonal (x : Fin 4 → ℝ) :
    4 * ∑ a, x a ^ 2 = ∑ μ, p μ x ^ 2 ∧
      4 * ∑ a, x a ^ 2 =
        2 * (p 0 x * p 0 x - 1 / 2 * (p 0 x ^ 2 - p 1 x ^ 2 - p 2 x ^ 2 - p 3 x ^ 2)) := by
  constructor <;> simp [p, n, Fin.sum_univ_four] <;> ring

/-- **The flow of squares through the place is time wire times space wire.** -/
theorem flow_of_squares_is_time_space (x : Fin 4 → ℝ) (i : Fin 4) (hi : i ≠ 0) :
    ∑ a, n a i * ((p 0 x / 2 - x a) ^ 2 - x a ^ 2) = -(p 0 x * p i x) := by
  fin_cases i <;> first
    | exact absurd rfl hi
    | (simp [p, n, Fin.sum_univ_four]; ring)

end TopDown.Einstein.TenOnWires
