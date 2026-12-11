import Mathlib

/-!
# The four, and one rule for all ten, from the four lines (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-094, EIN-005, EIN-032
**Shows:**
- Formalises top-down statements including lines_at_right_angles, alike_pairs_give_time_part, time_part_is_four_U, one_rule_for_all_ten, time_part_strength, put_in_coupling_is_one_strength.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.OneRuleForTen

open Finset

/-- The four lines of a place taken with time: `(1; m a)`. -/
def n : Fin 4 → Fin 4 → ℝ :=
  ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

/-- **The four lines, with time, stand at right angles**, each of squared length four. -/
theorem lines_at_right_angles (μ ν : Fin 4) :
    ∑ a, n a μ * n a ν = if μ = ν then 4 else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [n, Fin.sum_univ_four] <;> norm_num

/-- **All pairs alike: only the time part, and it is sixteen times the one number.** -/
theorem alike_pairs_give_time_part (c : ℝ) (μ ν : Fin 4) :
    ∑ a, ∑ b, n a μ * n b ν * c = if μ = 0 ∧ ν = 0 then 16 * c else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [n, Fin.sum_univ_four] <;> ring

/-- **With a quarter of `U` on every pair the time part is `4U`.** -/
theorem time_part_is_four_U (U : ℝ) : ∑ a, ∑ b, n a 0 * n b 0 * (U / 4) = 4 * U := by
  rw [alike_pairs_give_time_part]
  simp
  ring

/-- **One rule for all ten.** If every pair's number obeys the same adding rule `R`, so does
each of the ten numbers built from the pairs. -/
theorem one_rule_for_all_ten {A : Type*} [AddCommGroup A] [Module ℝ A] (R : A →ₗ[ℝ] A)
    (P S : Fin 4 → Fin 4 → A) (h : ∀ a b, R (P a b) = S a b) (μ ν : Fin 4) :
    R (∑ a, ∑ b, (n a μ * n b ν) • P a b) = ∑ a, ∑ b, (n a μ * n b ν) • S a b := by
  simp only [map_sum, map_smul, h]

/-! ## The coupling put in on 20 Nov is this one strength

Run 1104 (`FourteenLinks`): the field `U` obeys its rule with strength `g` (at rest
`∇²U = −2g·ρ`); each entry of the ruler by direction obeys the same rule "with coupling `8g`",
fed by what the field writes, `p/(4g)` for each appearance of a product `p` of two slopes; `8g`
was put in so that the entry is four times the tensor. In the terms of this file: the field's
stress has the weight of its energy, `p/(2g)` (`WalkMomentum.Ef`: energy `(1/4g)·|∇U|²`), and
the time part `4U` answers to the mass with strength `4g`. -/

/-- **The time part `4U` answers with strength `4g`.** -/
theorem time_part_strength (g ρ : ℝ) : 4 * (2 * g * ρ) = 2 * (4 * g) * ρ := by
  ring

/-- **The coupling of 20 Nov is that same strength**: `8g` against `p/(4g)` is `4g` against the
stress `p/(2g)`, and both give four times the product of the slopes. -/
theorem put_in_coupling_is_one_strength (g p : ℝ) (hg : g ≠ 0) :
    2 * (8 * g) * (p / (4 * g)) = 2 * (4 * g) * (p / (2 * g)) ∧
      2 * (4 * g) * (p / (2 * g)) = 4 * p := by
  constructor <;> field_simp <;> ring

end TopDown.Einstein.OneRuleForTen
