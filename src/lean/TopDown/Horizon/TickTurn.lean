import Mathlib
import TopDown.Horizon.UnruhWeight

/-!
# The tick's own turn: what tells which way it turns (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-004, BOT-005, WAL-043, WAL-044
**Shows:**
- Formalises top-down statements including whole_ticks_plain, half_ticks_plain, third_turns, three_is_least, thirds_sum_zero, written_is_sum.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.TickTurn

open Complex

/-- **Read at whole ticks, a turn a tick is the number one.** -/
theorem whole_ticks_plain (n : ℕ) : exp (n * (2 * Real.pi * I)) = 1 :=
  exp_nat_mul_two_pi_mul_I n

/-- **Read at half ticks it is `(−1)ⁿ`.** -/
theorem half_ticks_plain (n : ℕ) : exp (n * (Real.pi * I)) = (-1) ^ n := by
  rw [exp_nat_mul, exp_pi_mul_I]

/-- **A third of a turn is not a plain number.** -/
theorem third_turns : (exp ((2 * Real.pi / 3 : ℝ) * I)).im ≠ 0 := by
  rw [exp_ofReal_mul_I_im]
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  exact hpos.ne'

/-- **Three readings a turn are the least that tell which way it turns.** -/
theorem three_is_least :
    (∀ n : ℕ, (exp (n * (2 * Real.pi * I))).im = 0) ∧
    (∀ n : ℕ, (exp (n * (Real.pi * I))).im = 0) ∧
    (exp ((2 * Real.pi / 3 : ℝ) * I)).im ≠ 0 := by
  refine ⟨fun n => ?_, fun n => ?_, third_turns⟩
  · rw [whole_ticks_plain]; simp
  · rw [half_ticks_plain]
    have h : ((-1 : ℂ) ^ n) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; ring
    rw [h, ofReal_im]

/-- **The three readings of a full turn at thirds add up to nothing.** -/
theorem thirds_sum_zero :
    1 + exp ((2 * Real.pi / 3 : ℝ) * I) + exp ((2 * Real.pi / 3 : ℝ) * I) ^ 2 = 0 := by
  set z := exp ((2 * Real.pi / 3 : ℝ) * I) with hz
  have h3 : z ^ 3 = 1 := by
    rw [hz, ← exp_nat_mul]
    convert exp_two_pi_mul_I using 2
    push_cast; ring
  have hne : z ≠ 1 := fun h => third_turns (by rw [← hz, h]; simp)
  have hmul : (z - 1) * (1 + z + z ^ 2) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-! ## What is written at a tick (from the former file WrapWall) -/

/-- **Linear, and every reading of the tick alike: a multiple of the sum.** -/
theorem written_is_sum (s : ℕ) (f : (Fin (s + 1) → ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ i j, f (fun k => if i = k then 1 else 0) = f (fun k => if j = k then 1 else 0))
    (v : Fin (s + 1) → ℂ) :
    f v = f (fun k => if (0 : Fin (s + 1)) = k then 1 else 0) * ∑ i, v i := by
  rw [LinearMap.pi_apply_eq_sum_univ f v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i 0, smul_eq_mul, mul_comm]

/-- **The sum of a tick's readings weighs `+ω` and `−ω` alike.** -/
theorem tick_sum_weighs_alike (ω : ℝ) (s : ℕ) :
    ‖∑ n ∈ Finset.range s, cexp (I * (ω * n))‖ = ‖∑ n ∈ Finset.range s, cexp (-(I * (ω * n)))‖ := by
  simpa using UnruhWeight.plain_number_no_weight (fun _ => 1) ω s

end TopDown.Horizon.TickTurn
