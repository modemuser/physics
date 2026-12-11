import Mathlib

/-!
# What a horizon shows when its inside is in two places (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-035, QUA-036, WAL-060
**Shows:**
- Formalises top-down statements including shows_is_sum, inside_turn_unseen, own_turns_keep_sharing, turn_by_reading_keeps_product, norm one add exp, tie_under_turn_in_grid.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.HorizonShows

open Complex Matrix

/-- **What the outside sees is a sum over the inside's possibilities.** -/
theorem shows_is_sum {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i i' : Fin m) :
    (M * Mᴴ) i i' = ∑ j, M i j * star (M i' j) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **What the inside does to itself is not shown.** -/
theorem inside_turn_unseen {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V * Vᴴ = 1) : (M * V) * (M * V)ᴴ = M * Mᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul]

/-- **Each side turning its own possibilities keeps the sharing.** -/
theorem own_turns_keep_sharing (M U V : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det = 1) (hV : V.det = 1) :
    (U * M * V).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, hU, hV]; ring

/-- **A turn that follows the clock as read keeps two bodies a product.** `p j`, `q i` are the
amounts of B and of A at their places; `g i j` the phase a body would get with the other at
`j`. A's phase is the sum over B's places, B's the sum over A's. -/
theorem turn_by_reading_keeps_product (c0 c1 d0 d1 : ℂ) (p0 p1 q0 q1 g00 g01 g10 g11 : ℝ) :
    (c0 * d0 * (exp ((p0 * g00 + p1 * g01 : ℝ) * I) * exp ((q0 * g00 + q1 * g10 : ℝ) * I))) *
      (c1 * d1 * (exp ((p0 * g10 + p1 * g11 : ℝ) * I) * exp ((q0 * g01 + q1 * g11 : ℝ) * I))) =
    (c0 * d1 * (exp ((p0 * g00 + p1 * g01 : ℝ) * I) * exp ((q0 * g01 + q1 * g11 : ℝ) * I))) *
      (c1 * d0 * (exp ((p0 * g10 + p1 * g11 : ℝ) * I) * exp ((q0 * g00 + q1 * g10 : ℝ) * I))) := by
  ring

/-- `‖1 + e^{ix}‖ = 2·|cos(x/2)|`. -/
theorem norm_one_add_exp (x : ℝ) : ‖1 + exp (I * x)‖ = 2 * |Real.cos (x / 2)| := by
  have h : 1 + exp (I * x) = -(exp (I * ((x + Real.pi : ℝ))) - 1) := by
    have : exp (I * ((x + Real.pi : ℝ))) = -exp (I * x) := by
      push_cast; rw [mul_add, exp_add, mul_comm I (Real.pi : ℂ), exp_pi_mul_I]; ring
    rw [this]; ring
  rw [h, norm_neg, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  congr 2
  rw [show (x + Real.pi) / 2 = x / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]

/-- **A turn inside each possibility: what ties one body's two places, read alone.** Equal
amounts `½` in the four possibilities, phases `φ i j`. -/
theorem tie_under_turn_in_grid (φ00 φ01 φ10 φ11 : ℝ) :
    ‖(1 / 2 * exp (φ00 * I)) * (1 / 2 * exp (-(φ10 * I))) +
        (1 / 2 * exp (φ01 * I)) * (1 / 2 * exp (-(φ11 * I)))‖ =
      1 / 2 * |Real.cos ((φ00 + φ11 - φ01 - φ10) / 2)| := by
  have h : (1 / 2 * exp (φ00 * I)) * (1 / 2 * exp (-(φ10 * I))) +
      (1 / 2 * exp (φ01 * I)) * (1 / 2 * exp (-(φ11 * I))) =
      (1 / 4 : ℂ) * exp ((φ00 - φ10 : ℝ) * I) * (1 + exp (I * ((φ01 + φ10 - φ00 - φ11 : ℝ)))) := by
    rw [mul_add, mul_one, mul_assoc (1 / 4 : ℂ), ← exp_add]
    have e1 : exp (φ00 * I) * exp (-(φ10 * I)) = exp ((φ00 - φ10 : ℝ) * I) := by
      rw [← exp_add]; congr 1; push_cast; ring
    have e2 : exp (φ01 * I) * exp (-(φ11 * I)) =
        exp ((φ00 - φ10 : ℝ) * I + I * ((φ01 + φ10 - φ00 - φ11 : ℝ))) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [← e1, ← e2]; ring
  rw [h, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_one_add_exp]
  have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hc : Real.cos ((φ01 + φ10 - φ00 - φ11) / 2) = Real.cos ((φ00 + φ11 - φ01 - φ10) / 2) := by
    rw [← Real.cos_neg]; congr 1; ring
  rw [hq, hc]; ring

end TopDown.Horizon.HorizonShows
