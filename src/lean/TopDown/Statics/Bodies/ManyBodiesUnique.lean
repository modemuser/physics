import TopDown.Statics.Bodies.ManyBodiesOwnRate
import Mathlib

/-!
# Many bodies at rest: when the writings are unique, and when they are not (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-072
**Shows:**
- Formalises top-down statements including diff_bound, unique_writings, two_solutions_two_bodies, unequal_pair_forces_product.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Proven (TopDown/Statics/Bodies/ManyBodiesOwnRate): for n bodies on any net with symmetric nonnegative table G, the writings w_i(1+u_i)^2=mu_i exist, are positive and no more than the own rate; pulls cancel in pairs; shortfall formula.
**Rests on:** none (mathematics only)
-/

open Finset

namespace TopDown.Statics.Bodies.ManyBodiesUnique
open TopDown.Statics.Bodies.ManyBodiesOwnRate

variable {n : ℕ}

/-- For two writings of one body with fields `u, u' ≥ 0`: `|w − w'| ≤ 2 μ |u − u'|`. -/
theorem diff_bound (μ w w' u u' : ℝ) (hμ : 0 < μ) (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (h : w * (1 + u) ^ 2 = μ) (h' : w' * (1 + u') ^ 2 = μ) :
    |w - w'| ≤ 2 * μ * |u - u'| := by
  set A := 1 + u with hA
  set B := 1 + u' with hB
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  have hApos : 0 < A ^ 2 * B ^ 2 := by positivity
  have key : (w - w') * (A ^ 2 * B ^ 2) = μ * (B - A) * (B + A) := by
    have : (w - w') * (A ^ 2 * B ^ 2) = (w * A ^ 2) * B ^ 2 - (w' * B ^ 2) * A ^ 2 := by ring
    rw [this, h, h']; ring
  have hsum : B + A ≤ 2 * (A ^ 2 * B ^ 2) := by
    have h1 : A * 1 ≤ A * B := by nlinarith
    have h2 : A ≤ A ^ 2 * B ^ 2 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ A - 1) (by linarith : (0:ℝ) ≤ B - 1), mul_nonneg (by linarith : (0:ℝ) ≤ A) (by linarith : (0:ℝ) ≤ B)]
    have h3 : B ≤ A ^ 2 * B ^ 2 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ A - 1) (by linarith : (0:ℝ) ≤ B - 1), mul_nonneg (by linarith : (0:ℝ) ≤ A) (by linarith : (0:ℝ) ≤ B)]
    linarith
  have hBA : |B - A| = |u - u'| := by
    rw [hA, hB, abs_sub_comm]; congr 1; ring
  have e1 : |w - w'| * (A ^ 2 * B ^ 2) = μ * |B - A| * (B + A) := by
    have : |w - w'| * (A ^ 2 * B ^ 2) = |(w - w') * (A ^ 2 * B ^ 2)| := by
      rw [abs_mul, abs_of_pos hApos]
    rw [this, key, abs_mul, abs_mul, abs_of_pos hμ, abs_of_pos (by linarith : 0 < B + A)]
  have e2 : μ * |B - A| * (B + A) ≤ (2 * μ * |u - u'|) * (A ^ 2 * B ^ 2) := by
    rw [← hBA]
    have : 0 ≤ μ * |B - A| := mul_nonneg hμ.le (abs_nonneg _)
    nlinarith
  exact le_of_mul_le_mul_right (by rw [e1]; exact e2) hApos

/-- **Uniqueness of the writings** when the others could lay down less than one half at any body,
even with every other body writing its full own rate. -/
theorem unique_writings (G : Fin n → Fin n → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    (hsmall : ∀ i, 2 * ∑ j ∈ Finset.univ.erase i, G i j * μ j < 1)
    (w w' : Fin n → ℝ) (h : Writes G μ w) (h' : Writes G μ w') : w = w' := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · funext i; exact (hn.false i).elim
  have hb := writes_no_more_than_alone G hG μ w hμ h
  have hb' := writes_no_more_than_alone G hG μ w' hμ h'
  -- relative differences
  let e : Fin n → ℝ := fun j => |w j - w' j| / μ j
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  set M := e i0 with hM
  have hdj : ∀ j, |w j - w' j| ≤ M * μ j := by
    intro j
    have := hi0 j (Finset.mem_univ j)
    have : |w j - w' j| / μ j ≤ M := this
    have := (div_le_iff₀ (hμ j)).mp this
    linarith
  have hstep : ∀ i, |w i - w' i| ≤ 2 * μ i * ∑ j ∈ Finset.univ.erase i, G i j * |w j - w' j| := by
    intro i
    have d := diff_bound (μ i) (w i) (w' i) (field G w i) (field G w' i) (hμ i)
      (hb i).2.2 (hb' i).2.2 (h i) (h' i)
    have hf : |field G w i - field G w' i| ≤ ∑ j ∈ Finset.univ.erase i, G i j * |w j - w' j| := by
      unfold field
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      rw [← mul_sub, abs_mul, abs_of_nonneg (hG i j)]
    exact d.trans (by nlinarith [hμ i])
  have hM0 : 0 ≤ M := div_nonneg (abs_nonneg _) (hμ i0).le
  have hMi : |w i0 - w' i0| = M * μ i0 := by
    rw [hM]; show |w i0 - w' i0| = |w i0 - w' i0| / μ i0 * μ i0
    rw [div_mul_cancel₀ _ (hμ i0).ne']
  have h1 := hstep i0
  have h2 : ∑ j ∈ Finset.univ.erase i0, G i0 j * |w j - w' j|
      ≤ M * ∑ j ∈ Finset.univ.erase i0, G i0 j * μ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := mul_le_mul_of_nonneg_left (hdj j) (hG i0 j)
    nlinarith
  have hc := hsmall i0
  set S := ∑ j ∈ Finset.univ.erase i0, G i0 j * μ j with hS
  have h3 : M * μ i0 ≤ 2 * μ i0 * (M * S) := by
    rw [← hMi]; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith [hμ i0]))
  have h4 : M * μ i0 * (1 - 2 * S) ≤ 0 := by nlinarith
  have h5 : M = 0 := by
    by_contra hne
    have : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hne)
    have : 0 < M * μ i0 * (1 - 2 * S) := by
      apply mul_pos (mul_pos this (hμ i0)); linarith
    linarith
  funext j
  have := hdj j
  rw [h5, zero_mul] at this
  have := abs_nonpos_iff.mp this
  linarith

/-- **Uniqueness fails for strong enough fields.** Two bodies, field `1/2` each way, own rates
`9`: `(1, 4)` and `(4, 1)` are two different solutions. -/
theorem two_solutions_two_bodies :
    ∃ (G : Fin 2 → Fin 2 → ℝ) (μ w w' : Fin 2 → ℝ),
      (∀ i j, 0 ≤ G i j) ∧ (∀ i j, G i j = G j i) ∧ (∀ i, 0 < μ i) ∧
      Writes G μ w ∧ Writes G μ w' ∧ w ≠ w' := by
  refine ⟨fun _ _ => 1 / 2, fun _ => 9, ![1, 4], ![4, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; norm_num
  · intro i j; rfl
  · intro i; norm_num
  · intro i; fin_cases i <;> simp [field, Fin.sum_univ_two, Finset.sum_erase_eq_sub] <;> norm_num
  · intro i; fin_cases i <;> simp [field, Fin.sum_univ_two, Finset.sum_erase_eq_sub] <;> norm_num
  · intro h
    have := congrFun h 0
    norm_num at this

/-- **The shape of the counterexample** (two bodies, equal rates, field `k` each way): an unequal
pair `(a, b)` solves both equations only if `k √a √b = 1`. -/
theorem unequal_pair_forces_product (k a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hab : a ≠ b) (h : a * (1 + k * b) ^ 2 = b * (1 + k * a) ^ 2) :
    k * Real.sqrt a * Real.sqrt b = 1 := by
  have hp := Real.sq_sqrt ha.le
  have hq := Real.sq_sqrt hb.le
  have hp0 := Real.sqrt_pos.mpr ha
  have hq0 := Real.sqrt_pos.mpr hb
  set p := Real.sqrt a
  set q := Real.sqrt b
  rw [← hp, ← hq] at h hab
  have h2 : (p * (1 + k * q ^ 2) - q * (1 + k * p ^ 2)) *
      (p * (1 + k * q ^ 2) + q * (1 + k * p ^ 2)) = 0 := by nlinarith
  have hpos : 0 < p * (1 + k * q ^ 2) + q * (1 + k * p ^ 2) := by positivity
  have h3 : p * (1 + k * q ^ 2) - q * (1 + k * p ^ 2) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · linarith
  have h4 : (p - q) * (1 - k * p * q) = 0 := by nlinarith
  rcases mul_eq_zero.mp h4 with h | h
  · exfalso; apply hab; have : p = q := by linarith
    rw [this]
  · linarith

end TopDown.Statics.Bodies.ManyBodiesUnique
