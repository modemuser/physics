import Physics.E8.Basic
import Physics.PutIns
import Mathlib

/-!
# Pythagoras on a sphere is Einstein's relation up to fourth order

**Records:** CRY-560
**Shows:**
- Given `cos E = cos θ * cos E₀`:
- `theta_le`, `E0_le` : `θ ≤ E` and `E₀ ≤ E`.
- `sin_sq_identity` : `sin² E = sin² θ + cos² θ * sin² E₀` (exact).
- `upper` : `E² ≤ θ² + E₀² + (5/48) E⁴`.
- `lower` : `θ² + E₀² - (5/48)(θ⁴ + E₀⁴) - θ² E₀² / 2 ≤ E²`.
**Does not show:**
- That the model's walk obeys `cos E = cos θ cos E₀` (run 1621, computed, not in Lean); what `θ` is; anything about `E₀` as a function of momentum (`cos² E₀ = C² + S²`, run 1617); the true sign `E² ≤ θ² + E₀²` (dropped, not attempted). Physics words (energy, mass, momentum) are readings.
**Rests on:** WalkDispersion1D
-/

namespace Physics.Matter.SphericalPythagoras

open Real Physics.PutIns

/-- Lower and upper bounds on `1 - cos x` on `[0,1]`. -/
lemma one_sub_cos_le {x : ℝ} : 1 - cos x ≤ x ^ 2 / 2 := by
  have := Real.one_sub_sq_div_two_le_cos (x := x)
  linarith

lemma one_sub_cos_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ^ 2 / 2 - 5 / 96 * x ^ 4 ≤ 1 - cos x := by
  have hb := Real.cos_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at hb
  have := (abs_le.1 hb).2
  nlinarith

lemma one_sub_cos_nonneg {x : ℝ} : 0 ≤ 1 - cos x := by
  linarith [Real.cos_le_one x]

section
variable {θ E₀ E : ℝ}

theorem theta_le (hθ : 0 ≤ θ) (_hE : E ≤ 1) (h : WalkDispersion1D θ E₀ E)
    (hE₀ : 0 ≤ E₀) (hE₀1 : E₀ ≤ 1) (hθ1 : θ ≤ 1) (hE0 : 0 ≤ E) : θ ≤ E := by
  have hπ : (1 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_three]
  have hc0 : 0 ≤ cos E₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcθ : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hle : cos E ≤ cos θ := by
    rw [h]; nlinarith [Real.cos_le_one E₀]
  by_contra hlt
  replace hlt := not_le.mp hlt
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hE0 (by linarith [Real.pi_gt_three]) hlt
  linarith

theorem E0_le (hθ : 0 ≤ θ) (_hE : E ≤ 1) (h : WalkDispersion1D θ E₀ E)
    (hE₀ : 0 ≤ E₀) (hE₀1 : E₀ ≤ 1) (hθ1 : θ ≤ 1) (hE0 : 0 ≤ E) : E₀ ≤ E := by
  have hc0 : 0 ≤ cos E₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hcθ : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hle : cos E ≤ cos E₀ := by
    rw [h]; nlinarith [Real.cos_le_one θ]
  by_contra hlt
  replace hlt := not_le.mp hlt
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hE0 (by linarith [Real.pi_gt_three]) hlt
  linarith

theorem sin_sq_identity (h : WalkDispersion1D θ E₀ E) :
    sin E ^ 2 = sin θ ^ 2 + cos θ ^ 2 * sin E₀ ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq E
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 := Real.sin_sq_add_cos_sq E₀
  have : cos E ^ 2 = cos θ ^ 2 * cos E₀ ^ 2 := by rw [h]; ring
  nlinarith

/-- Key identity: `1 - cos E = a + b - a b`. -/
lemma key (h : WalkDispersion1D θ E₀ E) :
    1 - cos E = (1 - cos θ) + (1 - cos E₀) - (1 - cos θ) * (1 - cos E₀) := by
  rw [h]; ring

theorem upper (hE0 : 0 ≤ E) (hE : E ≤ 1) (h : WalkDispersion1D θ E₀ E) :
    E ^ 2 ≤ θ ^ 2 + E₀ ^ 2 + 5 / 48 * E ^ 4 := by
  have k := key h
  have a0 : 0 ≤ 1 - cos θ := one_sub_cos_nonneg
  have b0 : 0 ≤ 1 - cos E₀ := one_sub_cos_nonneg
  have ha := one_sub_cos_le (x := θ)
  have hb := one_sub_cos_le (x := E₀)
  have hE' := one_sub_cos_ge hE0 hE
  nlinarith [mul_nonneg a0 b0]

theorem lower (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hE₀ : 0 ≤ E₀) (hE₀1 : E₀ ≤ 1)
    (h : WalkDispersion1D θ E₀ E) :
    θ ^ 2 + E₀ ^ 2 - 5 / 48 * (θ ^ 4 + E₀ ^ 4) - θ ^ 2 * E₀ ^ 2 / 2 ≤ E ^ 2 := by
  have k := key h
  have a0 : 0 ≤ 1 - cos θ := one_sub_cos_nonneg
  have b0 : 0 ≤ 1 - cos E₀ := one_sub_cos_nonneg
  have ha := one_sub_cos_le (x := θ)
  have hb := one_sub_cos_le (x := E₀)
  have ha' := one_sub_cos_ge hθ hθ1
  have hb' := one_sub_cos_ge hE₀ hE₀1
  have hE := one_sub_cos_le (x := E)
  have hab : (1 - cos θ) * (1 - cos E₀) ≤ θ ^ 2 / 2 * (E₀ ^ 2 / 2) :=
    mul_le_mul ha hb b0 (by positivity)
  nlinarith

theorem E_sq_le_two (hE0 : 0 ≤ E) (hE : E ≤ 1) (h : WalkDispersion1D θ E₀ E) :
    E ^ 2 ≤ 2 * (θ ^ 2 + E₀ ^ 2) := by
  have u := upper hE0 hE h
  have : E ^ 4 ≤ E ^ 2 := by
    have : E ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg E, sq_nonneg (E ^ 2)]
  nlinarith [sq_nonneg θ, sq_nonneg E₀]

theorem einstein_error (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hE₀ : 0 ≤ E₀) (hE₀1 : E₀ ≤ 1)
    (hE0 : 0 ≤ E) (hE : E ≤ 1) (h : WalkDispersion1D θ E₀ E) :
    |E ^ 2 - (θ ^ 2 + E₀ ^ 2)| ≤ 5 / 12 * (θ ^ 2 + E₀ ^ 2) ^ 2 := by
  have u := upper hE0 hE h
  have l := lower hθ hθ1 hE₀ hE₀1 h
  have t := E_sq_le_two hE0 hE h
  have e4 : E ^ 4 ≤ 4 * (θ ^ 2 + E₀ ^ 2) ^ 2 := by
    have : E ^ 4 = (E ^ 2) ^ 2 := by ring
    rw [this]
    have : 0 ≤ E ^ 2 := sq_nonneg E
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (θ ^ 2 - E₀ ^ 2), sq_nonneg θ, sq_nonneg E₀,
    mul_nonneg (sq_nonneg θ) (sq_nonneg E₀)]

theorem einstein_error_eps {ε : ℝ} (hθ : 0 ≤ θ) (hE₀ : 0 ≤ E₀) (hθε : θ ≤ ε) (hE₀ε : E₀ ≤ ε)
    (hε : ε ≤ 1) (hE0 : 0 ≤ E) (hE : E ≤ 1) (h : WalkDispersion1D θ E₀ E) :
    |E ^ 2 - (θ ^ 2 + E₀ ^ 2)| ≤ 5 / 3 * ε ^ 4 := by
  have e := einstein_error hθ (by linarith) hE₀ (by linarith) hE0 hE h
  have s : θ ^ 2 + E₀ ^ 2 ≤ 2 * ε ^ 2 := by nlinarith
  have s0 : 0 ≤ θ ^ 2 + E₀ ^ 2 := by positivity
  have : (θ ^ 2 + E₀ ^ 2) ^ 2 ≤ 4 * ε ^ 4 := by nlinarith
  nlinarith

end

end Physics.Matter.SphericalPythagoras
