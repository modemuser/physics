import Physics.E8.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# OneTurnIsThePeriod

**Records:** CRY-1283
**Shows:**
- `cosh_add_pi_I`, `sinh_add_pi_I`, `tanh_add_pi_I`, `sech_add_pi_I`: under `φ ↦ φ + i π`, `tanh` is `i π`-periodic while `cosh` and `sech = cos θ` are `i π`-antiperiodic.
- `exp_neg_two_add_pi_I`, `exp_neg_four_add_pi_div_two_I`: `N` has period `i π`, `exp(-4φ)` has period `i π / 2`.
- `re_one_sub_exp_neg_four_pos`: for `0 < φ.re`, `0 < (1 - exp (-4 * φ)).re` (never crosses `log` branch cut).
- `t_C_add_pi_div_two_I`, `t_C_add_pi_I`: `t_C M (φ + i π / 2) = t_C M φ + 4 π i M` and `t_C M (φ + i π) = t_C M φ + 8 π i M`.
- `circle_reflection_at_pi_I`: `φ ↦ φ + i π` sends `(cos θ, sin θ) ↦ (-cos θ, sin θ)` (`θ ↦ π - θ`, NOT `θ ↦ θ + 2 π`); two shifts `φ ↦ φ + 2 i π` give the full turn `(cos θ, sin θ)`.
**Does not show:**
- Does not prove that a dynamical quantum state of the walk satisfies single-valuedness on the observer's circle (tested in T4).
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.OneTurnIsThePeriod

open Complex

noncomputable def t_C (M φ : ℂ) : ℂ :=
  8 * M * φ + 2 * M * Complex.log (1 - Complex.exp (-4 * φ)) -
    2 * M / (1 - Complex.exp (-4 * φ))

theorem exp_add_pi_I (z : ℂ) : Complex.exp (z + ↑Real.pi * I) = -Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem exp_neg_add_pi_I (z : ℂ) : Complex.exp (-(z + ↑Real.pi * I)) = -Complex.exp (-z) := by
  rw [show -(z + ↑Real.pi * I) = -z + -(↑Real.pi * I) by ring, Complex.exp_add]
  have h : Complex.exp (-(↑Real.pi * I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [h]; ring

theorem sinh_add_pi_I (φ : ℂ) : Complex.sinh (φ + ↑Real.pi * I) = -Complex.sinh φ := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  norm_num [Complex.sin_pi, Complex.cos_pi]

theorem cosh_add_pi_I (φ : ℂ) : Complex.cosh (φ + ↑Real.pi * I) = -Complex.cosh φ := by
  rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  norm_num [Complex.sin_pi, Complex.cos_pi]

theorem tanh_add_pi_I (φ : ℂ) : Complex.tanh (φ + ↑Real.pi * I) = Complex.tanh φ := by
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh, sinh_add_pi_I, cosh_add_pi_I]
  ring

theorem sech_add_pi_I (φ : ℂ) : (Complex.cosh (φ + ↑Real.pi * I))⁻¹ = -(Complex.cosh φ)⁻¹ := by
  rw [cosh_add_pi_I, inv_neg]

theorem sech_add_two_pi_I (φ : ℂ) :
    (Complex.cosh (φ + 2 * ↑Real.pi * I))⁻¹ = (Complex.cosh φ)⁻¹ := by
  rw [show φ + 2 * ↑Real.pi * I = (φ + ↑Real.pi * I) + ↑Real.pi * I by ring,
    sech_add_pi_I, sech_add_pi_I, neg_neg]

theorem tanh_add_two_pi_I (φ : ℂ) :
    Complex.tanh (φ + 2 * ↑Real.pi * I) = Complex.tanh φ := by
  rw [show φ + 2 * ↑Real.pi * I = (φ + ↑Real.pi * I) + ↑Real.pi * I by ring,
    tanh_add_pi_I, tanh_add_pi_I]

theorem exp_neg_two_add_pi_I (φ : ℂ) :
    Complex.exp (-2 * (φ + ↑Real.pi * I)) = Complex.exp (-2 * φ) := by
  rw [show -2 * (φ + ↑Real.pi * I) = -2 * φ + -(2 * ↑Real.pi * I) by ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  norm_num

theorem exp_neg_four_add_pi_div_two_I (φ : ℂ) :
    Complex.exp (-4 * (φ + (↑Real.pi / 2) * I)) = Complex.exp (-4 * φ) := by
  rw [show -4 * (φ + (↑Real.pi / 2) * I) = -4 * φ + -(2 * ↑Real.pi * I) by ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  norm_num

theorem exp_neg_four_add_pi_I (φ : ℂ) :
    Complex.exp (-4 * (φ + ↑Real.pi * I)) = Complex.exp (-4 * φ) := by
  rw [show φ + ↑Real.pi * I = (φ + (↑Real.pi / 2) * I) + (↑Real.pi / 2) * I by ring,
    exp_neg_four_add_pi_div_two_I, exp_neg_four_add_pi_div_two_I]

theorem re_one_sub_exp_neg_four_pos (φ : ℂ) (hre : 0 < φ.re) :
    0 < (1 - Complex.exp (-4 * φ)).re := by
  rw [Complex.sub_re, Complex.one_re]
  have hnorm : ‖Complex.exp (-4 * φ)‖ < 1 := by
    rw [Complex.norm_exp]
    have hre4 : (-4 * φ).re < 0 := by
      simp [Complex.mul_re]
      linarith
    exact Real.exp_lt_one_iff.mpr hre4
  have hle : (Complex.exp (-4 * φ)).re ≤ ‖Complex.exp (-4 * φ)‖ := Complex.re_le_norm _
  linarith

theorem t_C_add_pi_div_two_I (M φ : ℂ) :
    t_C M (φ + (↑Real.pi / 2) * I) = t_C M φ + 4 * ↑Real.pi * I * M := by
  unfold t_C
  rw [exp_neg_four_add_pi_div_two_I]
  ring

theorem t_C_add_pi_I (M φ : ℂ) :
    t_C M (φ + ↑Real.pi * I) = t_C M φ + 8 * ↑Real.pi * I * M := by
  unfold t_C
  rw [exp_neg_four_add_pi_I]
  ring

theorem circle_reflection_at_pi_I (φ : ℂ) :
    ((Complex.cosh (φ + ↑Real.pi * I))⁻¹, Complex.tanh (φ + ↑Real.pi * I)) =
      (-(Complex.cosh φ)⁻¹, Complex.tanh φ) := by
  rw [sech_add_pi_I, tanh_add_pi_I]

private lemma sin_nat_mul_pi_C (n : ℕ) : Complex.sin (↑n * ↑Real.pi) = 0 := by
  rw [show (↑n * ↑Real.pi : ℂ) = ↑((n : ℝ) * Real.pi) by push_cast; rfl, ← Complex.ofReal_sin]
  simp [Real.sin_nat_mul_pi]

private lemma cos_nat_mul_pi_C (n : ℕ) : Complex.cos (↑n * ↑Real.pi) = (-1) ^ n := by
  rw [show (↑n * ↑Real.pi : ℂ) = ↑((n : ℝ) * Real.pi) by push_cast; rfl, ← Complex.ofReal_cos]
  rw [Real.cos_nat_mul_pi]
  push_cast
  rfl

theorem cos_nat_pi_sub (n : ℕ) (θ : ℂ) :
    Complex.cos (↑n * (↑Real.pi - θ)) = (-1) ^ n * Complex.cos (↑n * θ) := by
  rw [show ↑n * (↑Real.pi - θ) = ↑n * ↑Real.pi - ↑n * θ by ring, Complex.cos_sub]
  rw [sin_nat_mul_pi_C, cos_nat_mul_pi_C]
  ring

theorem sin_nat_pi_sub (n : ℕ) (θ : ℂ) :
    Complex.sin (↑n * (↑Real.pi - θ)) = -((-1) ^ n) * Complex.sin (↑n * θ) := by
  rw [show ↑n * (↑Real.pi - θ) = ↑n * ↑Real.pi - ↑n * θ by ring, Complex.sin_sub]
  rw [sin_nat_mul_pi_C, cos_nat_mul_pi_C]
  ring

theorem circle_fn_shift_even (F : ℂ × ℂ → ℂ)
    (hEven : ∀ c s, F (-c, s) = F (c, s)) (φ : ℂ) :
    F ((Complex.cosh (φ + ↑Real.pi * I))⁻¹, Complex.tanh (φ + ↑Real.pi * I)) =
      F ((Complex.cosh φ)⁻¹, Complex.tanh φ) := by
  rw [sech_add_pi_I, tanh_add_pi_I, hEven]

theorem circle_fn_shift_odd (F : ℂ × ℂ → ℂ)
    (hOdd : ∀ c s, F (-c, s) = -F (c, s)) (φ : ℂ) :
    F ((Complex.cosh (φ + ↑Real.pi * I))⁻¹, Complex.tanh (φ + ↑Real.pi * I)) =
      -F ((Complex.cosh φ)⁻¹, Complex.tanh φ) := by
  rw [sech_add_pi_I, tanh_add_pi_I, hOdd]

theorem circle_fn_shift_two_pi_I (F : ℂ × ℂ → ℂ) (φ : ℂ) :
    F ((Complex.cosh (φ + 2 * ↑Real.pi * I))⁻¹, Complex.tanh (φ + 2 * ↑Real.pi * I)) =
      F ((Complex.cosh φ)⁻¹, Complex.tanh φ) := by
  rw [sech_add_two_pi_I, tanh_add_two_pi_I]

noncomputable def H_counter (M t : ℂ) : ℂ := Complex.exp (-t / (4 * M))

theorem converse_counterexample_periodic (M t : ℂ) (hM : M ≠ 0) :
    H_counter M (t + 8 * ↑Real.pi * I * M) = H_counter M t := by
  unfold H_counter
  have harg : -(t + 8 * ↑Real.pi * I * M) / (4 * M) = -t / (4 * M) + -(2 * ↑Real.pi * I) := by
    field_simp [hM]
    ring
  rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  norm_num

theorem converse_counterexample_blowup (M : ℝ) (hM : 0 < M) :
    ∀ B : ℝ, ∃ φ : ℝ, 0 < φ ∧
      B < ‖H_counter (M : ℂ) (t_C (M : ℂ) (φ : ℂ))‖ := by
  intro B
  have hM_ne : M ≠ 0 := hM.ne'
  have he4_pos : ∀ φ : ℝ, 0 < φ → 0 < 1 - Real.exp (-4 * φ) := fun φ hφ => by
    have : Real.exp (-4 * φ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have ht_real : ∀ φ : ℝ, 0 < φ →
      t_C (M : ℂ) (φ : ℂ) =
        ((8 * M * φ + 2 * M * Real.log (1 - Real.exp (-4 * φ)) -
          2 * M / (1 - Real.exp (-4 * φ)) : ℝ) : ℂ) := by
    intro φ hφ
    unfold t_C
    have hp := he4_pos φ hφ
    have hlog : Complex.log ((1 - Real.exp (-4 * φ) : ℝ) : ℂ) =
        ((Real.log (1 - Real.exp (-4 * φ)) : ℝ) : ℂ) :=
      (Complex.ofReal_log hp.le).symm
    have hexp : Complex.exp (-4 * (φ : ℂ)) = ((Real.exp (-4 * φ) : ℝ) : ℂ) := by
      push_cast; rfl
    have h1m : 1 - Complex.exp (-4 * (φ : ℂ)) = ((1 - Real.exp (-4 * φ) : ℝ) : ℂ) := by
      rw [hexp]; push_cast; rfl
    rw [h1m, hlog]
    push_cast
    rfl
  set K : ℝ := max 1 B + 1
  have hK : 0 < K := by positivity
  set φ : ℝ := 1 / (16 * (K + 1))
  have hφ : 0 < φ := by positivity
  have h4φ_eq : 4 * φ = 1 / (4 * (K + 1)) := by dsimp only [φ]; field_simp; ring
  have h1sub : 1 - Real.exp (-4 * φ) < 4 * φ := by
    have hne : -4 * φ ≠ 0 := by linarith
    linarith [Real.add_one_lt_exp hne]
  have hp := he4_pos φ hφ
  have h_prod_lt : 2 * (K + 1) * (1 - Real.exp (-4 * φ)) < 1 := by
    have h1 : 2 * (K + 1) * (4 * φ) = 1 / 2 := by
      rw [h4φ_eq]; field_simp; norm_num
    have h2 : 2 * (K + 1) * (1 - Real.exp (-4 * φ)) < 2 * (K + 1) * (4 * φ) :=
      mul_lt_mul_of_pos_left h1sub (by positivity)
    linarith
  have h_inv_gt : 2 * (K + 1) < (1 - Real.exp (-4 * φ))⁻¹ := by
    rw [← one_div, lt_div_iff₀ hp]
    exact h_prod_lt
  have h_log_neg : Real.log (1 - Real.exp (-4 * φ)) ≤ 0 := by
    apply Real.log_nonpos hp.le
    have : 0 < Real.exp (-4 * φ) := Real.exp_pos _
    linarith
  have h_φ_le : φ ≤ 1 / 16 := by
    dsimp only [φ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  set tR : ℝ := 8 * M * φ + 2 * M * Real.log (1 - Real.exp (-4 * φ)) - 2 * M / (1 - Real.exp (-4 * φ))
  have ht_eq : t_C (M : ℂ) (φ : ℂ) = (tR : ℂ) := ht_real φ hφ
  have htR_ub : tR ≤ 2 * M * (1 / 2) - 2 * M * (2 * (K + 1)) := by
    dsimp only [tR]
    have h1 : 8 * M * φ ≤ 2 * M * (1 / 2) := by nlinarith
    have h2 : 2 * M * Real.log (1 - Real.exp (-4 * φ)) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h_log_neg
    have h3 : 2 * M * (2 * (K + 1)) ≤ 2 * M / (1 - Real.exp (-4 * φ)) := by
      rw [div_eq_mul_inv]
      nlinarith
    linarith
  have h_arg_gt : K < -tR / (4 * M) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have h_exp_gt : B < Real.exp (-tR / (4 * M)) := by
    have h1 : (-tR / (4 * M)) + 1 ≤ Real.exp (-tR / (4 * M)) :=
      Real.add_one_le_exp _
    have hB_le : B ≤ K - 1 := by dsimp only [K]; linarith [le_max_right (1 : ℝ) B]
    linarith
  refine ⟨φ, hφ, ?_⟩
  unfold H_counter
  rw [ht_eq]
  have hcast : -(tR : ℂ) / (4 * (M : ℂ)) = ((-tR / (4 * M) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact h_exp_gt

#print axioms exp_add_pi_I
#print axioms sinh_add_pi_I
#print axioms cosh_add_pi_I
#print axioms tanh_add_pi_I
#print axioms sech_add_pi_I
#print axioms exp_neg_two_add_pi_I
#print axioms exp_neg_four_add_pi_div_two_I
#print axioms t_C_add_pi_div_two_I
#print axioms t_C_add_pi_I
#print axioms re_one_sub_exp_neg_four_pos
#print axioms circle_reflection_at_pi_I
#print axioms cos_nat_pi_sub
#print axioms sin_nat_pi_sub
#print axioms circle_fn_shift_even
#print axioms circle_fn_shift_odd
#print axioms circle_fn_shift_two_pi_I
#print axioms converse_counterexample_periodic
#print axioms converse_counterexample_blowup

end Physics.Counts.OneTurnIsThePeriod
