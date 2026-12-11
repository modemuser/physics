import Mathlib
import TopDown.Quantum.TwoSlits

/-!
# A phase round the loop of the diamond is seen (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-154
**Shows:**
- `diamondPhase_outputs`: `diamond 1 (e^{iΦ}) = (1 + e^{iΦ}, 1 - e^{iΦ})` (the map's own `diamond`, over ℂ).
- `shares_cos_sin`: the two shares (the square of an output over 4, `Complex.norm Sq`) are `cos²(Φ/2)` at the first output and `sin²(Φ/2)` at the second; they add to 1 (`shares_add_one`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- The phase is put on the links by hand; what writes it (a field inside the loop) is MAT-024's open.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.LoopPhaseSeen

open TopDown.Quantum.TwoSlits TopDown.Rule.FourLinks

/-- The phase factor on the arm. -/
noncomputable def ph (Φ : ℝ) : ℂ := Complex.exp ((Φ : ℂ) * Complex.I)

theorem ph_re_im (Φ : ℝ) : ph Φ = ⟨Real.cos Φ, Real.sin Φ⟩ := by
  apply Complex.ext
  · simp [ph, Complex.exp_ofReal_mul_I_re]
  · simp [ph, Complex.exp_ofReal_mul_I_im]

theorem diamondPhase_outputs (Φ : ℝ) : diamond (1 : ℂ) (ph Φ) = (1 + ph Φ, 1 - ph Φ) := by
  simp only [diamond, meet, Prod.mk.injEq]; constructor <;> ring

/-- The share of an output: its square over 4. -/
noncomputable def sh (z : ℂ) : ℝ := Complex.normSq z / 4

theorem shares_cos_sin (Φ : ℝ) :
    sh (diamond (1 : ℂ) (ph Φ)).1 = Real.cos (Φ / 2) ^ 2 ∧
      sh (diamond (1 : ℂ) (ph Φ)).2 = Real.sin (Φ / 2) ^ 2 := by
  rw [diamondPhase_outputs]
  have hc : Real.cos Φ = 2 * Real.cos (Φ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (Φ / 2); rwa [show 2 * (Φ / 2) = Φ by ring] at this
  have hs := Real.sin_sq_add_cos_sq (Φ / 2)
  have h2 := Real.sin_sq_add_cos_sq Φ
  constructor
  · simp only [sh, ph_re_im, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    nlinarith [h2, hc]
  · simp only [sh, ph_re_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    nlinarith [h2, hc, hs]

theorem shares_add_one (Φ : ℝ) :
    sh (diamond (1 : ℂ) (ph Φ)).1 + sh (diamond (1 : ℂ) (ph Φ)).2 = 1 := by
  obtain ⟨h1, h2⟩ := shares_cos_sin Φ
  rw [h1, h2]; linarith [Real.sin_sq_add_cos_sq (Φ / 2)]

theorem full_turn_returns (Φ : ℝ) : ph (Φ + 2 * Real.pi) = ph Φ := by
  unfold ph
  rw [show ((Φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I = (Φ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
    push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem shares_zero :
    sh (diamond (1 : ℂ) (ph 0)).1 = 1 ∧ sh (diamond (1 : ℂ) (ph 0)).2 = 0 := by
  obtain ⟨h1, h2⟩ := shares_cos_sin 0
  rw [h1, h2]; simp

theorem shares_pi :
    sh (diamond (1 : ℂ) (ph Real.pi)).1 = 0 ∧ sh (diamond (1 : ℂ) (ph Real.pi)).2 = 1 := by
  obtain ⟨h1, h2⟩ := shares_cos_sin Real.pi
  rw [h1, h2]
  have : Real.pi / 2 = Real.pi / 2 := rfl
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- The same phase on both arms is a common factor of both outputs: no share changes. -/
theorem common_phase_unseen (l z : ℂ) (hl : ‖l‖ = 1) :
    sh (diamond l (l * z)).1 = sh (diamond (1 : ℂ) z).1 ∧
      sh (diamond l (l * z)).2 = sh (diamond (1 : ℂ) z).2 := by
  have e1 : (diamond l (l * z)).1 = l * (diamond (1 : ℂ) z).1 := by
    simp only [diamond, meet]; ring
  have e2 : (diamond l (l * z)).2 = l * (diamond (1 : ℂ) z).2 := by
    simp only [diamond, meet]; ring
  have hn : Complex.normSq l = 1 := by
    rw [Complex.normSq_eq_norm_sq, hl]; norm_num
  rw [sh, sh, sh, sh, e1, e2, map_mul, map_mul, hn]; simp

end TopDown.Quantum.LoopPhaseSeen
