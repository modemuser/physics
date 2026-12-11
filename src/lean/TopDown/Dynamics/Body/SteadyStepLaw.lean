import TopDown.Dynamics.Body.BodyOctonion

/-!
# The law of a step for any steady octonion, and when it is the law of a wave (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-044
**Shows:**
- Formalises top-down statements including omul_add_right, omul_smul_right, step_undo, step_quadratic, step_quadratic_unit, real_phase.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Body.SteadyStepLaw

open Quaternion TopDown.Dynamics.Body.MassLaw TopDown.Dynamics.Body.BodyOctonion

noncomputable section

theorem omul_add_right (a x y : ℍ[ℝ] × ℍ[ℝ]) : omul a (x + y) = omul a x + omul a y := by
  refine Prod.ext ?_ ?_ <;> simp [omul] <;> noncomm_ring

theorem omul_smul_right (a x : ℍ[ℝ] × ℍ[ℝ]) (r : ℝ) : omul a (r • x) = r • omul a x := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [omul] <;> ring

/-- **The step undone**: `b̄·(ā·(a·(b·x))) = |a|²|b|²·x`, by `omul_undo` twice (inner first). -/
theorem step_undo (a b x : ℍ[ℝ] × ℍ[ℝ]) :
    omul (ostar b) (omul (ostar a) (omul a (omul b x))) = (osq a * osq b) • x := by
  rw [omul_undo a (omul b x), omul_smul_right, omul_undo, smul_smul]

/-- **The law of a step for any two octonions.** With `T x = a·(b·x)`:
`T(T x) − 2 Re(a·b)·T x + |a|²|b|²·x = 0`. -/
theorem step_quadratic (a b x : ℍ[ℝ] × ℍ[ℝ]) :
    omul a (omul b (omul a (omul b x))) - (2 * (omul a b).1.re) • omul a (omul b x)
      + (osq a * osq b) • x = 0 := by
  have h := two_mult_law a b (omul a (omul b x))
  rw [step_undo] at h
  rw [← h]
  abel

/-- For units: `T(T x) = 2 cos E · T x − x` with `cos E = Re(a·b)`. -/
theorem step_quadratic_unit (a b x : ℍ[ℝ] × ℍ[ℝ]) (ha : osq a = 1) (hb : osq b = 1) :
    omul a (omul b (omul a (omul b x))) = (2 * (omul a b).1.re) • omul a (omul b x) - x := by
  have h := step_quadratic a b x
  rw [ha, hb, one_mul, one_smul] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- **A real phase obeys the law.** If `a·(b·x) = λ x` with `x ≠ 0`, then
`λ² − 2 Re(a·b) λ + |a|²|b|² = 0`. -/
theorem real_phase (a b x : ℍ[ℝ] × ℍ[ℝ]) (l : ℝ) (hx : x ≠ 0) (h : omul a (omul b x) = l • x) :
    l ^ 2 - 2 * (omul a b).1.re * l + osq a * osq b = 0 := by
  have q := step_quadratic a b x
  rw [h, omul_smul_right, omul_smul_right, h, smul_smul, smul_smul, ← sub_smul, ← add_smul] at q
  have := (smul_eq_zero.mp q).resolve_right hx
  linarith [this, show l * l = l ^ 2 by ring]

/-- "Times `i` from the right" on both quaternions: what a wave turns by from site to site. -/
def rI (x : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] := (x.1 * DiracWalk.Iq, x.2 * DiracWalk.Iq)

/-- The move `(w, 0)` keeps the wave: it commutes with "times `i` from the right". -/
theorem move_keeps_wave (w : ℍ[ℝ]) (x : ℍ[ℝ] × ℍ[ℝ]) : omul (w, 0) (rI x) = rI (omul (w, 0) x) := by
  simp [omul, rI, mul_assoc]

/-- **Which steady octonions keep the wave.** Multiplying by `Q` commutes with "times `i` from the
right" for every `x` exactly when `Q` has no part along `jℓ` and `kℓ`. -/
theorem keeps_wave_iff (Q : ℍ[ℝ] × ℍ[ℝ]) :
    (∀ x, omul Q (rI x) = rI (omul Q x)) ↔ (Q.2.imJ = 0 ∧ Q.2.imK = 0) := by
  constructor
  · intro h
    have h1 := congrArg (fun z : ℍ[ℝ] × ℍ[ℝ] => z.2) (h (1, 0))
    simp only [omul, rI, DiracWalk.Iq] at h1
    have e1 := congrArg (fun q : ℍ[ℝ] => q.imJ) h1
    have e2 := congrArg (fun q : ℍ[ℝ] => q.imK) h1
    simp at e1 e2
    constructor <;> linarith
  · rintro ⟨hj, hk⟩ x
    refine Prod.ext ?_ ?_ <;> ext <;> simp [omul, rI, DiracWalk.Iq, hj, hk] <;> ring

/-- **A unit along `jℓ` turns the wave round**: it anticommutes with "times `i` from the right".
Likewise along `kℓ`. -/
theorem jl_turns_wave (x : ℍ[ℝ] × ℍ[ℝ]) :
    omul (0, DiracWalk.Jq) (rI x) = -rI (omul (0, DiracWalk.Jq) x)
      ∧ omul (0, DiracWalk.Kq) (rI x) = -rI (omul (0, DiracWalk.Kq) x) := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp [omul, rI, DiracWalk.Iq, DiracWalk.Jq, DiracWalk.Kq]

/-- **The step keeps the wave when `Q` has no part along `jℓ`, `kℓ`**, and then its law is
`step_quadratic_unit` at the momentum of `w`. -/
theorem step_keeps_wave (Q : ℍ[ℝ] × ℍ[ℝ]) (w : ℍ[ℝ]) (hj : Q.2.imJ = 0) (hk : Q.2.imK = 0)
    (x : ℍ[ℝ] × ℍ[ℝ]) : omul Q (omul (w, 0) (rI x)) = rI (omul Q (omul (w, 0) x)) := by
  rw [move_keeps_wave, (keeps_wave_iff Q).mpr ⟨hj, hk⟩]

end

end TopDown.Dynamics.Body.SteadyStepLaw
