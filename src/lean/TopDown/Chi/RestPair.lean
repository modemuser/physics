import TopDown.Chi.PairOfChi
import TopDown.Chi.StepQIsStepE

/-!
# The pair at rest: the walk's stationary states have their two χ pointing the same way (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-108
**Shows:**
- Formalises top-down statements including rest_step_eigen, rest_cross, rest_same_way, rest_light_like, stationary_rest_same_way, stationary_rest_light_like.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- What in the octonion carries the walk's mass, if not the summed square: not solved. Not chased by naming; kept open until the lattice forces it.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.RestPair

open Quaternion TopDown.Dynamics.Body.MassLaw TopDown.Chi.ChiFromQuaternion TopDown.Dynamics.Body.DiracWalk TopDown.Chi.PairOfChi
  TopDown.Chi.ChiOnLinks TopDown.Chi.ManyChi

noncomputable section

/-- **A state with `M = s·P·i`, `s = ±1`, is stationary at rest for the step `stepQ μ 0`**:
both halves are turned from the right by `cos μ − s·sin μ·i`. -/
theorem rest_step_eigen (μ : ℝ) (P : ℍ[ℝ]) (s : ℝ) (hs : s ^ 2 = 1) :
    omul (stepQ μ 0) (P, s • (P * Iq))
      = (P * ((Real.cos μ : ℝ) - s * Real.sin μ • Iq),
         (s • (P * Iq)) * ((Real.cos μ : ℝ) - s * Real.sin μ • Iq)) := by
  have hI : star Iq = -Iq := by ext <;> simp [Iq]
  have hII : Iq * Iq = -1 := by ext <;> simp [Iq]
  have h2 : s * s = 1 := by nlinarith
  simp only [omul, stepQ]
  simp [Real.cos_zero, Real.sin_zero, mul_sub, mul_assoc, hII,
    Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_smul, h2]
  rw [mul_comm]

/-- **`M = s·P·i` with `s = ±1`: the cross `P̄·M` has no `j`, `k` part.** -/
theorem rest_cross (P : ℍ[ℝ]) (s : ℝ) :
    (star P * (s • (P * Iq))).imJ = 0 ∧ (star P * (s • (P * Iq))).imK = 0 := by
  constructor <;> simp [Iq] <;> right <;> ring

/-- **Pointing the same way**: `dirOf M = |s|²·dirOf P`; for `s = ±1` the two directions are equal. -/
theorem rest_same_way (P : ℍ[ℝ]) (s : ℝ) (hs : s ^ 2 = 1) :
    dirOf (s • (P * Iq)) = dirOf P := by
  funext n
  fin_cases n <;> simp [dirOf, Iq] <;>
    first
    | nlinarith [hs]
    | linear_combination (P.re * P.imK + P.imI * P.imJ + P.imJ * P.imI + P.imK * P.re) * hs
    | linear_combination (-(P.re * P.imJ) + P.imI * P.imK - P.imJ * P.re + P.imK * P.imI) * hs

/-- **Light-like**: for `M = s·P·i`, `s = ±1`, the pair's determinant is nothing. -/
theorem rest_light_like (P : ℍ[ℝ]) (s : ℝ) :
    det4 (normSq P + normSq (s • (P * Iq))) (fun n => dirOf P n + dirOf (s • (P * Iq)) n) = 0 :=
  same_no_mass _ _ (rest_cross P s)

/-- **Every stationary state at rest has its two χ pointing the same way**, any `μ`, `θ`.
If `stepQ μ θ` turns `(P, M)` into `(P·u, M·u)`, `u = r + s·i`, and the step's second part is not
nothing, then `P̄·M` has no `j`, `k` part. -/
theorem stationary_rest_same_way (μ θ : ℝ) (P M : ℍ[ℝ]) (r s : ℝ)
    (hb : Real.cos θ * Real.sin μ ≠ 0 ∨ Real.sin θ ≠ 0)
    (h : omul (stepQ μ θ) (P, M) = (P * ((r : ℍ[ℝ]) + s • Iq), M * ((r : ℍ[ℝ]) + s • Iq))) :
    (star P * M).imJ = 0 ∧ (star P * M).imK = 0 := by
  have h1 := congrArg Prod.fst h
  simp only [omul, stepQ] at h1
  have h2 := congrArg (fun x => star P * x) h1
  simp only [mul_sub, ← mul_assoc, star_mul_self] at h2
  set c := star P * M with hc
  -- the j and k parts of the equation
  have hj := congrArg (fun x : ℍ[ℝ] => x.imJ) h2
  have hk := congrArg (fun x : ℍ[ℝ] => x.imK) h2
  simp [Iq, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul] at hj hk
  set b0 := Real.cos θ * Real.sin μ with hb0
  set b1 := Real.sin θ with hb1
  have hn : b0 ^ 2 + b1 ^ 2 ≠ 0 := by
    rcases hb with h | h
    · have : b0 ^ 2 > 0 := by positivity
      positivity
    · have : b1 ^ 2 > 0 := by positivity
      positivity
  have e : Real.sin μ * Real.cos θ = b0 := by rw [hb0]; ring
  rw [e] at hj hk
  have hj' : c.imJ * b0 - c.imK * b1 = 0 := by linarith [hj]
  have hk' : c.imJ * b1 + c.imK * b0 = 0 := by linarith [hk]
  constructor
  · have : c.imJ * (b0 ^ 2 + b1 ^ 2) = 0 := by linear_combination b0 * hj' + b1 * hk'
    exact (mul_eq_zero.mp this).resolve_right hn
  · have : c.imK * (b0 ^ 2 + b1 ^ 2) = 0 := by linear_combination b0 * hk' - b1 * hj'
    exact (mul_eq_zero.mp this).resolve_right hn

/-- **Light-like**: every such stationary state at rest has a pair determinant of nothing. -/
theorem stationary_rest_light_like (μ θ : ℝ) (P M : ℍ[ℝ]) (r s : ℝ)
    (hb : Real.cos θ * Real.sin μ ≠ 0 ∨ Real.sin θ ≠ 0)
    (h : omul (stepQ μ θ) (P, M) = (P * ((r : ℍ[ℝ]) + s • Iq), M * ((r : ℍ[ℝ]) + s • Iq))) :
    det4 (normSq P + normSq M) (fun n => dirOf P n + dirOf M n) = 0 :=
  same_no_mass P M (stationary_rest_same_way μ θ P M r s hb h)

end

end TopDown.Chi.RestPair
