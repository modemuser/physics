import TopDown.Statics.Rule.Defs

/-!
# Stage 3 — the rule gives Schwarzschild (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-020, STA-022
**Shows:**
- Formalises top-down statements including Hr_sq_sub, hasDerivAt_areal, hasDerivAt_r, rule_is_schwarzschild, horizon, Nr_of_r.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Rule.Schwarzschild
open TopDown.Statics.Rule.Defs

open Real

noncomputable section

/-- Tick count per place, `T = 1 − u/2` (a harmonic shortage `U = u` lowers the ticks). -/
def Tr (u : ℝ) : ℝ := 1 - u / 2

/-- Heat count per place, `H = 1 + u/2`. -/
def Hr (u : ℝ) : ℝ := 1 + u / 2

/-- Clock rate of the rule, `N = T/H`. -/
def Nr (u : ℝ) : ℝ := Tr u / Hr u

/-- Ruler (length factor) of the rule, `L = H²`. -/
def Lr (u : ℝ) : ℝ := Hr u ^ 2

/-- **Key identity.** Heat squared minus `2u` is ticks squared: `H² − 2u = T²`.
Physically: the Schwarzschild factor `1 − 2M/R` is a perfect square, `(T/H)²`. -/
lemma Hr_sq_sub (u : ℝ) : Hr u ^ 2 - 2 * u = Tr u ^ 2 := by
  unfold Hr Tr; ring

/-- `d/du (M/u · H²) = −M·H·T/u²`: the areal radius shrinks as one moves in (larger `u`)
until the horizon `T = 0`, where it turns around (the isotropic throat). -/
lemma hasDerivAt_areal (M : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun v => M / v * Lr v) (-M * Hr u * Tr u / u ^ 2) u := by
  have h1 : HasDerivAt (fun v : ℝ => M / v) (-M / u ^ 2) u := by
    have := (hasDerivAt_inv hu).const_mul M
    convert this using 1
    · funext v; simp [div_eq_mul_inv]
    · field_simp
  have h2 : HasDerivAt (fun v : ℝ => Lr v) (Hr u) u := by
    have := (((hasDerivAt_id u).div_const 2).const_add 1).pow 2
    convert this using 1
    · funext v; simp [Lr, Hr]
    · simp [Hr]; ring
  convert h1.mul h2 using 1
  unfold Lr Hr Tr
  field_simp
  ring

/-- `d/du (M/u) = −M/u²`. -/
lemma hasDerivAt_r (M : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun v : ℝ => M / v) (-M / u ^ 2) u := by
  have := (hasDerivAt_inv hu).const_mul M
  convert this using 1
  · funext v; simp [div_eq_mul_inv]
  · field_simp

/-- **Stage 3, main theorem: the rule is Schwarzschild.**
For mass `M > 0` and every `u = M/r` strictly between `0` and the horizon `u = 2`,
the clock `N = T/H` and ruler `L = H²` satisfy both Schwarzschild conditions:
(S1) clocks run at `√(1 − 2M/R)`, and (S2) radial proper lengths agree. -/
theorem rule_is_schwarzschild {M u : ℝ} (hM : 0 < M) (hu0 : 0 < u) (hu2 : u < 2) :
    S1 M Nr Lr u ∧ S2 M Lr u := by
  have hu : u ≠ 0 := hu0.ne'
  have hH : 0 < Hr u := by unfold Hr; linarith
  have hT : 0 < Tr u := by unfold Tr; linarith
  have key : 1 - 2 * M / (M / u * Lr u) = (Tr u / Hr u) ^ 2 := by
    rw [two_M_div_R hM.ne' hu, Lr]
    field_simp
    linear_combination (Hr_sq_sub u)
  refine ⟨?_, ?_⟩
  · unfold S1 Nr; rw [key]
  · unfold S2
    rw [(hasDerivAt_r M hu).deriv, (hasDerivAt_areal M hu).deriv, key,
      Real.sqrt_sq (div_pos hT hH).le]
    have e1 : |-M / u ^ 2| = M / u ^ 2 := by
      rw [abs_of_neg]; · ring
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have e2 : |-M * Hr u * Tr u / u ^ 2| = M * Hr u * Tr u / u ^ 2 := by
      rw [abs_of_neg]; · ring
      apply div_neg_of_neg_of_pos _ (by positivity)
      have : 0 < M * Hr u * Tr u := by positivity
      linarith
    rw [e1, e2, Lr]
    field_simp

/-- **Horizon.** For `u > 0` the clock stops (`N = 0`) exactly at `u = 2`, i.e. at
isotropic radius `r = M/2`, and there the areal radius is `R = 2M`: the horizon sits
exactly where Schwarzschild puts it. -/
theorem horizon {M : ℝ} :
    (∀ u : ℝ, 0 < u → (Nr u = 0 ↔ u = 2)) ∧ M / 2 * Lr 2 = 2 * M := by
  refine ⟨fun u hu => ?_, by unfold Lr Hr; ring⟩
  have hH : Hr u ≠ 0 := by unfold Hr; linarith
  unfold Nr
  rw [div_eq_zero_iff, or_iff_left hH]
  unfold Tr
  constructor <;> intro h <;> linarith

/-- The clock as a function of the isotropic radius `r`: `N(M/r) = (2r − M)/(2r + M)`. -/
lemma Nr_of_r {M r : ℝ} (hr : 0 < r) (hM : 0 < M) :
    Nr (M / r) = (2 * r - M) / (2 * r + M) := by
  unfold Nr Tr Hr
  have : 2 * r + M ≠ 0 := by linarith
  field_simp

/-- **Surface gravity.** The clock gradient per unit proper radial length,
`κ = (dN/dr) / L`, evaluated at the horizon `r = M/2` (`u = 2`), equals `1/(4M)` —
Schwarzschild's surface gravity. -/
theorem surface_gravity {M : ℝ} (hM : 0 < M) :
    deriv (fun r => Nr (M / r)) (M / 2) / Lr 2 = 1 / (4 * M) := by
  have hr : (0 : ℝ) < M / 2 := by positivity
  -- near `r = M/2` the clock equals `(2r − M)/(2r + M)`
  have hloc : (fun r => Nr (M / r)) =ᶠ[nhds (M / 2)] fun r => (2 * r - M) / (2 * r + M) := by
    filter_upwards [lt_mem_nhds hr] with r hr' using Nr_of_r hr' hM
  have hd : HasDerivAt (fun r => (2 * r - M) / (2 * r + M)) (1 / M) (M / 2) := by
    have hden : (2 * (M / 2) + M) ≠ 0 := by linarith
    have := (((hasDerivAt_id (M / 2)).const_mul 2).sub_const M).div
      (((hasDerivAt_id (M / 2)).const_mul 2).add_const M) hden
    convert this using 1
    · ext r; simp
    · simp only [id]
      field_simp
      ring
  rw [hloc.deriv_eq, hd.deriv]
  unfold Lr Hr
  field_simp
  ring

/-- **Hawking temperature.** `T_H = κ/(2π) = 1/(8πM)` (units `G = c = ħ = k_B = 1`). -/
theorem hawking_temperature {M : ℝ} (hM : 0 < M) :
    deriv (fun r => Nr (M / r)) (M / 2) / Lr 2 / (2 * π) = 1 / (8 * π * M) := by
  rw [surface_gravity hM]
  have := Real.pi_pos
  field_simp
  ring

end

end TopDown.Statics.Rule.Schwarzschild
