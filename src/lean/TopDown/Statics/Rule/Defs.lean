import Mathlib

/-!
# Shared definitions (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including two_M_div_R.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Rule.Defs

open Real

/-- **(S1) Schwarzschild's clock law at `u`.** The clock rate squared equals `1 − 2M/R`,
where `R = (M/u)·L(u)` is the areal radius. Physically: clocks at areal radius `R` run at
`√(1 − 2M/R)` of the far-away rate, exactly as in Schwarzschild's solution. -/
def S1 (M : ℝ) (N L : ℝ → ℝ) (u : ℝ) : Prop :=
  N u ^ 2 = 1 - 2 * M / (M / u * L u)

/-- **(S2) Schwarzschild's radial ruler at `u`.** A short radial step has proper length
`L·|dr|` (isotropic picture) and must equal `|dR| / √(1 − 2M/R)` (Schwarzschild picture),
with `r = M/u` and `R = r·L`. Written per unit change of `u`. -/
def S2 (M : ℝ) (L : ℝ → ℝ) (u : ℝ) : Prop :=
  L u * |deriv (fun v => M / v) u| =
    |deriv (fun v => M / v * L v) u| / √(1 - 2 * M / (M / u * L u))

/-- With `u ≠ 0` and `M ≠ 0`, the Schwarzschild ratio `2M/R` is `2u/L`. -/
lemma two_M_div_R {M u X : ℝ} (hM : M ≠ 0) (hu : u ≠ 0) :
    2 * M / (M / u * X) = 2 * u / X := by
  rcases eq_or_ne X 0 with hX | hX
  · simp [hX]
  · field_simp

end TopDown.Statics.Rule.Defs
