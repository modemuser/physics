import Mathlib
import Physics.E8.Basic

/-!
# The flux of the shares' stress through the mid plane is Newton's pull

**Records:** CRY-818
**Shows:**
- the radial integral `∫₀^∞ ρ/(ρ²+a²)³ dρ = 1/(4a⁴)` and, from it, `(1/4) ∫₀^∞ ρ · (4a²/(ρ²+a²)³) dρ = 1/(2a)²`, i.e. `M² · 1/d²` with `M = 1`.
**Does not show:**
- the pointwise formula of the mid-plane integrand (sympy, run 1768), the zero flat divergence of `N ψ² G_ij` (by hand and sympy), plane and sphere independence, unequal masses.
- Not in Lean beyond the radial integral: that J has no divergence, and the flux for every plane (a closer is writing it). Failed prediction: that no weight would be kept exactly.
**Rests on:** none (mathematics only)
-/

open MeasureTheory Set

namespace Physics.Gravity.ForceFromTheStress

theorem radial_integral (a : ℝ) (ha : 0 < a) :
    ∫ ρ in Ioi (0:ℝ), ρ / (ρ ^ 2 + a ^ 2) ^ 3 = 1 / (4 * a ^ 4) := by
  have hderiv : ∀ ρ ∈ Ioi (0:ℝ),
      HasDerivAt (fun ρ : ℝ => -(1 / (4 * (ρ ^ 2 + a ^ 2) ^ 2))) (ρ / (ρ ^ 2 + a ^ 2) ^ 3) ρ := by
    intro ρ _
    have hpos : ρ ^ 2 + a ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun ρ : ℝ => ρ ^ 2 + a ^ 2) (2 * ρ) ρ := by
      simpa using ((hasDerivAt_id ρ).pow 2).add_const (a ^ 2)
    have h2 : HasDerivAt (fun ρ : ℝ => (ρ ^ 2 + a ^ 2) ^ 2) (2 * (ρ ^ 2 + a ^ 2) * (2 * ρ)) ρ := by
      convert h1.pow 2 using 1
      simp
    have hne : (4:ℝ) * (ρ ^ 2 + a ^ 2) ^ 2 ≠ 0 := by positivity
    have h3 := ((h2.const_mul 4).inv hne).neg
    convert h3 using 1
    · ext ρ; simp [one_div]
    · field_simp
      ring
  have hcont : ContinuousWithinAt (fun ρ : ℝ => -(1 / (4 * (ρ ^ 2 + a ^ 2) ^ 2))) (Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    have : ∀ ρ : ℝ, 4 * (ρ ^ 2 + a ^ 2) ^ 2 ≠ 0 := fun ρ => by positivity
    fun_prop (disch := exact this _)
  have hlim : Filter.Tendsto (fun ρ : ℝ => -(1 / (4 * (ρ ^ 2 + a ^ 2) ^ 2))) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun ρ : ℝ => ρ ^ 2 + a ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ (Filter.tendsto_pow_atTop (by norm_num))
    have h : Filter.Tendsto (fun ρ : ℝ => 4 * (ρ ^ 2 + a ^ 2) ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) ((Filter.tendsto_pow_atTop (by norm_num)).comp h0)
    simpa using (tendsto_inv_atTop_zero.comp h).neg
  have hnn : ∀ ρ ∈ Ioi (0:ℝ), 0 ≤ ρ / (ρ ^ 2 + a ^ 2) ^ 3 := fun ρ hρ => by
    have : (0:ℝ) < ρ := hρ
    positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim]
  simp
  ring

/-- The force through the mid plane, for `M = 1`, `d = 2a`: `(1/4) ∫ ρ · 4a²/(ρ²+a²)³ dρ = 1/d²`. -/
theorem force_is_newton (a : ℝ) (ha : 0 < a) :
    (1 / 4 : ℝ) * ∫ ρ in Ioi (0:ℝ), ρ * (4 * a ^ 2 / (ρ ^ 2 + a ^ 2) ^ 3) = 1 / (2 * a) ^ 2 := by
  have : ∀ ρ : ℝ, ρ * (4 * a ^ 2 / (ρ ^ 2 + a ^ 2) ^ 3) = (4 * a ^ 2) * (ρ / (ρ ^ 2 + a ^ 2) ^ 3) := by
    intro ρ; ring
  simp_rw [this]
  rw [integral_const_mul, radial_integral a ha]
  field_simp
  ring

end Physics.Gravity.ForceFromTheStress
