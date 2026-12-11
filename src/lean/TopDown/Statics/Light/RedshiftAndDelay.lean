import Mathlib
import TopDown.Chi.RungCountDown

/-!
# Light on a link: redshift and the delay of light (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-036, STA-037, STA-039
**Shows:**
- Formalises top-down statements including light_line, redshift, redshift_shares, clock_schwarzschild, redshift_schwarzschild, slowness_exact.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Light.RedshiftAndDelay

open Real

/-- Without mass the body's law is light's: `E² = (N/L)² p²`. -/
theorem light_line (E N L : ℝ) (p : Fin 3 → ℝ) (hN : N ≠ 0) (hL : L ≠ 0) :
    TopDown.Chi.RungCountDown.shell E 0 N (fun i j => if i = j then 1 / L ^ 2 else 0) (fun _ => 0) p = 0
      ↔ E ^ 2 = (N / L) ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
  have h := TopDown.Chi.RungCountDown.shell_two_shares E 0 N L p hN hL
  simpa using h

/-- **Redshift.** Two clocks reading one phase per step read frequencies in the inverse ratio of
their rates. -/
theorem redshift (E NA NB : ℝ) (hE : E ≠ 0) (hA : NA ≠ 0) (hB : NB ≠ 0) :
    (E / NA) / (E / NB) = NB / NA := by
  field_simp

/-- The same in the two shares, clock `α/ω`. -/
theorem redshift_shares (E αA ωA αB ωB : ℝ) (hE : E ≠ 0) (h1 : αA ≠ 0) (h2 : ωA ≠ 0)
    (h3 : αB ≠ 0) (h4 : ωB ≠ 0) :
    (E / (αA / ωA)) / (E / (αB / ωB)) = (αB * ωA) / (αA * ωB) := by
  field_simp

/-- Paper one's clock, squared, is Schwarzschild's `1 − 2M/R`, with `M = 2ur`, `R = r(1 + u)²`. -/
theorem clock_schwarzschild (u r : ℝ) (hr : r ≠ 0) (h : 1 + u ≠ 0) :
    ((1 - u) / (1 + u)) ^ 2 = 1 - 2 * (2 * u * r) / (r * (1 + u) ^ 2) := by
  field_simp
  ring

/-- **Redshift round one body.** -/
theorem redshift_schwarzschild (E NA NB M RA RB : ℝ) (hE : E ≠ 0) (hNA : NA ≠ 0) (hNB : NB ≠ 0)
    (hA : NA ^ 2 = 1 - 2 * M / RA) (hB : NB ^ 2 = 1 - 2 * M / RB) :
    ((E / NA) / (E / NB)) ^ 2 = (1 - 2 * M / RB) / (1 - 2 * M / RA) := by
  rw [redshift E NA NB hE hNA hNB, ← hA, ← hB, div_pow]

/-- Ruler over clock, exactly. -/
theorem slowness_exact (u : ℝ) (h : 1 - u ≠ 0) (_h' : 1 + u ≠ 0) :
    (1 + u) ^ 2 / ((1 - u) / (1 + u)) = 1 + 4 * u + u ^ 2 * (7 + u) / (1 - u) := by
  field_simp
  ring

/-- The clock's half of the slowing. -/
theorem slowness_clock (u : ℝ) (h : 1 - u ≠ 0) :
    (1 + u) / (1 - u) = 1 + 2 * u + 2 * u ^ 2 / (1 - u) := by
  field_simp
  ring

/-- The ruler's half of the slowing. -/
theorem slowness_ruler (u : ℝ) : (1 + u) ^ 2 = 1 + 2 * u + u ^ 2 := by ring

theorem sqrt_scaled (x b : ℝ) (hb : 0 < b) : √(1 + (x / b) ^ 2) = √(x ^ 2 + b ^ 2) / b := by
  have h : 1 + (x / b) ^ 2 = (x ^ 2 + b ^ 2) / b ^ 2 := by
    field_simp
    ring
  rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]

/-- The delay grows along the path at the rate `2M/r`, `r = √(x² + b²)`. -/
theorem delay_slope (M b x : ℝ) (hb : 0 < b) :
    HasDerivAt (fun x => 2 * M * Real.arsinh (x / b)) (2 * M / √(x ^ 2 + b ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x / b) (1 / b) x := (hasDerivAt_id x).div_const b
  have h2 := ((Real.hasDerivAt_arsinh (x / b)).comp x h1).const_mul (2 * M)
  have hpos : 0 < √(x ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h3 : HasDerivAt (fun x => 2 * M * Real.arsinh (x / b))
      (2 * M * ((√(1 + (x / b) ^ 2))⁻¹ * (1 / b))) x := h2
  convert h3 using 1
  rw [sqrt_scaled x b hb]
  field_simp

/-- **The delay of light, first order.** -/
theorem delay_first_order (M b a d : ℝ) (hb : 0 < b) :
    ∫ x in (-a)..d, 2 * M / √(x ^ 2 + b ^ 2)
      = 2 * M * (Real.arsinh (d / b) + Real.arsinh (a / b)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => delay_slope M b x hb)]
  · rw [neg_div, Real.arsinh_neg]
    ring
  · apply Continuous.intervalIntegrable
    exact continuous_const.div (Real.continuous_sqrt.comp (by continuity))
      (fun x => (Real.sqrt_pos.mpr (by positivity)).ne')

/-- The logarithm in the delay. -/
theorem arsinh_log (d b : ℝ) (hb : 0 < b) :
    Real.arsinh (d / b) = Real.log ((d + √(d ^ 2 + b ^ 2)) / b) := by
  unfold Real.arsinh
  rw [sqrt_scaled d b hb]
  congr 1
  field_simp

end TopDown.Statics.Light.RedshiftAndDelay
