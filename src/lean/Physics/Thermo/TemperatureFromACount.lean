import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.E8.Basic

/-!
# TemperatureFromACount

**Records:** CRY-1260
**Shows:**
- `hasDerivAt_S_area`: `dS_area/dM = 32 * π * c * M / a^2`.
- `inv_deriv_S_area`: `(dS_area/dM)⁻¹ = a^2 / (32 * π * c * M)`.
- `T_area_eq_hawking_iff`: for `M > 0`, `c > 0`, `a > 0`, `a^2 / (32 * π * c * M) = 1 / (8 * π * M) ↔ a^2 = 4 * c`.
- `hasDerivAt_S_vol`: `dS_vol/dM = 3 * k * M^2`, so `(dS_vol/dM)⁻¹ = 1 / (3 * k * M^2)` (scales as `1 / M^2`).
- `hasDerivAt_S_arr`: for `M ≠ 0`, `dS_arr/dM = k * M * (2 * Real.log M + 1)`.
**Does not show:**
- Nothing here says which count (`S_area`, `S_vol`, or `S_arr`) is the physical entropy, step does it derive `a^2 = 4 * c` (`1/(8 π M)`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Thermo.TemperatureFromACount

noncomputable def S_area (c a M : ℝ) : ℝ := c * 16 * Real.pi * M ^ 2 / a ^ 2
noncomputable def S_vol (k M : ℝ) : ℝ := k * M ^ 3
noncomputable def S_arr (k M : ℝ) : ℝ := k * M ^ 2 * Real.log M

theorem hasDerivAt_S_area (c a M : ℝ) :
    HasDerivAt (S_area c a) (32 * Real.pi * c * M / a ^ 2) M := by
  unfold S_area
  have h := ((hasDerivAt_pow 2 M).const_mul (c * 16 * Real.pi)).div_const (a ^ 2)
  convert h using 1
  ring

theorem inv_deriv_S_area (c a M : ℝ) :
    (32 * Real.pi * c * M / a ^ 2)⁻¹ = a ^ 2 / (32 * Real.pi * c * M) := by
  rw [inv_div]

theorem T_area_eq_hawking_iff (c a M : ℝ) (hc : 0 < c) (ha : 0 < a) (hM : 0 < M) :
    a ^ 2 / (32 * Real.pi * c * M) = 1 / (8 * Real.pi * M) ↔ a ^ 2 = 4 * c := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpm : (0 : ℝ) < 8 * Real.pi * M := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have hz : (a ^ 2 - 4 * c) * (8 * Real.pi * M) = 0 := by linarith
    have hz' : a ^ 2 - 4 * c = 0 := (mul_eq_zero.mp hz).resolve_right (ne_of_gt hpm)
    linarith
  · intro h
    rw [h]
    ring

theorem hasDerivAt_S_vol (k M : ℝ) :
    HasDerivAt (S_vol k) (3 * k * M ^ 2) M := by
  unfold S_vol
  have h := (hasDerivAt_pow 3 M).const_mul k
  convert h using 1
  ring

theorem inv_deriv_S_vol (k M : ℝ) :
    (3 * k * M ^ 2)⁻¹ = 1 / (3 * k * M ^ 2) := by
  rw [one_div]

theorem hasDerivAt_S_arr (k M : ℝ) (hM : M ≠ 0) :
    HasDerivAt (S_arr k) (k * M * (2 * Real.log M + 1)) M := by
  unfold S_arr
  have h := ((hasDerivAt_pow 2 M).const_mul k).mul (Real.hasDerivAt_log hM)
  convert h using 1
  field_simp [hM]
  ring

#print axioms hasDerivAt_S_area
#print axioms inv_deriv_S_area
#print axioms T_area_eq_hawking_iff
#print axioms hasDerivAt_S_vol
#print axioms inv_deriv_S_vol
#print axioms hasDerivAt_S_arr

end Physics.Thermo.TemperatureFromACount
