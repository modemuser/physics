import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Physics.E8.Basic

/-!
# ShellsOfTheLimit

**Records:** CRY-1259
**Shows:**
- `rho_k_zero`: at `k = 0`, `rho_k M B 0 = M / 2` (the limit radius).
- `U_at_rho_k`: at `rho_k M B k = (M / 2) * (B / (B - 2 * k))`, `M / rho_k M B k = 2 * (B - 2 * k) / B`.
- `alpha_at_rho_k`, `omega_at_rho_k`, `N_at_rho_k`: `α = k / B`, `ω = (B - k) / B`, `N = k / (B - k)`.
- `proper_area_at_limit`: `4 * π * (M / 2)^2 * (psi 2)^4 = 16 * π * M^2`.
- `innermost_shell_thickness`: `rho_k M B 1 - M / 2 = M / (B - 2)` for `B - 2 ≠ 0`.
**Does not show:**
- Nothing fixes `B` or derives lattice spacing `a` or Schwarzschild metric dynamics; this file is algebra on the two-rules profile `U = M / ρ`.
**Rests on:** ClockAndRulerRules, HarmonicShares, RadialHarmonicExcess
-/

namespace Physics.Gravity.ShellsOfTheLimit

noncomputable def alpha (U : ℝ) : ℝ := (1 - U / 2) / 2
noncomputable def omega (U : ℝ) : ℝ := (1 + U / 2) / 2
noncomputable def N (U : ℝ) : ℝ := alpha U / omega U
noncomputable def psi (U : ℝ) : ℝ := 2 * omega U

noncomputable def rho_k (M B k : ℝ) : ℝ :=
  (M / 2) * (B / (B - 2 * k))

theorem rho_k_zero (M B : ℝ) (hB : B ≠ 0) :
    rho_k M B 0 = M / 2 := by
  unfold rho_k
  field_simp [hB]
  ring

theorem U_at_rho_k (M B k : ℝ) (hM : M ≠ 0) (hB : B ≠ 0) (hB2k : B - 2 * k ≠ 0) :
    M / rho_k M B k = 2 * (B - 2 * k) / B := by
  unfold rho_k
  field_simp [hM, hB, hB2k]

theorem alpha_at_rho_k (M B k : ℝ) (hM : M ≠ 0) (hB : B ≠ 0) (hB2k : B - 2 * k ≠ 0) :
    alpha (M / rho_k M B k) = k / B := by
  rw [U_at_rho_k M B k hM hB hB2k]
  unfold alpha
  field_simp [hB]
  ring

theorem omega_at_rho_k (M B k : ℝ) (hM : M ≠ 0) (hB : B ≠ 0) (hB2k : B - 2 * k ≠ 0) :
    omega (M / rho_k M B k) = (B - k) / B := by
  rw [U_at_rho_k M B k hM hB hB2k]
  unfold omega
  field_simp [hB]
  ring

theorem N_at_rho_k (M B k : ℝ) (hM : M ≠ 0) (hB : B ≠ 0) (hB2k : B - 2 * k ≠ 0) (hBk : B - k ≠ 0) :
    N (M / rho_k M B k) = k / (B - k) := by
  unfold N
  rw [alpha_at_rho_k M B k hM hB hB2k, omega_at_rho_k M B k hM hB hB2k]
  field_simp [hB, hBk]

theorem proper_area_at_limit (M : ℝ) :
    4 * Real.pi * (M / 2) ^ 2 * (psi 2) ^ 4 = 16 * Real.pi * M ^ 2 := by
  unfold psi omega
  ring

theorem innermost_shell_thickness (M B : ℝ) (hB2 : B - 2 ≠ 0) :
    rho_k M B 1 - M / 2 = M / (B - 2) := by
  unfold rho_k
  field_simp [hB2]
  ring

theorem shell_step_thickness (M B k : ℝ) (h1 : B - 2 * k ≠ 0) (h2 : B - 2 * (k + 1) ≠ 0) :
    rho_k M B (k + 1) - rho_k M B k =
      M * B / ((B - 2 * k) * (B - 2 * (k + 1))) := by
  unfold rho_k
  field_simp [h1, h2]
  ring

#print axioms rho_k_zero
#print axioms U_at_rho_k
#print axioms alpha_at_rho_k
#print axioms omega_at_rho_k
#print axioms N_at_rho_k
#print axioms proper_area_at_limit
#print axioms innermost_shell_thickness
#print axioms shell_step_thickness

end Physics.Gravity.ShellsOfTheLimit
