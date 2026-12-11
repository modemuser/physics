import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild

/-!
# Two masses of a body

**Records:** CRY-1218
**Shows:**
- `rest_frequency_eq_mass_angle`: at rest (`q = 0`), `cos ω = cos m * cos(0 / 2)` with `ω, m ∈ Set.Icc 0 Real.pi` forces `ω = m`.
- `harmonic_excess_from_shares`: for `u = M / (2 * ρ)`, `omega (M / ρ) - alpha (M / ρ) = M / (2 * ρ)` and `psi (M / ρ) = 1 + M / (2 * ρ)`.
- `schwarzschild_from_active_mass`: with `u = M / (2 * ρ)` and `R = arealRadius M ρ := ρ * psi (M / ρ) ^ 2`, `N (M / ρ) ^ 2 = 1 - 2 * M / arealRadius M ρ` for all `ρ > 0`, `M ≥ 0`.
- `active_mass_eq_G_mul_rest_mass`: `M = newtonConstant M m * m` for `m ≠ 0`.
**Does not show:**
- `TwoRulesGiveSchwarzschild.alpha`, `omega`, `N`, `psi` (the two working rules `N = α/ω`, `ψ = 2ω` and the harmonic profile `u = M/(2ρ)`).
- The 1D walk mass-shell relation `cos ω = cos m * cos(q/2)` (`earlier stage/TheHandLag`).
- Any relation between the rest mass angle `m` and the active mass `M` (`G = M/m` is only a definition here; proportionality `M ∝ m` is assumed in `spine/newtons-constant.md`, not proved).
- That a walker on the walk has `M ≠ 0` (`earlier stage B10` found `Δu = 0` outside a resting walker's packet; `earlier stage B1/B2` test which rules give `M ≠ 0`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.TwoMassesOfABody

open Physics.Gravity.TwoRulesGiveSchwarzschild

/-- Rest mass angle predicate: `ω` solves the 1D mass shell `cos ω = cos m * cos(q / 2)` at `q = 0`. -/
def IsRestMassAngle (ω m : ℝ) : Prop :=
  ω ∈ Set.Icc 0 Real.pi ∧ m ∈ Set.Icc 0 Real.pi ∧ Real.cos ω = Real.cos m * Real.cos (0 / 2)

/-- Harmonic excess `u = M / (2 * ρ)` associated to active mass `M` at isotropic radius `ρ`. -/
noncomputable def harmonicExcess (M ρ : ℝ) : ℝ := M / (2 * ρ)

/-- Areal radius `R = ρ * ψ(M / ρ)^2`. -/
noncomputable def arealRadius (M ρ : ℝ) : ℝ := ρ * psi (M / ρ) ^ 2

/-- Newton's constant `G = M / m` relating active mass `M` and rest mass angle `m`. -/
noncomputable def newtonConstant (M m : ℝ) : ℝ := M / m

theorem rest_frequency_eq_mass_angle {ω m : ℝ} (h : IsRestMassAngle ω m) : ω = m := by
  rcases h with ⟨hω, hm, hcos⟩
  rw [zero_div, Real.cos_zero, mul_one] at hcos
  exact Real.injOn_cos hω hm hcos

theorem harmonic_excess_from_shares (M ρ : ℝ) :
    omega (M / ρ) - alpha (M / ρ) = harmonicExcess M ρ ∧
    psi (M / ρ) = 1 + harmonicExcess M ρ := by
  constructor
  · unfold omega alpha harmonicExcess; ring
  · unfold psi omega harmonicExcess; ring

theorem schwarzschild_from_active_mass (M ρ : ℝ) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    N (M / ρ) ^ 2 = 1 - 2 * M / arealRadius M ρ := by
  unfold arealRadius
  exact N_sq_areal M ρ hρ hM

theorem active_mass_eq_G_mul_rest_mass {M m : ℝ} (hm : m ≠ 0) :
    M = newtonConstant M m * m := by
  unfold newtonConstant
  field_simp

#print axioms rest_frequency_eq_mass_angle
#print axioms harmonic_excess_from_shares
#print axioms schwarzschild_from_active_mass
#print axioms active_mass_eq_G_mul_rest_mass

end Physics.Gravity.TwoMassesOfABody
