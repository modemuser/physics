import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.GravityTests
import Mixed.Gravity.GravityPremisesOnTheTower

/-!
# Radial harmonic potential on the model's shares

**Records:** CRY-749
**Shows:**
- `radial_harmonic_ode`: for any `U : ℝ → ℝ` twice differentiable on `(0, ∞)` satisfying the spherically symmetric 3D Laplace equation `U'' + (2/ρ) U' = 0` (`hODE`), multiplying by `ρ²` gives `(ρ² U')' = 0` on `(0, ∞)`.
- `radial_harmonic_params_unique` and `radial_harmonic_iff`: uniqueness of `(a, b)`, and the converse via `GravityTests.harmonic_radial` showing `U'' + (2/ρ) U' = 0` on `(0, ∞)` holds iff `∃ a b, ∀ ρ > 0, U ρ = a + b / ρ`.
- `radial_harmonic_vanishing_at_top`: the asymptotic boundary condition `U(ρ) → 0` as `ρ → ∞` forces `a = 0`, leaving `U ρ = b / ρ`.
- `schwarzschild_from_harmonic_shares` and `radial_harmonic_on_the_shares` (collecting theorem): derives `U ρ = a + b / ρ` and Gauss's flux `-4 π ρ² U'(ρ) = 4 π b` from the ODE, evaluates the model's shares `alpha (U ρ)`, `omega (U ρ)`, ruler `psi (U ρ)`, and clock `N (U ρ)` (`TwoRulesGiveSchwarzschild`), and under.
**Does not show:**
- That stationary link counts on the discrete model net satisfy the continuum 3D radial Laplace equation `U'' + (2/ρ) U' = 0` (the discrete-to-continuum limit is a separate item; `Gravity Premises On The chain.chain mean value` proves the discrete 8-neighbour mean-value property).
- Derivation of the two working rules `N = α/ω`, `ψ = 2ω` or the linear share ansatz `α = (1 - U/2)/2` from dynamics alone (`TwoRulesGiveSchwarzschild` definitions).
- Time-dependent spherically symmetric perturbations (only static radial harmonic potentials are treated).
- `hODE`: `U` is spherically symmetric and static on `(0, ∞)`, twice differentiable, and satisfies `U''(ρ) + (2/ρ) U'(ρ) = 0` for all `ρ > 0`.
**Rests on:** ClockAndRulerRules, HarmonicShares, RadialHarmonicExcess
-/

namespace Mixed.Gravity.RadialHarmonicOnTheShares

open Real Filter Topology Set
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.GravityTests
open Mixed.Gravity.GravityPremisesOnTheTower

/-- **ODE derivation:** any twice-differentiable radial solution of `U'' + (2/ρ) U' = 0` on
`(0, ∞)` has the exact form `U ρ = a + b / ρ`, derived by integrating `(ρ² U')' = 0` and
`(U - b/ρ)' = 0` via `is_const_of_deriv_eq_zero`. -/
theorem radial_harmonic_ode (U : ℝ → ℝ)
    (hODE : ∀ ρ > 0, HasDerivAt (fun r => deriv U r) (-(2 / ρ) * deriv U ρ) ρ ∧
      DifferentiableAt ℝ U ρ) :
    ∃ a b : ℝ,
      (∀ ρ > 0, U ρ = a + b / ρ) ∧
      (∀ ρ > 0, deriv U ρ = -b / ρ ^ 2) ∧
      (∀ ρ > 0, -4 * Real.pi * ρ ^ 2 * deriv U ρ = 4 * Real.pi * b) := by
  let f : ℝ → ℝ := fun r => r ^ 2 * deriv U r
  have hf : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivAt f 0 ρ := by
    intro ρ hρ
    have hρ0 : ρ ≠ 0 := ne_of_gt hρ
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * ρ) ρ := by
      simpa using hasDerivAt_pow 2 ρ
    have h2 : HasDerivAt (fun r => deriv U r) (-(2 / ρ) * deriv U ρ) ρ := (hODE ρ hρ).1
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    field_simp [hρ0]
    ring
  have hf_const : ∀ ρ ∈ Ioi (0 : ℝ), f ρ = f 1 := fun ρ hρ =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hf x hx).deriv) hρ (by norm_num)
  let b : ℝ := -(f 1)
  have hderivU : ∀ ρ > 0, deriv U ρ = -b / ρ ^ 2 := by
    intro ρ hρ
    have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
    have heq : ρ ^ 2 * deriv U ρ = -b := by
      simpa [f, b] using hf_const ρ hρ
    field_simp [hρ2]
    linarith
  let g : ℝ → ℝ := fun r => U r - b / r
  have hg : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivAt g 0 ρ := by
    intro ρ hρ
    have hρ0 : ρ ≠ 0 := ne_of_gt hρ
    have hU' : HasDerivAt U (deriv U ρ) ρ := (hODE ρ hρ).2.hasDerivAt
    have hdiv : HasDerivAt (fun r : ℝ => b / r) (-b / ρ ^ 2) ρ := by
      have h := (hasDerivAt_const ρ b).div (hasDerivAt_id' ρ) hρ0
      refine h.congr_deriv ?_
      ring
    have hsub := hU'.sub hdiv
    refine hsub.congr_deriv ?_
    rw [hderivU ρ hρ]
    ring
  have hg_const : ∀ ρ ∈ Ioi (0 : ℝ), g ρ = g 1 := fun ρ hρ =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hg x hx).deriv) hρ (by norm_num)
  let a : ℝ := g 1
  refine ⟨a, b, ?_, hderivU, ?_⟩
  · intro ρ hρ
    have heq : U ρ - b / ρ = a := hg_const ρ hρ
    linarith
  · intro ρ hρ
    have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
    rw [hderivU ρ hρ]
    field_simp [hρ2]

/-- Uniqueness of the constants `(a, b)` on `(0, ∞)`. -/
theorem radial_harmonic_params_unique {a₁ b₁ a₂ b₂ : ℝ}
    (h : ∀ ρ > 0, a₁ + b₁ / ρ = a₂ + b₂ / ρ) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  norm_num at h1 h2
  constructor <;> linarith

/-- Equivalence with the converse (`GravityTests.harmonic_radial`): `U` solves `U'' + (2/ρ) U' = 0`
on `(0, ∞)` if and only if `U ρ = a + b / ρ` on `(0, ∞)` for some constants `a, b : ℝ`. -/
theorem radial_harmonic_iff (U : ℝ → ℝ) :
    (∀ ρ > 0, HasDerivAt (fun r => deriv U r) (-(2 / ρ) * deriv U ρ) ρ ∧
      DifferentiableAt ℝ U ρ) ↔
    ∃ a b : ℝ, ∀ ρ > 0, U ρ = a + b / ρ := by
  constructor
  · intro hODE
    obtain ⟨a, b, hU, _, _⟩ := radial_harmonic_ode U hODE
    exact ⟨a, b, hU⟩
  · rintro ⟨a, b, hU⟩ ρ hρ
    have hU_deriv : ∀ r > 0, HasDerivAt U (-b / r ^ 2) r := by
      intro r hr
      have h := (hasDerivAt_const r a).add (harmonic_radial b r hr).1
      have hcongr := h.congr_of_eventuallyEq (f₁ := U) (by
        filter_upwards [Ioi_mem_nhds hr] with s hs
        exact hU s hs)
      refine hcongr.congr_deriv ?_
      ring
    have hdiff : DifferentiableAt ℝ U ρ := (hU_deriv ρ hρ).differentiableAt
    have hderiv_eq : ∀ᶠ r in nhds ρ, deriv U r = -b / r ^ 2 := by
      filter_upwards [Ioi_mem_nhds hρ] with r hr
      exact (hU_deriv r hr).deriv
    have hd2 : HasDerivAt (fun r : ℝ => -b / r ^ 2) (2 * b / ρ ^ 3) ρ :=
      (harmonic_radial b ρ hρ).2.1
    have hdd := hd2.congr_of_eventuallyEq hderiv_eq
    have heq : 2 * b / ρ ^ 3 = -(2 / ρ) * deriv U ρ := by
      rw [(hU_deriv ρ hρ).deriv]
      field_simp [hρ.ne']
    refine ⟨hdd.congr_deriv heq, hdiff⟩

/-- The asymptotic boundary condition `U(ρ) → 0` as `ρ → ∞` forces the constant `a = 0`. -/
theorem radial_harmonic_vanishing_at_top {U : ℝ → ℝ} {a b : ℝ}
    (hU : ∀ ρ > 0, U ρ = a + b / ρ) (hInf : Tendsto U atTop (𝓝 0)) :
    a = 0 ∧ ∀ ρ > 0, U ρ = b / ρ := by
  have hdiv : Tendsto (fun ρ : ℝ => b / ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun ρ : ℝ => a + b / ρ) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add hdiv
  have hlimU : Tendsto U atTop (𝓝 a) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact (hU ρ hρ).symm
  have ha : a = 0 := tendsto_nhds_unique hlimU hInf
  refine ⟨ha, fun ρ hρ => ?_⟩
  rw [hU ρ hρ, ha, zero_add]

/-- **Isotropic Schwarzschild shares from the harmonic potential `U = M / ρ`:** clock `N`,
ruler `psi`, shares `alpha` and `omega`, coordinate speed `C`, areal identity `N² = 1 - 2M/R`,
and the Schwarzschild metric conditions `S1`, `S2`. -/
theorem schwarzschild_from_harmonic_shares {U : ℝ → ℝ} (M : ℝ) (hU : ∀ ρ > 0, U ρ = M / ρ)
    (ρ : ℝ) (hρ : 0 < ρ) :
    alpha (U ρ) = (1 - M / (2 * ρ)) / 2 ∧
    omega (U ρ) = (1 + M / (2 * ρ)) / 2 ∧
    psi (U ρ) = 1 + M / (2 * ρ) ∧
    (-2 < M / ρ → N (U ρ) = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ))) ∧
    (0 ≤ M → N (U ρ) ^ 2 = 1 - 2 * M / (ρ * psi (U ρ) ^ 2)) ∧
    (0 < M → M < 2 * ρ →
      C (U ρ) = N (U ρ) / psi (U ρ) ^ 2 ∧
      psi (U ρ) ^ 2 / (tau (U ρ) * N (U ρ)) = 1 ∧
      TopDown.Statics.Rule.Defs.S1 M N (fun u => psi u ^ 2) (U ρ) ∧
      TopDown.Statics.Rule.Defs.S2 M (fun u => psi u ^ 2) (U ρ)) := by
  rw [hU ρ hρ]
  refine ⟨?_, ?_, psi_isotropic M ρ, fun h => N_isotropic M ρ h, fun hM => N_sq_areal M ρ hρ hM, ?_⟩
  · unfold alpha; ring
  · unfold omega; ring
  · intro hM hMρ
    have hu0 : 0 < M / ρ := div_pos hM hρ
    have hu2 : M / ρ < 2 := (div_lt_iff₀ hρ).2 hMρ
    have hu1 : -2 < M / ρ := by linarith
    exact ⟨C_eq_N_div hu1 hu2, local_speed hu1 hu2,
      (tower_schwarzschild hM hu0 hu2).1, (tower_schwarzschild hM hu0 hu2).2⟩

/-- **Collecting theorem:** any spherically symmetric static solution `U` of `U'' + (2/ρ) U' = 0`
on `(0, ∞)` is derived to equal `a + b / ρ` (with Gauss flux `-4 π ρ² U'(ρ) = 4 π b`) and
determines the tower's shares `alpha`, `omega`, ruler `psi`, and clock `N`; under the boundary
condition `U → 0` at infinity and Gauss flux `4 π M`, `U = M / ρ` and the tower's clock and
ruler take the exact isotropic Schwarzschild forms (`N_isotropic`, `psi_isotropic`, `N_sq_areal`,
`tower_schwarzschild`). -/
theorem radial_harmonic_on_the_shares (U : ℝ → ℝ)
    (hODE : ∀ ρ > 0, HasDerivAt (fun r => deriv U r) (-(2 / ρ) * deriv U ρ) ρ ∧
      DifferentiableAt ℝ U ρ) :
    (∃ a b : ℝ, ∀ ρ > 0,
      U ρ = a + b / ρ ∧
      -4 * Real.pi * ρ ^ 2 * deriv U ρ = 4 * Real.pi * b ∧
      alpha (U ρ) = (1 - (a + b / ρ) / 2) / 2 ∧
      omega (U ρ) = (1 + (a + b / ρ) / 2) / 2 ∧
      psi (U ρ) = 1 + (a + b / ρ) / 2 ∧
      (-2 < a + b / ρ → N (U ρ) = (1 - (a + b / ρ) / 2) / (1 + (a + b / ρ) / 2))) ∧
    (Tendsto U atTop (𝓝 0) →
      ∀ M : ℝ, (∃ ρ₀ > 0, -4 * Real.pi * ρ₀ ^ 2 * deriv U ρ₀ = 4 * Real.pi * M) →
        ∀ ρ > 0,
          U ρ = M / ρ ∧
          -4 * Real.pi * ρ ^ 2 * deriv U ρ = 4 * Real.pi * M ∧
          alpha (U ρ) = (1 - M / (2 * ρ)) / 2 ∧
          omega (U ρ) = (1 + M / (2 * ρ)) / 2 ∧
          psi (U ρ) = 1 + M / (2 * ρ) ∧
          (-2 < M / ρ → N (U ρ) = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ))) ∧
          (0 ≤ M → N (U ρ) ^ 2 = 1 - 2 * M / (ρ * psi (U ρ) ^ 2)) ∧
          (0 < M → M < 2 * ρ →
            C (U ρ) = N (U ρ) / psi (U ρ) ^ 2 ∧
            TopDown.Statics.Rule.Defs.S1 M N (fun u => psi u ^ 2) (U ρ) ∧
            TopDown.Statics.Rule.Defs.S2 M (fun u => psi u ^ 2) (U ρ))) := by
  obtain ⟨a, b, hU, _, hflux⟩ := radial_harmonic_ode U hODE
  refine ⟨⟨a, b, fun ρ hρ => ?_⟩, ?_⟩
  · refine ⟨hU ρ hρ, hflux ρ hρ, ?_, ?_, ?_, ?_⟩
    · rw [hU ρ hρ]; rfl
    · rw [hU ρ hρ]; rfl
    · rw [hU ρ hρ]; exact psi_form (a + b / ρ)
    · intro hgt; rw [hU ρ hρ]; exact N_form' hgt
  · intro hInf M ⟨ρ₀, hρ₀, hflux₀⟩ ρ hρ
    obtain ⟨_, hUb⟩ := radial_harmonic_vanishing_at_top hU hInf
    have hbM : b = M := by
      have h1 := hflux ρ₀ hρ₀
      have hpi : (4 : ℝ) * Real.pi ≠ 0 := by positivity
      have : 4 * Real.pi * b = 4 * Real.pi * M := by linarith
      exact mul_left_cancel₀ hpi this
    have hUM : ∀ r > 0, U r = M / r := fun r hr => by rw [hUb r hr, hbM]
    have hS := schwarzschild_from_harmonic_shares M hUM ρ hρ
    refine ⟨hUM ρ hρ, ?_, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, fun hM hMρ => ?_⟩
    · rw [← hbM]; exact hflux ρ hρ
    · have hS' := hS.2.2.2.2.2 hM hMρ
      exact ⟨hS'.1, hS'.2.2.1, hS'.2.2.2⟩

end Mixed.Gravity.RadialHarmonicOnTheShares

#print axioms Mixed.Gravity.RadialHarmonicOnTheShares.radial_harmonic_on_the_shares
