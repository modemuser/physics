import Mathlib
import Physics.Counts.ThreeCoordinates
import Physics.Gravity.FallOnTheWalk
import Reached.RapidityIsAHeight

/-!
# Energy, mass, and gravitational redshift

**Records:** CRY-1356
**Shows:**
- Proves the main results (restEnergy_eq_exp, restEnergy_empty, restEnergy_eq_self_iff, redshift_additivity, redshift_chain, local_freq_redshift, conserved_energy_fall_join, disp_cos_eq_identity) on the module's objects.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** none (mathematics only)
-/

namespace Reached.EnergyAndMass

open Real
open Physics.Counts.ThreeCoordinates (Hinge)
open Physics.Gravity.FallOnTheWalk (walk_fall_speed_sq walk_fall_limit_einstein)
open Reached.RapidityIsAHeight (walk_shell_rapidity)

noncomputable section

/-- Empty-space hinge (`α = ω = 1/2`, `φ = 0`, `N = 1`). -/
def emptyHinge : Hinge where
  alpha := 1 / 2
  omega := 1 / 2
  alpha_pos := by norm_num
  omega_pos := by norm_num
  sum_one := by norm_num

@[simp] theorem emptyHinge_phi : emptyHinge.phi = 0 := by
  unfold Hinge.phi emptyHinge
  norm_num [Real.log_one]

@[simp] theorem emptyHinge_N : emptyHinge.N = 1 := by
  unfold Hinge.N emptyHinge
  norm_num

/-- Machine-side energy per global tick for a body of rest mass `m` at rest at height `h`:
`E = m * h.N = m * exp(-2 * h.phi)` (`run 1889` / D2). -/
def restEnergy (m : ℝ) (h : Hinge) : ℝ := m * h.N

theorem restEnergy_eq_exp (m : ℝ) (h : Hinge) :
    restEnergy m h = m * Real.exp (-2 * h.phi) := by
  rw [restEnergy, Hinge.N_eq_exp_neg_two_phi]

theorem restEnergy_empty (m : ℝ) :
    restEnergy m emptyHinge = m := by
  rw [restEnergy, emptyHinge_N, mul_one]

theorem restEnergy_eq_self_iff (m : ℝ) (hm : m ≠ 0) (h : Hinge) :
    restEnergy m h = m ↔ h.phi = 0 := by
  rw [restEnergy_eq_exp]
  constructor
  · intro heq
    have h1 : Real.exp (-2 * h.phi) = Real.exp 0 := by
      have hm1 := mul_left_cancel₀ hm (heq.trans (mul_one m).symm)
      simpa using hm1
    have h2 : -2 * h.phi = 0 := Real.exp_injective h1
    linarith
  · intro hp
    rw [hp, mul_zero, Real.exp_zero, mul_one]

/-- D1 additive height law & redshift factor `1 + z = N₁ / N₂ = exp(2 * (φ₂ - φ₁))`. -/
theorem redshift_additivity (h₁ h₂ : Hinge) :
    h₁.N / h₂.N = Real.exp (2 * (h₂.phi - h₁.phi)) := by
  rw [Hinge.N_eq_exp_neg_two_phi h₁, Hinge.N_eq_exp_neg_two_phi h₂, ← Real.exp_sub]
  congr 1
  ring

theorem redshift_chain (h₁ h₂ h₃ : Hinge) :
    (h₁.N / h₂.N) * (h₂.N / h₃.N) = h₁.N / h₃.N := by
  have h2ne : h₂.N ≠ 0 := (div_pos h₂.alpha_pos h₂.omega_pos).ne'
  field_simp [h2ne]

/-- At two places `h₁, h₂`, for a signal or body keeping fixed machine energy `E` per global tick,
the local proper frequencies `w₁ = E / h₁.N`, `w₂ = E / h₂.N` satisfy
`w₂ = w₁ * exp(2 * (h₂.phi - h₁.phi))`. Also `restEnergy m h₁ / restEnergy m h₂ = exp(2 * (h₂.phi - h₁.phi))`. -/
theorem local_freq_redshift (E : ℝ) (h₁ h₂ : Hinge) :
    (E / h₂.N) = (E / h₁.N) * Real.exp (2 * (h₂.phi - h₁.phi)) ∧
    (∀ m : ℝ, restEnergy m h₁ = restEnergy m h₂ * Real.exp (2 * (h₂.phi - h₁.phi))) := by
  have h1ne : h₁.N ≠ 0 := (div_pos h₁.alpha_pos h₁.omega_pos).ne'
  have h2ne : h₂.N ≠ 0 := (div_pos h₂.alpha_pos h₂.omega_pos).ne'
  have hr := redshift_additivity h₁ h₂
  constructor
  · rw [← hr]; field_simp [h1ne, h2ne]
  · intro m; unfold restEnergy; rw [← hr]; field_simp [h2ne]

/-- **D2 Moving dispersion & fall join:**
If a particle drops from rest at `h₀` (conserved machine energy `E = m * h₀.N`) to height `h`
where it moves with wavevector `k` satisfying `cos(E / h.N) = cos m * cos k`, then:
1. Setting `r := h₀.N / h.N = exp(2 * (h.phi - h₀.phi))` gives `E / h.N = m * r`
   and `cos(m * r) = cos m * cos k`.
2. Provided `0 < m * r < π`, `walk_fall_speed_sq` gives
   `v² = 1 - (sin m)² / (sin (m * r))²`.
3. Provided also `0 < m < π/2`, `walk_shell_rapidity` gives `cosh(rap) = sin(m * r) / sin m`. -/
theorem conserved_energy_fall_join {m k : ℝ} (h₀ h : Hinge)
    (hm0 : 0 < m) (hm_pi : m < Real.pi / 2)
    (hlt : m * (h₀.N / h.N) < Real.pi)
    (hshell : Real.cos (restEnergy m h₀ / h.N) = Real.cos m * Real.cos k) :
    let r := h₀.N / h.N
    let v := Real.cos m * Real.sin k / Real.sin (m * r)
    r = Real.exp (2 * (h.phi - h₀.phi)) ∧
    Real.cos (m * r) = Real.cos m * Real.cos k ∧
    v ^ 2 = 1 - (Real.sin m) ^ 2 / (Real.sin (m * r)) ^ 2 ∧
    Real.cosh (Reached.RapidityIsAHeight.velHinge v
      (Reached.RapidityIsAHeight.walk_group_speed_lt_one hm0 hm_pi
        (mul_pos hm0 (div_pos (div_pos h₀.alpha_pos h₀.omega_pos) (div_pos h.alpha_pos h.omega_pos)))
        hlt (by
          have heq : restEnergy m h₀ / h.N = m * (h₀.N / h.N) := by
            unfold restEnergy; ring
          simpa [heq] using hshell))).phi = Real.sin (m * r) / Real.sin m := by
  intro r v
  have hN0 : 0 < h₀.N := div_pos h₀.alpha_pos h₀.omega_pos
  have hNh : 0 < h.N := div_pos h.alpha_pos h.omega_pos
  have hr_pos : 0 < r := div_pos hN0 hNh
  have hmr_pos : 0 < m * r := mul_pos hm0 hr_pos
  have hcos_mr : Real.cos (m * r) = Real.cos m * Real.cos k := by
    have heq : restEnergy m h₀ / h.N = m * r := by unfold restEnergy r; ring
    rwa [← heq]
  have hfall := walk_fall_speed_sq hmr_pos hlt hcos_mr rfl
  have hrap := walk_shell_rapidity hm0 hm_pi hmr_pos hlt hcos_mr
  exact ⟨redshift_additivity h₀ h, hcos_mr, hfall, hrap.1⟩

/-- Second-order static energy balance for `cos(E / N) = cos m * cos k`:
at small `(E/N, m, k)`, `(E / N)² ≈ m² + k²`, equivalently `E ≈ N * √(m² + k²)`. -/
theorem disp_cos_eq_identity (E m k : ℝ) (h : Hinge)
    (hshell : Real.cos (E / h.N) = Real.cos m * Real.cos k) :
    Real.sin (E / h.N) ^ 2 = Real.sin m ^ 2 + Real.cos m ^ 2 * Real.sin k ^ 2 := by
  have hs1 : Real.sin (E / h.N) ^ 2 = 1 - Real.cos (E / h.N) ^ 2 := Real.sin_sq (E / h.N)
  have hs2 : Real.sin m ^ 2 = 1 - Real.cos m ^ 2 := Real.sin_sq m
  have hs3 : Real.sin k ^ 2 = 1 - Real.cos k ^ 2 := Real.sin_sq k
  rw [hs1, hshell, hs2, hs3]
  ring

end

end Reached.EnergyAndMass

#print axioms Reached.EnergyAndMass.emptyHinge_phi
#print axioms Reached.EnergyAndMass.emptyHinge_N
#print axioms Reached.EnergyAndMass.restEnergy_eq_exp
#print axioms Reached.EnergyAndMass.restEnergy_empty
#print axioms Reached.EnergyAndMass.restEnergy_eq_self_iff
#print axioms Reached.EnergyAndMass.redshift_additivity
#print axioms Reached.EnergyAndMass.redshift_chain
#print axioms Reached.EnergyAndMass.local_freq_redshift
#print axioms Reached.EnergyAndMass.conserved_energy_fall_join
#print axioms Reached.EnergyAndMass.disp_cos_eq_identity
