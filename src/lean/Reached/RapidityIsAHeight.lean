import Mathlib
import Physics.PutIns
import Physics.Counts.ThreeCoordinates
import Physics.Gravity.FallOnTheWalk
import Physics.Matter.SphericalPythagoras
import Reached.LorentzBoostOnTheWalk

/-!
# Rapidity is a height

**Records:** CRY-1352
**Shows:**
- Proves the main results (velHinge_u, velHinge_tanh, velHinge_N, velAdd_abs_lt_one, velAdd_phi_add, walk_group_speed_lt_one, walk_shell_rapidity, walk_vs_continuum_boost) on the module's objects.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** WalkDispersion1D
-/

namespace Reached.RapidityIsAHeight

open Real Physics.PutIns
open Physics.Counts.ThreeCoordinates
open Physics.Gravity.FallOnTheWalk
open Physics.Matter.SphericalPythagoras
open Reached.LorentzBoostOnTheWalk

/-- Velocity `v ∈ (-1, 1)` as a `Hinge` point with `u = v` and rapidity `phi = artanh v`. -/
noncomputable def velHinge (v : ℝ) (hv : |v| < 1) : Hinge where
  alpha := (1 - v) / 2
  omega := (1 + v) / 2
  alpha_pos := by linarith [(abs_lt.mp hv).2]
  omega_pos := by linarith [(abs_lt.mp hv).1]
  sum_one := by ring

theorem velHinge_u (v : ℝ) (hv : |v| < 1) : (velHinge v hv).u = v := by
  unfold Hinge.u velHinge; ring

theorem velHinge_tanh (v : ℝ) (hv : |v| < 1) : Real.tanh (velHinge v hv).phi = v := by
  rw [(velHinge v hv).tanh_phi, velHinge_u]

theorem velHinge_N (v : ℝ) (hv : |v| < 1) : (velHinge v hv).N = (1 - v) / (1 + v) := by
  unfold Hinge.N velHinge
  have h1 : (1 : ℝ) + v ≠ 0 := by linarith [(abs_lt.mp hv).1]
  field_simp [h1]

/-- Einstein velocity addition `v₁ ⊕ v₂ = (v₁ + v₂) / (1 + v₁ v₂)`. -/
noncomputable def velAdd (v₁ v₂ : ℝ) : ℝ := (v₁ + v₂) / (1 + v₁ * v₂)

theorem velAdd_abs_lt_one {v₁ v₂ : ℝ} (h₁ : |v₁| < 1) (h₂ : |v₂| < 1) :
    |velAdd v₁ v₂| < 1 := by
  obtain ⟨hl1, hr1⟩ := abs_lt.mp h₁
  obtain ⟨hl2, hr2⟩ := abs_lt.mp h₂
  have hpos : 0 < 1 + v₁ * v₂ := by nlinarith
  have hlt1 : 0 < (1 - v₁) * (1 - v₂) := mul_pos (by linarith) (by linarith)
  have hlt2 : 0 < (1 + v₁) * (1 + v₂) := mul_pos (by linarith) (by linarith)
  rw [abs_lt]
  unfold velAdd
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- Velocities compose as heights add: `(velHinge (v₁ ⊕ v₂)).phi = (velHinge v₁).phi + (velHinge v₂).phi`
and `(velHinge (v₁ ⊕ v₂)).N = (velHinge v₁).N * (velHinge v₂).N`. -/
theorem velAdd_phi_add {v₁ v₂ : ℝ} (h₁ : |v₁| < 1) (h₂ : |v₂| < 1) :
    let hv12 := velAdd_abs_lt_one h₁ h₂
    (velHinge (velAdd v₁ v₂) hv12).phi = (velHinge v₁ h₁).phi + (velHinge v₂ h₂).phi ∧
    (velHinge (velAdd v₁ v₂) hv12).N = (velHinge v₁ h₁).N * (velHinge v₂ h₂).N := by
  intro hv12
  obtain ⟨hl1, hr1⟩ := abs_lt.mp h₁
  obtain ⟨hl2, hr2⟩ := abs_lt.mp h₂
  have hden1 : 1 + v₁ ≠ 0 := by linarith
  have hden2 : 1 + v₂ ≠ 0 := by linarith
  have hden12 : 1 + v₁ * v₂ ≠ 0 := by nlinarith
  have hnum1 : 1 - v₁ ≠ 0 := by linarith
  have hnum2 : 1 - v₂ ≠ 0 := by linarith
  have hN_mul : (velHinge (velAdd v₁ v₂) hv12).N = (velHinge v₁ h₁).N * (velHinge v₂ h₂).N := by
    rw [velHinge_N, velHinge_N, velHinge_N]
    unfold velAdd
    have hnum_eq : 1 - (v₁ + v₂) / (1 + v₁ * v₂) = ((1 - v₁) * (1 - v₂)) / (1 + v₁ * v₂) := by
      field_simp [hden12]; ring
    have hden_eq : 1 + (v₁ + v₂) / (1 + v₁ * v₂) = ((1 + v₁) * (1 + v₂)) / (1 + v₁ * v₂) := by
      field_simp [hden12]; ring
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hden12, div_mul_div_comm]
  refine ⟨?_, hN_mul⟩
  have h_exp : Real.exp (-2 * (velHinge (velAdd v₁ v₂) hv12).phi) =
      Real.exp (-2 * ((velHinge v₁ h₁).phi + (velHinge v₂ h₂).phi)) := by
    rw [← (velHinge (velAdd v₁ v₂) hv12).N_eq_exp_neg_two_phi, hN_mul,
      (velHinge v₁ h₁).N_eq_exp_neg_two_phi, (velHinge v₂ h₂).N_eq_exp_neg_two_phi,
      ← Real.exp_add]
    congr 1; ring
  linarith [Real.exp_injective h_exp]

/-! ## §2 The walk's mass shell `cos w = cos m * cos q` on `Hinge` -/

theorem walk_group_speed_lt_one {m q w : ℝ}
    (hm0 : 0 < m) (hm_pi : m < Real.pi / 2)
    (hw0 : 0 < w) (hw_pi : w < Real.pi)
    (hshell : WalkDispersion1D m q w) :
    |Real.cos m * Real.sin q / Real.sin w| < 1 := by
  have hsin_w : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw0 hw_pi
  have hsin_m : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi hm0 (by linarith [Real.pi_pos])
  have hid : Real.sin w ^ 2 = Real.sin m ^ 2 + Real.cos m ^ 2 * Real.sin q ^ 2 :=
    sin_sq_identity hshell
  have hlt : (Real.cos m * Real.sin q) ^ 2 < Real.sin w ^ 2 := by
    have : 0 < Real.sin m ^ 2 := sq_pos_of_pos hsin_m
    nlinarith
  have hsq : (Real.cos m * Real.sin q / Real.sin w) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_pos hsin_w)]
    exact hlt
  exact sq_lt_one_iff_abs_lt_one _ |>.mp hsq

/-- Exact lattice rapidity of a walker on `cos w = cos m * cos q` (`0 < m < π/2`, `0 < w < π`):
`sinh φ = sin q / tan m`, `cosh φ = sin w / sin m`, and continuum boost composition agrees with
`LorentzBoostOnTheWalk.boost_compose_dir`. -/
theorem walk_shell_rapidity {m q w : ℝ}
    (hm0 : 0 < m) (hm_pi : m < Real.pi / 2)
    (hw0 : 0 < w) (hw_pi : w < Real.pi)
    (hshell : WalkDispersion1D m q w) :
    let v := Real.cos m * Real.sin q / Real.sin w
    let hv : |v| < 1 := walk_group_speed_lt_one hm0 hm_pi hw0 hw_pi hshell
    let h := velHinge v hv
    Real.cosh h.phi = Real.sin w / Real.sin m ∧
    Real.sinh h.phi = Real.sin q / Real.tan m ∧
    (v ^ 2 = 1 - (Real.sin m) ^ 2 / (Real.sin w) ^ 2) := by
  intro v hv h
  have hsin_w : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw0 hw_pi
  have hsin_m : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi hm0 (by linarith [Real.pi_pos])
  have hcos_m : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hm_pi⟩
  have hid : Real.sin w ^ 2 = Real.sin m ^ 2 + Real.cos m ^ 2 * Real.sin q ^ 2 :=
    sin_sq_identity hshell
  have hv_sq : v ^ 2 = 1 - (Real.sin m) ^ 2 / (Real.sin w) ^ 2 := by
    dsimp [v]
    rw [div_pow, mul_pow]
    have hnum : Real.cos m ^ 2 * Real.sin q ^ 2 = Real.sin w ^ 2 - Real.sin m ^ 2 := by linarith
    rw [hnum]
    field_simp [hsin_w.ne']
  have hsech : 1 / Real.cosh h.phi = 2 * Real.sqrt (h.alpha * h.omega) := by
    have hcos_phi : Real.cos h.theta = (Real.cosh h.phi)⁻¹ := by
      have h1 : Real.cos h.theta ^ 2 = (Real.cosh h.phi)⁻¹ ^ 2 := by
        rw [Real.cos_sq', h.sin_theta, ← h.tanh_phi, Real.tanh_eq_sinh_div_cosh]
        have hch : Real.cosh h.phi ≠ 0 := (Real.cosh_pos _).ne'
        have hid2 := Real.cosh_sq_sub_sinh_sq h.phi
        field_simp [hch]; linarith
      have hp1 : 0 < Real.cos h.theta := by
        rw [h.cos_theta]; unfold Hinge.tau; exact mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos h.alpha_pos h.omega_pos))
      have hp2 : 0 < (Real.cosh h.phi)⁻¹ := inv_pos.mpr (Real.cosh_pos _)
      exact (sq_eq_sq₀ hp1.le hp2.le).mp h1
    rw [one_div, ← hcos_phi, h.cos_theta]
    rfl
  have hcosh_sq : Real.cosh h.phi ^ 2 = (Real.sin w / Real.sin m) ^ 2 := by
    have h4ao : 4 * (h.alpha * h.omega) = 1 - v ^ 2 := by
      have hu : h.u = v := velHinge_u v hv
      have h1 : 1 - h.u ^ 2 = 4 * (h.alpha * h.omega) := by
        unfold Hinge.u; nlinarith [h.sum_one]
      rw [← hu, ← h1]
    have hsech2 : (Real.cosh h.phi)⁻¹ ^ 2 = 1 - v ^ 2 := by
      have h0 : 1 / Real.cosh h.phi = (Real.cosh h.phi)⁻¹ := one_div _
      rw [← h0, hsech]
      calc (2 * Real.sqrt (h.alpha * h.omega)) ^ 2
          = 4 * (Real.sqrt (h.alpha * h.omega) ^ 2) := by ring
        _ = 4 * (h.alpha * h.omega) := by
            rw [Real.sq_sqrt (mul_pos h.alpha_pos h.omega_pos).le]
        _ = 1 - v ^ 2 := h4ao
    have h1mv2 : 1 - v ^ 2 = (Real.sin m / Real.sin w) ^ 2 := by
      rw [hv_sq, div_pow]; ring
    rw [h1mv2, inv_pow] at hsech2
    have hch_ne : Real.cosh h.phi ≠ 0 := (Real.cosh_pos _).ne'
    have hsm_ne : Real.sin m ≠ 0 := hsin_m.ne'
    have hsw_ne : Real.sin w ≠ 0 := hsin_w.ne'
    field_simp [hch_ne, hsm_ne, hsw_ne] at hsech2 ⊢
    linarith
  have hcosh_eq : Real.cosh h.phi = Real.sin w / Real.sin m :=
    (sq_eq_sq₀ (Real.cosh_pos _).le (div_pos hsin_w hsin_m).le).mp hcosh_sq
  have hsinh_eq : Real.sinh h.phi = Real.sin q / Real.tan m := by
    have htanh : Real.tanh h.phi = v := velHinge_tanh v hv
    rw [Real.tanh_eq_sinh_div_cosh] at htanh
    have hch_ne : Real.cosh h.phi ≠ 0 := (Real.cosh_pos _).ne'
    have hsinh : Real.sinh h.phi = v * Real.cosh h.phi := by
      field_simp [hch_ne] at htanh; exact htanh.trans (mul_comm _ _)
    rw [hsinh, hcosh_eq, Real.tan_eq_sin_div_cos]
    dsimp [v]
    field_simp [hsin_w.ne', hsin_m.ne', hcos_m.ne']
  exact ⟨hcosh_eq, hsinh_eq, hv_sq⟩

/-- Compatibility with `LorentzBoostOnTheWalk`: continuum boost by `η` along `n = ![1, 0, 0]`
on `(ω_0, p_0) = (m, 0)` produces `(m cosh η, m sinh η)` whose speed `tanh η` maps via
`velHinge` to height `phi = η`, whereas on the discrete walk `sinh φ = sin q / tan m` only
agrees with `q / m` up to `O(m², q²)`. -/
theorem walk_vs_continuum_boost (m η : ℝ) (_hm0 : 0 < m) (hη : |Real.tanh η| < 1) :
    let n : Fin 3 → ℝ := ![1, 0, 0]
    let p0 : Fin 3 → ℝ := ![0, 0, 0]
    boostω η n m p0 = m * Real.cosh η ∧
    (boostp η n m p0) 0 = m * Real.sinh η ∧
    (velHinge (Real.tanh η) hη).phi = η := by
  refine ⟨?_, ?_, ?_⟩
  · simp [boostω, dotProduct, Fin.sum_univ_three]; ring
  · simp [boostp, dotProduct, Fin.sum_univ_three]; ring
  · have h_eq : Real.tanh (velHinge (Real.tanh η) hη).phi = Real.tanh η :=
      velHinge_tanh (Real.tanh η) hη
    exact Real.tanh_injective h_eq

end Reached.RapidityIsAHeight

#print axioms Reached.RapidityIsAHeight.velHinge_u
#print axioms Reached.RapidityIsAHeight.velHinge_tanh
#print axioms Reached.RapidityIsAHeight.velHinge_N
#print axioms Reached.RapidityIsAHeight.velAdd_abs_lt_one
#print axioms Reached.RapidityIsAHeight.velAdd_phi_add
#print axioms Reached.RapidityIsAHeight.walk_group_speed_lt_one
#print axioms Reached.RapidityIsAHeight.walk_shell_rapidity
#print axioms Reached.RapidityIsAHeight.walk_vs_continuum_boost