import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.Counts.ThreeCoordinates
import Physics.Gravity.ShellsOfTheLimit
import Physics.Counts.TheAngleIsTheGradient
import Physics.Counts.ObserversSphereCorollaries

/-!
# WholeCountsOnTheHinge

**Records:** CRY-1319
**Shows:**
- Proves the main results (wholeHinge_u, wholeHinge_lambda, wholeHinge_theta, wholeHinge_phi, wholeHinge_N, wholeHinge_bridge_shells, wholeHinge_complement_theta, mark_step_monotone) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.WholeCountsOnTheHinge

open Real Filter Topology
open Physics.Counts.ThreeCoordinates
open Physics.Gravity.ShellsOfTheLimit
open Physics.Counts.TheAngleIsTheGradient
open Physics.Counts.ObserversSphereCorollaries

/-- Hinge point for `B` total ticks and `k` empty ticks (`0 < k < B`). -/
noncomputable def wholeHinge (B k : ℕ) (hk : 0 < k) (hkB : k < B) : Hinge where
  alpha := (k : ℝ) / (B : ℝ)
  omega := ((B : ℝ) - (k : ℝ)) / (B : ℝ)
  alpha_pos := div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr (lt_trans hk hkB))
  omega_pos := by
    have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (lt_trans hk hkB)
    have hlt : (k : ℝ) < B := Nat.cast_lt.mpr hkB
    exact div_pos (by linarith) hB
  sum_one := by
    have hB : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_trans hk hkB)).ne'
    field_simp [hB]
    ring

theorem wholeHinge_u (B k : ℕ) (hk : 0 < k) (hkB : k < B) :
    (wholeHinge B k hk hkB).u = ((B : ℝ) - 2 * (k : ℝ)) / (B : ℝ) := by
  unfold Hinge.u wholeHinge
  have hB : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_trans hk hkB)).ne'
  field_simp [hB]
  ring

theorem wholeHinge_lambda (B k : ℕ) (hk : 0 < k) (hkB : k < B) :
    (wholeHinge B k hk hkB).lambda = Real.arccos (Real.sqrt ((k : ℝ) / (B : ℝ))) := rfl

theorem wholeHinge_theta (B k : ℕ) (hk : 0 < k) (hkB : k < B) :
    (wholeHinge B k hk hkB).theta = Real.arcsin (((B : ℝ) - 2 * (k : ℝ)) / (B : ℝ)) := by
  unfold Hinge.theta
  rw [wholeHinge_u]

theorem wholeHinge_phi (B k : ℕ) (hk : 0 < k) (hkB : k < B) :
    (wholeHinge B k hk hkB).phi = (1 / 2) * Real.log (((B : ℝ) - (k : ℝ)) / (k : ℝ)) := by
  unfold Hinge.phi wholeHinge
  have hB : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_trans hk hkB)).ne'
  congr 2
  field_simp [hB]

theorem wholeHinge_N (B k : ℕ) (hk : 0 < k) (hkB : k < B) :
    (wholeHinge B k hk hkB).N = (k : ℝ) / ((B : ℝ) - (k : ℝ)) := by
  unfold Hinge.N wholeHinge
  have hB : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_trans hk hkB)).ne'
  field_simp [hB]

theorem wholeHinge_bridge_shells (M : ℝ) (B k : ℕ) (hM : M ≠ 0) (hk : 0 < k) (hkB : k < B)
    (hB2k : (B : ℝ) - 2 * (k : ℝ) ≠ 0) :
    (wholeHinge B k hk hkB).alpha =
      Physics.Gravity.ShellsOfTheLimit.alpha (M / rho_k M (B : ℝ) (k : ℝ)) ∧
    (wholeHinge B k hk hkB).omega =
      Physics.Gravity.ShellsOfTheLimit.omega (M / rho_k M (B : ℝ) (k : ℝ)) ∧
    (wholeHinge B k hk hkB).N =
      Physics.Gravity.ShellsOfTheLimit.N (M / rho_k M (B : ℝ) (k : ℝ)) ∧
    Real.exp (-2 * (wholeHinge B k hk hkB).phi) = (k : ℝ) / ((B : ℝ) - (k : ℝ)) := by
  have hB : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr (lt_trans hk hkB)).ne'
  have hBk : (B : ℝ) - (k : ℝ) ≠ 0 := by
    have hlt : (k : ℝ) < B := Nat.cast_lt.mpr hkB
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (alpha_at_rho_k M B k hM hB hB2k).symm
  · exact (omega_at_rho_k M B k hM hB hB2k).symm
  · rw [wholeHinge_N, N_at_rho_k M B k hM hB hB2k hBk]
  · rw [wholeHinge_phi, show (1 / 2 : ℝ) * Real.log (((B : ℝ) - k) / k) = Real.log (((B : ℝ) - k) / k) / 2 by ring]
    exact u3_staircase_phi_N B k (Nat.cast_pos.mpr hk) (Nat.cast_lt.mpr hkB)

theorem wholeHinge_complement_theta (B k : ℕ) (hk : 0 < k) (hkB : 2 * k ≤ B) :
    Real.pi / 2 - (wholeHinge B k hk (by omega)).theta =
      2 * Real.arcsin (Real.sqrt ((k : ℝ) / (B : ℝ))) := by
  rw [wholeHinge_theta]
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk2 : 2 * (k : ℝ) ≤ B := by exact_mod_cast hkB
  exact whole_count_complement_angle B k hB hk0 hk2

/-- A mark (`k ↦ k - 1`, `2 ≤ k`) strictly increases `omega`, hence strictly increases `lambda`,
`theta`, `phi` and strictly decreases `N`. -/
theorem mark_step_monotone (B k : ℕ) (hk : 2 ≤ k) (hkB : k < B) :
    let h₀ := wholeHinge B k (by omega) hkB
    let h₁ := wholeHinge B (k - 1) (by omega) (by omega)
    h₀ < h₁ ∧
    h₀.lambda < h₁.lambda ∧
    h₀.theta < h₁.theta ∧
    h₀.phi < h₁.phi ∧
    h₁.N < h₀.N := by
  intro h₀ h₁
  have hlt : h₀ < h₁ := by
    rw [Hinge.lt_iff_omega]
    dsimp [h₀, h₁, wholeHinge]
    have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
    have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)]; norm_num
    rw [hkm]
    exact div_lt_div_of_pos_right (by linarith) hB
  refine ⟨hlt, ?_, ?_, ?_, ?_⟩
  · exact (Hinge.equivLambda.strictMono hlt)
  · exact (Hinge.equivTheta.strictMono hlt)
  · exact (Hinge.equivPhi.strictMono hlt)
  · exact (Hinge.orderIsoNDual.strictMono hlt)

theorem mark_step_phi_diff (B k : ℕ) (hk : 2 ≤ k) (hkB : k < B) :
    (wholeHinge B (k - 1) (by omega) (by omega)).phi - (wholeHinge B k (by omega) hkB).phi =
      (1 / 2) * Real.log (((B : ℝ) - (k : ℝ) + 1) * (k : ℝ) / (((B : ℝ) - (k : ℝ)) * ((k : ℝ) - 1))) := by
  rw [wholeHinge_phi, wholeHinge_phi]
  have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)]; norm_num
  rw [hkm]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkm_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hBk_pos : (0 : ℝ) < (B : ℝ) - k := by
    have : (k : ℝ) < B := Nat.cast_lt.mpr hkB
    linarith
  have hBkm_pos : (0 : ℝ) < (B : ℝ) - ((k : ℝ) - 1) := by linarith
  have hq1 : 0 < ((B : ℝ) - ((k : ℝ) - 1)) / ((k : ℝ) - 1) := div_pos hBkm_pos hkm_pos
  have hq2 : 0 < ((B : ℝ) - k) / k := div_pos hBk_pos hk_pos
  rw [← mul_sub, ← Real.log_div hq1.ne' hq2.ne']
  congr 2
  field_simp [hk_pos.ne', hkm_pos.ne', hBk_pos.ne']
  ring

/-- The last step `k = 1 → 0`: `pi/2 - lambda_1` and `pi/2 - theta_1` are finite (`arcsin(1/sqrt B)`
and `2 arcsin(1/sqrt B)`), while `phi_1 = (1/2) log(B - 1)` and `N_1 = 1 / (B - 1)`. -/
theorem last_step_gaps (B : ℕ) (hB : 2 ≤ B) :
    let h₁ := wholeHinge B 1 one_pos hB
    Real.pi / 2 - h₁.lambda = Real.arcsin (1 / Real.sqrt (B : ℝ)) ∧
    Real.pi / 2 - h₁.theta = 2 * Real.arcsin (1 / Real.sqrt (B : ℝ)) ∧
    h₁.phi = (1 / 2) * Real.log ((B : ℝ) - 1) ∧
    h₁.N = 1 / ((B : ℝ) - 1) := by
  intro h₁
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [h₁]; rw [wholeHinge_lambda, Nat.cast_one, show Real.sqrt (1 / (B : ℝ)) = 1 / Real.sqrt (B : ℝ) by simp]
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]; ring
  · have hc := wholeHinge_complement_theta B 1 one_pos (by omega)
    simpa [h₁, Nat.cast_one, Real.sqrt_div] using hc
  · dsimp [h₁]; rw [wholeHinge_phi, Nat.cast_one, div_one]
  · dsimp [h₁]; rw [wholeHinge_N, Nat.cast_one]

theorem last_step_phi_tendsto_atTop :
    Tendsto (fun B : ℕ => (1 / 2 : ℝ) * Real.log ((B : ℝ) - 1)) atTop atTop := by
  have hnat : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun B : ℕ => (B : ℝ) - 1) atTop atTop :=
    hnat.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  exact Filter.Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_log_atTop.comp hsub)

#print axioms wholeHinge_u
#print axioms wholeHinge_lambda
#print axioms wholeHinge_theta
#print axioms wholeHinge_phi
#print axioms wholeHinge_N
#print axioms wholeHinge_bridge_shells
#print axioms wholeHinge_complement_theta
#print axioms mark_step_monotone
#print axioms mark_step_phi_diff
#print axioms last_step_gaps
#print axioms last_step_phi_tendsto_atTop

end Physics.Gravity.WholeCountsOnTheHinge
