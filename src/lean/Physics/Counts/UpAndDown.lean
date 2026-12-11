import Mathlib
import Physics.Counts.TheStep

/-!
# Up and Down (`UpAndDown`)

**Records:** CRY-1584
**Shows:**
- §1 `hingeOfCounts`, `up_from_counts`: maps `(E, Q)` (`E > 0, Q > 0`) to `(u, θ, φ, N, ψ²)`.
- §2 `down_formulas`: `h.omega = (1 + h.u)/2 = 1/(1 + h.N) = (1 + Real.sin h.theta)/2 = Real.sin h.lambda ^ 2` and `h.alpha = 1 - h.omega`.
- §3 `equivU`, `hinge_injective_coords`: `equivU : Hinge ≃ Set.Ioo (-1 : ℝ) 1` and injectivity of `u, theta, phi, N, lambda` on `Hinge`.
**Does not show:**
- `Hinge`, `equivTheta`, `equivPhi`, `equivN`, `equivLambda` from `ThreeCoordinates`.
- Boundary cases `E = 0` or `Q = 0` (where `phi` diverges; treated in `TheTwoRulesOnTheHinge` / `NothingInside`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.UpAndDown

open Real
open Physics.Counts.ThreeCoordinates
open Physics.Counts.TheStep

/-! ## §1 Up: from positive whole counts `(E, Q)` to `Hinge` -/

noncomputable def hingeOfCounts (E Q : ℕ) (hE : 0 < E) (hQ : 0 < Q) : Hinge where
  alpha := (E : ℝ) / ((E : ℝ) + (Q : ℝ))
  omega := (Q : ℝ) / ((E : ℝ) + (Q : ℝ))
  alpha_pos := by positivity
  omega_pos := by positivity
  sum_one := by
    have hden : (E : ℝ) + (Q : ℝ) ≠ 0 := by positivity
    field_simp [hden]

theorem up_from_counts (E Q : ℕ) (hE : 0 < E) (hQ : 0 < Q) :
    let h := hingeOfCounts E Q hE hQ
    let B : ℝ := (E : ℝ) + (Q : ℝ)
    h.u = ((Q : ℝ) - (E : ℝ)) / B ∧
    h.N = (E : ℝ) / (Q : ℝ) ∧
    h.psi ^ 2 = (2 * (Q : ℝ) / B) ^ 2 ∧
    h.theta = Real.arcsin (((Q : ℝ) - (E : ℝ)) / B) ∧
    h.phi = (1 / 2 : ℝ) * Real.log ((Q : ℝ) / (E : ℝ)) := by
  intro h B
  have hB : B ≠ 0 := by dsimp [B]; positivity
  have hE_ne : (E : ℝ) ≠ 0 := by positivity
  have hQ_ne : (Q : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [h, hingeOfCounts, Hinge.u, B]; ring
  · dsimp only [h, hingeOfCounts, Hinge.N]; field_simp [hB, hQ_ne]
  · dsimp only [h, hingeOfCounts, Hinge.psi, B]; ring
  · dsimp only [h, hingeOfCounts, Hinge.theta, Hinge.u, B]; ring_nf
  · dsimp only [h, hingeOfCounts, Hinge.phi]; field_simp [hB, hE_ne, hQ_ne]

/-! ## §2 Down: from `u`, `N`, `theta`, or `lambda` back to `(alpha, omega)` -/

theorem down_formulas (h : Hinge) :
    h.omega = (1 + h.u) / 2 ∧
    (1 + h.u) / 2 = 1 / (1 + h.N) ∧
    1 / (1 + h.N) = (1 + Real.sin h.theta) / 2 ∧
    (1 + Real.sin h.theta) / 2 = Real.sin h.lambda ^ 2 ∧
    h.alpha = 1 - h.omega := by
  have ho_ne : h.omega ≠ 0 := h.omega_pos.ne'
  have h1N : 1 + h.N ≠ 0 := by positivity [h.alpha_pos, h.omega_pos, show 0 < h.N from div_pos h.alpha_pos h.omega_pos]
  have hN_eq : 1 / (1 + h.N) = h.omega := by
    unfold Hinge.N
    have hsum : h.alpha + h.omega = 1 := h.sum_one
    field_simp [ho_ne]
    rw [add_comm h.omega h.alpha, hsum, div_one]
  refine ⟨h.omega_eq_of_u, ?_, ?_, ?_, by linarith [h.sum_one]⟩
  · rw [← h.omega_eq_of_u, hN_eq]
  · rw [hN_eq, h.sin_theta, ← h.omega_eq_of_u]
  · rw [h.sin_theta, ← h.omega_eq_of_u, h.sin_sq_lambda]

/-! ## §3 Bijection `Hinge ≃ (-1, 1)` via `u` and injectivity of all five coordinates -/

noncomputable def ofU (u : Set.Ioo (-1 : ℝ) 1) : Hinge where
  alpha := (1 - u.1) / 2
  omega := (1 + u.1) / 2
  alpha_pos := by linarith [u.2.2]
  omega_pos := by linarith [u.2.1]
  sum_one := by ring

noncomputable def equivU : Hinge ≃ Set.Ioo (-1 : ℝ) 1 where
  toFun h := ⟨h.u, h.u_mem_Ioo⟩
  invFun u := ofU u
  left_inv h := by
    ext
    · exact h.alpha_eq_of_u.symm
    · exact h.omega_eq_of_u.symm
  right_inv u := by
    ext
    dsimp [ofU, Hinge.u]
    ring

theorem hinge_injective_coords :
    Function.Injective Hinge.u ∧
    Function.Injective Hinge.theta ∧
    Function.Injective Hinge.phi ∧
    Function.Injective Hinge.N ∧
    Function.Injective Hinge.lambda := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h₁ h₂ h
    apply equivU.injective
    exact Subtype.ext h
  · intro h₁ h₂ h
    apply Hinge.equivTheta.injective
    exact Subtype.ext h
  · exact Hinge.equivPhi.injective
  · intro h₁ h₂ h
    apply Hinge.equivN.injective
    exact Subtype.ext h
  · intro h₁ h₂ h
    apply Hinge.equivLambda.injective
    exact Subtype.ext h

end Physics.Counts.UpAndDown
