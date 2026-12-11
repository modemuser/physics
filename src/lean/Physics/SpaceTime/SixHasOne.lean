import Mathlib
import Physics.E8.Basic

/-!
# On `ℝ⁶`, One Turn Exists and Two Anticommuting Turns Do Not (`SixHasOne`)

**Records:** CRY-1607
**Shows:**
- Proves the main results (J6_sq_and_orth, finrank_quat, four_dvd_of_anticommuting_turns, six_has_no_two_anticommuting_turns) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.SixHasOne

open Matrix

/-- Explicit `6 × 6` real orthogonal turn `J6` with `J6 * J6 = -1`. -/
def J6 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, -1, 0,  0, 0,  0;
     1,  0, 0,  0, 0,  0;
     0,  0, 0, -1, 0,  0;
     0,  0, 1,  0, 0,  0;
     0,  0, 0,  0, 0, -1;
     0,  0, 0,  0, 1,  0]

theorem J6_sq_and_orth : J6 * J6 = -1 ∧ J6ᵀ * J6 = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [J6, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six]

section QuatModule

private def qSmul {k : ℕ} (J K : Matrix (Fin k) (Fin k) ℝ)
    (q : Quaternion ℝ) (v : Fin k → ℝ) : Fin k → ℝ :=
  q.re • v + q.imI • (J *ᵥ v) + q.imJ • (K *ᵥ v) + q.imK • (J *ᵥ (K *ᵥ v))

private lemma finrank_quat : Module.finrank ℝ (Quaternion ℝ) = 4 := by
  let e : Quaternion ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun q => ![q.re, q.imI, q.imJ, q.imK]
      invFun := fun v => ⟨v 0, v 1, v 2, v 3⟩
      left_inv := fun q => by cases q; rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun r a => by ext i; fin_cases i <;> simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Anticommuting turns `J² = K² = -1, JK = -KJ` give `Fin k → ℝ` a left `Quaternion ℝ`-module
    structure compatible with `ℝ`, forcing `4 ∣ k`. -/
theorem four_dvd_of_anticommuting_turns {k : ℕ} (J K : Matrix (Fin k) (Fin k) ℝ)
    (hJ : J * J = -1) (hK : K * K = -1) (hJK : J * K = -(K * J)) :
    4 ∣ k := by
  have hKJ : K * J = -(J * K) := by rw [hJK, neg_neg]
  have hvJJ : ∀ v : Fin k → ℝ, J *ᵥ (J *ᵥ v) = -v := fun v => by
    rw [Matrix.mulVec_mulVec, hJ, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hvKK : ∀ v : Fin k → ℝ, K *ᵥ (K *ᵥ v) = -v := fun v => by
    rw [Matrix.mulVec_mulVec, hK, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hvKJ : ∀ v : Fin k → ℝ, K *ᵥ (J *ᵥ v) = -(J *ᵥ (K *ᵥ v)) := fun v => by
    rw [Matrix.mulVec_mulVec, hKJ, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  have hvJJK : ∀ v : Fin k → ℝ, J *ᵥ (J *ᵥ (K *ᵥ v)) = -(K *ᵥ v) := fun v =>
    hvJJ (K *ᵥ v)
  have hvKJK : ∀ v : Fin k → ℝ, K *ᵥ (J *ᵥ (K *ᵥ v)) = J *ᵥ v := fun v => by
    rw [hvKJ, hvKK, Matrix.mulVec_neg, neg_neg]
  have hvJKJK : ∀ v : Fin k → ℝ, J *ᵥ (K *ᵥ (J *ᵥ (K *ᵥ v))) = -v := fun v => by
    rw [hvKJK, hvJJ]
  let : SMul (Quaternion ℝ) (Fin k → ℝ) := ⟨qSmul J K⟩
  let : Module (Quaternion ℝ) (Fin k → ℝ) :=
    { smul := qSmul J K
      one_smul := fun v => by
        change qSmul J K ⟨1, 0, 0, 0⟩ v = v
        simp [qSmul]
      mul_smul := fun p q v => by
        cases p with | mk a₁ a₂ a₃ a₄ =>
        cases q with | mk b₁ b₂ b₃ b₄ =>
        change qSmul J K (⟨a₁, a₂, a₃, a₄⟩ * ⟨b₁, b₂, b₃, b₄⟩) v =
          qSmul J K ⟨a₁, a₂, a₃, a₄⟩ (qSmul J K ⟨b₁, b₂, b₃, b₄⟩ v)
        rw [QuaternionAlgebra.mk_mul_mk]
        dsimp only [qSmul]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
        simp only [hvKJK, hvJJK, hvKJ, hvJJ, hvKK, Matrix.mulVec_neg]
        ext i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      smul_zero := fun p => by
        change qSmul J K p 0 = 0
        simp [qSmul, Matrix.mulVec_zero]
      smul_add := fun p u v => by
        change qSmul J K p (u + v) = qSmul J K p u + qSmul J K p v
        simp only [qSmul, Matrix.mulVec_add]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      add_smul := fun p q v => by
        cases p; cases q
        change qSmul J K (⟨_, _, _, _⟩ + ⟨_, _, _, _⟩) v =
          qSmul J K ⟨_, _, _, _⟩ v + qSmul J K ⟨_, _, _, _⟩ v
        dsimp only [qSmul]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change (_ + _) * _ + (_ + _) * _ + (_ + _) * _ + (_ + _) * _ = _
        ring
      zero_smul := fun v => by
        change qSmul J K 0 v = 0
        simp [qSmul] }
  let : IsScalarTower ℝ (Quaternion ℝ) (Fin k → ℝ) :=
    ⟨fun r p v => by
      cases p
      change qSmul J K (r • ⟨_, _, _, _⟩) v = r • qSmul J K ⟨_, _, _, _⟩ v
      dsimp only [qSmul]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change (r * _) * _ + (r * _) * _ + (r * _) * _ + (r * _) * _ = _
      ring⟩
  have : Module.Finite (Quaternion ℝ) (Fin k → ℝ) :=
    Module.Finite.of_restrictScalars_finite ℝ (Quaternion ℝ) (Fin k → ℝ)
  let B := Module.Free.chooseBasis (Quaternion ℝ) (Fin k → ℝ)
  let eQ : (Fin k → ℝ) ≃ₗ[Quaternion ℝ]
      (Module.Free.ChooseBasisIndex (Quaternion ℝ) (Fin k → ℝ) → Quaternion ℝ) := B.equivFun
  let eR : (Fin k → ℝ) ≃ₗ[ℝ]
      (Module.Free.ChooseBasisIndex (Quaternion ℝ) (Fin k → ℝ) → Quaternion ℝ) :=
    { toFun := eQ
      invFun := eQ.symm
      left_inv := eQ.left_inv
      right_inv := eQ.right_inv
      map_add' := eQ.map_add
      map_smul' := fun r u => by simp [← algebraMap_smul (Quaternion ℝ) r] }
  have hrank : Module.finrank ℝ (Fin k → ℝ) =
      Fintype.card (Module.Free.ChooseBasisIndex (Quaternion ℝ) (Fin k → ℝ)) *
        Module.finrank ℝ (Quaternion ℝ) := by
    rw [eR.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Module.finrank_fin_fun, finrank_quat] at hrank
  exact ⟨_, by linarith⟩

theorem six_has_no_two_anticommuting_turns (J K : Matrix (Fin 6) (Fin 6) ℝ)
    (hJ : J * J = -1) (hK : K * K = -1) (hJK : J * K = -(K * J)) : False := by
  have hdvd : 4 ∣ 6 := four_dvd_of_anticommuting_turns J K hJ hK hJK
  omega

end QuatModule

end Physics.SpaceTime.SixHasOne
