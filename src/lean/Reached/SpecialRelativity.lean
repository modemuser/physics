import Mathlib
import Physics.SpaceTime.Core
import Reached.QuantumMotionAndTunnelling
import Physics.Particles.SpinorAndDirac
import Physics.SpaceTime.WebBoostAndDwell
import Reached.Photon
import Physics.Particles.E10126AndE11E12GravityLine

/-!
# Special Relativity

**Records:** CRY-094, CRY-145, CRY-149, CRY-442
**Shows:**
- Proves the main results (so13_integer_skew_and_brackets, eta4_sq, eta4_T, eta4_det, eta4_eq_cast, eta4_conj_apply, eta4_right_apply, minkQuad_eq) on the module's objects.
**Does not show:**
- Split on 1 Dec 2026 (our standing permission, CRY-593): the part earned is CRY-599; what stays here is the leading term of the Lorentz defect (isolated only as a bound), a lower bound, and the full Lorentz group (only an x-boost is treated).
**Rests on:** none (mathematics only)
-/

namespace Reached.SpecialRelativity

open Matrix BigOperators Filter Topology Set
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core
open Reached.QuantumMotionAndTunnelling
open Physics.Particles.SpinorAndDirac
open Physics.SpaceTime.WebBoostAndDwell
open Physics.Particles.StandardModelBase
open Reached.Photon

/-! ## §1a `3+1D` `SO^+(1, 3)` Lorentz Group, Shared Light Cone, and Velocity Addition (`CRY-094`) -/

/-- `(3, 0, 1)` Minkowski metric `diag(-1, 1, 1, 1)` matching `E_{12}` `G_E8perpLor` and `etaLor`. -/
def eta4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Minkowski quadratic form `-v_0^2 + v_1^2 + v_2^2 + v_3^2` on `Fin 4 → ℝ`. -/
def minkQuad (v : Fin 4 → ℝ) : ℝ :=
  v ⬝ᵥ (eta4 *ᵥ v)

/-- Proper orthochronous `x`-boost with rapidity `η`. -/
noncomputable def boostX (η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh η, Real.sinh η, 0, 0;
     Real.sinh η, Real.cosh η, 0, 0;
     0,           0,           1, 0;
     0,           0,           0, 1]

/-- Proper orthochronous `y`-boost with rapidity `η`. -/
noncomputable def boostY (η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh η, 0, Real.sinh η, 0;
     0,           1, 0,           0;
     Real.sinh η, 0, Real.cosh η, 0;
     0,           0, 0,           1]

/-- Proper orthochronous `z`-boost with rapidity `η`. -/
noncomputable def boostZ (η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh η, 0, 0, Real.sinh η;
     0,           1, 0, 0;
     0,           0, 1, 0;
     Real.sinh η, 0, 0, Real.cosh η]

/-- Spatial rotation in the `(x, y)` plane by angle `θ`. -/
noncomputable def rotXY (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0,           0,            0;
     0, Real.cos θ, -Real.sin θ,   0;
     0, Real.sin θ,  Real.cos θ,   0;
     0, 0,           0,            1]

/-- Spatial rotation in the `(y, z)` plane by angle `θ`. -/
noncomputable def rotYZ (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0,           0;
     0, 1, 0,           0;
     0, 0, Real.cos θ, -Real.sin θ;
     0, 0, Real.sin θ,  Real.cos θ]

/-- Spatial rotation in the `(z, x)` plane by angle `θ`. -/
noncomputable def rotZX (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0,           0, 0;
     0, Real.cos θ,  0, Real.sin θ;
     0, 0,           1, 0;
     0, -Real.sin θ, 0, Real.cos θ]

/-- Predicate characterizing proper orthochronous Lorentz transformations `SO^+(1, 3)`. -/
def IsSOPlus13 (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Mᵀ * eta4 * M = eta4 ∧ M.det = 1 ∧ 1 ≤ M 0 0

/-- Minkowski inverse `η M^T η` of a Lorentz transformation. -/
def lorInv (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  eta4 * Mᵀ * eta4

/-- Relativistic collinear velocity addition `(u + v) / (1 + u * v)` (`c = 1`). -/
noncomputable def velAdd (u v : ℝ) : ℝ :=
  (u + v) / (1 + u * v)

/-- Integer rotation generators `J4_genZ` matching `Part1`'s `J_su2` (`-so13GenZ 5, so13GenZ 4, -so13GenZ 3`). -/
def J4_genZ : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![-so13GenZ 5, so13GenZ 4, -so13GenZ 3]

/-- Integer boost generators `K4_genZ` matching `Part1`'s `K_boost` (`so13GenZ 0, so13GenZ 1, so13GenZ 2`). -/
def K4_genZ : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![so13GenZ 0, so13GenZ 1, so13GenZ 2]

private lemma so13_integer_skew_and_brackets :
    (∀ p : Fin 6, (so13GenZ p)ᵀ * etaLorZ + etaLorZ * so13GenZ p = 0) ∧
    (∀ a b c : Fin 3, (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) →
      J4_genZ a * J4_genZ b - J4_genZ b * J4_genZ a = J4_genZ c ∧
      K4_genZ a * K4_genZ b - K4_genZ b * K4_genZ a = -J4_genZ c ∧
      J4_genZ a * K4_genZ b - K4_genZ b * J4_genZ a = K4_genZ c) ∧
    (∀ a : Fin 3, J4_genZ a * K4_genZ a - K4_genZ a * J4_genZ a = 0) := by
  decide +kernel

private lemma eta4_sq : eta4 * eta4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eta4]

private lemma eta4_T : eta4ᵀ = eta4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eta4]

private lemma eta4_det : eta4.det = -1 := by
  rw [det_fin_four]
  simp [eta4]

private lemma eta4_eq_cast : eta4 = etaLor.map (Rat.cast : ℚ → ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eta4, etaLor]

private lemma eta4_conj_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (Mᵀ * eta4 * M) i j =
      -M 0 i * M 0 j + M 1 i * M 1 j + M 2 i * M 2 j + M 3 i * M 3 j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, eta4, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp

private lemma eta4_right_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (M * eta4 * Mᵀ) i j =
      -M i 0 * M j 0 + M i 1 * M j 1 + M i 2 * M j 2 + M i 3 * M j 3 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, eta4, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp

private lemma minkQuad_eq (v : Fin 4 → ℝ) :
    minkQuad v = -(v 0 ^ 2) + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp only [minkQuad, dotProduct, Matrix.mulVec, eta4, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp; ring

private lemma minkQuad_invariant {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : Mᵀ * eta4 * M = eta4) (k : Fin 4 → ℝ) :
    minkQuad (M *ᵥ k) = minkQuad k := by
  unfold minkQuad
  calc (M *ᵥ k) ⬝ᵥ (eta4 *ᵥ (M *ᵥ k))
      = (k ᵥ* Mᵀ) ⬝ᵥ (eta4 *ᵥ (M *ᵥ k)) := by rw [Matrix.vecMul_transpose]
    _ = k ⬝ᵥ (Mᵀ *ᵥ (eta4 *ᵥ (M *ᵥ k))) := by rw [← Matrix.dotProduct_mulVec]
    _ = k ⬝ᵥ ((Mᵀ * eta4 * M) *ᵥ k) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = k ⬝ᵥ (eta4 *ᵥ k) := by rw [hM]

private lemma generators_soPlus13 (η θ : ℝ) :
    IsSOPlus13 (boostX η) ∧ IsSOPlus13 (boostY η) ∧ IsSOPlus13 (boostZ η) ∧
    IsSOPlus13 (rotXY θ) ∧ IsSOPlus13 (rotYZ θ) ∧ IsSOPlus13 (rotZX θ) := by
  have hcsh := Real.cosh_sq_sub_sinh_sq η
  have hcsn := Real.sin_sq_add_cos_sq θ
  have h1c := Real.one_le_cosh η
  refine ⟨⟨?_, ?_, by simp [boostX, h1c]⟩,
          ⟨?_, ?_, by simp [boostY, h1c]⟩,
          ⟨?_, ?_, by simp [boostZ, h1c]⟩,
          ⟨?_, ?_, by simp [rotXY]⟩,
          ⟨?_, ?_, by simp [rotYZ]⟩,
          ⟨?_, ?_, by simp [rotZX]⟩⟩
  · ext i j; rw [eta4_conj_apply]; fin_cases i <;> fin_cases j <;>
      simp [boostX, eta4] <;> nlinarith [hcsh]
  · rw [det_fin_four]; simp [boostX]; nlinarith [hcsh]
  · ext i j; rw [eta4_conj_apply]; fin_cases i <;> fin_cases j <;>
      simp [boostY, eta4] <;> nlinarith [hcsh]
  · rw [det_fin_four]; simp [boostY]; nlinarith [hcsh]
  · ext i j; rw [eta4_conj_apply]; fin_cases i <;> fin_cases j <;>
      simp [boostZ, eta4] <;> nlinarith [hcsh]
  · rw [det_fin_four]; simp [boostZ]; nlinarith [hcsh]
  · ext i j; rw [eta4_conj_apply]; fin_cases i <;> fin_cases j <;>
      simp [rotXY, eta4] <;> nlinarith [hcsn]
  · rw [det_fin_four]; simp [rotXY]; nlinarith [hcsn]
  · ext i j; rw [eta4_conj_apply]; fin_cases i <;> fin_cases j <;>
      simp [rotYZ, eta4] <;> nlinarith [hcsn]
  · rw [det_fin_four]; simp [rotYZ]; nlinarith [hcsn]
  · ext i j; rw [eta4_conj_apply]; fin_cases i <;> fin_cases j <;>
      simp [rotZX, eta4] <;> nlinarith [hcsn]
  · rw [det_fin_four]; simp [rotZX]; nlinarith [hcsn]

private lemma soPlus13_group_laws :
    IsSOPlus13 (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    (∀ M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ, IsSOPlus13 M₁ → IsSOPlus13 M₂ → IsSOPlus13 (M₁ * M₂)) ∧
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, IsSOPlus13 M →
      IsSOPlus13 (lorInv M) ∧ lorInv M * M = 1 ∧ M * lorInv M = 1) := by
  have h1 : IsSOPlus13 (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    refine ⟨by simp, by simp, by simp⟩
  have hinv_all : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, IsSOPlus13 M →
      IsSOPlus13 (lorInv M) ∧ lorInv M * M = 1 ∧ M * lorInv M = 1 ∧ M * eta4 * Mᵀ = eta4 := by
    intro M ⟨hmet, hdet, h00⟩
    have hL : lorInv M * M = 1 := by
      unfold lorInv
      calc eta4 * Mᵀ * eta4 * M = eta4 * (Mᵀ * eta4 * M) := by simp only [Matrix.mul_assoc]
        _ = eta4 * eta4 := by rw [hmet]
        _ = 1 := eta4_sq
    have hR : M * lorInv M = 1 := mul_eq_one_comm.mp hL
    have hright : M * eta4 * Mᵀ = eta4 := by
      calc M * eta4 * Mᵀ = (M * eta4 * Mᵀ) * (eta4 * eta4) := by rw [eta4_sq, Matrix.mul_one]
        _ = (M * (eta4 * Mᵀ * eta4)) * eta4 := by simp only [Matrix.mul_assoc]
        _ = (M * lorInv M) * eta4 := rfl
        _ = eta4 := by rw [hR, Matrix.one_mul]
    have hinv_met : (lorInv M)ᵀ * eta4 * (lorInv M) = eta4 := by
      have hT : (lorInv M)ᵀ = eta4 * M * eta4 := by
        simp [lorInv, Matrix.transpose_mul, eta4_T, Matrix.mul_assoc]
      rw [hT]
      calc (eta4 * M * eta4) * eta4 * (eta4 * Mᵀ * eta4)
          = eta4 * M * (eta4 * eta4) * eta4 * Mᵀ * eta4 := by simp only [Matrix.mul_assoc]
        _ = eta4 * (M * eta4 * Mᵀ) * eta4 := by
            rw [eta4_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = eta4 * eta4 * eta4 := by rw [hright]
        _ = eta4 := by rw [eta4_sq, Matrix.one_mul]
    have hinv_det : (lorInv M).det = 1 := by
      simp [lorInv, Matrix.det_mul, Matrix.det_transpose, eta4_det, hdet]
    have hinv_00 : 1 ≤ lorInv M 0 0 := by
      have h00_eq : lorInv M 0 0 = M 0 0 := by
        simp [lorInv, eta4, Matrix.mul_apply, Fin.sum_univ_four]
      linarith
    exact ⟨⟨hinv_met, hinv_det, hinv_00⟩, hL, hR, hright⟩
  have hmul : ∀ M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ, IsSOPlus13 M₁ → IsSOPlus13 M₂ → IsSOPlus13 (M₁ * M₂) := by
    intro M₁ M₂ hM₁ hM₂
    obtain ⟨hmet₁, hdet₁, h00₁⟩ := hM₁
    obtain ⟨hmet₂, hdet₂, h00₂⟩ := hM₂
    have hright₁ := (hinv_all M₁ ⟨hmet₁, hdet₁, h00₁⟩).2.2.2
    have hmet_prod : (M₁ * M₂)ᵀ * eta4 * (M₁ * M₂) = eta4 := by
      rw [Matrix.transpose_mul]
      calc M₂ᵀ * M₁ᵀ * eta4 * (M₁ * M₂)
          = M₂ᵀ * (M₁ᵀ * eta4 * M₁) * M₂ := by simp only [Matrix.mul_assoc]
        _ = M₂ᵀ * eta4 * M₂ := by rw [hmet₁]
        _ = eta4 := hmet₂
    have hdet_prod : (M₁ * M₂).det = 1 := by
      rw [Matrix.det_mul, hdet₁, hdet₂, mul_one]
    have hrow1 : M₁ 0 1 ^ 2 + M₁ 0 2 ^ 2 + M₁ 0 3 ^ 2 = M₁ 0 0 ^ 2 - 1 := by
      have h := congrFun (congrFun hright₁ 0) 0
      rw [eta4_right_apply] at h
      have he : eta4 0 0 = -1 := by simp [eta4]
      linarith
    have hcol2 : M₂ 1 0 ^ 2 + M₂ 2 0 ^ 2 + M₂ 3 0 ^ 2 = M₂ 0 0 ^ 2 - 1 := by
      have h := congrFun (congrFun hmet₂ 0) 0
      rw [eta4_conj_apply] at h
      have he : eta4 0 0 = -1 := by simp [eta4]
      linarith
    have hcs : (M₁ 0 1 * M₂ 1 0 + M₁ 0 2 * M₂ 2 0 + M₁ 0 3 * M₂ 3 0) ^ 2 ≤
        (M₁ 0 0 * M₂ 0 0 - 1) ^ 2 := by
      have h12 : (M₁ 0 1 * M₂ 1 0 + M₁ 0 2 * M₂ 2 0 + M₁ 0 3 * M₂ 3 0) ^ 2 ≤
          (M₁ 0 1 ^ 2 + M₁ 0 2 ^ 2 + M₁ 0 3 ^ 2) * (M₂ 1 0 ^ 2 + M₂ 2 0 ^ 2 + M₂ 3 0 ^ 2) := by
        nlinarith [sq_nonneg (M₁ 0 1 * M₂ 2 0 - M₁ 0 2 * M₂ 1 0),
                   sq_nonneg (M₁ 0 1 * M₂ 3 0 - M₁ 0 3 * M₂ 1 0),
                   sq_nonneg (M₁ 0 2 * M₂ 3 0 - M₁ 0 3 * M₂ 2 0)]
      have hdiff : (M₁ 0 0 ^ 2 - 1) * (M₂ 0 0 ^ 2 - 1) =
          (M₁ 0 0 * M₂ 0 0 - 1) ^ 2 - (M₁ 0 0 - M₂ 0 0) ^ 2 := by ring
      rw [hrow1, hcol2, hdiff] at h12
      nlinarith [sq_nonneg (M₁ 0 0 - M₂ 0 0)]
    have hnonneg : 0 ≤ M₁ 0 0 * M₂ 0 0 - 1 := by nlinarith
    have hneg_le : -(M₁ 0 0 * M₂ 0 0 - 1) ≤
        M₁ 0 1 * M₂ 1 0 + M₁ 0 2 * M₂ 2 0 + M₁ 0 3 * M₂ 3 0 := by
      by_contra hlt
      push_neg at hlt
      have hpos : 0 < (M₁ 0 0 * M₂ 0 0 - 1) - (M₁ 0 1 * M₂ 1 0 + M₁ 0 2 * M₂ 2 0 + M₁ 0 3 * M₂ 3 0) := by
        linarith
      nlinarith
    have h00_prod : 1 ≤ (M₁ * M₂) 0 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      linarith
    exact ⟨hmet_prod, hdet_prod, h00_prod⟩
  exact ⟨h1, hmul, fun M hM => let r := hinv_all M hM; ⟨r.1, r.2.1, r.2.2.1⟩⟩

private lemma generators_deriv_at_zero :
    (∀ i j : Fin 4, HasDerivAt (fun t => boostX t i j) ((K4_genZ 0 i j : ℤ) : ℝ) 0 ∧
      HasDerivAt (fun t => boostY t i j) ((K4_genZ 1 i j : ℤ) : ℝ) 0 ∧
      HasDerivAt (fun t => boostZ t i j) ((K4_genZ 2 i j : ℤ) : ℝ) 0 ∧
      HasDerivAt (fun t => rotYZ t i j) ((J4_genZ 0 i j : ℤ) : ℝ) 0 ∧
      HasDerivAt (fun t => rotZX t i j) ((J4_genZ 1 i j : ℤ) : ℝ) 0 ∧
      HasDerivAt (fun t => rotXY t i j) ((J4_genZ 2 i j : ℤ) : ℝ) 0) := by
  have hK0 : K4_genZ 0 = ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K4_genZ, so13GenZ, a3PairIdx, eMat4Z]
  have hK1 : K4_genZ 1 = ![![0, 0, 1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K4_genZ, so13GenZ, a3PairIdx, eMat4Z]
  have hK2 : K4_genZ 2 = ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K4_genZ, so13GenZ, a3PairIdx, eMat4Z]
  have hJ0 : J4_genZ 0 = ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J4_genZ, so13GenZ, a3PairIdx, eMat4Z]
  have hJ1 : J4_genZ 1 = ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, -1, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J4_genZ, so13GenZ, a3PairIdx, eMat4Z]
  have hJ2 : J4_genZ 2 = ![![0, 0, 0, 0], ![0, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J4_genZ, so13GenZ, a3PairIdx, eMat4Z]
  have hc : HasDerivAt Real.cosh 0 0 := by
    simpa [Real.sinh_zero] using (hasDerivAt_id (0 : ℝ)).cosh
  have hs : HasDerivAt Real.sinh 1 0 := by
    simpa [Real.cosh_zero] using (hasDerivAt_id (0 : ℝ)).sinh
  have hcos : HasDerivAt Real.cos 0 0 := by
    simpa [Real.sin_zero] using (hasDerivAt_id (0 : ℝ)).cos
  have hsin : HasDerivAt Real.sin 1 0 := by
    simpa [Real.cos_zero] using (hasDerivAt_id (0 : ℝ)).sin
  have hnsin : HasDerivAt (fun t => -Real.sin t) (-1) 0 := hsin.neg
  intro i j
  rw [hK0, hK1, hK2, hJ0, hJ1, hJ2]
  fin_cases i <;> fin_cases j <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [boostX, boostY, boostZ, rotYZ, rotZX, rotXY] <;>
    first | exact hc | exact hs | exact hcos | exact hsin | exact hnsin | exact hasDerivAt_const _ _

/-- **Theorem 1 (`Lorentz31D_SO13_Group_SharedLightCone_And_VelocityAddition`, `CRY-094` / `QUA-018`):**
1. Links `E_{12}` `G_E8perpLor` `(3, 0, 1)` signature, `so13Gen`, `Part1` `sl(2, ℂ)` `(J_su2, K_boost)`,
   and `1+1D` `E_{10}` `B_lorentz` / `B_lc` / `toMinkowski` directly to `4 x 4` `SO^+(1, 3)` generators.
2. Proves full `SO^+(1, 3)` group closure (identity, multiplication, `lorInv` inverse) and additive
   rapidity / angle composition.
3. Proves shared invariant light cone (`c = 1`): ALL `SO^+(1, 3)` transformations preserve `minkQuad`
   on BOTH massless `3D` photon dispersion (`3 * fccLead2 = kx^2 + ky^2 + kz^2` from `Photon.lean`)
   AND massive `3+1D` matter dispersion (`E^2 = |p|^2 + m^2`, linked to `DwellFlip_8D` `dispSq`).
4. Proves collinear relativistic velocity addition (`(-1, 1)` closure, `±1` invariance, `tanh (η₁ + η₂)`)
   and exact Doppler shift `exp η * ω = ω * √((1 + v) / (1 - v))`. -/
theorem Lorentz31D_SO13_Group_SharedLightCone_And_VelocityAddition :
    (((G_E8perpLor.submatrix (Fin.castLE (by omega) : Fin 1 → Fin 4) (Fin.castLE (by omega))).det = 2 ∧
      (G_E8perpLor.submatrix (Fin.castLE (by omega) : Fin 2 → Fin 4) (Fin.castLE (by omega))).det = 3 ∧
      (G_E8perpLor.submatrix (Fin.castLE (by omega) : Fin 3 → Fin 4) (Fin.castLE (by omega))).det = 4 ∧
      G_E8perpLor.det = -3) ∧
      eta4 = etaLor.map (Rat.cast : ℚ → ℝ) ∧ eta4.det = -1 ∧
      (∀ p : Fin 6, let G := (so13Gen p).map (Rat.cast : ℚ → ℝ); Gᵀ * eta4 + eta4 * G = 0) ∧
      (∀ i j : Fin 4, HasDerivAt (fun t => boostX t i j) ((K4_genZ 0 i j : ℤ) : ℝ) 0 ∧
        HasDerivAt (fun t => boostY t i j) ((K4_genZ 1 i j : ℤ) : ℝ) 0 ∧
        HasDerivAt (fun t => boostZ t i j) ((K4_genZ 2 i j : ℤ) : ℝ) 0 ∧
        HasDerivAt (fun t => rotYZ t i j) ((J4_genZ 0 i j : ℤ) : ℝ) 0 ∧
        HasDerivAt (fun t => rotZX t i j) ((J4_genZ 1 i j : ℤ) : ℝ) 0 ∧
        HasDerivAt (fun t => rotXY t i j) ((J4_genZ 2 i j : ℤ) : ℝ) 0) ∧
      (∀ a b c : Fin 3, (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) →
        (J4_genZ a * J4_genZ b - J4_genZ b * J4_genZ a = J4_genZ c ∧
         K4_genZ a * K4_genZ b - K4_genZ b * K4_genZ a = -J4_genZ c ∧
         J4_genZ a * K4_genZ b - K4_genZ b * J4_genZ a = K4_genZ c) ∧
        (J_su2 a * J_su2 b - J_su2 b * J_su2 a = J_su2 c ∧
         K_boost a * K_boost b - K_boost b * K_boost a = -J_su2 c ∧
         J_su2 a * K_boost b - K_boost b * J_su2 a = K_boost c)) ∧
      (∀ (η y z : ℝ) (p : ℝ × ℝ),
        let tx := toMinkowski p
        let tx' := toMinkowski (B_lc η p)
        boostX η *ᵥ ![tx.1, tx.2, y, z] = ![tx'.1, tx'.2, y, z])) ∧
    (IsSOPlus13 (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      (∀ η θ : ℝ, IsSOPlus13 (boostX η) ∧ IsSOPlus13 (boostY η) ∧ IsSOPlus13 (boostZ η) ∧
        IsSOPlus13 (rotXY θ) ∧ IsSOPlus13 (rotYZ θ) ∧ IsSOPlus13 (rotZX θ)) ∧
      (∀ η₁ η₂ θ₁ θ₂ : ℝ,
        boostX η₁ * boostX η₂ = boostX (η₁ + η₂) ∧
        boostY η₁ * boostY η₂ = boostY (η₁ + η₂) ∧
        boostZ η₁ * boostZ η₂ = boostZ (η₁ + η₂) ∧
        rotXY θ₁ * rotXY θ₂ = rotXY (θ₁ + θ₂) ∧
        rotYZ θ₁ * rotYZ θ₂ = rotYZ (θ₁ + θ₂) ∧
        rotZX θ₁ * rotZX θ₂ = rotZX (θ₁ + θ₂)) ∧
      (∀ M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ, IsSOPlus13 M₁ → IsSOPlus13 M₂ → IsSOPlus13 (M₁ * M₂)) ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ, IsSOPlus13 M →
        IsSOPlus13 (lorInv M) ∧ lorInv M * M = 1 ∧ M * lorInv M = 1)) ∧
    ((∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ * eta4 * M = eta4 → ∀ k : Fin 4 → ℝ,
        minkQuad (M *ᵥ k) = minkQuad k) ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ * eta4 * M = eta4 → ∀ kx ky kz : ℝ,
        let k_light : Fin 4 → ℝ := ![Real.sqrt (3 * fccLead2 kx ky kz), kx, ky, kz]
        minkQuad k_light = 0 ∧ minkQuad (M *ᵥ k_light) = 0 ∧
        (M *ᵥ k_light) 0 ^ 2 = (M *ᵥ k_light) 1 ^ 2 + (M *ᵥ k_light) 2 ^ 2 + (M *ᵥ k_light) 3 ^ 2) ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ * eta4 * M = eta4 → ∀ m px py pz : ℝ,
        let p_mass : Fin 4 → ℝ := ![Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2), px, py, pz]
        minkQuad p_mass = -(m ^ 2) ∧ minkQuad (M *ᵥ p_mass) = -(m ^ 2)) ∧
      (∀ m px : ℝ, Tendsto (fun ε : ℝ => dispSq (ε * px) (ε * m) / ε ^ 2) (𝓝[>] 0) (𝓝 (px ^ 2 + m ^ 2)))) ∧
    ((∀ u v : ℝ, |u| < 1 → |v| < 1 → |velAdd u v| < 1) ∧
      (∀ u : ℝ, |u| < 1 → velAdd u 1 = 1 ∧ velAdd u (-1) = -1) ∧
      (∀ η₁ η₂ : ℝ, Real.tanh (η₁ + η₂) = velAdd (Real.tanh η₁) (Real.tanh η₂)) ∧
      (∀ η ω : ℝ, 0 < ω →
        let v := Real.tanh η
        Real.exp η * ω = ω * Real.sqrt ((1 + v) / (1 - v)) ∧
        (boostX η *ᵥ ![ω, ω, 0, 0]) 0 = ω * Real.sqrt ((1 + v) / (1 - v)) ∧
        (boostX (-η) *ᵥ ![ω, ω, 0, 0]) 0 = ω * Real.sqrt ((1 - v) / (1 + v)))) := by
  have hG := E8_To_E13_CartanDet_Signature_And_GravityLineCuts.2.2.2.2.2.2.2.2.1
  have hSpin := E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac.2.2.2.2.2.1.2.1
  have hWeb := E10_Web_Boost_Rapidity_ProperTime_And_MassShell.2.1
  have hskew : ∀ p : Fin 6, let G := (so13Gen p).map (Rat.cast : ℚ → ℝ); Gᵀ * eta4 + eta4 * G = 0 := by
    intro p
    have hz := so13_integer_skew_and_brackets.1 p
    have hq : (so13Gen p).map (Rat.cast : ℚ → ℝ) = (so13GenZ p).map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [so13Gen]
    rw [hq, eta4_eq_cast]
    have hez : etaLor.map (Rat.cast : ℚ → ℝ) = etaLorZ.map (Int.cast : ℤ → ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [etaLor, etaLorZ]
    rw [hez]
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hz i) j)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.zero_apply, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_zero] at hij ⊢
    exact hij
  have hadd_b : ∀ η₁ η₂ θ₁ θ₂ : ℝ,
      boostX η₁ * boostX η₂ = boostX (η₁ + η₂) ∧
      boostY η₁ * boostY η₂ = boostY (η₁ + η₂) ∧
      boostZ η₁ * boostZ η₂ = boostZ (η₁ + η₂) ∧
      rotXY θ₁ * rotXY θ₂ = rotXY (θ₁ + θ₂) ∧
      rotYZ θ₁ * rotYZ θ₂ = rotYZ (θ₁ + θ₂) ∧
      rotZX θ₁ * rotZX θ₂ = rotZX (θ₁ + θ₂) := by
    intro η₁ η₂ θ₁ θ₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [boostX, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_add, Real.sinh_add] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [boostY, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_add, Real.sinh_add] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [boostZ, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_add, Real.sinh_add] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotXY, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_add, Real.sin_add] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotYZ, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_add, Real.sin_add] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotZX, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_add, Real.sin_add] <;> ring
  have hbx_web : ∀ (η y z : ℝ) (p : ℝ × ℝ),
      let tx := toMinkowski p
      let tx' := toMinkowski (B_lc η p)
      boostX η *ᵥ ![tx.1, tx.2, y, z] = ![tx'.1, tx'.2, y, z] := by
    intro η y z p
    have hw := hWeb η p
    dsimp only
    rw [hw]
    ext i; fin_cases i <;> simp [boostX, B_lorentz, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hdisp_lim : ∀ m px : ℝ,
      Tendsto (fun ε : ℝ => dispSq (ε * px) (ε * m) / ε ^ 2) (𝓝[>] 0) (𝓝 (px ^ 2 + m ^ 2)) := by
    intro m px
    have hsin_slope : ∀ a : ℝ, Tendsto (fun ε : ℝ => Real.sin (ε * a) / ε) (𝓝[>] 0) (𝓝 a) := by
      intro a
      have hd : HasDerivAt (fun ε : ℝ => Real.sin (ε * a)) a 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const a).sin
        simpa [zero_mul, Real.cos_zero] using h1
      have hs := hd.tendsto_slope_zero_right
      refine hs.congr fun ε => ?_
      simp [div_eq_inv_mul]
    have hcos_lim : ∀ a : ℝ, Tendsto (fun ε : ℝ => Real.cos (ε * a)) (𝓝[>] 0) (𝓝 1) := by
      intro a
      have hc : Continuous (fun ε : ℝ => Real.cos (ε * a)) := Real.continuous_cos.comp (continuous_id.mul continuous_const)
      simpa [zero_mul, Real.cos_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hcomb : Tendsto (fun ε : ℝ => (Real.sin (ε * px) / ε) ^ 2 +
        Real.cos (ε * px) ^ 2 * (Real.sin (ε * m) / ε) ^ 2) (𝓝[>] 0)
        (𝓝 (px ^ 2 + 1 ^ 2 * m ^ 2)) :=
      ((hsin_slope px).pow 2).add (((hcos_lim px).pow 2).mul ((hsin_slope m).pow 2))
    rw [one_pow, one_mul] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    unfold dispSq
    field_simp [hε.ne']
  have hvel : (∀ u v : ℝ, |u| < 1 → |v| < 1 → |velAdd u v| < 1) ∧
      (∀ u : ℝ, |u| < 1 → velAdd u 1 = 1 ∧ velAdd u (-1) = -1) ∧
      (∀ η₁ η₂ : ℝ, Real.tanh (η₁ + η₂) = velAdd (Real.tanh η₁) (Real.tanh η₂)) ∧
      (∀ η ω : ℝ, 0 < ω →
        let v := Real.tanh η
        Real.exp η * ω = ω * Real.sqrt ((1 + v) / (1 - v)) ∧
        (boostX η *ᵥ ![ω, ω, 0, 0]) 0 = ω * Real.sqrt ((1 + v) / (1 - v)) ∧
        (boostX (-η) *ᵥ ![ω, ω, 0, 0]) 0 = ω * Real.sqrt ((1 - v) / (1 + v))) := by
    refine ⟨fun u v hu hv => ?_, fun u hu => ?_, fun η₁ η₂ => ?_, fun η ω hω => ?_⟩
    · rw [abs_lt] at hu hv ⊢
      have hu2 : 0 < 1 - u ^ 2 := by nlinarith
      have hv2 : 0 < 1 - v ^ 2 := by nlinarith
      have hden : 0 < 1 + u * v := by nlinarith
      have hnum : (u + v) ^ 2 < (1 + u * v) ^ 2 := by
        have : (1 + u * v) ^ 2 - (u + v) ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) := by ring
        nlinarith [mul_pos hu2 hv2]
      have hsq : velAdd u v ^ 2 < 1 := by
        unfold velAdd; rw [div_pow, div_lt_one (sq_pos_of_pos hden)]; exact hnum
      constructor <;> nlinarith
    · rw [abs_lt] at hu
      have h1p : 1 + u ≠ 0 := by linarith
      have h1m : 1 - u ≠ 0 := by linarith
      refine ⟨by unfold velAdd; field_simp [h1p]; ring,
              by unfold velAdd; rw [show (1 + u * (-1) : ℝ) = 1 - u by ring]; field_simp [h1m]; ring⟩
    · unfold velAdd
      have hc1 : Real.cosh η₁ ≠ 0 := (Real.cosh_pos η₁).ne'
      have hc2 : Real.cosh η₂ ≠ 0 := (Real.cosh_pos η₂).ne'
      have hc12 : Real.cosh (η₁ + η₂) ≠ 0 := (Real.cosh_pos (η₁ + η₂)).ne'
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        Real.sinh_add, Real.cosh_add]
      have hden : 1 + Real.sinh η₁ / Real.cosh η₁ * (Real.sinh η₂ / Real.cosh η₂) ≠ 0 := by
        intro hz
        have hmul := congrArg (· * (Real.cosh η₁ * Real.cosh η₂)) hz
        field_simp [hc1, hc2] at hmul
        have hca := Real.cosh_add η₁ η₂
        have hc12_pos := Real.cosh_pos (η₁ + η₂)
        linarith
      field_simp [hc1, hc2, hc12, hden]
    · dsimp only
      have hpos_v : 0 < 1 + Real.tanh η ∧ 0 < 1 - Real.tanh η := by
        have ht := Real.abs_tanh_lt_one η
        rw [abs_lt] at ht
        exact ⟨by linarith, by linarith⟩
      have hrat_p : (1 + Real.tanh η) / (1 - Real.tanh η) = Real.exp η ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
        have he : Real.exp η ≠ 0 := (Real.exp_pos η).ne'
        have hp : Real.exp η + (Real.exp η)⁻¹ ≠ 0 := by positivity
        field_simp [he, hp]; ring
      have hrat_m : (1 - Real.tanh η) / (1 + Real.tanh η) = Real.exp (-η) ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
        have he : Real.exp η ≠ 0 := (Real.exp_pos η).ne'
        have hp : Real.exp η + (Real.exp η)⁻¹ ≠ 0 := by positivity
        field_simp [he, hp]; ring
      have hsq_p : Real.sqrt ((1 + Real.tanh η) / (1 - Real.tanh η)) = Real.exp η := by
        rw [hrat_p, Real.sqrt_sq (Real.exp_pos η).le]
      have hsq_m : Real.sqrt ((1 - Real.tanh η) / (1 + Real.tanh η)) = Real.exp (-η) := by
        rw [hrat_m, Real.sqrt_sq (Real.exp_pos (-η)).le]
      have hbx_p : (boostX η *ᵥ ![ω, ω, 0, 0]) 0 = Real.exp η * ω := by
        simp [boostX, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.cosh_eq, Real.sinh_eq]; ring
      have hbx_m : (boostX (-η) *ᵥ ![ω, ω, 0, 0]) 0 = Real.exp (-η) * ω := by
        simp [boostX, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.cosh_eq, Real.sinh_eq]; ring
      refine ⟨by rw [hsq_p]; ring, by rw [hbx_p, hsq_p]; ring, by rw [hbx_m, hsq_m]; ring⟩
  refine ⟨⟨hG, eta4_eq_cast, eta4_det, hskew, generators_deriv_at_zero, fun a b c hab =>
      ⟨so13_integer_skew_and_brackets.2.1 a b c hab, hSpin a b c hab⟩, hbx_web⟩,
    ⟨soPlus13_group_laws.1, generators_soPlus13, hadd_b, soPlus13_group_laws.2.1, soPlus13_group_laws.2.2⟩,
    ⟨fun M hM k => minkQuad_invariant hM k, fun M hM kx ky kz => ?_, fun M hM m px py pz => ?_, hdisp_lim⟩,
    hvel⟩
  · have hlead : 3 * fccLead2 kx ky kz = kx ^ 2 + ky ^ 2 + kz ^ 2 := by
      unfold fccLead2; ring
    have hnn : 0 ≤ 3 * fccLead2 kx ky kz := by rw [hlead]; positivity
    have hq0 : minkQuad ![Real.sqrt (3 * fccLead2 kx ky kz), kx, ky, kz] = 0 := by
      rw [minkQuad_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [Real.sq_sqrt hnn, hlead]
      ring
    have hqm : minkQuad (M *ᵥ ![Real.sqrt (3 * fccLead2 kx ky kz), kx, ky, kz]) = 0 := by
      rw [minkQuad_invariant hM, hq0]
    have hq_eq : (M *ᵥ ![Real.sqrt (3 * fccLead2 kx ky kz), kx, ky, kz]) 0 ^ 2 =
        (M *ᵥ ![Real.sqrt (3 * fccLead2 kx ky kz), kx, ky, kz]) 1 ^ 2 +
        (M *ᵥ ![Real.sqrt (3 * fccLead2 kx ky kz), kx, ky, kz]) 2 ^ 2 +
        (M *ᵥ ![Real.sqrt (3 * fccLead2 kx ky kz), kx, ky, kz]) 3 ^ 2 := by
      rw [minkQuad_eq] at hqm; linarith
    exact ⟨hq0, hqm, hq_eq⟩
  · have hnn : 0 ≤ m ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 := by positivity
    have hq0 : minkQuad ![Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2), px, py, pz] = -(m ^ 2) := by
      rw [minkQuad_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [Real.sq_sqrt hnn]
      ring
    exact ⟨hq0, by rw [minkQuad_invariant hM, hq0]⟩


/-! ## §1b Time Dilation from Light Clock, Moving `DwellFlip_8D` Walk, Length Contraction, and Twin Paradox (`CRY-149`) -/

/-- Lorentz factor `γ(v) = 1 / √(1 - v^2)` (`c = 1`). -/
noncomputable def gamma (v : ℝ) : ℝ :=
  1 / Real.sqrt (1 - v ^ 2)

/-- Clean-crystal `DwellFlip_8D` walk energy angle `E(μ, k) = arccos(cos μ * cos k)`. -/
noncomputable def E_lat (μ k : ℝ) : ℝ :=
  Real.arccos (Real.cos μ * Real.cos k)

/-- Lattice walk group velocity `∂E_lat/∂k = cos μ * sin k / √(dispSq k μ)`. -/
noncomputable def v_g_lat (μ k : ℝ) : ℝ :=
  Real.cos μ * Real.sin k / Real.sqrt (dispSq k μ)

/-- Lattice walk internal rest-mass clock rate `∂E_lat/∂μ = sin μ * cos k / √(dispSq k μ)`. -/
noncomputable def tickRate_lat (μ k : ℝ) : ℝ :=
  Real.sin μ * Real.cos k / Real.sqrt (dispSq k μ)

private lemma one_sub_cos_mul_cos_sq_eq (μ k : ℝ) :
    1 - (Real.cos μ * Real.cos k) ^ 2 = dispSq k μ := by
  unfold dispSq
  nlinarith [Real.sin_sq_add_cos_sq μ, Real.sin_sq_add_cos_sq k]

private lemma dispSq_pos_of_mem {μ k : ℝ} (hμ0 : 0 < μ) (hμπ : μ < Real.pi / 2)
    (hk0 : 0 ≤ k) (hkπ : k < Real.pi / 2) :
    0 < dispSq k μ := by
  have hcm : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hμπ⟩
  have hck : 0 < Real.cos k := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hkπ⟩
  have hsm : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ0 (by linarith [Real.pi_pos])
  unfold dispSq
  have : 0 < (Real.cos k * Real.sin μ) ^ 2 := sq_pos_of_pos (mul_pos hck hsm)
  linarith [sq_nonneg (Real.sin k)]

private lemma E_lat_derivs {μ k : ℝ} (hμ0 : 0 < μ) (hμπ : μ < Real.pi / 2)
    (hk0 : 0 ≤ k) (hkπ : k < Real.pi / 2) :
    HasDerivAt (fun x => E_lat μ x) (v_g_lat μ k) k ∧
    HasDerivAt (fun x => E_lat x k) (tickRate_lat μ k) μ := by
  have hcm_pos : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hμπ⟩
  have hcm_lt : Real.cos μ < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hμ0
  have hck_pos : 0 < Real.cos k := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hkπ⟩
  have hck_le : Real.cos k ≤ 1 := Real.cos_le_one k
  have hprod_pos : 0 < Real.cos μ * Real.cos k := mul_pos hcm_pos hck_pos
  have hprod_lt : Real.cos μ * Real.cos k < 1 := by nlinarith
  have hne_m1 : Real.cos μ * Real.cos k ≠ -1 := by linarith
  have hne_p1 : Real.cos μ * Real.cos k ≠ 1 := hprod_lt.ne
  have harc := Real.hasDerivAt_arccos hne_m1 hne_p1
  have hk_in : HasDerivAt (fun x => Real.cos μ * Real.cos x) (Real.cos μ * (-Real.sin k * 1)) k :=
    ((hasDerivAt_id k).cos).const_mul (Real.cos μ)
  have hμ_in : HasDerivAt (fun x => Real.cos x * Real.cos k) (-Real.sin μ * 1 * Real.cos k) μ :=
    ((hasDerivAt_id μ).cos).mul_const (Real.cos k)
  have hdk : HasDerivAt (fun x => E_lat μ x) (v_g_lat μ k) k := by
    have hcomp := harc.comp k hk_in
    change HasDerivAt (fun x => E_lat μ x) _ k at hcomp
    rw [one_sub_cos_mul_cos_sq_eq] at hcomp
    convert hcomp using 1
    unfold v_g_lat; ring
  have hdμ : HasDerivAt (fun x => E_lat x k) (tickRate_lat μ k) μ := by
    have hcomp := harc.comp μ hμ_in
    change HasDerivAt (fun x => E_lat x k) _ μ at hcomp
    rw [one_sub_cos_mul_cos_sq_eq] at hcomp
    convert hcomp using 1
    unfold tickRate_lat; ring
  exact ⟨hdk, hdμ⟩

/-- **Theorem 2 (`TimeDilation_LightClock_MovingWalk_LengthContraction_And_TwinParadox`, `CRY-149` / `EIN-125`):**
1. Transverse light-clock derivation: diagonal photon path uniquely forces `Δt = γ(v) * Δτ > Δτ`.
2. Clean-crystal `DwellFlip_8D` internal clock slowing: for `cos E = cos μ * cos k`, moving at `0 < k < π/2`
   strictly slows `tickRate_lat = dE/dμ` (`0 < tickRate_lat < 1`), obeys `tickRate_lat = cos k * √(1 - v_g^2)`,
   and converges under continuum scaling `(k, μ) = (ε p, ε m)` (`ε -> 0+`) to `v_g -> v = p / √(m^2 + p^2)`
   and `tickRate_lat -> √(1 - v^2) = 1 / γ(v)`.
3. Exact relativistic length contraction (`L_moving = L_0 / γ(v) < L_0`, derived both from `γ(v)` and from
   simultaneous `boostX` rod endpoints at `Δt' = 0`) and strict twin paradox proper-time inequality. -/
theorem TimeDilation_LightClock_MovingWalk_LengthContraction_And_TwinParadox :
    ((∀ v : ℝ, |v| < 1 → 1 ≤ gamma v ∧ (0 < |v| → 1 < gamma v)) ∧
      (∀ L v Δt : ℝ, 0 < L → |v| < 1 → 0 < Δt →
        let Δτ := 2 * L
        (Real.sqrt (L ^ 2 + (v * Δt / 2) ^ 2) = Δt / 2 ↔ Δt = gamma v * Δτ) ∧
        (0 < |v| → Δτ < gamma v * Δτ))) ∧
    ((∀ μ k : ℝ, 0 < μ → μ < Real.pi / 2 → 0 ≤ k → k < Real.pi / 2 →
        E_lat μ 0 = μ ∧ tickRate_lat μ 0 = 1 ∧ v_g_lat μ 0 = 0 ∧
        HasDerivAt (fun x => E_lat μ x) (v_g_lat μ k) k ∧
        HasDerivAt (fun x => E_lat x k) (tickRate_lat μ k) μ ∧
        tickRate_lat μ k = Real.cos k * Real.sqrt (1 - v_g_lat μ k ^ 2) ∧
        (0 < k → 0 < tickRate_lat μ k ∧ tickRate_lat μ k < 1)) ∧
      (∀ m p : ℝ, 0 < m →
        let v := p / Real.sqrt (m ^ 2 + p ^ 2)
        Tendsto (fun ε : ℝ => v_g_lat (ε * m) (ε * p)) (𝓝[>] 0) (𝓝 v) ∧
        Tendsto (fun ε : ℝ => tickRate_lat (ε * m) (ε * p)) (𝓝[>] 0) (𝓝 (m / Real.sqrt (m ^ 2 + p ^ 2))) ∧
        |v| < 1 ∧ m / Real.sqrt (m ^ 2 + p ^ 2) = Real.sqrt (1 - v ^ 2) ∧
        Real.sqrt (1 - v ^ 2) = 1 / gamma v)) ∧
    ((∀ L₀ v : ℝ, 0 < L₀ → |v| < 1 →
        L₀ / gamma v = L₀ * Real.sqrt (1 - v ^ 2) ∧
        (0 < |v| → L₀ / gamma v < L₀)) ∧
      (∀ η L₀ : ℝ,
        let Δt := Real.sinh η / Real.cosh η * L₀
        (boostX (-η) *ᵥ ![Δt, L₀, 0, 0]) 0 = 0 ∧
        (boostX (-η) *ᵥ ![Δt, L₀, 0, 0]) 1 = L₀ / gamma (Real.tanh η)) ∧
      (∀ T v : ℝ, 0 < T → 0 < |v| → |v| < 1 →
        (T / 2) * Real.sqrt (1 - v ^ 2) + (T / 2) * Real.sqrt (1 - (-v) ^ 2) =
          T * Real.sqrt (1 - v ^ 2) ∧
        T * Real.sqrt (1 - v ^ 2) < T)) := by
  have hgam : ∀ v : ℝ, |v| < 1 → 1 ≤ gamma v ∧ (0 < |v| → 1 < gamma v) := by
    intro v hv
    have hv2 : v ^ 2 < 1 := by rw [abs_lt] at hv; nlinarith
    have hpos : 0 < 1 - v ^ 2 := by linarith
    have hsq_le : Real.sqrt (1 - v ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg v])).trans_eq Real.sqrt_one
    have hs_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr hpos
    refine ⟨(one_le_div hs_pos).mpr hsq_le, fun hnz => ?_⟩
    have hv2_pos : 0 < v ^ 2 := sq_pos_iff.mpr (abs_pos.mp hnz)
    have hsq_lt : Real.sqrt (1 - v ^ 2) < 1 :=
      (Real.sqrt_lt_sqrt hpos.le (by linarith)).trans_eq Real.sqrt_one
    exact (one_lt_div hs_pos).mpr hsq_lt
  have hlc : ∀ L v Δt : ℝ, 0 < L → |v| < 1 → 0 < Δt →
      let Δτ := 2 * L
      (Real.sqrt (L ^ 2 + (v * Δt / 2) ^ 2) = Δt / 2 ↔ Δt = gamma v * Δτ) ∧
      (0 < |v| → Δτ < gamma v * Δτ) := by
    intro L v Δt hL hv hΔt Δτ
    have hv2 : v ^ 2 < 1 := by rw [abs_lt] at hv; nlinarith
    have hpos : 0 < 1 - v ^ 2 := by linarith
    have hs_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr hpos
    constructor
    · constructor
      · intro hsq
        have hsq2 := congrArg (· ^ 2) hsq
        rw [Real.sq_sqrt (by positivity)] at hsq2
        have hmul : (1 - v ^ 2) * Δt ^ 2 = (2 * L) ^ 2 := by linarith
        have hgam_eq : Δt ^ 2 = (gamma v * (2 * L)) ^ 2 := by
          unfold gamma
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hpos.le]
          field_simp [hpos.ne']; linarith
        have hg_pos : 0 < gamma v * (2 * L) := by unfold gamma; positivity
        nlinarith
      · intro hdt
        rw [hdt]
        have harg : L ^ 2 + (v * (gamma v * Δτ) / 2) ^ 2 = (gamma v * Δτ / 2) ^ 2 := by
          unfold gamma
          have hsq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt hpos.le
          dsimp only [Δτ]
          field_simp [hs_pos.ne']
          rw [hsq]; ring
        rw [harg, Real.sqrt_sq]
        have : 0 < gamma v := by unfold gamma; positivity
        dsimp only [Δτ]; positivity
    · intro hnz
      have hg1 : 1 < gamma v := (hgam v hv).2 hnz
      dsimp only [Δτ]
      nlinarith
  have hwalk_pt : ∀ μ k : ℝ, 0 < μ → μ < Real.pi / 2 → 0 ≤ k → k < Real.pi / 2 →
      E_lat μ 0 = μ ∧ tickRate_lat μ 0 = 1 ∧ v_g_lat μ 0 = 0 ∧
      HasDerivAt (fun x => E_lat μ x) (v_g_lat μ k) k ∧
      HasDerivAt (fun x => E_lat x k) (tickRate_lat μ k) μ ∧
      tickRate_lat μ k = Real.cos k * Real.sqrt (1 - v_g_lat μ k ^ 2) ∧
      (0 < k → 0 < tickRate_lat μ k ∧ tickRate_lat μ k < 1) := by
    intro μ k hμ0 hμπ hk0 hkπ
    have hsm : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ0 (by linarith [Real.pi_pos])
    have hck : 0 < Real.cos k := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hkπ⟩
    have hd_pos : 0 < dispSq k μ := dispSq_pos_of_mem hμ0 hμπ hk0 hkπ
    have hE0 : E_lat μ 0 = μ := by
      unfold E_lat
      rw [Real.cos_zero, mul_one, Real.arccos_cos hμ0.le (by linarith [Real.pi_pos])]
    have htr0 : tickRate_lat μ 0 = 1 := by
      unfold tickRate_lat dispSq
      rw [Real.sin_zero, Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, one_mul, mul_one,
        Real.sqrt_sq hsm.le, div_self hsm.ne']
    have hvg0 : v_g_lat μ 0 = 0 := by
      unfold v_g_lat; simp [Real.sin_zero]
    have hder := E_lat_derivs hμ0 hμπ hk0 hkπ
    have hrel : tickRate_lat μ k = Real.cos k * Real.sqrt (1 - v_g_lat μ k ^ 2) := by
      have hnum : dispSq k μ - (Real.cos μ * Real.sin k) ^ 2 = Real.sin μ ^ 2 := by
        unfold dispSq; nlinarith [Real.sin_sq_add_cos_sq μ, Real.sin_sq_add_cos_sq k]
      have h1v : 1 - v_g_lat μ k ^ 2 = Real.sin μ ^ 2 / dispSq k μ := by
        unfold v_g_lat
        rw [div_pow, Real.sq_sqrt hd_pos.le, one_sub_div hd_pos.ne', hnum]
      rw [h1v, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsm.le]
      unfold tickRate_lat; ring
    refine ⟨hE0, htr0, hvg0, hder.1, hder.2, hrel, fun hk_pos => ?_⟩
    have hsk : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk_pos (by linarith [Real.pi_pos])
    have hnum_lt : (Real.sin μ * Real.cos k) ^ 2 < dispSq k μ := by
      unfold dispSq
      have : 0 < Real.sin k ^ 2 := sq_pos_of_pos hsk
      linarith
    have hrt_pos : 0 < tickRate_lat μ k := by unfold tickRate_lat; positivity
    have hrt_lt : tickRate_lat μ k < 1 := by
      unfold tickRate_lat
      rw [div_lt_one (Real.sqrt_pos.mpr hd_pos)]
      rw [← Real.sqrt_sq (mul_pos hsm hck).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hnum_lt
    exact ⟨hrt_pos, hrt_lt⟩
  have hwalk_lim : ∀ m p : ℝ, 0 < m →
      let v := p / Real.sqrt (m ^ 2 + p ^ 2)
      Tendsto (fun ε : ℝ => v_g_lat (ε * m) (ε * p)) (𝓝[>] 0) (𝓝 v) ∧
      Tendsto (fun ε : ℝ => tickRate_lat (ε * m) (ε * p)) (𝓝[>] 0) (𝓝 (m / Real.sqrt (m ^ 2 + p ^ 2))) ∧
      |v| < 1 ∧ m / Real.sqrt (m ^ 2 + p ^ 2) = Real.sqrt (1 - v ^ 2) ∧
      Real.sqrt (1 - v ^ 2) = 1 / gamma v := by
    intro m p hm v
    have hmp_pos : 0 < m ^ 2 + p ^ 2 := by positivity
    have hrt_pos : 0 < Real.sqrt (m ^ 2 + p ^ 2) := Real.sqrt_pos.mpr hmp_pos
    have hsin_slope : ∀ a : ℝ, Tendsto (fun ε : ℝ => Real.sin (ε * a) / ε) (𝓝[>] 0) (𝓝 a) := by
      intro a
      have hd : HasDerivAt (fun ε : ℝ => Real.sin (ε * a)) a 0 := by
        simpa [zero_mul, Real.cos_zero] using ((hasDerivAt_id (0 : ℝ)).mul_const a).sin
      refine hd.tendsto_slope_zero_right.congr fun ε => by simp [div_eq_inv_mul]
    have hcos_lim : ∀ a : ℝ, Tendsto (fun ε : ℝ => Real.cos (ε * a)) (𝓝[>] 0) (𝓝 1) := fun a => by
      have hc : Continuous (fun ε : ℝ => Real.cos (ε * a)) := Real.continuous_cos.comp (continuous_id.mul continuous_const)
      simpa [zero_mul, Real.cos_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hden_sq : Tendsto (fun ε : ℝ => dispSq (ε * p) (ε * m) / ε ^ 2) (𝓝[>] 0) (𝓝 (m ^ 2 + p ^ 2)) := by
      have h1 := (((hsin_slope p).pow 2).add (((hcos_lim p).pow 2).mul ((hsin_slope m).pow 2)))
      rw [one_pow, one_mul, add_comm] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      unfold dispSq; field_simp [hε.ne']
    have hden_rt : Tendsto (fun ε : ℝ => Real.sqrt (dispSq (ε * p) (ε * m) / ε ^ 2)) (𝓝[>] 0)
        (𝓝 (Real.sqrt (m ^ 2 + p ^ 2))) := hden_sq.sqrt
    have hvg_lim : Tendsto (fun ε : ℝ => v_g_lat (ε * m) (ε * p)) (𝓝[>] 0) (𝓝 v) := by
      have hdiv := (((hcos_lim m).mul (hsin_slope p)).div hden_rt hrt_pos.ne')
      rw [one_mul] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [Pi.div_apply]
      unfold v_g_lat
      have hnn : 0 ≤ dispSq (ε * p) (ε * m) := by unfold dispSq; positivity
      rw [Real.sqrt_div hnn, Real.sqrt_sq hε.le]
      field_simp [hε.ne']
    have htr_lim : Tendsto (fun ε : ℝ => tickRate_lat (ε * m) (ε * p)) (𝓝[>] 0)
        (𝓝 (m / Real.sqrt (m ^ 2 + p ^ 2))) := by
      have hdiv := (((hsin_slope m).mul (hcos_lim p)).div hden_rt hrt_pos.ne')
      rw [mul_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [Pi.div_apply]
      unfold tickRate_lat
      have hnn : 0 ≤ dispSq (ε * p) (ε * m) := by unfold dispSq; positivity
      rw [Real.sqrt_div hnn, Real.sqrt_sq hε.le]
      field_simp [hε.ne']
    have hv_lt : |v| < 1 := by
      have hv2 : v ^ 2 < 1 := by
        dsimp only [v]
        rw [div_pow, Real.sq_sqrt hmp_pos.le, div_lt_one hmp_pos]
        nlinarith [sq_pos_of_pos hm]
      rw [abs_lt]; constructor <;> nlinarith
    have h1v2 : 1 - v ^ 2 = m ^ 2 / (m ^ 2 + p ^ 2) := by
      dsimp only [v]
      rw [div_pow, Real.sq_sqrt hmp_pos.le]
      field_simp [hmp_pos.ne']; ring
    have hrt_eq : m / Real.sqrt (m ^ 2 + p ^ 2) = Real.sqrt (1 - v ^ 2) := by
      rw [h1v2, Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm.le]
    have hgam_eq : Real.sqrt (1 - v ^ 2) = 1 / gamma v := by
      unfold gamma; rw [one_div_one_div]
    exact ⟨hvg_lim, htr_lim, hv_lt, hrt_eq, hgam_eq⟩
  refine ⟨⟨hgam, hlc⟩, ⟨hwalk_pt, hwalk_lim⟩, ⟨fun L₀ v hL₀ hv => ?_, fun η L₀ => ?_, fun T v hT hnz hv => ?_⟩⟩
  · have hv2 : v ^ 2 < 1 := by rw [abs_lt] at hv; nlinarith
    have hpos : 0 < 1 - v ^ 2 := by linarith
    have hs_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr hpos
    have hL_eq : L₀ / gamma v = L₀ * Real.sqrt (1 - v ^ 2) := by
      unfold gamma; rw [div_eq_mul_inv, one_div, inv_inv]
    refine ⟨hL_eq, fun hnz => ?_⟩
    have hg1 : 1 < gamma v := (hgam v hv).2 hnz
    exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  · have hc_pos : 0 < Real.cosh η := Real.cosh_pos η
    have hc_sq : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
    have hth : 1 - Real.tanh η ^ 2 = 1 / Real.cosh η ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (sq_pos_of_pos hc_pos).ne', hc_sq]
    have hgam_tanh : gamma (Real.tanh η) = Real.cosh η := by
      unfold gamma
      rw [hth, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hc_pos.le, one_div_one_div]
    refine ⟨?_, ?_⟩
    · simp [boostX, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      field_simp [hc_pos.ne']; ring
    · simp [boostX, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hgam_tanh]
      field_simp [hc_pos.ne']
      linear_combination L₀ * hc_sq
  · have hv2 : v ^ 2 < 1 := by rw [abs_lt] at hv; nlinarith
    have hpos : 0 < 1 - v ^ 2 := by linarith
    have hv2_pos : 0 < v ^ 2 := sq_pos_iff.mpr (abs_pos.mp hnz)
    have hsq_lt : Real.sqrt (1 - v ^ 2) < 1 :=
      (Real.sqrt_lt_sqrt hpos.le (by linarith)).trans_eq Real.sqrt_one
    refine ⟨by rw [show (-v) ^ 2 = v ^ 2 by ring]; ring, by nlinarith⟩


/-! ## §1c Mass-Energy Equivalence `E = mc^2`, `DwellFlip` Continuum Limit, and Two-Photon Invariant Mass (`CRY-145`) -/

/-- `3+1D` relativistic dispersion energy `E(p) = √(m^2 c^4 + |p|^2 c^2)`. -/
noncomputable def E_rel (m c : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (m ^ 2 * c ^ 4 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) * c ^ 2)

/-- `x`-momentum slice `p_x ↦ E_rel m c ![p_x, p_y, p_z]`. -/
noncomputable def E_rel_x (m c py pz px : ℝ) : ℝ :=
  E_rel m c ![px, py, pz]

/-- Effective inertial mass `m_inert = sin μ / cos^2 μ = tan μ / cos μ` from `Part2` `Hsin_8d`. -/
noncomputable def m_inert_Hsin (μ : ℝ) : ℝ :=
  Real.sin μ / Real.cos μ ^ 2

/-- Effective dispersion speed `c_eff = cos μ` from `Part2` `dispSq`. -/
noncomputable def c_eff_Hsin (μ : ℝ) : ℝ :=
  Real.cos μ

/-- **Theorem 3 (`MassEnergyEquivalence_Emc2_ContinuumWalkLimit_And_KineticExpansion`, `CRY-145` / `EIN-112`):**
1. For `3+1D` `E_rel m c p = √(m^2 c^4 + |p|^2 c^2)` (`m > 0, c > 0`): exact rest energy `E_rel m c 0 = m c^2`,
   group velocity `dE_rel/dp_x = p_x c^2 / E_rel` (`|v| < c`), exact second derivative `d^2 E_rel/dp_x^2 |_{p=0} = 1 / m`,
   so `E_0 / (m_inert c^2) = 1` IDENTICALLY, exact boosted energy `E = γ(v/c) m c^2`, and kinetic expansion
   `0 < E_rel - m c^2 < p_x^2 / (2m)` with `(E_rel - m c^2) / (p_x^2 / (2m)) -> 1` as `p_x -> 0`.
2. Direct closure of Audit AZ's `Part2` `DwellFlip_8D` `cos^2 μ` obstruction:
   at finite `0 < μ < π/2`, `Part2`'s `E_s(0) / m_inert_Hsin = cos^2 μ < 1`, whereas `cos^2 μ -> 1` as `μ -> 0`;
   moreover, for the exact walk angle `E_lat μ k = arccos(cos μ cos k)`, `E_lat μ 0 = μ`,
   `HasDerivAt (v_g_lat μ) (cos μ / sin μ) 0` (inertial mass `tan μ`), and BOTH `E_lat μ 0 / tan μ -> 1`
   and `E_lat μ 0 / (m_inert_Hsin μ * (c_eff_Hsin μ)^2) -> 1` as `μ -> 0+`.
3. Two-photon annihilation: two massless photons (`p₁ = (E_γ, E_γ, 0, 0)`, `p₂ = (E_γ, -E_γ, 0, 0)`)
   satisfy `minkQuad p₁ = minkQuad p₂ = 0` and invariant center-of-mass mass `√(-minkQuad(p₁ + p₂)) = 2 E_γ`. -/
theorem MassEnergyEquivalence_Emc2_ContinuumWalkLimit_And_KineticExpansion :
    (∀ m c : ℝ, 0 < m → 0 < c →
      E_rel m c 0 = m * c ^ 2 ∧
      (∀ px py pz : ℝ,
        HasDerivAt (E_rel_x m c py pz) (px * c ^ 2 / E_rel m c ![px, py, pz]) px ∧
        |px * c ^ 2 / E_rel m c ![px, py, pz]| < c) ∧
      HasDerivAt (fun px => px * c ^ 2 / E_rel_x m c 0 0 px) (1 / m) 0 ∧
      E_rel m c 0 / (m * c ^ 2) = 1 ∧
      (∀ v : ℝ, |v| < c →
        let p := m * v / Real.sqrt (1 - (v / c) ^ 2)
        E_rel m c ![p, 0, 0] = gamma (v / c) * (m * c ^ 2)) ∧
      (∀ px : ℝ, px ≠ 0 →
        0 < E_rel_x m c 0 0 px - m * c ^ 2 ∧
        E_rel_x m c 0 0 px - m * c ^ 2 < px ^ 2 / (2 * m)) ∧
      Tendsto (fun px : ℝ => (E_rel_x m c 0 0 px - m * c ^ 2) / (px ^ 2 / (2 * m))) (𝓝[≠] 0) (𝓝 1)) ∧
    ((∀ μ : ℝ, 0 < μ → μ < Real.pi / 2 →
        m_inert_Hsin μ = Real.tan μ / Real.cos μ ∧
        Real.sin μ / (m_inert_Hsin μ * 1 ^ 2) = Real.cos μ ^ 2 ∧ Real.cos μ ^ 2 < 1 ∧
        E_lat μ 0 = μ ∧
        HasDerivAt (v_g_lat μ) (Real.cos μ / Real.sin μ) 0 ∧
        Real.cos μ / Real.sin μ = 1 / Real.tan μ ∧
        E_lat μ 0 / (m_inert_Hsin μ * c_eff_Hsin μ ^ 2) = μ / Real.sin μ) ∧
      Tendsto (fun μ : ℝ => Real.cos μ ^ 2) (𝓝 0) (𝓝 1) ∧
      Tendsto (fun μ : ℝ => E_lat μ 0 / Real.tan μ) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun μ : ℝ => E_lat μ 0 / (m_inert_Hsin μ * c_eff_Hsin μ ^ 2)) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ E_gamma : ℝ, 0 < E_gamma →
      let p1 : Fin 4 → ℝ := ![E_gamma, E_gamma, 0, 0]
      let p2 : Fin 4 → ℝ := ![E_gamma, -E_gamma, 0, 0]
      let Ptot : Fin 4 → ℝ := p1 + p2
      minkQuad p1 = 0 ∧ minkQuad p2 = 0 ∧
      minkQuad Ptot = -((2 * E_gamma) ^ 2) ∧
      Real.sqrt (-minkQuad Ptot) = p1 0 + p2 0) := by
  have hrel : ∀ m c : ℝ, 0 < m → 0 < c →
      E_rel m c 0 = m * c ^ 2 ∧
      (∀ px py pz : ℝ,
        HasDerivAt (E_rel_x m c py pz) (px * c ^ 2 / E_rel m c ![px, py, pz]) px ∧
        |px * c ^ 2 / E_rel m c ![px, py, pz]| < c) ∧
      HasDerivAt (fun px => px * c ^ 2 / E_rel_x m c 0 0 px) (1 / m) 0 ∧
      E_rel m c 0 / (m * c ^ 2) = 1 ∧
      (∀ v : ℝ, |v| < c →
        let p := m * v / Real.sqrt (1 - (v / c) ^ 2)
        E_rel m c ![p, 0, 0] = gamma (v / c) * (m * c ^ 2)) ∧
      (∀ px : ℝ, px ≠ 0 →
        0 < E_rel_x m c 0 0 px - m * c ^ 2 ∧
        E_rel_x m c 0 0 px - m * c ^ 2 < px ^ 2 / (2 * m)) ∧
      Tendsto (fun px : ℝ => (E_rel_x m c 0 0 px - m * c ^ 2) / (px ^ 2 / (2 * m))) (𝓝[≠] 0) (𝓝 1) := by
    intro m c hm hc
    have hmc2_pos : 0 < m * c ^ 2 := by positivity
    have hE0 : E_rel m c 0 = m * c ^ 2 := by
      unfold E_rel
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, zero_mul]
      rw [show m ^ 2 * c ^ 4 = (m * c ^ 2) ^ 2 by ring, Real.sqrt_sq hmc2_pos.le]
    have hvel_x : ∀ px py pz : ℝ,
        HasDerivAt (E_rel_x m c py pz) (px * c ^ 2 / E_rel m c ![px, py, pz]) px ∧
        |px * c ^ 2 / E_rel m c ![px, py, pz]| < c := by
      intro px py pz
      let s : ℝ → ℝ := fun u => m ^ 2 * c ^ 4 + (u ^ 2 + py ^ 2 + pz ^ 2) * c ^ 2
      have hs_pos : ∀ u, 0 < s u := fun u => by dsimp only [s]; positivity
      have hs_der : HasDerivAt s (2 * px * c ^ 2) px := by
        have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * px) px := by
          simpa using hasDerivAt_pow 2 px
        have hsum : HasDerivAt (fun u : ℝ => u ^ 2 + py ^ 2 + pz ^ 2) (2 * px) px :=
          (hp.add_const (py ^ 2)).add_const (pz ^ 2)
        have hmul := hsum.mul_const (c ^ 2)
        simpa [s] using hmul.const_add (m ^ 2 * c ^ 4)
      have hsq := hs_der.sqrt (hs_pos px).ne'
      have heq_f : (fun u => Real.sqrt (s u)) = E_rel_x m c py pz := by
        ext u; rfl
      rw [heq_f] at hsq
      have hE_eq : E_rel m c ![px, py, pz] = Real.sqrt (s px) := rfl
      have hd1 : HasDerivAt (E_rel_x m c py pz) (px * c ^ 2 / E_rel m c ![px, py, pz]) px := by
        convert hsq using 1
        rw [← hE_eq]
        have hE_pos : 0 < E_rel m c ![px, py, pz] := Real.sqrt_pos.mpr (hs_pos px)
        field_simp [hE_pos.ne']
      have hE_pos : 0 < E_rel m c ![px, py, pz] := Real.sqrt_pos.mpr (hs_pos px)
      have hsq_lt : (px * c ^ 2 / E_rel m c ![px, py, pz]) ^ 2 < c ^ 2 := by
        rw [div_pow]
        have hE2 : E_rel m c ![px, py, pz] ^ 2 = s px := Real.sq_sqrt (hs_pos px).le
        rw [hE2, div_lt_iff₀ (hs_pos px)]
        dsimp only [s]
        have : 0 < m ^ 2 * c ^ 6 := by positivity
        nlinarith [sq_nonneg (py * c ^ 2), sq_nonneg (pz * c ^ 2)]
      have habs : |px * c ^ 2 / E_rel m c ![px, py, pz]| < c := by
        rw [abs_lt]; constructor <;> nlinarith
      exact ⟨hd1, habs⟩
    have hd2 : HasDerivAt (fun px => px * c ^ 2 / E_rel_x m c 0 0 px) (1 / m) 0 := by
      have hnum : HasDerivAt (fun px : ℝ => px * c ^ 2) (c ^ 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (c ^ 2)
      have hden : HasDerivAt (E_rel_x m c 0 0) 0 0 := by
        simpa [zero_mul, zero_div] using (hvel_x 0 0 0).1
      have h0vec : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
      have hE0' : E_rel_x m c 0 0 0 = m * c ^ 2 := by simpa [E_rel_x, h0vec] using hE0
      have hdiv := hnum.fun_div hden (by rw [hE0']; exact hmc2_pos.ne')
      rw [hE0'] at hdiv
      convert hdiv using 1
      field_simp [hm.ne', hc.ne']; ring
    have hrat1 : E_rel m c 0 / (m * c ^ 2) = 1 := by
      rw [hE0, div_self hmc2_pos.ne']
    have hboost : ∀ v : ℝ, |v| < c →
        let p := m * v / Real.sqrt (1 - (v / c) ^ 2)
        E_rel m c ![p, 0, 0] = gamma (v / c) * (m * c ^ 2) := by
      intro v hv p
      have hvc : (v / c) ^ 2 < 1 := by
        rw [div_pow, div_lt_one (sq_pos_of_pos hc)]
        rw [abs_lt] at hv; nlinarith
      have h1v_pos : 0 < 1 - (v / c) ^ 2 := by linarith
      have hs_pos : 0 < Real.sqrt (1 - (v / c) ^ 2) := Real.sqrt_pos.mpr h1v_pos
      have harg : m ^ 2 * c ^ 4 + (p ^ 2 + 0 ^ 2 + 0 ^ 2) * c ^ 2 =
          (gamma (v / c) * (m * c ^ 2)) ^ 2 := by
        unfold gamma
        dsimp only [p]
        have hsq : Real.sqrt (1 - (v / c) ^ 2) ^ 2 = 1 - (v / c) ^ 2 := Real.sq_sqrt h1v_pos.le
        have hden : 1 - v ^ 2 / c ^ 2 ≠ 0 := by rw [← div_pow]; exact h1v_pos.ne'
        have hcv_pos : 0 < c ^ 2 - v ^ 2 := by rw [abs_lt] at hv; nlinarith
        have hp2 : (m * v / Real.sqrt (1 - (v / c) ^ 2)) ^ 2 = m ^ 2 * v ^ 2 / (1 - v ^ 2 / c ^ 2) := by
          rw [div_pow, mul_pow, hsq, div_pow]
        have hg2 : (1 / Real.sqrt (1 - (v / c) ^ 2) * (m * c ^ 2)) ^ 2 =
            (m * c ^ 2) ^ 2 / (1 - v ^ 2 / c ^ 2) := by
          rw [mul_pow, div_pow, one_pow, hsq, div_pow]; ring
        rw [hp2, hg2]
        field_simp [hden, hcv_pos.ne', hc.ne']; ring
      unfold E_rel
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [harg, Real.sqrt_sq]
      have : 0 < gamma (v / c) := by unfold gamma; positivity
      positivity
    have hkin_bds : ∀ px : ℝ, px ≠ 0 →
        0 < E_rel_x m c 0 0 px - m * c ^ 2 ∧
        E_rel_x m c 0 0 px - m * c ^ 2 < px ^ 2 / (2 * m) := by
      intro px hpx
      have hpx2 : 0 < px ^ 2 := sq_pos_iff.mpr hpx
      have harg_gt : (m * c ^ 2) ^ 2 < m ^ 2 * c ^ 4 + (px ^ 2 + 0 ^ 2 + 0 ^ 2) * c ^ 2 := by
        have : 0 < px ^ 2 * c ^ 2 := by positivity
        linarith
      have hE_gt : m * c ^ 2 < E_rel_x m c 0 0 px := by
        unfold E_rel_x E_rel
        rw [← Real.sqrt_sq hmc2_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) harg_gt
      have hE2 : E_rel_x m c 0 0 px ^ 2 = (m * c ^ 2) ^ 2 + px ^ 2 * c ^ 2 := by
        unfold E_rel_x E_rel
        rw [Real.sq_sqrt (by positivity)]
        simp; ring
      have hdiff : E_rel_x m c 0 0 px - m * c ^ 2 =
          (px ^ 2 * c ^ 2) / (E_rel_x m c 0 0 px + m * c ^ 2) := by
        have hsum_pos : 0 < E_rel_x m c 0 0 px + m * c ^ 2 := by linarith
        rw [eq_div_iff hsum_pos.ne']
        linear_combination hE2
      refine ⟨sub_pos.mpr hE_gt, ?_⟩
      rw [hdiff]
      have hden_gt : 2 * (m * c ^ 2) < E_rel_x m c 0 0 px + m * c ^ 2 := by linarith
      calc (px ^ 2 * c ^ 2) / (E_rel_x m c 0 0 px + m * c ^ 2)
          < (px ^ 2 * c ^ 2) / (2 * (m * c ^ 2)) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hden_gt
        _ = px ^ 2 / (2 * m) := by field_simp [hm.ne', hc.ne']
    have hkin_lim : Tendsto (fun px : ℝ => (E_rel_x m c 0 0 px - m * c ^ 2) / (px ^ 2 / (2 * m)))
        (𝓝[≠] 0) (𝓝 1) := by
      have hcont : Continuous (fun px : ℝ => E_rel_x m c 0 0 px) := by
        unfold E_rel_x E_rel
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        fun_prop
      have hE_lim : Tendsto (fun px : ℝ => E_rel_x m c 0 0 px) (𝓝[≠] 0) (𝓝 (m * c ^ 2)) := by
        have h0vec : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
        have hlim : Tendsto (fun px => E_rel_x m c 0 0 px) (𝓝[≠] 0) (𝓝 (E_rel_x m c 0 0 0)) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [E_rel_x, h0vec, hE0] using hlim
      have hquot : Tendsto (fun px : ℝ => (2 * m * c ^ 2) / (E_rel_x m c 0 0 px + m * c ^ 2))
          (𝓝[≠] 0) (𝓝 ((2 * m * c ^ 2) / (m * c ^ 2 + m * c ^ 2))) :=
        tendsto_const_nhds.div (hE_lim.add tendsto_const_nhds) (by linarith)
      rw [show (2 * m * c ^ 2) / (m * c ^ 2 + m * c ^ 2) = (1 : ℝ) by
        field_simp [hm.ne', hc.ne']; ring] at hquot
      refine hquot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with px (hpx : px ≠ 0)
      have hE_pos : 0 < E_rel_x m c 0 0 px := by
        unfold E_rel_x E_rel; exact Real.sqrt_pos.mpr (by positivity)
      have hE2 : E_rel_x m c 0 0 px ^ 2 - (m * c ^ 2) ^ 2 = px ^ 2 * c ^ 2 := by
        unfold E_rel_x E_rel; rw [Real.sq_sqrt (by positivity)]; simp; ring
      have hden_ne : E_rel_x m c 0 0 px + m * c ^ 2 ≠ 0 := by linarith
      have hsub : E_rel_x m c 0 0 px - m * c ^ 2 =
          (px ^ 2 * c ^ 2) / (E_rel_x m c 0 0 px + m * c ^ 2) := by
        rw [eq_div_iff hden_ne]; linear_combination hE2
      rw [hsub]
      field_simp [hpx, hm.ne', hc.ne', hden_ne]
    exact ⟨hE0, hvel_x, hd2, hrat1, hboost, hkin_bds, hkin_lim⟩
  have hwalk_bridge : (∀ μ : ℝ, 0 < μ → μ < Real.pi / 2 →
        m_inert_Hsin μ = Real.tan μ / Real.cos μ ∧
        Real.sin μ / (m_inert_Hsin μ * 1 ^ 2) = Real.cos μ ^ 2 ∧ Real.cos μ ^ 2 < 1 ∧
        E_lat μ 0 = μ ∧
        HasDerivAt (v_g_lat μ) (Real.cos μ / Real.sin μ) 0 ∧
        Real.cos μ / Real.sin μ = 1 / Real.tan μ ∧
        E_lat μ 0 / (m_inert_Hsin μ * c_eff_Hsin μ ^ 2) = μ / Real.sin μ) ∧
      Tendsto (fun μ : ℝ => Real.cos μ ^ 2) (𝓝 0) (𝓝 1) ∧
      Tendsto (fun μ : ℝ => E_lat μ 0 / Real.tan μ) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun μ : ℝ => E_lat μ 0 / (m_inert_Hsin μ * c_eff_Hsin μ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have hsin_div : Tendsto (fun μ : ℝ => μ / Real.sin μ) (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt Real.sin 1 0 := by
        simpa [Real.cos_zero] using (hasDerivAt_id (0 : ℝ)).sin
      have hsl := hd.tendsto_slope_zero_right
      have hsl' : Tendsto (fun μ : ℝ => Real.sin μ / μ) (𝓝[>] 0) (𝓝 1) := by
        refine hsl.congr fun μ => by simp [div_eq_inv_mul]
      have hinv := hsl'.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr fun μ => by simp [inv_div]
    have hcos_lim : Tendsto (fun μ : ℝ => Real.cos μ) (𝓝 0) (𝓝 1) := by
      simpa [Real.cos_zero] using (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto
    have hcos2_lim : Tendsto (fun μ : ℝ => Real.cos μ ^ 2) (𝓝 0) (𝓝 1) := by
      simpa using hcos_lim.pow 2
    have hcos_within : Tendsto (fun μ : ℝ => Real.cos μ) (𝓝[>] 0) (𝓝 1) :=
      hcos_lim.mono_left nhdsWithin_le_nhds
    have htan_lim : Tendsto (fun μ : ℝ => E_lat μ 0 / Real.tan μ) (𝓝[>] 0) (𝓝 1) := by
      have hmul := hsin_div.mul hcos_within
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with μ ⟨hμ0, hμπ⟩
      have hE0 : E_lat μ 0 = μ := by
        unfold E_lat; rw [Real.cos_zero, mul_one, Real.arccos_cos hμ0.le (by linarith [Real.pi_pos])]
      have hc : Real.cos μ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hμπ⟩).ne'
      have hs : Real.sin μ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hμ0 (by linarith [Real.pi_pos])).ne'
      rw [hE0, Real.tan_eq_sin_div_cos]
      field_simp [hc, hs]
    have hm_lim : Tendsto (fun μ : ℝ => E_lat μ 0 / (m_inert_Hsin μ * c_eff_Hsin μ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      refine hsin_div.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with μ ⟨hμ0, hμπ⟩
      have hE0 : E_lat μ 0 = μ := by
        unfold E_lat; rw [Real.cos_zero, mul_one, Real.arccos_cos hμ0.le (by linarith [Real.pi_pos])]
      have hc : Real.cos μ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hμπ⟩).ne'
      unfold m_inert_Hsin c_eff_Hsin
      rw [hE0]
      field_simp [hc]
    refine ⟨fun μ hμ0 hμπ => ?_, hcos2_lim, htan_lim, hm_lim⟩
    have hcm_pos : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hμπ⟩
    have hcm_lt : Real.cos μ < 1 := by
      simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hμ0
    have hsm_pos : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ0 (by linarith [Real.pi_pos])
    have hm1 : m_inert_Hsin μ = Real.tan μ / Real.cos μ := by
      unfold m_inert_Hsin; rw [Real.tan_eq_sin_div_cos]; field_simp [hcm_pos.ne']
    have hm2 : Real.sin μ / (m_inert_Hsin μ * 1 ^ 2) = Real.cos μ ^ 2 := by
      unfold m_inert_Hsin; field_simp [hcm_pos.ne', hsm_pos.ne']
    have hc2_lt : Real.cos μ ^ 2 < 1 := by nlinarith
    have hE0 : E_lat μ 0 = μ := by
      unfold E_lat; rw [Real.cos_zero, mul_one, Real.arccos_cos hμ0.le (by linarith [Real.pi_pos])]
    have hvg_der : HasDerivAt (v_g_lat μ) (Real.cos μ / Real.sin μ) 0 := by
      have hnum : HasDerivAt (fun k => Real.cos μ * Real.sin k) (Real.cos μ) 0 := by
        simpa [Real.cos_zero] using ((hasDerivAt_id (0 : ℝ)).sin).const_mul (Real.cos μ)
      have hd_disp : HasDerivAt (fun k => dispSq k μ) 0 0 := by
        have h1 : HasDerivAt (fun k => Real.sin k ^ 2) 0 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).sin).fun_pow 2
          simpa [Real.sin_zero] using this
        have h2 : HasDerivAt (fun k => (Real.cos k * Real.sin μ) ^ 2) 0 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).cos).mul_const (Real.sin μ)).fun_pow 2
          simpa [Real.sin_zero] using this
        simpa [dispSq] using h1.fun_add h2
      have hdisp0 : dispSq 0 μ = Real.sin μ ^ 2 := by
        unfold dispSq; simp [Real.sin_zero, Real.cos_zero]
      have hden : HasDerivAt (fun k => Real.sqrt (dispSq k μ)) 0 0 := by
        have hsq := hd_disp.sqrt (by rw [hdisp0]; exact (sq_pos_of_pos hsm_pos).ne')
        simpa [hdisp0] using hsq
      have hden0 : Real.sqrt (dispSq 0 μ) = Real.sin μ := by
        rw [hdisp0, Real.sqrt_sq hsm_pos.le]
      have hdiv := hnum.fun_div hden (by rw [hden0]; exact hsm_pos.ne')
      rw [hden0] at hdiv
      convert hdiv using 1
      · ext k; rfl
      · simp [Real.sin_zero]; field_simp [hsm_pos.ne']
    have htan_inv : Real.cos μ / Real.sin μ = 1 / Real.tan μ := by
      rw [Real.tan_eq_sin_div_cos, one_div_div]
    have hm_rat : E_lat μ 0 / (m_inert_Hsin μ * c_eff_Hsin μ ^ 2) = μ / Real.sin μ := by
      unfold m_inert_Hsin c_eff_Hsin
      rw [hE0]
      field_simp [hcm_pos.ne']
    exact ⟨hm1, hm2, hc2_lt, hE0, hvg_der, htan_inv, hm_rat⟩
  refine ⟨hrel, hwalk_bridge, fun E_gamma hEg => ?_⟩
  have h1 : minkQuad ![E_gamma, E_gamma, 0, 0] = 0 := by
    rw [minkQuad_eq]; simp
  have h2 : minkQuad ![E_gamma, -E_gamma, 0, 0] = 0 := by
    rw [minkQuad_eq]; simp
  have hP : (![E_gamma, E_gamma, 0, 0] + ![E_gamma, -E_gamma, 0, 0] : Fin 4 → ℝ) =
      ![2 * E_gamma, 0, 0, 0] := by
    ext i; fin_cases i <;> simp <;> ring
  have hqP : minkQuad (![E_gamma, E_gamma, 0, 0] + ![E_gamma, -E_gamma, 0, 0]) = -((2 * E_gamma) ^ 2) := by
    rw [hP, minkQuad_eq]; simp
  have hrt : Real.sqrt (-minkQuad (![E_gamma, E_gamma, 0, 0] + ![E_gamma, -E_gamma, 0, 0])) =
      (![E_gamma, E_gamma, 0, 0] : Fin 4 → ℝ) 0 + (![E_gamma, -E_gamma, 0, 0] : Fin 4 → ℝ) 0 := by
    rw [hqP, neg_neg, Real.sqrt_sq (by linarith)]
    simp; ring
  exact ⟨h1, h2, hqP, hrt⟩


/-! ## §1d Headline Theorem (`SpecialRelativity_SO13Boosts_LightClockTimeDilation_And_Emc2`) -/

/-- **Combined Headline Theorem (`CRY-094`, `CRY-149`, `CRY-145`, `shape, not a result`):**
Combines `3+1D` `SO^+(1, 3)` Lorentz group closure linked to `E_{12}`/`E_{10}` and shared light-cone
invariance across `FCC12` photons and massive `DwellFlip_8D` matter, transverse light-clock &
moving `DwellFlip_8D` walk time dilation with length contraction and twin paradox, and `E = mc^2`
from `3+1D` relativistic inertia, `Part2` `cos^2 μ -> 1` continuum limit, and two-photon annihilation. -/
theorem SpecialRelativity_SO13Boosts_LightClockTimeDilation_And_Emc2 :
    (IsSOPlus13 (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      (∀ η θ : ℝ, IsSOPlus13 (boostX η) ∧ IsSOPlus13 (boostY η) ∧ IsSOPlus13 (boostZ η) ∧
        IsSOPlus13 (rotXY θ) ∧ IsSOPlus13 (rotYZ θ) ∧ IsSOPlus13 (rotZX θ)) ∧
      (∀ M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ, IsSOPlus13 M₁ → IsSOPlus13 M₂ → IsSOPlus13 (M₁ * M₂)) ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ, IsSOPlus13 M →
        IsSOPlus13 (lorInv M) ∧ lorInv M * M = 1 ∧ M * lorInv M = 1) ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ * eta4 * M = eta4 → ∀ kx ky kz : ℝ,
        minkQuad (M *ᵥ ![Real.sqrt (3 * fccLead2 kx ky kz), kx, ky, kz]) = 0) ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ * eta4 * M = eta4 → ∀ m px py pz : ℝ,
        minkQuad (M *ᵥ ![Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2), px, py, pz]) = -(m ^ 2)) ∧
      (∀ u v : ℝ, |u| < 1 → |v| < 1 → |velAdd u v| < 1)) ∧
    ((∀ L v Δt : ℝ, 0 < L → |v| < 1 → 0 < Δt →
        (Real.sqrt (L ^ 2 + (v * Δt / 2) ^ 2) = Δt / 2 ↔ Δt = gamma v * (2 * L))) ∧
      (∀ μ k : ℝ, 0 < μ → μ < Real.pi / 2 → 0 < k → k < Real.pi / 2 →
        0 < tickRate_lat μ k ∧ tickRate_lat μ k < 1) ∧
      (∀ m p : ℝ, 0 < m →
        Tendsto (fun ε : ℝ => tickRate_lat (ε * m) (ε * p)) (𝓝[>] 0)
          (𝓝 (Real.sqrt (1 - (p / Real.sqrt (m ^ 2 + p ^ 2)) ^ 2)))) ∧
      (∀ T v : ℝ, 0 < T → 0 < |v| → |v| < 1 → T * Real.sqrt (1 - v ^ 2) < T)) ∧
    ((∀ m c : ℝ, 0 < m → 0 < c →
        E_rel m c 0 = m * c ^ 2 ∧
        HasDerivAt (fun px => px * c ^ 2 / E_rel_x m c 0 0 px) (1 / m) 0 ∧
        E_rel m c 0 / (m * c ^ 2) = 1) ∧
      Tendsto (fun μ : ℝ => Real.cos μ ^ 2) (𝓝 0) (𝓝 1) ∧
      Tendsto (fun μ : ℝ => E_lat μ 0 / Real.tan μ) (𝓝[>] 0) (𝓝 1) ∧
      (∀ E_gamma : ℝ, 0 < E_gamma →
        Real.sqrt (-minkQuad (![E_gamma, E_gamma, 0, 0] + ![E_gamma, -E_gamma, 0, 0])) = 2 * E_gamma)) := by
  have h1 := Lorentz31D_SO13_Group_SharedLightCone_And_VelocityAddition
  have h2 := TimeDilation_LightClock_MovingWalk_LengthContraction_And_TwinParadox
  have h3 := MassEnergyEquivalence_Emc2_ContinuumWalkLimit_And_KineticExpansion
  refine ⟨⟨h1.2.1.1, h1.2.1.2.1, h1.2.1.2.2.2.1, h1.2.1.2.2.2.2,
      fun M hM kx ky kz => (h1.2.2.1.2.1 M hM kx ky kz).2.1,
      fun M hM m px py pz => (h1.2.2.1.2.2.1 M hM m px py pz).2, h1.2.2.2.1⟩,
    ⟨fun L v Δt hL hv hΔt => (h2.1.2 L v Δt hL hv hΔt).1,
      fun μ k hμ0 hμπ hk0 hkπ => (h2.2.1.1 μ k hμ0 hμπ hk0.le hkπ).2.2.2.2.2.2 hk0,
      fun m p hm => by
        have hl := h2.2.1.2 m p hm
        rw [hl.2.2.2.1] at hl
        exact hl.2.1,
      fun T v hT hnz hv => (h2.2.2.2.2 T v hT hnz hv).2⟩,
    ⟨fun m c hm hc => let r := h3.1 m c hm hc; ⟨r.1, r.2.2.1, r.2.2.2.1⟩,
      h3.2.1.2.1, h3.2.1.2.2.1, fun E_gamma hEg => by
        have r := h3.2.2 E_gamma hEg
        have h0 : (![E_gamma, E_gamma, 0, 0] : Fin 4 → ℝ) 0 + (![E_gamma, -E_gamma, 0, 0] : Fin 4 → ℝ) 0 =
            2 * E_gamma := by simp; ring
        rw [← h0]; exact r.2.2.2⟩⟩

#print axioms Lorentz31D_SO13_Group_SharedLightCone_And_VelocityAddition
#print axioms TimeDilation_LightClock_MovingWalk_LengthContraction_And_TwinParadox
#print axioms MassEnergyEquivalence_Emc2_ContinuumWalkLimit_And_KineticExpansion

end Reached.SpecialRelativity

#print axioms Reached.SpecialRelativity.SpecialRelativity_SO13Boosts_LightClockTimeDilation_And_Emc2
