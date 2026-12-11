import Mathlib
import Physics.E8.Basic

/-!
# The zero of the up-type table (`TheZeroOfTheUpType`)

**Records:** CRY-1847
**Shows:**
- `upM_transpose`: `(upM a b c)ᵀ = -upM a b c` (antisymmetric).
- `upM_det`: `(upM a b c).det = 0`.
- `upM_mulVec_null`: `(upM a b c) *ᵥ upNullVec a b c = 0`, where `upNullVec a b c = ![-a, b, c]`.
- `upM_mul_transpose`: `upM a b c * (upM a b c)ᵀ = (a^2 + b^2 + c^2) • 1 - Matrix.vecMulVec v v`.
- `diag_mul_upM_diag_det`: for ALL `d, d' : Fin 3 → R`, `(Matrix.diagonal d * upM a b c * Matrix.diagonal d').det = 0`.
**Does not show:**
- That `upM` comes from E8 structure constants (proved in `M1b`: `TheUpTypeTableIsTheBrackets`);
- Which physical mechanisms produce a symmetric added term `S` (see `X2` for the day vector).
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.TheZeroOfTheUpType

open Matrix

section Ring

variable {R : Type*} [CommRing R]

/-- The `3 × 3` antisymmetric up-type table `[[0, c, -b], [-c, 0, -a], [b, a, 0]]`
    in the project's signs (`CRY-1626`, `CRY-1730`). -/
def upM (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, c, -b; -c, 0, -a; b, a, 0]

/-- Its null vector `v = ![-a, b, c]`. -/
def upNullVec (a b c : R) : Fin 3 → R := ![-a, b, c]

theorem upM_transpose (a b c : R) : (upM a b c)ᵀ = -upM a b c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upM]

theorem upM_det (a b c : R) : (upM a b c).det = 0 := by
  simp [upM, Matrix.det_fin_three]; ring

theorem upM_mulVec_null (a b c : R) : upM a b c *ᵥ upNullVec a b c = 0 := by
  ext i; fin_cases i <;> simp [upM, upNullVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem upM_mul_transpose (a b c : R) :
    upM a b c * (upM a b c)ᵀ =
      (a ^ 2 + b ^ 2 + c ^ 2) • (1 : Matrix (Fin 3) (Fin 3) R) -
      Matrix.vecMulVec (upNullVec a b c) (upNullVec a b c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upM, upNullVec, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMulVec] <;>
    ring

/-- **Left-times-right factors never lift the zero:** `det(D M D') = 0` for all `D, D'`. -/
theorem diag_mul_upM_diag_det (a b c : R) (d d' : Fin 3 → R) :
    (Matrix.diagonal d * upM a b c * Matrix.diagonal d').det = 0 := by
  rw [Matrix.det_mul, Matrix.det_mul, upM_det, mul_zero, zero_mul]

/-- Exact order-`ε²` coefficient in `det(upM a b c + ε B)`. -/
def quadCoeffExact (a b c : R) (B : Matrix (Fin 3) (Fin 3) R) : R :=
  a * (B 0 0 * B 2 1 - B 0 0 * B 1 2 + B 1 0 * B 0 2 - B 0 1 * B 2 0) +
  b * (B 1 1 * B 2 0 - B 1 0 * B 2 1 + B 0 1 * B 1 2 - B 0 2 * B 1 1) +
  c * (B 1 2 * B 2 0 - B 1 0 * B 2 2 + B 0 1 * B 2 2 - B 0 2 * B 2 1)

theorem det_upM_add_smul_general (a b c ε : R) (B : Matrix (Fin 3) (Fin 3) R) :
    (upM a b c + ε • B).det =
      ε * (upNullVec a b c ⬝ᵥ (B *ᵥ upNullVec a b c)) +
      ε ^ 2 * quadCoeffExact a b c B +
      ε ^ 3 * B.det := by
  simp [Matrix.det_fin_three, upM, upNullVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, quadCoeffExact]
  ring

theorem quadCoeffExact_symm (a b c : R) (S : Matrix (Fin 3) (Fin 3) R) (hS : Sᵀ = S) :
    quadCoeffExact a b c S = 0 := by
  have h01 : S 0 1 = S 1 0 := congrFun (congrFun hS 1) 0
  have h02 : S 0 2 = S 2 0 := congrFun (congrFun hS 2) 0
  have h12 : S 1 2 = S 2 1 := congrFun (congrFun hS 2) 1
  unfold quadCoeffExact
  rw [h01, h02, h12]
  ring

/-- **Symmetric perturbation lifts at first order by `ε vᵀ S v` (order-`ε²` term vanishes).** -/
theorem det_upM_add_smul_symm (a b c ε : R) (S : Matrix (Fin 3) (Fin 3) R) (hS : Sᵀ = S) :
    (upM a b c + ε • S).det =
      ε * (upNullVec a b c ⬝ᵥ (S *ᵥ upNullVec a b c)) + ε ^ 3 * S.det := by
  rw [det_upM_add_smul_general, quadCoeffExact_symm a b c S hS, mul_zero, add_zero]

end Ring

section CharZero

/-- **Alternating perturbation (zero diagonal, `Aᵀ = -A`) never lifts `det`.** -/
theorem det_upM_add_smul_alternating {R : Type*} [CommRing R] (a b c ε : R)
    (A : Matrix (Fin 3) (Fin 3) R) (hA : Aᵀ = -A)
    (hd : A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0) :
    (upM a b c + ε • A).det = 0 := by
  have h01 : A 1 0 = -A 0 1 := congrFun (congrFun hA 0) 1
  have h02 : A 2 0 = -A 0 2 := congrFun (congrFun hA 0) 2
  have h12 : A 2 1 = -A 1 2 := congrFun (congrFun hA 1) 2
  simp [Matrix.det_fin_three, upM, hd.1, hd.2.1, hd.2.2, h01, h02, h12]
  ring

/-- **Antisymmetric perturbation over `2 ≠ 0` (or alternating over any `CommRing`) never lifts `det`.** -/
theorem det_upM_add_smul_antisymm {R : Type*} [CommRing R] [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) (a b c ε : R) (A : Matrix (Fin 3) (Fin 3) R) (hA : Aᵀ = -A) :
    (upM a b c + ε • A).det = 0 := by
  have hdiag : ∀ i : Fin 3, A i i = 0 := fun i => by
    have h := congrFun (congrFun hA i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    have h2x : (2 : R) * A i i = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2x).resolve_left h2
  exact det_upM_add_smul_alternating a b c ε A hA ⟨hdiag 0, hdiag 1, hdiag 2⟩

/-- **Witness over `ℤ`:** `(a, b, c) = (2, 3, 5)`, `S = 1`, `ε = 1`. -/
theorem witness_upM_lift :
    (upM (2 : ℤ) 3 5).det = 0 ∧
    upNullVec (2 : ℤ) 3 5 ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ upNullVec 2 3 5) = 38 ∧
    (upM (2 : ℤ) 3 5 + (1 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)).det = 39 := by
  refine ⟨upM_det 2 3 5, ?_, ?_⟩
  · simp [upNullVec, dotProduct, Fin.sum_univ_three]
  · rw [det_upM_add_smul_symm 2 3 5 1 1 (by simp)]
    simp [upNullVec, dotProduct, Fin.sum_univ_three]

end CharZero

end Physics.Masses.TheZeroOfTheUpType

#print axioms Physics.Masses.TheZeroOfTheUpType.upM_transpose
#print axioms Physics.Masses.TheZeroOfTheUpType.upM_det
#print axioms Physics.Masses.TheZeroOfTheUpType.upM_mulVec_null
#print axioms Physics.Masses.TheZeroOfTheUpType.upM_mul_transpose
#print axioms Physics.Masses.TheZeroOfTheUpType.diag_mul_upM_diag_det
#print axioms Physics.Masses.TheZeroOfTheUpType.det_upM_add_smul_general
#print axioms Physics.Masses.TheZeroOfTheUpType.det_upM_add_smul_symm
#print axioms Physics.Masses.TheZeroOfTheUpType.det_upM_add_smul_alternating
#print axioms Physics.Masses.TheZeroOfTheUpType.witness_upM_lift
