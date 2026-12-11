import Mathlib
import Mixed.Gravity.ThePairOfChiInLean

/-!
# Symmetric Product of Two Light-Like `χ`

**Records:** CRY-1386
**Shows:**
- Proves the main results (symProd4_isSymm, symProd4_scale, symProd4_det_eq_zero, trace_eta4_mul_symProd4, trace_eta4_mul_symProd4_sq, Q_CRY_identity, Q_CRY_vanishes_of_lightlike) on the module's objects.
**Does not show:**
- `eta4`, `Sym10`, `symMat4EquivSym10` from `ThePairOfChiInLean`. Whether wave flux picks `-1` vs `+1` between `2 Tr(η h η h)` and `(Tr η h)²` (`P2` refutation caveat).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.SymmetricProductOfLightLike

open Matrix
open Mixed.Gravity.ThePairOfChiInLean (Sym10 symMat4EquivSym10 eta4)

noncomputable def symProd4 (a b : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (a i * b j + b i * a j) / 2

def minkDot (a b : Fin 4 → ℝ) : ℝ :=
  a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3

def Q_CRY (c : ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  2 * Matrix.trace (eta4 * h * eta4 * h) - c * (Matrix.trace (eta4 * h)) ^ 2

theorem symProd4_isSymm (a b : Fin 4 → ℝ) : (symProd4 a b).IsSymm := by
  ext i j; simp [symProd4]; ring

noncomputable def symProd10 (a b : Fin 4 → ℝ) : Sym10 :=
  symMat4EquivSym10 ⟨symProd4 a b, symProd4_isSymm a b⟩

theorem symProd4_scale (a b : Fin 4 → ℝ) {s : ℝ} (hs : s ≠ 0) :
    symProd4 (s • a) (s⁻¹ • b) = symProd4 a b := by
  ext i j
  simp only [symProd4, Pi.smul_apply, smul_eq_mul]
  field_simp [hs]

theorem symProd4_det_eq_zero (a b : Fin 4 → ℝ) :
    Matrix.det (symProd4 a b) = 0 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, symProd4, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num
  ring

theorem trace_eta4_mul_symProd4 (a b : Fin 4 → ℝ) :
    Matrix.trace (eta4 * symProd4 a b) = minkDot a b := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
    eta4, Matrix.diagonal_apply, symProd4, minkDot]
  norm_num
  ring

theorem trace_eta4_mul_symProd4_sq (a b : Fin 4 → ℝ) :
    Matrix.trace (eta4 * symProd4 a b * eta4 * symProd4 a b) =
      (minkDot a b ^ 2 + minkDot a a * minkDot b b) / 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
    eta4, Matrix.diagonal_apply, symProd4, minkDot]
  norm_num
  ring

theorem Q_CRY_identity (c : ℝ) (a b : Fin 4 → ℝ) :
    Q_CRY c (symProd4 a b) = (1 - c) * minkDot a b ^ 2 + minkDot a a * minkDot b b := by
  unfold Q_CRY
  rw [trace_eta4_mul_symProd4_sq, trace_eta4_mul_symProd4]
  ring

theorem Q_CRY_vanishes_of_lightlike (a b : Fin 4 → ℝ)
    (ha : minkDot a a = 0) (hb : minkDot b b = 0) :
    Q_CRY 1 (symProd4 a b) = 0 := by
  rw [Q_CRY_identity, ha, hb]
  ring

end Mixed.Gravity.SymmetricProductOfLightLike

#print axioms Mixed.Gravity.SymmetricProductOfLightLike.symProd4_isSymm
#print axioms Mixed.Gravity.SymmetricProductOfLightLike.symProd4_scale
#print axioms Mixed.Gravity.SymmetricProductOfLightLike.symProd4_det_eq_zero
#print axioms Mixed.Gravity.SymmetricProductOfLightLike.trace_eta4_mul_symProd4
#print axioms Mixed.Gravity.SymmetricProductOfLightLike.trace_eta4_mul_symProd4_sq
#print axioms Mixed.Gravity.SymmetricProductOfLightLike.Q_CRY_identity
#print axioms Mixed.Gravity.SymmetricProductOfLightLike.Q_CRY_vanishes_of_lightlike
