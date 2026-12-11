import Mathlib
import Physics.E8.Basic

/-!
# The Up-Type Table Is Antisymmetric (`TheUpTypeIsAntisymmetric`)

**Records:** CRY-1707
**Shows:**
- Proves the main results (upTable_antisymm, upTable_diag_zero, upThree_eq_upTable, upThree_mulVec_zero, upThree_gram_eq, witness_upThree_nonzero) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.TheUpTypeIsAntisymmetric

/-- The `5 × 5` up-type Yukawa table over `ℚ` linear in the `10` pair amounts `h : Fin 10 → ℚ`
    (`0:12, 1:13, 2:14, 3:1X, 4:23, 5:24, 6:2X, 7:34, 8:3X, 9:4X`), from `E8` cocycle `EPS0`. -/
def upTable (h : Fin 10 → ℚ) (i j : Fin 5) : ℚ :=
  match i, j with
  | 0, 1 => h 0 | 0, 2 => -h 1 | 0, 3 => -h 2 | 0, 4 => -h 3
  | 1, 0 => -h 0 | 1, 2 => -h 4 | 1, 3 => h 5 | 1, 4 => -h 6
  | 2, 0 => h 1 | 2, 1 => h 4 | 2, 3 => -h 7 | 2, 4 => -h 8
  | 3, 0 => h 2 | 3, 1 => -h 5 | 3, 2 => h 7 | 3, 4 => h 9
  | 4, 0 => h 3 | 4, 1 => h 6 | 4, 2 => h 8 | 4, 3 => -h 9
  | _, _ => 0

theorem upTable_antisymm (h : Fin 10 → ℚ) (i j : Fin 5) :
    upTable h i j = -upTable h j i := by
  fin_cases i <;> fin_cases j <;> simp [upTable]

theorem upTable_diag_zero (h : Fin 10 → ℚ) (i : Fin 5) :
    upTable h i i = 0 := by
  fin_cases i <;> simp [upTable]

/-- Restriction to the three `Fin 3` (`{1, 2, 3}` off `{4, X}`). -/
def upThree (a b c : ℚ) (i j : Fin 3) : ℚ :=
  match i, j with
  | 0, 1 => c | 0, 2 => -b
  | 1, 0 => -c | 1, 2 => -a
  | 2, 0 => b | 2, 1 => a
  | _, _ => 0

/-- Exact zero-mode vector of `upThree a b c`: `![-a, b, c]`. -/
def upZeroVec (a b c : ℚ) : Fin 3 → ℚ
  | 0 => -a
  | 1 => b
  | 2 => c

theorem upThree_eq_upTable (h : Fin 10 → ℚ) (i j : Fin 3) :
    upThree (h 4) (h 1) (h 0) i j = upTable h i.castSucc.castSucc j.castSucc.castSucc := by
  fin_cases i <;> fin_cases j <;> rfl

theorem upThree_mulVec_zero (a b c : ℚ) (i : Fin 3) :
    (∑ j : Fin 3, upThree a b c i j * upZeroVec a b c j) = 0 := by
  fin_cases i <;> simp [upThree, upZeroVec, Fin.sum_univ_three] <;> ring

/-- `(U3 * U3ᵀ) = (a² + b² + c²) I - v vᵀ` (`r²` degeneracy and `0` along `v`). -/
theorem upThree_gram_eq (a b c : ℚ) (i j : Fin 3) :
    (∑ k : Fin 3, upThree a b c i k * upThree a b c j k) =
      (if i = j then a * a + b * b + c * c else 0) - upZeroVec a b c i * upZeroVec a b c j := by
  fin_cases i <;> fin_cases j <;> simp [upThree, upZeroVec, Fin.sum_univ_three] <;> ring

/-- Explicit non-vacuity witness `(a, b, c) = (2, 3, 5)` (`r² = 38`, nonzero off-diagonal entries). -/
theorem witness_upThree_nonzero :
    upThree 2 3 5 0 1 = 5 ∧ (∑ k : Fin 3, upThree 2 3 5 0 k * upThree 2 3 5 0 k) = 34 ∧
    (∑ j : Fin 3, upThree 2 3 5 0 j * upZeroVec 2 3 5 j) = 0 := by
  refine ⟨rfl, by norm_num [upThree, Fin.sum_univ_three], upThree_mulVec_zero 2 3 5 0⟩

end Physics.Masses.TheUpTypeIsAntisymmetric
