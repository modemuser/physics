import Mathlib
import Physics.Masses.TheUpTypeIsAntisymmetric

/-!
# Complement of the Up Type (`ComplementOfTheUpType`)

**Records:** CRY-1708
**Shows:**
- Proves the main results (sum_fin10, comp_row0, comp_row1, comp_row2, comp_row3, comp_row4, complement_of_up_type, witness_one_slot_complement) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.ComplementOfTheUpType

open Physics.Masses.TheUpTypeIsAntisymmetric (upTable upTable_antisymm)

/-- The `5 × 10` down-type / lepton table over `ℚ` from `E8` cocycle `EPS0`
    (with `QD` row sign `(1, 1, -1, -1, 1)` matching `upTable`). -/
def downTable (h : Fin 10 → ℚ) : Fin 5 → Fin 10 → ℚ
  | 0 => ![    0,     0,     0,     0,   h 9,  h 8,  h 7,  h 6,  h 5,  h 4]
  | 1 => ![    0,  -h 9,   h 8,  -h 7,     0,    0,    0, -h 3,  h 2, -h 1]
  | 2 => ![ -h 9,     0,  -h 6,  -h 5,     0, -h 3, -h 2,    0,    0, -h 0]
  | 3 => ![ -h 8,  -h 6,     0,  -h 4,   h 3,    0,  h 1,    0,  h 0,    0]
  | 4 => ![  h 7,  -h 5,   h 4,     0,  -h 2,  h 1,    0, -h 0,    0,    0]

lemma sum_fin10 (f : Fin 10 → ℚ) :
    (∑ k : Fin 10, f k) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have hu : (Finset.univ : Finset (Fin 10)) =
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)).toFinset := by decide
  rw [hu, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

def sumSq10 (h : Fin 10 → ℚ) : ℚ := ∑ k : Fin 10, h k * h k

private def downDot (h : Fin 10 → ℚ) (i j : Fin 5) : ℚ :=
  ∑ k : Fin 10, downTable h i k * downTable h j k

private def upDot (h : Fin 10 → ℚ) (i j : Fin 5) : ℚ :=
  ∑ m : Fin 5, upTable h i m * upTable h j m

private lemma comp_row0 (h : Fin 10 → ℚ) (j : Fin 5) :
    downDot h 0 j = (if (0 : Fin 5) = j then sumSq10 h else 0) - upDot h 0 j := by
  fin_cases j <;> simp [downDot, upDot, sumSq10, sum_fin10, Fin.sum_univ_five, downTable, upTable] <;> ring

private lemma comp_row1 (h : Fin 10 → ℚ) (j : Fin 5) :
    downDot h 1 j = (if (1 : Fin 5) = j then sumSq10 h else 0) - upDot h 1 j := by
  fin_cases j <;> simp [downDot, upDot, sumSq10, sum_fin10, Fin.sum_univ_five, downTable, upTable] <;> ring

private lemma comp_row2 (h : Fin 10 → ℚ) (j : Fin 5) :
    downDot h 2 j = (if (2 : Fin 5) = j then sumSq10 h else 0) - upDot h 2 j := by
  fin_cases j <;> simp [downDot, upDot, sumSq10, sum_fin10, Fin.sum_univ_five, downTable, upTable] <;> ring

private lemma comp_row3 (h : Fin 10 → ℚ) (j : Fin 5) :
    downDot h 3 j = (if (3 : Fin 5) = j then sumSq10 h else 0) - upDot h 3 j := by
  fin_cases j <;> simp [downDot, upDot, sumSq10, sum_fin10, Fin.sum_univ_five, downTable, upTable] <;> ring

private lemma comp_row4 (h : Fin 10 → ℚ) (j : Fin 5) :
    downDot h 4 j = (if (4 : Fin 5) = j then sumSq10 h else 0) - upDot h 4 j := by
  fin_cases j <;> simp [downDot, upDot, sumSq10, sum_fin10, Fin.sum_univ_five, downTable, upTable] <;> ring

theorem complement_of_up_type (h : Fin 10 → ℚ) (i j : Fin 5) :
    (∑ k : Fin 10, downTable h i k * downTable h j k) =
      (if i = j then sumSq10 h else 0) - (∑ m : Fin 5, upTable h i m * upTable h j m) := by
  fin_cases i
  · exact comp_row0 h j
  · exact comp_row1 h j
  · exact comp_row2 h j
  · exact comp_row3 h j
  · exact comp_row4 h j

/-- Explicit non-vacuity witness on unit amount `h 9 = 1`, all others `0` (`S = 1`). -/
theorem witness_one_slot_complement :
    let h : Fin 10 → ℚ := fun k => if k = 9 then 1 else 0
    (∑ k : Fin 10, downTable h 0 k * downTable h 0 k) = 1 ∧
    (∑ m : Fin 5, upTable h 3 m * upTable h 3 m) = 1 := by
  intro h
  refine ⟨?_, ?_⟩
  · rw [sum_fin10]; norm_num [h, downTable]
  · norm_num [h, upTable, Fin.sum_univ_five]

end Physics.Masses.ComplementOfTheUpType
