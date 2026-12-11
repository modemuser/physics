import Mathlib
import Physics.E8.Basic

/-!
# The Neutral Table (`TheNeutralTable`)

**Records:** CRY-1709
**Shows:**
- Proves the main results (massive_card, neutralMat_gram_check, sum_fin40, neutralMat_gram, neutralTable_gram, zero_L0_rows_check, neutralL_three_without_mass, witness_neutral_massive) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.TheNeutralTable

/-- Exact signed `40 × 40` integer matrix for `h = 1` on `{4, X}` from `E8` cocycle `EPS0`. -/
def neutralMat (i j : Fin 40) : ℤ :=
  match i.1, j.1 with
  | 2, 36 => -1 | 3, 32 => -1 | 5, 37 =>  1 | 6, 33 =>  1 | 7, 38 => -1 | 8, 34 => -1
  | 12, 23 => -1 | 13, 22 => -1 | 15, 27 =>  1 | 16, 26 =>  1 | 17, 31 => -1 | 18, 30 => -1
  | 22, 13 =>  1 | 23, 12 =>  1 | 26, 16 => -1 | 27, 15 => -1 | 30, 18 =>  1 | 31, 17 =>  1
  | 32, 3 =>  1 | 33, 6 => -1 | 34, 8 =>  1 | 36, 2 =>  1 | 37, 5 => -1 | 38, 7 =>  1
  | _, _ => 0

/-- The `24` massive neutral rows/columns under one amount on `{4, X}` (`6 L_0 + 6 Lbar_0 + 12 movers`). -/
def isMassive40 (i : Fin 40) : Bool :=
  match i.1 with
  | 2 | 3 | 5 | 6 | 7 | 8
  | 12 | 13 | 15 | 16 | 17 | 18
  | 22 | 23 | 26 | 27 | 30 | 31
  | 32 | 33 | 34 | 36 | 37 | 38 => true
  | _ => false

def neutralTable (h : ℚ) (i j : Fin 40) : ℚ :=
  h * (neutralMat i j : ℚ)

private lemma massive_card : ((List.finRange 40).countP isMassive40) = 24 := by decide

private lemma neutralMat_gram_check :
    (List.finRange 40).all (fun i =>
      (List.finRange 40).all fun j =>
        let s := ((List.finRange 40).map fun k => neutralMat i k * neutralMat j k).sum
        decide (s = if i = j ∧ isMassive40 i then 1 else 0)) = true := by
  decide

private lemma sum_fin40 (f : Fin 40 → ℤ) :
    (∑ k : Fin 40, f k) = ((List.finRange 40).map f).sum := by
  have hu : (Finset.univ : Finset (Fin 40)) = (List.finRange 40).toFinset := by
    ext x; simp [List.mem_finRange]
  rw [hu, List.sum_toFinset _ (List.nodup_finRange 40)]

lemma neutralMat_gram (i j : Fin 40) :
    (∑ k : Fin 40, neutralMat i k * neutralMat j k) =
      if i = j ∧ isMassive40 i = true then 1 else 0 := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp neutralMat_gram_check i (List.mem_finRange i))
    j (List.mem_finRange j)
  rw [decide_eq_true_eq] at hchk
  rw [sum_fin40]
  exact hchk

/-- `(F(h) * F(h)ᵀ)_{ij} = h²` for the `24` massive states and `0` on the `16` zero states. -/
theorem neutralTable_gram (h : ℚ) (i j : Fin 40) :
    (∑ k : Fin 40, neutralTable h i k * neutralTable h j k) =
      if i = j ∧ isMassive40 i = true then h * h else 0 := by
  have hg := neutralMat_gram i j
  have hcast : ((∑ k : Fin 40, neutralMat i k * neutralMat j k : ℤ) : ℚ) =
      if i = j ∧ isMassive40 i = true then 1 else 0 := by
    rw [hg]; split_ifs <;> norm_num
  have hfun : (fun k : Fin 40 => neutralTable h i k * neutralTable h j k) =
      fun k => (h * h) * ((neutralMat i k : ℚ) * (neutralMat j k : ℚ)) := by
    funext k; simp only [neutralTable]; ring
  have hsum : (∑ k : Fin 40, neutralTable h i k * neutralTable h j k) =
      (h * h) * ((∑ k : Fin 40, neutralMat i k * neutralMat j k : ℤ) : ℚ) := by
    rw [hfun, ← Finset.mul_sum]; push_cast; rfl
  rw [hsum, hcast]
  split_ifs <;> ring

private lemma zero_L0_rows_check :
    (([0, 1, 4, 9] : List (Fin 40)).all fun i =>
      (List.finRange 40).all fun j => decide (neutralMat i j = 0)) = true := by
  decide

/-- Exact `3` non-Higgs neutral doublets (`12, 13, 23` = indices `0, 1, 4`) plus `{4,X}` (`9`)
    vanish identically, leaving the `6` cross-pairs at `h²`. -/
theorem neutralL_three_without_mass (h : ℚ) :
    (∀ i ∈ ([0, 1, 4, 9] : List (Fin 40)), ∀ j : Fin 40, neutralTable h i j = 0) ∧
    (∀ i ∈ ([2, 3, 5, 6, 7, 8] : List (Fin 40)),
      (∑ k : Fin 40, neutralTable h i k * neutralTable h i k) = h * h) := by
  constructor
  · intro i hi j
    have hz := decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp zero_L0_rows_check i hi) j (List.mem_finRange j))
    simp [neutralTable, hz]
  · intro i hi
    have hm : isMassive40 i = true := by
      have hmchk : (([2, 3, 5, 6, 7, 8] : List (Fin 40)).all isMassive40) = true := by decide
      exact List.all_eq_true.mp hmchk i hi
    rw [neutralTable_gram h i i, if_pos ⟨rfl, hm⟩]

theorem witness_neutral_massive :
    neutralTable 1 2 36 = -1 ∧ (∑ k : Fin 40, neutralTable 1 2 k * neutralTable 1 2 k) = 1 := by
  refine ⟨by norm_num [neutralTable, neutralMat], ?_⟩
  have h := neutralTable_gram 1 2 2
  simpa [isMassive40] using h

end Physics.Masses.TheNeutralTable
