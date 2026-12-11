import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Tick.MeetingsOfTwo

/-!
# Only Hypercharge Is Steady (`OnlyHyperchargeIsSteady`)

**Records:** CRY-1646
**Shows:**
- Proves the main results (bDay_orth_rings, E8_symm_mul, y5_bDay_exact, pair_symm_d3, only_hypercharge_is_steady) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.OnlyHyperchargeIsSteady

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Tick.TickIsThreeClocks (W P2_30 P3_30 P5_30 b)
open Physics.Tick.CountsOfARoot (Vec8 daySum)
open Physics.Tick.ClassesInTheTicksFrame (c5Tick y5)
open Physics.Tick.MeetingsOfTwo (bDay meetAt meetings_of_two)

private lemma bDay_orth_rings :
    P2_30 *ᵥ bDay = 0 ∧ P3_30 *ᵥ bDay = 0 ∧ P5_30 *ᵥ bDay = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private lemma E8_symm_mul (A : Matrix (Fin 8) (Fin 8) ℤ) (hT : (E8 * A)ᵀ = E8 * A)
    (x y : Vec8) : pair x (A *ᵥ y) = pair (A *ᵥ x) y := by
  unfold pair
  have hE : E8ᵀ = E8 := by decide
  calc x ⬝ᵥ (E8 *ᵥ (A *ᵥ y))
      = x ⬝ᵥ ((E8 * A) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = (x ᵥ* (E8 * A)) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
    _ = (x ᵥ* (E8 * A)ᵀ) ⬝ᵥ y := by rw [hT]
    _ = ((E8 * A) *ᵥ x) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
    _ = y ⬝ᵥ ((E8 * A) *ᵥ x) := by rw [dotProduct_comm]
    _ = (A *ᵥ x) ⬝ᵥ (E8 *ᵥ y) := by
          rw [← Matrix.mulVec_mulVec]
          calc y ⬝ᵥ (E8 *ᵥ (A *ᵥ x))
              = (y ᵥ* E8) ⬝ᵥ (A *ᵥ x) := by rw [Matrix.dotProduct_mulVec]
            _ = (y ᵥ* E8ᵀ) ⬝ᵥ (A *ᵥ x) := by rw [hE]
            _ = (E8 *ᵥ y) ⬝ᵥ (A *ᵥ x) := by rw [Matrix.vecMul_transpose]
            _ = (A *ᵥ x) ⬝ᵥ (E8 *ᵥ y) := by rw [dotProduct_comm]

private lemma y5_bDay_exact :
    y5 bDay 0 = -10 ∧ y5 bDay 1 = -10 ∧ y5 bDay 2 = -10 ∧
    y5 bDay 3 = 15 ∧ y5 bDay 4 = 15 ∧ daySum bDay = 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Main theorem (`D3`, `CRY-1562`, `CRY-1573`, `CRY-1565`):**
    1. `bDay` is orthogonal to `im P2_30`, `im P3_30`, `im P5_30`, to the `T3` direction
       `c5Tick 3 - c5Tick 4`, and to the colour directions `3 • c5Tick k - (c5Tick 0 + c5Tick 1 + c5Tick 2)`.
    2. For every `r : Vec8`, the sum over a 30-tick day along `W^t *ᵥ r` is `0` for `T3`, all `3`
       colour weights, and all `P2/P3/P5` projections, whereas `-daySum` (`sixY = 6 Y`) sums to
       `30 * (-daySum r)`. -/
private lemma pair_symm_d3 (x y : Vec8) : pair x y = pair y x := by
  unfold pair
  have hE : E8ᵀ = E8 := by decide
  calc x ⬝ᵥ (E8 *ᵥ y) = (x ᵥ* E8) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
    _ = (x ᵥ* E8ᵀ) ⬝ᵥ y := by rw [hE]
    _ = (E8 *ᵥ x) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
    _ = y ⬝ᵥ (E8 *ᵥ x) := by rw [dotProduct_comm]

theorem only_hypercharge_is_steady :
    (∀ v : Vec8, pair bDay (P2_30 *ᵥ v) = 0 ∧ pair bDay (P3_30 *ᵥ v) = 0 ∧ pair bDay (P5_30 *ᵥ v) = 0) ∧
    (y5 bDay 3 - y5 bDay 4 = 0) ∧
    (∀ k : Fin 3, 3 * y5 bDay ⟨k.1, by omega⟩ - (y5 bDay 0 + y5 bDay 1 + y5 bDay 2) = 0) ∧
    (daySum bDay = 30) ∧
    (∀ r : Vec8,
      (∑ t : Fin 30, (y5 ((W ^ t.1) *ᵥ r) 3 - y5 ((W ^ t.1) *ᵥ r) 4)) = 0 ∧
      (∀ k : Fin 3, ∑ t : Fin 30,
        (3 * y5 ((W ^ t.1) *ᵥ r) ⟨k.1, by omega⟩ -
          (y5 ((W ^ t.1) *ᵥ r) 0 + y5 ((W ^ t.1) *ᵥ r) 1 + y5 ((W ^ t.1) *ᵥ r) 2)) = 0) ∧
      (∀ v : Vec8,
        ∑ t : Fin 30, pair ((W ^ t.1) *ᵥ r) (P2_30 *ᵥ v) = 0 ∧
        ∑ t : Fin 30, pair ((W ^ t.1) *ᵥ r) (P3_30 *ᵥ v) = 0 ∧
        ∑ t : Fin 30, pair ((W ^ t.1) *ᵥ r) (P5_30 *ᵥ v) = 0) ∧
      (∑ t : Fin 30, (-daySum ((W ^ t.1) *ᵥ r))) = 30 * (-daySum r)) := by
  have hP2T : (E8 * P2_30)ᵀ = E8 * P2_30 := by decide
  have hP3T : (E8 * P3_30)ᵀ = E8 * P3_30 := by decide
  have hP5T : (E8 * P5_30)ᵀ = E8 * P5_30 := by decide
  have hb_orth : ∀ v : Vec8,
      pair bDay (P2_30 *ᵥ v) = 0 ∧ pair bDay (P3_30 *ᵥ v) = 0 ∧ pair bDay (P5_30 *ᵥ v) = 0 := by
    intro v
    obtain ⟨hp2, hp3, hp5⟩ := bDay_orth_rings
    refine ⟨?_, ?_, ?_⟩
    · rw [E8_symm_mul P2_30 hP2T, hp2]; simp [pair]
    · rw [E8_symm_mul P3_30 hP3T, hp3]; simp [pair]
    · rw [E8_symm_mul P5_30 hP5T, hp5]; simp [pair]
  obtain ⟨hy0, hy1, hy2, hy3, hy4, hdb⟩ := y5_bDay_exact
  have hT3_b : y5 bDay 3 - y5 bDay 4 = 0 := by omega
  have hcol_b : ∀ k : Fin 3, 3 * y5 bDay ⟨k.1, by omega⟩ - (y5 bDay 0 + y5 bDay 1 + y5 bDay 2) = 0 := by
    intro k; fin_cases k <;> dsimp <;> omega
  refine ⟨hb_orth, hT3_b, hcol_b, hdb, fun r => ?_⟩
  have hmeet := meetings_of_two.2.1 r
  have hday_eq : ∀ x : Vec8, daySum x = pair bDay x := by
    intro x
    rw [pair_symm_d3]
    unfold daySum bDay pair
    rw [Matrix.mulVec_neg, dotProduct_neg]
  have hsum_pair_b : ∀ v : Vec8, ∑ t : Fin 30, pair ((W ^ t.1) *ᵥ r) v = daySum r * pair bDay v := by
    intro v
    have h1 := hmeet v
    simp only [meetAt] at h1
    rw [h1, hday_eq v]
  have hsum_y : ∀ i : Fin 5, ∑ t : Fin 30, y5 ((W ^ t.1) *ᵥ r) i = daySum r * y5 bDay i := by
    intro i
    simp only [y5]
    exact hsum_pair_b (c5Tick i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Finset.sum_sub_distrib, hsum_y]
    rw [← mul_sub, hT3_b, mul_zero]
  · intro k
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_y]
    rw [← mul_add, ← mul_add, mul_left_comm 3 (daySum r), ← mul_sub, hcol_b k, mul_zero]
  · intro v
    obtain ⟨hp2, hp3, hp5⟩ := hb_orth v
    exact ⟨by rw [hsum_pair_b, hp2, mul_zero],
           by rw [hsum_pair_b, hp3, mul_zero],
           by rw [hsum_pair_b, hp5, mul_zero]⟩
  · simp only [Finset.sum_neg_distrib]
    have hday_wt : ∑ t : Fin 30, daySum ((W ^ t.1) *ᵥ r) = 30 * daySum r := by
      have h1 : ∀ x : Vec8, daySum x = pair x bDay := by
        intro x; unfold daySum bDay pair; rw [Matrix.mulVec_neg, dotProduct_neg]
      conv_lhs => arg 2; ext t; rw [h1]
      rw [hsum_pair_b, ← h1 bDay, hdb, mul_comm]
    rw [hday_wt]; ring

end Physics.Tick.OnlyHyperchargeIsSteady
