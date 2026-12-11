import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ThreeRings

/-!
# Parseval Root by Root (`ParsevalRootByRoot`)

**Records:** CRY-1650
**Shows:**
- Proves the main results (parseval_gram_identity, ring_proj_self_int, bit_eq_bitDual_dot, daySum_eq_neg_fDual_dot, quad_matrix_mulVec, outer_quad, ring Norm Sq eq int, parseval_int) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.ParsevalRootByRoot

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks
open Physics.Tick.CountsOfARoot
open Physics.Tick.ThreeRings

/-- Dual covector `(W ^ t)ᵀ *ᵥ (E8 *ᵥ θ)` for tick `t : Fin 30`. -/
def bitDual (t : Fin 30) : Vec8 := (W ^ t.1)ᵀ *ᵥ (E8 *ᵥ theta)

/-- Bit Gram matrix `∑_{t<30} (bitDual t) (bitDual t)ᵀ`. -/
def bitGram : Matrix (Fin 8) (Fin 8) ℤ :=
  ∑ t : Fin 30, Matrix.of fun i j => bitDual t i * bitDual t j

/-- Day-sum dual covector `E8 *ᵥ b`. -/
def fDual : Vec8 := E8 *ᵥ b

/-- Day-sum Gram matrix `(fDual) (fDual)ᵀ`. -/
def fGram : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => fDual i * fDual j

private lemma parseval_gram_identity :
    (30 : ℤ) • bitGram =
      fGram + (15 : ℤ) • (E8 * P2_30) + (10 : ℤ) • (E8 * P3_30) + (6 : ℤ) • (E8 * P5_30) := by
  decide +kernel

lemma ring_proj_self_int :
    P2_30ᵀ * E8 * P2_30 = (30 : ℤ) • (E8 * P2_30) ∧
    P3_30ᵀ * E8 * P3_30 = (30 : ℤ) • (E8 * P3_30) ∧
    P5_30ᵀ * E8 * P5_30 = (30 : ℤ) • (E8 * P5_30) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Rational E8 squared norm `⟨P r, P r⟩ = (P *ᵥ rQ) ⬝ᵥ (E8Q *ᵥ (P *ᵥ rQ))`. -/
def ringNormSq (P : Matrix (Fin 8) (Fin 8) ℚ) (r : Vec8) : ℚ :=
  let rQ : Fin 8 → ℚ := fun i => (r i : ℚ)
  (P *ᵥ rQ) ⬝ᵥ ((E8.map (Int.cast : ℤ → ℚ)) *ᵥ (P *ᵥ rQ))

private lemma bit_eq_bitDual_dot (r : Vec8) (t : Fin 30) :
    bit r t = r ⬝ᵥ bitDual t := by
  unfold bit pair bitDual dotProduct
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc ∑ k : Fin 8, (∑ i : Fin 8, (W ^ t.1) k i * r i) * ∑ j : Fin 8, E8 k j * theta j
      = ∑ k : Fin 8, ∑ i : Fin 8, r i * ((W ^ t.1) k i * ∑ j : Fin 8, E8 k j * theta j) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin 8, r i * ∑ k : Fin 8, (W ^ t.1) k i * ∑ j : Fin 8, E8 k j * theta j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]

private lemma daySum_eq_neg_fDual_dot (r : Vec8) :
    daySum r = -(r ⬝ᵥ fDual) := by
  unfold daySum pair fDual dotProduct
  simp only [Matrix.mulVec, dotProduct]

private lemma quad_matrix_mulVec (r : Vec8) (M : Matrix (Fin 8) (Fin 8) ℤ) :
    r ⬝ᵥ (M *ᵥ r) = ∑ i : Fin 8, ∑ j : Fin 8, r i * M i j * r j := by
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma outer_quad (r v : Vec8) :
    (r ⬝ᵥ v) ^ 2 = ∑ i : Fin 8, ∑ j : Fin 8, r i * (v i * v j) * r j := by
  rw [sq]
  unfold dotProduct
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma ringNormSq_eq_int (P_int : Matrix (Fin 8) (Fin 8) ℤ)
    (hself : P_intᵀ * E8 * P_int = (30 : ℤ) • (E8 * P_int)) (r : Vec8) :
    30 * ringNormSq ((1 / 30 : ℚ) • P_int.map (Int.cast : ℤ → ℚ)) r =
      ((r ⬝ᵥ ((E8 * P_int) *ᵥ r) : ℤ) : ℚ) := by
  unfold ringNormSq
  dsimp only
  rw [Matrix.smul_mulVec, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  have hint_quad :
      (P_int *ᵥ r) ⬝ᵥ (E8 *ᵥ (P_int *ᵥ r)) = (30 : ℤ) * (r ⬝ᵥ ((E8 * P_int) *ᵥ r)) := by
    have hcalc : (P_int *ᵥ r) ⬝ᵥ (E8 *ᵥ (P_int *ᵥ r)) = r ⬝ᵥ ((P_intᵀ * E8 * P_int) *ᵥ r) := by
      calc (P_int *ᵥ r) ⬝ᵥ (E8 *ᵥ (P_int *ᵥ r))
          = (r ᵥ* P_intᵀ) ⬝ᵥ (E8 *ᵥ (P_int *ᵥ r)) := by rw [← Matrix.vecMul_transpose]
        _ = r ⬝ᵥ (P_intᵀ *ᵥ (E8 *ᵥ (P_int *ᵥ r))) := (Matrix.dotProduct_mulVec r P_intᵀ _).symm
        _ = r ⬝ᵥ ((P_intᵀ * E8 * P_int) *ᵥ r) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hcalc, hself, Matrix.smul_mulVec, dotProduct_smul, zsmul_eq_mul]
    norm_num
  have heq : (P_int.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (r i : ℚ))) ⬝ᵥ
      ((E8.map (Int.cast : ℤ → ℚ)) *ᵥ (P_int.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (r i : ℚ)))) =
      (((P_int *ᵥ r) ⬝ᵥ (E8 *ᵥ (P_int *ᵥ r)) : ℤ) : ℚ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  rw [heq, hint_quad]
  push_cast
  ring

private lemma parseval_int (r : Vec8) :
    30 * (∑ t : Fin 30, bit r t ^ 2) =
      daySum r ^ 2 +
      15 * (r ⬝ᵥ ((E8 * P2_30) *ᵥ r)) +
      10 * (r ⬝ᵥ ((E8 * P3_30) *ᵥ r)) +
      6 * (r ⬝ᵥ ((E8 * P5_30) *ᵥ r)) := by
  have hlhs : ∑ t : Fin 30, bit r t ^ 2 = r ⬝ᵥ (bitGram *ᵥ r) := by
    simp only [bit_eq_bitDual_dot, outer_quad, quad_matrix_mulVec, bitGram]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sum_apply, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
  have hf : daySum r ^ 2 = r ⬝ᵥ (fGram *ᵥ r) := by
    rw [daySum_eq_neg_fDual_dot, neg_sq, outer_quad, quad_matrix_mulVec]
    rfl
  rw [hlhs, hf]
  have hg := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => r ⬝ᵥ (M *ᵥ r)) parseval_gram_identity
  simp only [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add] at hg
  simp only [zsmul_eq_mul] at hg
  exact hg

private def q2Fast (u : V8) : ℤ :=
  let r := ofV8 u
  r ⬝ᵥ ((E8 * P2_30) *ᵥ r)

private def q3Fast (u : V8) : ℤ :=
  let r := ofV8 u
  r ⬝ᵥ ((E8 * P3_30) *ᵥ r)

private def q5Fast (u : V8) : ℤ :=
  let r := ofV8 u
  r ⬝ᵥ ((E8 * P5_30) *ᵥ r)

private lemma pure_tone_counts_fast :
    (rl.filter fun r => decide (daySum r ≠ 0 ∧ q2Fast (toV8 r) = 0 ∧ q3Fast (toV8 r) = 0 ∧ q5Fast (toV8 r) = 0)).length = 0 ∧
    (rl.filter fun r => decide (daySum r = 0 ∧ q2Fast (toV8 r) = 60 ∧ q3Fast (toV8 r) = 0 ∧ q5Fast (toV8 r) = 0)).length = 2 ∧
    (rl.filter fun r => decide (daySum r = 0 ∧ q2Fast (toV8 r) = 0 ∧ q3Fast (toV8 r) = 60 ∧ q5Fast (toV8 r) = 0)).length = 6 ∧
    (rl.filter fun r => decide (daySum r = 0 ∧ q2Fast (toV8 r) = 0 ∧ q3Fast (toV8 r) = 0 ∧ q5Fast (toV8 r) = 60)).length = 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Exact root-by-root Parseval theorem (`CRY-1235`, `CRY-1568`):**
    1. For every `r : Vec8`,
       `∑ t, (bit r t : ℚ) ^ 2 = (daySum r : ℚ) ^ 2 / 30 + 15 * |P2 r|^2 + 10 * |P3 r|^2 + 6 * |P5 r|^2`.
    2. Across the `240` E8 roots in `rl`, the pure-tone counts are:
       `0` steady-only, `2` ring-2-only, `6` ring-3-only, and `20` ring-5-only. -/
theorem parseval_root_by_root :
    (∀ r : Vec8,
      ∑ t : Fin 30, (bit r t : ℚ) ^ 2 =
        (daySum r : ℚ) ^ 2 / 30 +
        15 * ringNormSq P2 r +
        10 * ringNormSq P3 r +
        6 * ringNormSq P5 r) ∧
    (rl.filter fun r => decide (daySum r ≠ 0 ∧ ringNormSq P2 r = 0 ∧ ringNormSq P3 r = 0 ∧ ringNormSq P5 r = 0)).length = 0 ∧
    (rl.filter fun r => decide (daySum r = 0 ∧ ringNormSq P2 r = 2 ∧ ringNormSq P3 r = 0 ∧ ringNormSq P5 r = 0)).length = 2 ∧
    (rl.filter fun r => decide (daySum r = 0 ∧ ringNormSq P2 r = 0 ∧ ringNormSq P3 r = 2 ∧ ringNormSq P5 r = 0)).length = 6 ∧
    (rl.filter fun r => decide (daySum r = 0 ∧ ringNormSq P2 r = 0 ∧ ringNormSq P3 r = 0 ∧ ringNormSq P5 r = 2)).length = 20 := by
  have h2 := ring_proj_self_int.1
  have h3 := ring_proj_self_int.2.1
  have h5 := ring_proj_self_int.2.2
  have hof : ∀ r : Vec8, ofV8 (toV8 r) = r := fun r => by
    funext i; fin_cases i <;> rfl
  have hn2 : ∀ r : Vec8, ringNormSq P2 r = (q2Fast (toV8 r) : ℚ) / 30 := fun r => by
    have h := ringNormSq_eq_int P2_30 h2 r
    have heq : q2Fast (toV8 r) = r ⬝ᵥ ((E8 * P2_30) *ᵥ r) := by simp [q2Fast, hof]
    change 30 * ringNormSq P2 r = _ at h
    rw [heq]; linarith
  have hn3 : ∀ r : Vec8, ringNormSq P3 r = (q3Fast (toV8 r) : ℚ) / 30 := fun r => by
    have h := ringNormSq_eq_int P3_30 h3 r
    have heq : q3Fast (toV8 r) = r ⬝ᵥ ((E8 * P3_30) *ᵥ r) := by simp [q3Fast, hof]
    change 30 * ringNormSq P3 r = _ at h
    rw [heq]; linarith
  have hn5 : ∀ r : Vec8, ringNormSq P5 r = (q5Fast (toV8 r) : ℚ) / 30 := fun r => by
    have h := ringNormSq_eq_int P5_30 h5 r
    have heq : q5Fast (toV8 r) = r ⬝ᵥ ((E8 * P5_30) *ᵥ r) := by simp [q5Fast, hof]
    change 30 * ringNormSq P5 r = _ at h
    rw [heq]; linarith
  refine ⟨fun r => ?_, ?_, ?_, ?_, ?_⟩
  · have hi : (30 : ℚ) * (∑ t : Fin 30, (bit r t : ℚ) ^ 2) =
        (daySum r : ℚ) ^ 2 +
        15 * (((r ⬝ᵥ ((E8 * P2_30) *ᵥ r) : ℤ) : ℚ)) +
        10 * (((r ⬝ᵥ ((E8 * P3_30) *ᵥ r) : ℤ) : ℚ)) +
        6 * (((r ⬝ᵥ ((E8 * P5_30) *ᵥ r) : ℤ) : ℚ)) := by
      exact_mod_cast parseval_int r
    rw [← ringNormSq_eq_int P2_30 h2 r, ← ringNormSq_eq_int P3_30 h3 r,
      ← ringNormSq_eq_int P5_30 h5 r] at hi
    change 30 * ∑ t : Fin 30, (bit r t : ℚ) ^ 2 =
      (daySum r : ℚ) ^ 2 + 15 * (30 * ringNormSq P2 r) + 10 * (30 * ringNormSq P3 r) +
        6 * (30 * ringNormSq P5 r) at hi
    linarith
  · obtain ⟨h0, _, _, _⟩ := pure_tone_counts_fast
    simp only [hn2, hn3, hn5]
    simp only [div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, Int.cast_eq_zero]
    exact h0
  all_goals
    obtain ⟨_, h2c, h3c, h5c⟩ := pure_tone_counts_fast
    simp only [hn2, hn3, hn5]
    have hrw : ∀ x : ℤ, ((x : ℚ) / 30 = 2 ↔ x = 60) := fun x => by
      constructor <;> intro hx
      · exact_mod_cast (by linarith : (x : ℚ) = 60)
      · subst hx; norm_num
    simp only [hrw, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false, Int.cast_eq_zero]
    first | exact h2c | exact h3c | exact h5c

end Physics.Stack.ParsevalRootByRoot
