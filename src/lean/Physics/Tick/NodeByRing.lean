import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.ThreeRings

/-!
# Node by Ring (`NodeByRing`)

**Records:** CRY-1636
**Shows:**
- Proves the main results (node_ring_int_table, lenSqRat_of_int, node_by_ring) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.NodeByRing

open Matrix Physics.E8.Storeys
open Physics.Tick.TickIsThreeClocks
open Physics.Tick.ThreeRings

/-- Rational quadratic form value `⟨α_k, R *ᵥ α_k⟩` using the integer Cartan pairing
    `α_k ⬝ᵥ (E8 *ᵥ (R_30 *ᵥ α_k)) / 30` (equal to `⟨R α_k, R α_k⟩` since `R` is an E8-orthogonal
    projection). -/
def lenSqInt (R_int : Matrix (Fin 8) (Fin 8) ℤ) (k : Fin 8) : ℤ :=
  (E8 *ᵥ (R_int *ᵥ (fun i => if i = k then 1 else 0))) k

def lenSqRat (R : Matrix (Fin 8) (Fin 8) ℚ) (k : Fin 8) : ℚ :=
  let ek : Fin 8 → ℚ := fun i => if i = k then 1 else 0
  ek ⬝ᵥ ((E8.map (Int.cast : ℤ → ℚ)) *ᵥ (R *ᵥ ek))

/-- Orthogonal projection self-pairing identity over `ℤ` checked on all simple roots:
    `⟨P_p_30 α_k, P_p_30 α_k⟩ = 30 * ⟨α_k, P_p_30 α_k⟩`. -/
private lemma node_ring_int_table :
    (∀ k : Fin 8,
      let v : Fin 8 → ℤ := fun i => if i = k then 1 else 0
      (P1_30 *ᵥ v) ⬝ᵥ (E8 *ᵥ (P1_30 *ᵥ v)) = 30 * lenSqInt P1_30 k ∧
      (P2_30 *ᵥ v) ⬝ᵥ (E8 *ᵥ (P2_30 *ᵥ v)) = 30 * lenSqInt P2_30 k ∧
      (P3_30 *ᵥ v) ⬝ᵥ (E8 *ᵥ (P3_30 *ᵥ v)) = 30 * lenSqInt P3_30 k ∧
      (P5_30 *ᵥ v) ⬝ᵥ (E8 *ᵥ (P5_30 *ᵥ v)) = 30 * lenSqInt P5_30 k) ∧
    (lenSqInt P1_30 0 = 4 ∧ lenSqInt P2_30 0 = 0 ∧ lenSqInt P3_30 0 = 20 ∧ lenSqInt P5_30 0 = 36) ∧
    (lenSqInt P1_30 1 = 9 ∧ lenSqInt P2_30 1 = 15 ∧ lenSqInt P3_30 1 = 0 ∧ lenSqInt P5_30 1 = 36) ∧
    (lenSqInt P1_30 2 = 4 ∧ lenSqInt P2_30 2 = 0 ∧ lenSqInt P3_30 2 = 20 ∧ lenSqInt P5_30 2 = 36) ∧
    (lenSqInt P1_30 3 = 36 ∧ lenSqInt P2_30 3 = 0 ∧ lenSqInt P3_30 3 = 0 ∧ lenSqInt P5_30 3 = 24) ∧
    (∀ k : Fin 8, 4 ≤ k.1 →
      lenSqInt P1_30 k = 1 ∧ lenSqInt P2_30 k = 15 ∧ lenSqInt P3_30 k = 20 ∧ lenSqInt P5_30 k = 24) := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    decide +kernel

private lemma lenSqRat_of_int (R_int : Matrix (Fin 8) (Fin 8) ℤ) (k : Fin 8) :
    lenSqRat ((1 / 30 : ℚ) • R_int.map (Int.cast : ℤ → ℚ)) k = (lenSqInt R_int k : ℚ) / 30 := by
  unfold lenSqRat lenSqInt
  dsimp only
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have heq : ((fun i : Fin 8 => if i = k then (1 : ℚ) else 0) ⬝ᵥ
      ((E8.map (Int.cast : ℤ → ℚ)) *ᵥ
        (R_int.map (Int.cast : ℤ → ℚ) *ᵥ (fun i : Fin 8 => if i = k then (1 : ℚ) else 0)))) =
      ((E8 *ᵥ (R_int *ᵥ (fun i => if i = k then 1 else 0))) k : ℚ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Int.cast_sum, Int.cast_mul]
  rw [heq]
  ring

/-- **Exact squared lengths of every Bourbaki simple root `α_1..α_8` in each of the four rings:**
    - `α_1, α_3` (`0, 2`): `(2/15, 0, 2/3, 6/5)`
    - `α_2` (`1`): `(3/10, 1/2, 0, 6/5)`
    - `α_4` (`3`, hub): `(6/5, 0, 0, 4/5)` — vanishes on rings `2` and `3`
    - `α_5..α_8` (`4..7`, long arm): `(1/30, 1/2, 2/3, 4/5)` = `(1/30, (2-1)/2, (3-1)/3, (5-1)/5)`.
    Also verifies `P_k` projection norm² equality and total `2 = len1 + len2 + len3 + len5`. -/
theorem node_by_ring :
    (∀ k : Fin 8,
      let ek : Fin 8 → ℚ := fun i => if i = k then 1 else 0
      let E8Q := E8.map (Int.cast : ℤ → ℚ)
      ((P1 *ᵥ ek) ⬝ᵥ (E8Q *ᵥ (P1 *ᵥ ek)) = lenSqRat P1 k) ∧
      ((P2 *ᵥ ek) ⬝ᵥ (E8Q *ᵥ (P2 *ᵥ ek)) = lenSqRat P2 k) ∧
      ((P3 *ᵥ ek) ⬝ᵥ (E8Q *ᵥ (P3 *ᵥ ek)) = lenSqRat P3 k) ∧
      ((P5 *ᵥ ek) ⬝ᵥ (E8Q *ᵥ (P5 *ᵥ ek)) = lenSqRat P5 k) ∧
      lenSqRat P1 k + lenSqRat P2 k + lenSqRat P3 k + lenSqRat P5 k = 2) ∧
    (lenSqRat P1 0 = 2 / 15 ∧ lenSqRat P2 0 = 0 ∧ lenSqRat P3 0 = 2 / 3 ∧ lenSqRat P5 0 = 6 / 5) ∧
    (lenSqRat P1 1 = 3 / 10 ∧ lenSqRat P2 1 = 1 / 2 ∧ lenSqRat P3 1 = 0 ∧ lenSqRat P5 1 = 6 / 5) ∧
    (lenSqRat P1 2 = 2 / 15 ∧ lenSqRat P2 2 = 0 ∧ lenSqRat P3 2 = 2 / 3 ∧ lenSqRat P5 2 = 6 / 5) ∧
    (lenSqRat P1 3 = 6 / 5 ∧ lenSqRat P2 3 = 0 ∧ lenSqRat P3 3 = 0 ∧ lenSqRat P5 3 = 4 / 5) ∧
    (∀ k : Fin 8, 4 ≤ k.1 →
      lenSqRat P1 k = 1 / 30 ∧
      lenSqRat P2 k = (2 - 1 : ℚ) / 2 ∧
      lenSqRat P3 k = (3 - 1 : ℚ) / 3 ∧
      lenSqRat P5 k = (5 - 1 : ℚ) / 5) := by
  obtain ⟨hOrth, h0, h1, h2, h3, hlong⟩ := node_ring_int_table
  have liftQuad : ∀ (R_int : Matrix (Fin 8) (Fin 8) ℤ) (k : Fin 8),
      (∀ v : Fin 8 → ℤ, v = (fun i => if i = k then 1 else 0) →
        (R_int *ᵥ v) ⬝ᵥ (E8 *ᵥ (R_int *ᵥ v)) = 30 * lenSqInt R_int k) →
      let ek : Fin 8 → ℚ := fun i => if i = k then 1 else 0
      (((1 / 30 : ℚ) • R_int.map (Int.cast : ℤ → ℚ)) *ᵥ ek) ⬝ᵥ
        ((E8.map (Int.cast : ℤ → ℚ)) *ᵥ (((1 / 30 : ℚ) • R_int.map (Int.cast : ℤ → ℚ)) *ᵥ ek)) =
        lenSqRat ((1 / 30 : ℚ) • R_int.map (Int.cast : ℤ → ℚ)) k := by
    intro R_int k hq ek
    rw [lenSqRat_of_int]
    have hqi := hq (fun i => if i = k then 1 else 0) rfl
    have hq_rat : (((R_int *ᵥ (fun x => if x = k then 1 else 0)) ⬝ᵥ
        (E8 *ᵥ (R_int *ᵥ (fun x => if x = k then 1 else 0))) : ℤ) : ℚ) =
        30 * (lenSqInt R_int k : ℚ) := by
      exact_mod_cast hqi
    rw [Matrix.smul_mulVec, smul_dotProduct, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have heq : (R_int.map (Int.cast : ℤ → ℚ) *ᵥ ek) ⬝ᵥ
        ((E8.map (Int.cast : ℤ → ℚ)) *ᵥ (R_int.map (Int.cast : ℤ → ℚ) *ᵥ ek)) =
        (((R_int *ᵥ (fun i => if i = k then 1 else 0)) ⬝ᵥ
          (E8 *ᵥ (R_int *ᵥ (fun i => if i = k then 1 else 0))) : ℤ) : ℚ) := by
      have hek : ek = fun i => ((if i = k then (1 : ℤ) else 0) : ℚ) := by
        ext i; by_cases hi : i = k <;> simp [ek, hi]
      rw [hek]
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
        Int.cast_ite, Int.cast_one, Int.cast_zero]
    rw [heq, hq_rat]
    ring
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_, fun k hk => ?_⟩
  · have hq := hOrth k
    refine ⟨liftQuad P1_30 k (fun v hv => by subst hv; exact hq.1),
      liftQuad P2_30 k (fun v hv => by subst hv; exact hq.2.1),
      liftQuad P3_30 k (fun v hv => by subst hv; exact hq.2.2.1),
      liftQuad P5_30 k (fun v hv => by subst hv; exact hq.2.2.2), ?_⟩
    simp only [P1, P2, P3, P5, lenSqRat_of_int]
    fin_cases k <;> norm_num [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
      h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
      h3.1, h3.2.1, h3.2.2.1, h3.2.2.2,
      (hlong 4 (by omega)).1, (hlong 4 (by omega)).2.1, (hlong 4 (by omega)).2.2.1, (hlong 4 (by omega)).2.2.2,
      (hlong 5 (by omega)).1, (hlong 5 (by omega)).2.1, (hlong 5 (by omega)).2.2.1, (hlong 5 (by omega)).2.2.2,
      (hlong 6 (by omega)).1, (hlong 6 (by omega)).2.1, (hlong 6 (by omega)).2.2.1, (hlong 6 (by omega)).2.2.2,
      (hlong 7 (by omega)).1, (hlong 7 (by omega)).2.1, (hlong 7 (by omega)).2.2.1, (hlong 7 (by omega)).2.2.2]
  · simp only [P1, P2, P3, P5, lenSqRat_of_int, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]; norm_num
  · simp only [P1, P2, P3, P5, lenSqRat_of_int, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]; norm_num
  · simp only [P1, P2, P3, P5, lenSqRat_of_int, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]; norm_num
  · simp only [P1, P2, P3, P5, lenSqRat_of_int, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]; norm_num
  · have hl := hlong k hk
    simp only [P1, P2, P3, P5, lenSqRat_of_int, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]; norm_num

end Physics.Tick.NodeByRing
