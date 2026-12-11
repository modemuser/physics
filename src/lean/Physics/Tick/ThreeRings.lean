import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot

/-!
# The Tick's Characteristic Polynomial and Four Ring Projectors (`ThreeRings`)

**Records:** CRY-1633
**Shows:**
- Proves the main results (cert_int_mul, cert_rat_conj, BQ_reindex_eq, B1_charpoly, B2_charpoly, B3_charpoly, B5_charpoly, charpoly_fromBlocks_zero₂₁') on the module's objects.
**Does not show:**
- Does not factor `W` by the three arms (`W4`) or explain *why* each ring has one direction fewer than its arm's order (remaining part of `B2`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.ThreeRings

open Matrix Polynomial
open Physics.Tick.TickIsThreeClocks
  (W P1_30 P2_30 P3_30 P5_30 P_sum_eq_30 P_idempotent P_orthogonal P_traces)

/-- Rational linear part `W` of the tick. -/
def WQ : Matrix (Fin 8) (Fin 8) ℚ := W.map Int.cast

/-- Integer Krylov change-of-basis matrix adapted to the four ring spaces `V1, V2, V3, V5`. -/
def Q_int : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-3,  1,  3,  0,   1,  1,  -4,  1;
     -6,  2,  3,  0,  -3,  2,  -3, -3;
     -8,  2,  4,  1,  -4,  6,  -9,  1;
    -15,  3,  6,  0,  -5,  5, -10,  0;
    -10,  2,  5, -1,  -5,  5, -10,  0;
     -6,  2,  3,  0,  -3,  2,  -8,  2;
     -3,  1,  3,  0,  -4,  1,  -4,  1;
     -1,  1,  2, -1,  -3,  2,  -3,  2]

/-- `30 * Q⁻¹` as an exact integer matrix. -/
def Qinv30_int : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 2,  3,  2, -6,   1,   1,   1,   1;
      0, 15,  0,  0, -15,  15, -15,  15;
     10,  0,  0,  0,   0, -10,  10,   0;
      0,  0, 10,  0, -10,   0,  10, -10;
      6,  0,  0,  0,   0,   0,  -6,   0;
      0,  0,  6,  0,   0,  -6,  -6,   6;
      0,  0,  0,  6,  -6,  -6,   0,   6;
      0, -6,  0,  6,  -6,   0,   0,   6]

/-- Block-diagonal companion matrix of `(x-1)(x+1)(x²+x+1)(x⁴+x³+x²+x+1)`. -/
def B_int : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1,  0, 0,  0, 0, 0, 0,  0;
     0, -1, 0,  0, 0, 0, 0,  0;
     0,  0, 0, -1, 0, 0, 0,  0;
     0,  0, 1, -1, 0, 0, 0,  0;
     0,  0, 0,  0, 0, 0, 0, -1;
     0,  0, 0,  0, 1, 0, 0, -1;
     0,  0, 0,  0, 0, 1, 0, -1;
     0,  0, 0,  0, 0, 0, 1, -1]

private lemma cert_int_mul :
    Q_int * Qinv30_int = (30 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) ∧
    Qinv30_int * Q_int = (30 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) ∧
    (30 : ℤ) • W = Q_int * B_int * Qinv30_int := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

def QQ : Matrix (Fin 8) (Fin 8) ℚ := Q_int.map Int.cast
def QQinv : Matrix (Fin 8) (Fin 8) ℚ := (1 / 30 : ℚ) • Qinv30_int.map Int.cast
def BQ : Matrix (Fin 8) (Fin 8) ℚ := B_int.map Int.cast

private lemma cert_rat_conj :
    QQ * QQinv = 1 ∧ QQinv * QQ = 1 ∧ WQ = QQ * BQ * QQinv := by
  have ⟨h1, h2, h3⟩ := cert_int_mul
  have cast_mul : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ,
      (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast := by
    intro A B; ext i j; simp [Matrix.mul_apply, Matrix.map_apply]
  have cast_smul30 : ∀ A : Matrix (Fin 8) (Fin 8) ℤ,
      ((30 : ℤ) • A).map (Int.cast : ℤ → ℚ) = (30 : ℚ) • A.map Int.cast := by
    intro A; ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]
    norm_num
  have cast_one : (1 : Matrix (Fin 8) (Fin 8) ℤ).map (Int.cast : ℤ → ℚ) = 1 := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  refine ⟨?_, ?_, ?_⟩
  · have hm : (Q_int * Qinv30_int).map (Int.cast : ℤ → ℚ) =
        ((30 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)).map Int.cast := by rw [h1]
    rw [cast_mul, cast_smul30, cast_one] at hm
    unfold QQ QQinv
    rw [Matrix.mul_smul, hm, smul_smul]
    norm_num
  · have hm : (Qinv30_int * Q_int).map (Int.cast : ℤ → ℚ) =
        ((30 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)).map Int.cast := by rw [h2]
    rw [cast_mul, cast_smul30, cast_one] at hm
    unfold QQ QQinv
    rw [Matrix.smul_mul, hm, smul_smul]
    norm_num
  · have hm : ((30 : ℤ) • W).map (Int.cast : ℤ → ℚ) =
        (Q_int * B_int * Qinv30_int).map Int.cast := by rw [h3]
    rw [cast_smul30, cast_mul, cast_mul] at hm
    have hWQ : WQ = (1 / 30 : ℚ) • ((30 : ℚ) • WQ) := by rw [smul_smul]; norm_num
    rw [hWQ]
    unfold WQ QQ BQ QQinv at *
    rw [hm, Matrix.mul_smul]

-- Block decomposition of BQ for fast charpoly
private def B1 : Matrix (Fin 1) (Fin 1) ℚ := !![1]
private def B2 : Matrix (Fin 1) (Fin 1) ℚ := !![-1]
private def B3 : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, -1]
private def B5 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 0, -1; 1, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -1]

private def to8 : Fin 1 ⊕ (Fin 1 ⊕ (Fin 2 ⊕ Fin 4)) → Fin 8
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl ⟨i, hi⟩)) => ⟨2 + i, by omega⟩
  | .inr (.inr (.inr ⟨i, hi⟩)) => ⟨4 + i, by omega⟩

private def of8 : Fin 8 → Fin 1 ⊕ (Fin 1 ⊕ (Fin 2 ⊕ Fin 4))
  | 0 => .inl 0
  | 1 => .inr (.inl 0)
  | 2 => .inr (.inr (.inl 0))
  | 3 => .inr (.inr (.inl 1))
  | 4 => .inr (.inr (.inr 0))
  | 5 => .inr (.inr (.inr 1))
  | 6 => .inr (.inr (.inr 2))
  | 7 => .inr (.inr (.inr 3))

private def e8Sum : Fin 8 ≃ Fin 1 ⊕ (Fin 1 ⊕ (Fin 2 ⊕ Fin 4)) where
  toFun := of8
  invFun := to8
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    rcases x with i | (i | (i | i)) <;> fin_cases i <;> rfl

private lemma BQ_reindex_eq :
    BQ.reindex e8Sum e8Sum =
      Matrix.fromBlocks B1 0 0
        (Matrix.fromBlocks B2 0 0 (Matrix.fromBlocks B3 0 0 B5)) := by
  ext i j
  rcases i with i | (i | (i | i)) <;> rcases j with j | (j | (j | j)) <;>
    fin_cases i <;> fin_cases j <;>
    simp [BQ, B_int, B1, B2, B3, B5, e8Sum, to8, Matrix.fromBlocks]

private lemma B1_charpoly : B1.charpoly = X - 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp [B1, Matrix.charmatrix]

private lemma B2_charpoly : B2.charpoly = X + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp [B2, Matrix.charmatrix]

private lemma B3_charpoly : B3.charpoly = X ^ 2 + X + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [B3, Matrix.charmatrix]; ring

private lemma B5_charpoly : B5.charpoly = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  rw [Matrix.charpoly]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_succ_row_zero, Fin.sum_univ_three,
    B5, Matrix.charmatrix, Fin.succAbove]
  ring

private lemma charpoly_fromBlocks_zero₂₁' {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℚ) (D : Matrix n n ℚ) :
    (Matrix.fromBlocks A 0 0 D).charpoly = A.charpoly * D.charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.charpoly]
  have hcm : (Matrix.fromBlocks A (0 : Matrix m n ℚ) 0 D).charmatrix =
      Matrix.fromBlocks A.charmatrix 0 0 D.charmatrix := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.charmatrix, Matrix.fromBlocks, Matrix.diagonal]
  rw [hcm, Matrix.det_fromBlocks_zero₂₁]

/-- **Characteristic polynomial of `W` over `ℚ` (`CRY-1568`, `CORE-PAPER-v3.md` line 56):**
    `det(x - W) = (x - 1)(x + 1)(x² + x + 1)(x⁴ + x³ + x² + x + 1)`. -/
theorem W_charpoly_Q :
    WQ.charpoly = (X - 1) * (X + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
  obtain ⟨_, hinv, hconj⟩ := cert_rat_conj
  calc WQ.charpoly = (QQ * (BQ * QQinv)).charpoly := by rw [hconj, Matrix.mul_assoc]
    _ = ((BQ * QQinv) * QQ).charpoly := Matrix.charpoly_mul_comm QQ (BQ * QQinv)
    _ = BQ.charpoly := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    _ = (BQ.reindex e8Sum e8Sum).charpoly := (Matrix.charpoly_reindex e8Sum BQ).symm
    _ = (Matrix.fromBlocks B1 0 0
          (Matrix.fromBlocks B2 0 0 (Matrix.fromBlocks B3 0 0 B5))).charpoly := by
          rw [BQ_reindex_eq]
    _ = B1.charpoly * (B2.charpoly * (B3.charpoly * B5.charpoly)) := by
          rw [charpoly_fromBlocks_zero₂₁', charpoly_fromBlocks_zero₂₁', charpoly_fromBlocks_zero₂₁']
    _ = (X - 1) * (X + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
          rw [B1_charpoly, B2_charpoly, B3_charpoly, B5_charpoly]; ring

/-- Normalized rational projections `P1, P2, P3, P5 : Matrix (Fin 8) (Fin 8) ℚ` onto the
    steady line and the rings of `2`, `3`, and `5`. -/
def P1 : Matrix (Fin 8) (Fin 8) ℚ := (1 / 30 : ℚ) • P1_30.map Int.cast
def P2 : Matrix (Fin 8) (Fin 8) ℚ := (1 / 30 : ℚ) • P2_30.map Int.cast
def P3 : Matrix (Fin 8) (Fin 8) ℚ := (1 / 30 : ℚ) • P3_30.map Int.cast
def P5 : Matrix (Fin 8) (Fin 8) ℚ := (1 / 30 : ℚ) • P5_30.map Int.cast

private lemma P_comm_W_int :
    W * P1_30 = P1_30 * W ∧
    W * P2_30 = P2_30 * W ∧
    W * P3_30 = P3_30 * W ∧
    W * P5_30 = P5_30 * W := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma P_annihilate_int :
    (W - 1) * P1_30 = 0 ∧
    (W + 1) * P2_30 = 0 ∧
    (W * W + W + 1) * P3_30 = 0 ∧
    (W * W * W * W + W * W * W + W * W + W + 1) * P5_30 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Exact algebraic properties of the four ring projections `P1, P2, P3, P5`:**
    1. Partition of unity `P1 + P2 + P3 + P5 = 1`.
    2. Idempotence `P_k * P_k = P_k` and pairwise orthogonality `P_j * P_k = 0`.
    3. Commutation with `WQ` and exact cyclotomic annihilation on each ring space.
    4. Traces and formal `Module.finrank ℚ` dimensions `1, 1, 2, 4` (`8 = 1 + 1 + 2 + 4`). -/
theorem four_ring_projections :
    P1 + P2 + P3 + P5 = 1 ∧
    (P1 * P1 = P1 ∧ P2 * P2 = P2 ∧ P3 * P3 = P3 ∧ P5 * P5 = P5) ∧
    (P1 * P2 = 0 ∧ P1 * P3 = 0 ∧ P1 * P5 = 0 ∧
     P2 * P3 = 0 ∧ P2 * P5 = 0 ∧ P3 * P5 = 0) ∧
    (WQ * P1 = P1 * WQ ∧ WQ * P2 = P2 * WQ ∧ WQ * P3 = P3 * WQ ∧ WQ * P5 = P5 * WQ) ∧
    ((WQ - 1) * P1 = 0 ∧ (WQ + 1) * P2 = 0 ∧
     (WQ ^ 2 + WQ + 1) * P3 = 0 ∧ (WQ ^ 4 + WQ ^ 3 + WQ ^ 2 + WQ + 1) * P5 = 0) ∧
    (P1.trace = 1 ∧ P2.trace = 1 ∧ P3.trace = 2 ∧ P5.trace = 4) ∧
    (Module.finrank ℚ (LinearMap.range (Matrix.toLin' P1)) = 1 ∧
     Module.finrank ℚ (LinearMap.range (Matrix.toLin' P2)) = 1 ∧
     Module.finrank ℚ (LinearMap.range (Matrix.toLin' P3)) = 2 ∧
     Module.finrank ℚ (LinearMap.range (Matrix.toLin' P5)) = 4) := by
  have cast_add : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ,
      (A + B).map (Int.cast : ℤ → ℚ) = A.map Int.cast + B.map Int.cast := by
    intro A B; ext i j; simp
  have cast_sub : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ,
      (A - B).map (Int.cast : ℤ → ℚ) = A.map Int.cast - B.map Int.cast := by
    intro A B; ext i j; simp
  have cast_mul : ∀ A B : Matrix (Fin 8) (Fin 8) ℤ,
      (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have cast_one : (1 : Matrix (Fin 8) (Fin 8) ℤ).map (Int.cast : ℤ → ℚ) = 1 := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have cast_zero : (0 : Matrix (Fin 8) (Fin 8) ℤ).map (Int.cast : ℤ → ℚ) = 0 := by
    ext i j; simp
  have hsum : P1 + P2 + P3 + P5 = 1 := by
    have hP30 : P1_30 + P2_30 + P3_30 + P5_30 = (30 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
      decide +kernel
    unfold P1 P2 P3 P5
    rw [← smul_add, ← smul_add, ← smul_add, ← cast_add, ← cast_add, ← cast_add, hP30]
    have h30 : ((30 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ)).map (Int.cast : ℤ → ℚ) =
        (30 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [h30, smul_smul]; norm_num
  have hIdem_helper : ∀ (P_int : Matrix (Fin 8) (Fin 8) ℤ),
      P_int * P_int = 30 • P_int →
      ((1 / 30 : ℚ) • P_int.map (Int.cast : ℤ → ℚ)) *
          ((1 / 30 : ℚ) • P_int.map (Int.cast : ℤ → ℚ)) =
        (1 / 30 : ℚ) • P_int.map (Int.cast : ℤ → ℚ) := by
    intro P_int h
    have hm : (P_int * P_int).map (Int.cast : ℤ → ℚ) = (30 • P_int).map (Int.cast : ℤ → ℚ) := by
      rw [h]
    rw [cast_mul] at hm
    have hsm : (30 • P_int).map (Int.cast : ℤ → ℚ) =
        (30 : ℚ) • P_int.map (Int.cast : ℤ → ℚ) := by
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul,
        Int.cast_mul]
      norm_num
    rw [hsm] at hm
    rw [Matrix.smul_mul, Matrix.mul_smul, hm, smul_smul, smul_smul]
    norm_num
  obtain ⟨hi1, hi2, hi3, hi5⟩ := P_idempotent
  have hIdem : P1 * P1 = P1 ∧ P2 * P2 = P2 ∧ P3 * P3 = P3 ∧ P5 * P5 = P5 :=
    ⟨hIdem_helper P1_30 hi1, hIdem_helper P2_30 hi2,
     hIdem_helper P3_30 hi3, hIdem_helper P5_30 hi5⟩
  have hOrth_helper : ∀ (A B : Matrix (Fin 8) (Fin 8) ℤ),
      A * B = 0 →
      ((1 / 30 : ℚ) • A.map (Int.cast : ℤ → ℚ)) *
          ((1 / 30 : ℚ) • B.map (Int.cast : ℤ → ℚ)) = 0 := by
    intro A B h
    have hm : (A * B).map (Int.cast : ℤ → ℚ) =
        (0 : Matrix (Fin 8) (Fin 8) ℤ).map (Int.cast : ℤ → ℚ) := by rw [h]
    rw [cast_mul, cast_zero] at hm
    rw [Matrix.smul_mul, Matrix.mul_smul, hm, smul_zero, smul_zero]
  obtain ⟨ho12, ho13, ho15, ho23, ho25, ho35⟩ := P_orthogonal
  have hOrth : P1 * P2 = 0 ∧ P1 * P3 = 0 ∧ P1 * P5 = 0 ∧
      P2 * P3 = 0 ∧ P2 * P5 = 0 ∧ P3 * P5 = 0 :=
    ⟨hOrth_helper P1_30 P2_30 ho12, hOrth_helper P1_30 P3_30 ho13,
     hOrth_helper P1_30 P5_30 ho15, hOrth_helper P2_30 P3_30 ho23,
     hOrth_helper P2_30 P5_30 ho25, hOrth_helper P3_30 P5_30 ho35⟩
  have hComm_helper : ∀ (P_int : Matrix (Fin 8) (Fin 8) ℤ),
      W * P_int = P_int * W →
      WQ * ((1 / 30 : ℚ) • P_int.map (Int.cast : ℤ → ℚ)) =
        ((1 / 30 : ℚ) • P_int.map (Int.cast : ℤ → ℚ)) * WQ := by
    intro P_int h
    have hm : (W * P_int).map (Int.cast : ℤ → ℚ) = (P_int * W).map (Int.cast : ℤ → ℚ) := by
      rw [h]
    rw [cast_mul, cast_mul] at hm
    unfold WQ
    rw [Matrix.mul_smul, Matrix.smul_mul, hm]
  obtain ⟨hc1, hc2, hc3, hc5⟩ := P_comm_W_int
  have hComm : WQ * P1 = P1 * WQ ∧ WQ * P2 = P2 * WQ ∧ WQ * P3 = P3 * WQ ∧ WQ * P5 = P5 * WQ :=
    ⟨hComm_helper P1_30 hc1, hComm_helper P2_30 hc2,
     hComm_helper P3_30 hc3, hComm_helper P5_30 hc5⟩
  obtain ⟨ha1, ha2, ha3, ha5⟩ := P_annihilate_int
  have hAnn_helper : ∀ (M_int P_int : Matrix (Fin 8) (Fin 8) ℤ),
      M_int * P_int = 0 →
      M_int.map (Int.cast : ℤ → ℚ) * ((1 / 30 : ℚ) • P_int.map (Int.cast : ℤ → ℚ)) = 0 := by
    intro M_int P_int h
    have hm : (M_int * P_int).map (Int.cast : ℤ → ℚ) =
        (0 : Matrix (Fin 8) (Fin 8) ℤ).map (Int.cast : ℤ → ℚ) := by rw [h]
    rw [cast_mul, cast_zero] at hm
    rw [Matrix.mul_smul, hm, smul_zero]
  have hAnn : (WQ - 1) * P1 = 0 ∧ (WQ + 1) * P2 = 0 ∧
      (WQ ^ 2 + WQ + 1) * P3 = 0 ∧ (WQ ^ 4 + WQ ^ 3 + WQ ^ 2 + WQ + 1) * P5 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hAnn_helper (W - 1) P1_30 ha1
      rwa [cast_sub, cast_one] at h
    · have h := hAnn_helper (W + 1) P2_30 ha2
      rwa [cast_add, cast_one] at h
    · have h := hAnn_helper (W * W + W + 1) P3_30 ha3
      rwa [cast_add, cast_add, cast_mul, cast_one, ← sq] at h
    · have h := hAnn_helper (W * W * W * W + W * W * W + W * W + W + 1) P5_30 ha5
      simp only [cast_add, cast_mul, cast_one] at h
      have hp2 : WQ ^ 2 = WQ * WQ := sq WQ
      have hp3 : WQ ^ 3 = WQ * WQ * WQ := by rw [pow_succ, hp2]
      have hp4 : WQ ^ 4 = WQ * WQ * WQ * WQ := by rw [pow_succ, hp3]
      rwa [hp2, hp3, hp4]
  obtain ⟨ht1, ht2, ht3, ht5⟩ := P_traces
  have hTr_helper : ∀ (P_int : Matrix (Fin 8) (Fin 8) ℤ) (d : ℕ),
      P_int.trace = 30 * (d : ℤ) →
      ((1 / 30 : ℚ) • P_int.map (Int.cast : ℤ → ℚ)).trace = (d : ℚ) := by
    intro P_int d h
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      ← Finset.mul_sum, ← Int.cast_sum]
    rw [show ∑ i : Fin 8, P_int i i = P_int.trace from rfl, h]
    push_cast
    ring
  have hTr : P1.trace = 1 ∧ P2.trace = 1 ∧ P3.trace = 2 ∧ P5.trace = 4 :=
    ⟨hTr_helper P1_30 1 ht1, hTr_helper P2_30 1 ht2,
     hTr_helper P3_30 2 ht3, hTr_helper P5_30 4 ht5⟩
  have hRank_helper : ∀ (P : Matrix (Fin 8) (Fin 8) ℚ) (d : ℕ),
      P * P = P → P.trace = (d : ℚ) →
      Module.finrank ℚ (LinearMap.range (Matrix.toLin' P)) = d := by
    intro P d hpp htr
    have hproj : LinearMap.IsProj (LinearMap.range (Matrix.toLin' P)) (Matrix.toLin' P) :=
      ⟨LinearMap.mem_range_self _, fun _ ⟨y, hy⟩ => by
        subst hy; rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hpp]⟩
    have htr_lin : LinearMap.trace ℚ (Fin 8 → ℚ) (Matrix.toLin' P) = (d : ℚ) := by
      rw [Matrix.trace_toLin'_eq, htr]
    rw [hproj.trace] at htr_lin
    exact Nat.cast_injective htr_lin
  exact ⟨hsum, hIdem, hOrth, hComm, hAnn, hTr,
    ⟨hRank_helper P1 1 hIdem.1 hTr.1, hRank_helper P2 1 hIdem.2.1 hTr.2.1,
     hRank_helper P3 2 hIdem.2.2.1 hTr.2.2.1, hRank_helper P5 4 hIdem.2.2.2 hTr.2.2.2⟩⟩

end Physics.Tick.ThreeRings
