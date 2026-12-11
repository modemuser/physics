import Mathlib
import Physics.E8.Basic

/-!
# The hand lag

**Records:** CRY-1122
**Shows:**
- `lagged_block_eq` & `hand_step_inv`: abstract block identities over any commutative ring.
- `walk_matrices_identities`: exact `8 × 8` rational identities for `S8Q, RevQ, PiQ, T1Q, LQ, RQ`.
- `lagged_R_is_L_inv_conj`: exact 3D polynomial relation `U_R_lag(q) = Pi * U_L_inv(q) * Piᵀ`.
- `lagged_step_equiv_Pi`, `lagged_parity_X16`, `W_lag_det_one`: exact `16 × 16` conjugations, parity, and `det = 1`.
- `charpoly_1d_exact`, `rest_charpoly_exact`, `second_order_mass_shell`: exact factorised charpolys and mass shell.
**Does not show:**
- Eight-link coin `S8`, reversal `Rev`, link quaternion generators `L_0..L_2, R_0..R_2`, and swap `T1` (`sims/run1660`, `sims/run1803`).
- Orthogonality constraints `c_a^2 + s_a^2 = 1`, `cm^2 + sm^2 = 1`, and `iu^2 = -1`.
- Symbolic factorisation of `det(λ I_16 - W_lag)` in general 3D off-axis momenta `(q_0, q_1, q_2)`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheHandLag

open Matrix

set_option maxHeartbeats 2000000

section BlockHelpers
variable {R : Type*} [CommRing R]

lemma sum_fin_add {m n : ℕ} (f : Fin m ⊕ Fin n → R) :
    ∑ x : Fin (m + n), f ((finSumFinEquiv (m := m) (n := n)).symm x) = ∑ y : Fin m ⊕ Fin n, f y :=
  Equiv.sum_comp (finSumFinEquiv (m := m) (n := n)).symm f

def blk44 (A B : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

def blk8 (A B : Matrix (Fin 8) (Fin 8) R) : Matrix (Fin 16) (Fin 16) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

def block16 (B0 B1 B2 B3 : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 16) (Fin 16) R :=
  blk8 (blk44 B0 B1) (blk44 B2 B3)

lemma blk44_mul (A1 B1 A2 B2 : Matrix (Fin 4) (Fin 4) R) :
    blk44 A1 B1 * blk44 A2 B2 = blk44 (A1 * A2) (B1 * B2) := by
  ext i j
  simp only [blk44, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [sum_fin_add (m := 4) (n := 4) (fun y =>
    Matrix.fromBlocks A1 0 0 B1 ((finSumFinEquiv (m := 4) (n := 4)).symm i) y *
    Matrix.fromBlocks A2 0 0 B2 y ((finSumFinEquiv (m := 4) (n := 4)).symm j))]
  simp only [Fintype.sum_sum_type]
  cases (finSumFinEquiv (m := 4) (n := 4)).symm i <;>
    cases (finSumFinEquiv (m := 4) (n := 4)).symm j <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply]

lemma blk8_mul (A1 B1 A2 B2 : Matrix (Fin 8) (Fin 8) R) :
    blk8 A1 B1 * blk8 A2 B2 = blk8 (A1 * A2) (B1 * B2) := by
  ext i j
  simp only [blk8, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [sum_fin_add (m := 8) (n := 8) (fun y =>
    Matrix.fromBlocks A1 0 0 B1 ((finSumFinEquiv (m := 8) (n := 8)).symm i) y *
    Matrix.fromBlocks A2 0 0 B2 y ((finSumFinEquiv (m := 8) (n := 8)).symm j))]
  simp only [Fintype.sum_sum_type]
  cases (finSumFinEquiv (m := 8) (n := 8)).symm i <;>
    cases (finSumFinEquiv (m := 8) (n := 8)).symm j <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply]

lemma swap_conj_blk {n : ℕ} (X Y A B : Matrix (Fin n) (Fin n) R) :
    Matrix.reindex (finSumFinEquiv (m := n) (n := n)) (finSumFinEquiv (m := n) (n := n)) (Matrix.fromBlocks 0 X Y 0) *
    Matrix.reindex (finSumFinEquiv (m := n) (n := n)) (finSumFinEquiv (m := n) (n := n)) (Matrix.fromBlocks A 0 0 B) *
    Matrix.reindex (finSumFinEquiv (m := n) (n := n)) (finSumFinEquiv (m := n) (n := n)) (Matrix.fromBlocks 0 X Y 0) =
      Matrix.reindex (finSumFinEquiv (m := n) (n := n)) (finSumFinEquiv (m := n) (n := n)) (Matrix.fromBlocks (X * B * Y) 0 0 (Y * A * X)) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [sum_fin_add (m := n) (n := n) (fun y =>
    (∑ k : Fin (n + n), Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) X Y 0
        ((finSumFinEquiv (m := n) (n := n)).symm i) ((finSumFinEquiv (m := n) (n := n)).symm k) *
      Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin n) R) 0 B ((finSumFinEquiv (m := n) (n := n)).symm k) y) *
    Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) X Y 0 y ((finSumFinEquiv (m := n) (n := n)).symm j))]
  have hinner : ∀ y : Fin n ⊕ Fin n,
      (∑ k : Fin (n + n), Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) X Y 0
          ((finSumFinEquiv (m := n) (n := n)).symm i) ((finSumFinEquiv (m := n) (n := n)).symm k) *
        Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin n) R) 0 B ((finSumFinEquiv (m := n) (n := n)).symm k) y) =
      (∑ z : Fin n ⊕ Fin n, Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) X Y 0
          ((finSumFinEquiv (m := n) (n := n)).symm i) z *
        Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin n) R) 0 B z y) :=
    fun y => sum_fin_add (m := n) (n := n) (fun z =>
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) X Y 0 ((finSumFinEquiv (m := n) (n := n)).symm i) z *
      Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin n) R) 0 B z y)
  simp only [hinner, Fintype.sum_sum_type]
  cases (finSumFinEquiv (m := n) (n := n)).symm i <;>
    cases (finSumFinEquiv (m := n) (n := n)).symm j <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc] <;> rw [Finset.sum_comm]

lemma det4x4_eq (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 -
               M 1 3 * M 2 2 * M 3 1 - M 1 2 * M 2 1 * M 3 3 - M 1 1 * M 2 3 * M 3 2) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 + M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 -
               M 1 3 * M 2 2 * M 3 0 - M 1 2 * M 2 0 * M 3 3 - M 1 0 * M 2 3 * M 3 2) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 + M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 -
               M 1 3 * M 2 1 * M 3 0 - M 1 1 * M 2 0 * M 3 3 - M 1 0 * M 2 3 * M 3 1) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 -
               M 1 2 * M 2 1 * M 3 0 - M 1 1 * M 2 0 * M 3 2 - M 1 0 * M 2 2 * M 3 1) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.isValue, Fin.succAbove]
  norm_num; ring

lemma blk44_one : blk44 (1 : Matrix (Fin 4) (Fin 4) R) 1 = 1 := by
  simp [blk44, ← Matrix.fromBlocks_one]

lemma blk8_one : blk8 (1 : Matrix (Fin 8) (Fin 8) R) 1 = 1 := by
  simp [blk8, ← Matrix.fromBlocks_one]

lemma blk44_smul (r : R) (A B : Matrix (Fin 4) (Fin 4) R) : blk44 (r • A) (r • B) = r • blk44 A B := by
  ext i j; simp only [blk44, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  rcases (finSumFinEquiv (m := 4) (n := 4)).symm i with i | i <;>
    rcases (finSumFinEquiv (m := 4) (n := 4)).symm j with j | j <;> simp

lemma blk8_smul (r : R) (A B : Matrix (Fin 8) (Fin 8) R) : blk8 (r • A) (r • B) = r • blk8 A B := by
  ext i j; simp only [blk8, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  rcases (finSumFinEquiv (m := 8) (n := 8)).symm i with i | i <;>
    rcases (finSumFinEquiv (m := 8) (n := 8)).symm j with j | j <;> simp

lemma blk44_add (A1 B1 A2 B2 : Matrix (Fin 4) (Fin 4) R) : blk44 (A1 + A2) (B1 + B2) = blk44 A1 B1 + blk44 A2 B2 := by
  ext i j; simp only [blk44, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
  rcases (finSumFinEquiv (m := 4) (n := 4)).symm i with i | i <;>
    rcases (finSumFinEquiv (m := 4) (n := 4)).symm j with j | j <;> simp

lemma blk8_add (A1 B1 A2 B2 : Matrix (Fin 8) (Fin 8) R) : blk8 (A1 + A2) (B1 + B2) = blk8 A1 B1 + blk8 A2 B2 := by
  ext i j; simp only [blk8, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
  rcases (finSumFinEquiv (m := 8) (n := 8)).symm i with i | i <;>
    rcases (finSumFinEquiv (m := 8) (n := 8)).symm j with j | j <;> simp

lemma blk44_transpose (A B : Matrix (Fin 4) (Fin 4) R) : (blk44 A B)ᵀ = blk44 Aᵀ Bᵀ := by
  ext i j; simp only [blk44, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  rcases (finSumFinEquiv (m := 4) (n := 4)).symm i with i | i <;>
    rcases (finSumFinEquiv (m := 4) (n := 4)).symm j with j | j <;> simp

lemma blk8_transpose (A B : Matrix (Fin 8) (Fin 8) R) : (blk8 A B)ᵀ = blk8 Aᵀ Bᵀ := by
  ext i j; simp only [blk8, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  rcases (finSumFinEquiv (m := 8) (n := 8)).symm i with i | i <;>
    rcases (finSumFinEquiv (m := 8) (n := 8)).symm j with j | j <;> simp

lemma blk8_det (A B : Matrix (Fin 8) (Fin 8) R) : (blk8 A B).det = A.det * B.det := by
  rw [blk8, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

lemma blk44_det (A B : Matrix (Fin 4) (Fin 4) R) : (blk44 A B).det = A.det * B.det := by
  rw [blk44, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

lemma block16_det (B0 B1 B2 B3 : Matrix (Fin 4) (Fin 4) R) :
    (block16 B0 B1 B2 B3).det = B0.det * B1.det * B2.det * B3.det := by
  rw [block16, blk8_det, blk44_det, blk44_det]; ring

lemma det_conj_eq {n : Type*} [DecidableEq n] [Fintype n] (P Pinv M : Matrix n n R)
    (hinv : Pinv * P = 1) : (Pinv * M * P).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have hd : Pinv.det * P.det = 1 := by rw [← Matrix.det_mul, hinv, Matrix.det_one]
  calc Pinv.det * M.det * P.det = M.det * (Pinv.det * P.det) := by ring
    _ = M.det := by rw [hd, mul_one]

lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
               M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1)
    - M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
               M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0)
    + M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
               M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0)
    - M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
               M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.isValue, Fin.succAbove]
  norm_num
  ring

-- 1. Abstract ring identities
theorem lagged_block_eq (Rev S8 : Matrix (Fin 8) (Fin 8) R) (A B : Matrix (Fin 4) (Fin 4) R)
    (hS8 : S8 * S8 = 1) (hcomm : Rev * S8 = S8 * Rev) :
    S8 * (Rev * blk44 A B * S8) * S8 = S8 * Rev * blk44 A B ∧
    S8 * (Rev * blk44 A B * S8) * S8 = Rev * S8 * blk44 A B := by
  have h1 : S8 * (Rev * blk44 A B * S8) * S8 = S8 * Rev * blk44 A B := by
    calc S8 * (Rev * blk44 A B * S8) * S8
        = S8 * Rev * blk44 A B * (S8 * S8) := by simp only [Matrix.mul_assoc]
      _ = S8 * Rev * blk44 A B := by rw [hS8, Matrix.mul_one]
  refine ⟨h1, ?_⟩
  rw [h1, ← hcomm]

theorem hand_step_inv (Rev S8 : Matrix (Fin 8) (Fin 8) R) (A B Ainv Binv : Matrix (Fin 4) (Fin 4) R)
    (hS8 : S8 * S8 = 1) (hRev : Rev * Rev = 1)
    (hA : A * Ainv = 1) (hB : B * Binv = 1) (hA' : Ainv * A = 1) (hB' : Binv * B = 1) :
    (Rev * blk44 A B * S8) * (S8 * blk44 Ainv Binv * Rev) = 1 ∧
    (S8 * blk44 Ainv Binv * Rev) * (Rev * blk44 A B * S8) = 1 := by
  constructor
  · calc (Rev * blk44 A B * S8) * (S8 * blk44 Ainv Binv * Rev)
        = Rev * (blk44 A B * ((S8 * S8) * blk44 Ainv Binv)) * Rev := by simp only [Matrix.mul_assoc]
      _ = Rev * (blk44 A B * blk44 Ainv Binv) * Rev := by rw [hS8, Matrix.one_mul]
      _ = Rev * blk44 (A * Ainv) (B * Binv) * Rev := by rw [blk44_mul]
      _ = Rev * 1 * Rev := by rw [hA, hB, blk44_one]
      _ = Rev * Rev := by rw [Matrix.mul_one]
      _ = 1 := hRev
  · calc (S8 * blk44 Ainv Binv * Rev) * (Rev * blk44 A B * S8)
        = S8 * (blk44 Ainv Binv * ((Rev * Rev) * blk44 A B)) * S8 := by simp only [Matrix.mul_assoc]
      _ = S8 * (blk44 Ainv Binv * blk44 A B) * S8 := by rw [hRev, Matrix.one_mul]
      _ = S8 * blk44 (Ainv * A) (Binv * B) * S8 := by rw [blk44_mul]
      _ = S8 * 1 * S8 := by rw [hA', hB', blk44_one]
      _ = S8 * S8 := by rw [Matrix.mul_one]
      _ = 1 := hS8

end BlockHelpers

-- 2. Pure-Z constant matrices and fast decide +kernel identities
def fourS8Z : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![-3, 1, 1, 1, 1, 1, 1, 1],
    ![1, -3, 1, 1, 1, 1, 1, 1],
    ![1, 1, -3, 1, 1, 1, 1, 1],
    ![1, 1, 1, -3, 1, 1, 1, 1],
    ![1, 1, 1, 1, -3, 1, 1, 1],
    ![1, 1, 1, 1, 1, -3, 1, 1],
    ![1, 1, 1, 1, 1, 1, -3, 1],
    ![1, 1, 1, 1, 1, 1, 1, -3]]
def RevZ : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0]]
def twoPi4Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, -1, -1, -1],
    ![-1, -1, -1, 1],
    ![-1, 1, -1, -1],
    ![-1, -1, 1, -1]]
def twoPiZ : Matrix (Fin 8) (Fin 8) ℤ := blk44 twoPi4Z twoPi4Z
def fourT1Z : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![3, -1, -1, -1, 1, 1, 1, 1],
    ![-1, -1, -1, 3, 1, 1, 1, 1],
    ![-1, 3, -1, -1, 1, 1, 1, 1],
    ![-1, -1, 3, -1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 3, -1, -1, -1],
    ![1, 1, 1, 1, -1, -1, -1, 3],
    ![1, 1, 1, 1, -1, 3, -1, -1],
    ![1, 1, 1, 1, -1, -1, 3, -1]]
def LZ : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 =>
  ![![0, -1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, -1],
    ![0, 0, 1, 0]]
  | 1 =>
  ![![0, 0, -1, 0],
    ![0, 0, 0, 1],
    ![1, 0, 0, 0],
    ![0, -1, 0, 0]]
  | 2 =>
  ![![0, 0, 0, -1],
    ![0, 0, -1, 0],
    ![0, 1, 0, 0],
    ![1, 0, 0, 0]]
def RZ : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 =>
  ![![0, -1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, -1, 0]]
  | 1 =>
  ![![0, 0, -1, 0],
    ![0, 0, 0, -1],
    ![1, 0, 0, 0],
    ![0, 1, 0, 0]]
  | 2 =>
  ![![0, 0, 0, -1],
    ![0, 0, 1, 0],
    ![0, -1, 0, 0],
    ![1, 0, 0, 0]]
def Q8Z : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, -1, 1, -1, 1, -1, 1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, -1, 1, 1, -1, -1, 1],
    ![1, 1, -1, -1, 1, 1, -1, -1],
    ![1, -1, 1, -1, -1, 1, -1, 1],
    ![1, 1, 1, 1, -1, -1, -1, -1],
    ![1, -1, -1, 1, -1, 1, 1, -1],
    ![1, 1, -1, -1, -1, -1, 1, 1]]
def HrevZ : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 0, 0, 0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1],
    ![1, 0, 0, 0, -1, 0, 0, 0],
    ![0, 1, 0, 0, 0, -1, 0, 0],
    ![0, 0, 1, 0, 0, 0, -1, 0],
    ![0, 0, 0, 1, 0, 0, 0, -1]]
def diagS8Vec : Fin 8 → ℤ := ![32, -32, -32, -32, -32, -32, -32, -32]
def diagRevVec : Fin 8 → ℤ := ![2, 2, 2, 2, -2, -2, -2, -2]
def P16Z : Matrix (Fin 16) (Fin 16) ℤ :=
  ![![1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0],
    ![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
    ![1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0],
    ![1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0],
    ![1, -1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0],
    ![1, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0],
    ![1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0],
    ![1, 1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0],
    ![0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, -1, 1],
    ![0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 0, 1, 1],
    ![0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 1, -1, 0, 0, -1, -1],
    ![0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, 1, 0, 0, 1, -1],
    ![0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, 0, 0, 1, -1],
    ![0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, -1, -1],
    ![0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, 1, 0, 0, 1, 1],
    ![0, 0, -1, 1, 0, 0, 1, -1, 0, 0, -1, -1, 0, 0, -1, 1]]
def eightP16invZ : Matrix (Fin 16) (Fin 16) ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, -1, 1, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 1, -1, -1, 1],
    ![1, 1, -1, -1, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 1, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, -1, 1, -1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 1, 1, -1, -1],
    ![1, 1, 1, 1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, -1, 1, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, -1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, -1, 1, 1, -1],
    ![1, 1, -1, -1, -1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 1, -1, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 1, -1, 1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, -1, -1, 1, 1]]
def swap8Z (A B C D : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)
def fourX16Z : Matrix (Fin 16) (Fin 16) ℤ := swap8Z 0 fourT1Zᵀ fourT1Z 0
def twoXpiZ : Matrix (Fin 16) (Fin 16) ℤ := swap8Z 0 (-twoPiZᵀ) (-twoPiZ) 0
def XstdZ : Matrix (Fin 16) (Fin 16) ℤ := swap8Z 0 1 1 0
def fourMccZ : Matrix (Fin 16) (Fin 16) ℤ :=
  ![![1, 1, 1, 1, -3, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, -3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, -3, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, -3, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-3, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, -3, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, -3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, -3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, -3, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, -3, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, -3, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, -3],
    ![0, 0, 0, 0, 0, 0, 0, 0, -3, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -3, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, -3, 1, 1, 1, 1]]
def fourMcsZ : Matrix (Fin 16) (Fin 16) ℤ :=
  ![![1, 1, 1, 1, 1, -3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, -1, -1, -1, 3, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1, 1, -3, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, -1, -1, -1, -1, -1, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, -3, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![3, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, -3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, -1, 3, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, -1, -3, 1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 3, 1, 1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, -1, 1, 1, 3],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, -1, 1, -3, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, -3, 1, -1, -1, 1, 1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 1, -1, -1, 1, 1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 3, -1, 1, 1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -3, -1, -1, 1, 1, -1]]
def fourMscZ : Matrix (Fin 16) (Fin 16) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, -2, -2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, -2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -2, 2, -2, -2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -2, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -2, -2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-2, -2, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-2, 2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-2, -2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def fourMssZ : Matrix (Fin 16) (Fin 16) ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, 2, 0, 0, 0, 0],
    ![-2, 0, -2, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 2, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 2, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-2, 0, -2, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, -2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, -2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -2, 0, 2, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def Bcc0Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0],
    ![0, -1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, -1]]
def Bcc1Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![-1, 0, 0, 0],
    ![0, -1, 0, 0],
    ![0, 0, -1, 0],
    ![0, 0, 0, -1]]
def Bcc2Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]
def Bcc3Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]
def Bcs0Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0],
    ![-1, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, 1, 0]]
def Bcs1Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, -1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, -1, 0]]
def Bcs2Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0],
    ![-1, 0, 0, 0],
    ![0, 0, 0, -1],
    ![0, 0, 1, 0]]
def Bcs3Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0],
    ![-1, 0, 0, 0],
    ![0, 0, 0, -1],
    ![0, 0, 1, 0]]
def Bsc0Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0],
    ![0, 0, 0, -1],
    ![1, 0, 0, 0],
    ![0, -1, 0, 0]]
def Bsc1Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, -1, 0],
    ![0, 0, 0, -1],
    ![-1, 0, 0, 0],
    ![0, -1, 0, 0]]
def Bsc2Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![1, 0, 0, 0],
    ![0, 1, 0, 0]]
def Bsc3Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![1, 0, 0, 0],
    ![0, 1, 0, 0]]
def Bss0Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 0, 1],
    ![0, 0, 1, 0],
    ![0, -1, 0, 0],
    ![-1, 0, 0, 0]]
def Bss1Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 0, 1],
    ![0, 0, -1, 0],
    ![0, -1, 0, 0],
    ![1, 0, 0, 0]]
def Bss2Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 0, -1],
    ![0, 0, 1, 0],
    ![0, 1, 0, 0],
    ![-1, 0, 0, 0]]
def Bss3Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 0, 0, -1],
    ![0, 0, 1, 0],
    ![0, 1, 0, 0],
    ![-1, 0, 0, 0]]

private lemma z_S8_sq : fourS8Z * fourS8Z = (16 : ℤ) • 1 := by decide +kernel
private lemma z_Rev_sq : RevZ * RevZ = 1 := by decide +kernel
private lemma z_S8_Rev : fourS8Z * RevZ = RevZ * fourS8Z := by decide +kernel
private lemma z_Pi4_orth : twoPi4Z * twoPi4Zᵀ = (4 : ℤ) • 1 := by decide +kernel
private lemma z_Pi4_orth' : twoPi4Zᵀ * twoPi4Z = (4 : ℤ) • 1 := by decide +kernel
private lemma z_T1_eq : (2 : ℤ) • fourT1Z = -fourS8Z * twoPiZ := by decide +kernel
private lemma z_T1_orth' : fourT1Zᵀ * fourT1Z = (16 : ℤ) • 1 := by decide +kernel
private lemma z_T1_orth : fourT1Z * fourT1Zᵀ = (16 : ℤ) • 1 := by decide +kernel
private lemma z_Pi4_LR : ∀ a : Fin 3, twoPi4Z * LZ a * twoPi4Zᵀ = (-4 : ℤ) • RZ a := by intro a; fin_cases a <;> decide +kernel
private lemma z_LR_alg : ∀ a : Fin 3, (LZ a) * (LZ a) = -1 ∧ (LZ a)ᵀ = -LZ a ∧ (RZ a) * (RZ a) = -1 ∧ (RZ a)ᵀ = -RZ a := by
  intro a; fin_cases a <;> decide +kernel
private lemma z_Pi_S8 : twoPiZ * fourS8Z = fourS8Z * twoPiZ := by decide +kernel
private lemma z_Pi_Rev : twoPiZ * RevZ = RevZ * twoPiZ := by decide +kernel
private lemma z_Rev_T1 : RevZ * fourT1Z = fourT1Z * RevZ := by decide +kernel
private lemma z_S8_symm : fourS8Zᵀ = fourS8Z := by decide +kernel
private lemma z_Q8_orth : Q8Zᵀ * Q8Z = (8 : ℤ) • 1 := by decide +kernel
private lemma z_Q8_diag : Q8Zᵀ * fourS8Z * Q8Z = Matrix.diagonal diagS8Vec := by decide +kernel
private lemma z_Hrev_sq : HrevZ * HrevZ = (2 : ℤ) • 1 := by decide +kernel
private lemma z_Hrev_diag : HrevZ * RevZ * HrevZ = Matrix.diagonal diagRevVec := by decide +kernel
private lemma z_P16_inv : eightP16invZ * P16Z = (8 : ℤ) • 1 := by decide +kernel
private lemma z_Mcc_blk : eightP16invZ * fourMccZ * P16Z = (32 : ℤ) • block16 Bcc0Z Bcc1Z Bcc2Z Bcc3Z := by decide +kernel
private lemma z_Mcs_blk : eightP16invZ * fourMcsZ * P16Z = (32 : ℤ) • block16 Bcs0Z Bcs1Z Bcs2Z Bcs3Z := by decide +kernel
private lemma z_Msc_blk : eightP16invZ * fourMscZ * P16Z = (32 : ℤ) • block16 Bsc0Z Bsc1Z Bsc2Z Bsc3Z := by decide +kernel
private lemma z_Mss_blk : eightP16invZ * fourMssZ * P16Z = (32 : ℤ) • block16 Bss0Z Bss1Z Bss2Z Bss3Z := by decide +kernel
private lemma z_Mcc_def : (16 : ℤ) • fourMccZ = blk8 ((16 : ℤ) • (RevZ * fourS8Z)) (fourS8Z * (RevZ * fourS8Z) * fourS8Z) := by decide +kernel
private lemma z_Mcs_def : (16 : ℤ) • fourMcsZ = blk8 ((16 : ℤ) • (RevZ * blk44 (-LZ 0) (-LZ 0) * fourS8Z)) (fourS8Z * (RevZ * blk44 (-RZ 0) (-RZ 0) * fourS8Z) * fourS8Z) := by decide +kernel
private lemma z_Msc_def : (4 : ℤ) • fourMscZ = -fourX16Z * fourMccZ := by decide +kernel
private lemma z_Mss_def : (4 : ℤ) • fourMssZ = -fourX16Z * fourMcsZ := by decide +kernel
private lemma z_X16_blk_S8 : blk8 ((4 : ℤ) • 1) fourS8Z * fourX16Z * blk8 ((4 : ℤ) • 1) fourS8Z = (32 : ℤ) • twoXpiZ := by decide +kernel
private lemma z_X16_blk_T1 : (blk8 ((4 : ℤ) • 1) (-fourT1Z))ᵀ * fourX16Z * blk8 ((4 : ℤ) • 1) (-fourT1Z) = (-64 : ℤ) • XstdZ := by decide +kernel
private lemma z_X16_sq : fourX16Z * fourX16Z = (16 : ℤ) • 1 := by decide +kernel
private lemma z_Rev_swap : RevZ = Matrix.reindex (finSumFinEquiv (m := 4) (n := 4)) (finSumFinEquiv (m := 4) (n := 4)) (Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℤ) 1 1 0) := by decide +kernel

def liftQ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
def S8Q : Matrix (Fin 8) (Fin 8) ℚ := (1 / 4 : ℚ) • liftQ fourS8Z
def RevQ : Matrix (Fin 8) (Fin 8) ℚ := liftQ RevZ
def Pi4Q : Matrix (Fin 4) (Fin 4) ℚ := (1 / 2 : ℚ) • liftQ twoPi4Z
def PiQ : Matrix (Fin 8) (Fin 8) ℚ := blk44 Pi4Q Pi4Q
def T1Q : Matrix (Fin 8) (Fin 8) ℚ := (1 / 4 : ℚ) • liftQ fourT1Z
def LQ (a : Fin 3) : Matrix (Fin 4) (Fin 4) ℚ := liftQ (LZ a)
def RQ (a : Fin 3) : Matrix (Fin 4) (Fin 4) ℚ := liftQ (RZ a)

section LiftZ
variable {R : Type*} [CommRing R]

def liftZ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) R :=
  M.map (Int.castRingHom R)

lemma liftZ_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (B : Matrix (Fin k) (Fin n) ℤ) :
    liftZ (R := R) (A * B) = liftZ (R := R) A * liftZ (R := R) B := Matrix.map_mul
lemma liftZ_one {n : ℕ} : (liftZ (1 : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) R) = 1 := by
  simp [liftZ]
lemma liftZ_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : liftZ (R := R) (-A) = -liftZ (R := R) A := by
  ext i j; simp [liftZ]
lemma liftZ_smul {m n : ℕ} (c : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    liftZ (R := R) (c • A) = (c : R) • liftZ (R := R) A := by
  ext i j; simp [liftZ]
lemma liftZ_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : liftZ (R := R) Aᵀ = (liftZ (R := R) A)ᵀ := by
  rw [liftZ, Matrix.transpose_map]; rfl
lemma liftZ_blk44 (A B : Matrix (Fin 4) (Fin 4) ℤ) : liftZ (R := R) (blk44 A B) = blk44 (liftZ (R := R) A) (liftZ (R := R) B) := by
  ext i j; simp only [liftZ, blk44, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (finSumFinEquiv (m := 4) (n := 4)).symm i with i | i <;> rcases (finSumFinEquiv (m := 4) (n := 4)).symm j with j | j <;> simp
lemma liftZ_blk8 (A B : Matrix (Fin 8) (Fin 8) ℤ) : liftZ (R := R) (blk8 A B) = blk8 (liftZ (R := R) A) (liftZ (R := R) B) := by
  ext i j; simp only [liftZ, blk8, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (finSumFinEquiv (m := 8) (n := 8)).symm i with i | i <;> rcases (finSumFinEquiv (m := 8) (n := 8)).symm j with j | j <;> simp
lemma liftZ_block16 (B0 B1 B2 B3 : Matrix (Fin 4) (Fin 4) ℤ) :
    liftZ (R := R) (block16 B0 B1 B2 B3) = block16 (liftZ (R := R) B0) (liftZ (R := R) B1) (liftZ (R := R) B2) (liftZ (R := R) B3) := by
  rw [block16, liftZ_blk8, liftZ_blk44, liftZ_blk44]; rfl

def RevR : Matrix (Fin 8) (Fin 8) R := liftZ RevZ
def LR (a : Fin 3) : Matrix (Fin 4) (Fin 4) R := liftZ (LZ a)
def RR (a : Fin 3) : Matrix (Fin 4) (Fin 4) R := liftZ (RZ a)
def XstdR : Matrix (Fin 16) (Fin 16) R := liftZ XstdZ
def P16R : Matrix (Fin 16) (Fin 16) R := liftZ P16Z
end LiftZ

section LagAlgebra
variable {R : Type*} [CommRing R] [Algebra ℚ R]

local notation "qR" => algebraMap ℚ R

lemma qR_mul (a b : ℚ) : qR a * qR b = qR (a * b) := (map_mul (algebraMap ℚ R) a b).symm
lemma qR_add (a b : ℚ) : qR a + qR b = qR (a + b) := (map_add (algebraMap ℚ R) a b).symm
lemma qR_one : qR 1 = 1 := map_one (algebraMap ℚ R)
lemma qR_zero : qR 0 = 0 := map_zero (algebraMap ℚ R)
lemma qR_int (z : ℤ) : (z : R) = qR (z : ℚ) := (map_intCast (algebraMap ℚ R) z).symm
lemma qR_nat (n : ℕ) : (n : R) = qR (n : ℚ) := (map_natCast (algebraMap ℚ R) n).symm
lemma qR_smul_z {m n : ℕ} (q : ℚ) (z : ℤ) (A : Matrix (Fin m) (Fin n) R) (h : q * (z : ℚ) = 1) :
    qR q • ((z : R) • A) = A := by
  rw [smul_smul, qR_int, qR_mul, h, qR_one, one_smul]
lemma qR_sq_smul_z {m n : ℕ} (q : ℚ) (z : ℤ) (A : Matrix (Fin m) (Fin n) R) (h : q * q * (z : ℚ) = 1) :
    qR q • (qR q • ((z : R) • A)) = A := by
  rw [smul_smul, smul_smul, qR_int, qR_mul, qR_mul, h, qR_one, one_smul]

def S8R : Matrix (Fin 8) (Fin 8) R := qR (1 / 4) • liftZ fourS8Z
def Pi4R : Matrix (Fin 4) (Fin 4) R := qR (1 / 2) • liftZ twoPi4Z
def PiR : Matrix (Fin 8) (Fin 8) R := blk44 Pi4R Pi4R
def T1R : Matrix (Fin 8) (Fin 8) R := qR (1 / 4) • liftZ fourT1Z
def X16R : Matrix (Fin 16) (Fin 16) R := qR (1 / 4) • liftZ fourX16Z
def XpiR : Matrix (Fin 16) (Fin 16) R := qR (1 / 2) • liftZ twoXpiZ
def P16invR : Matrix (Fin 16) (Fin 16) R := qR (1 / 8) • liftZ eightP16invZ

lemma S8R_sq : (S8R : Matrix (Fin 8) (Fin 8) R) * S8R = 1 := by
  rw [S8R, Matrix.smul_mul, Matrix.mul_smul, ← liftZ_mul (R := R), z_S8_sq, liftZ_smul, liftZ_one]
  exact qR_sq_smul_z (1 / 4) 16 1 (by norm_num)
lemma RevR_sq : (RevR : Matrix (Fin 8) (Fin 8) R) * RevR = 1 := by
  rw [RevR, ← liftZ_mul (R := R), z_Rev_sq, liftZ_one]
lemma S8R_RevR : (S8R : Matrix (Fin 8) (Fin 8) R) * RevR = RevR * S8R := by
  rw [S8R, RevR, Matrix.smul_mul, Matrix.mul_smul, ← liftZ_mul (R := R), z_S8_Rev, liftZ_mul (R := R)]
lemma Pi4R_orth : (Pi4R : Matrix (Fin 4) (Fin 4) R) * Pi4Rᵀ = 1 := by
  rw [Pi4R, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← liftZ_transpose, ← liftZ_mul (R := R), z_Pi4_orth, liftZ_smul, liftZ_one]
  exact qR_sq_smul_z (1 / 2) 4 1 (by norm_num)
lemma Pi4R_orth' : (Pi4R : Matrix (Fin 4) (Fin 4) R)ᵀ * Pi4R = 1 := by
  rw [Pi4R, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← liftZ_transpose, ← liftZ_mul (R := R), z_Pi4_orth', liftZ_smul, liftZ_one]
  exact qR_sq_smul_z (1 / 2) 4 1 (by norm_num)
lemma PiR_eq_blk : (PiR : Matrix (Fin 8) (Fin 8) R) = blk44 Pi4R Pi4R := rfl
lemma PiR_orth : (PiR : Matrix (Fin 8) (Fin 8) R) * PiRᵀ = 1 := by rw [PiR_eq_blk, blk44_transpose, blk44_mul, Pi4R_orth, blk44_one]
lemma PiR_orth' : (PiR : Matrix (Fin 8) (Fin 8) R)ᵀ * PiR = 1 := by rw [PiR_eq_blk, blk44_transpose, blk44_mul, Pi4R_orth', blk44_one]
lemma PiR_eq_twoPi : (PiR : Matrix (Fin 8) (Fin 8) R) = qR (1 / 2) • liftZ twoPiZ := by
  rw [PiR_eq_blk, Pi4R, blk44_smul, twoPiZ, liftZ_blk44]
lemma T1R_eq : (T1R : Matrix (Fin 8) (Fin 8) R) = -S8R * PiR := by
  have h : ((2 : ℤ) : R) • liftZ (R := R) fourT1Z = -liftZ (R := R) fourS8Z * liftZ twoPiZ := by
    rw [← liftZ_smul (R := R), z_T1_eq, liftZ_mul (R := R), liftZ_neg (R := R), Matrix.neg_mul]
  have hq2 : ((1 / 8 : ℚ) * (2 : ℤ)) = 1 / 4 := by norm_num
  have hq8 : (-(1 / 4 : ℚ) * (1 / 2)) = -(1 / 8 : ℚ) := by norm_num
  calc T1R = qR (1 / 8) • (((2 : ℤ) : R) • liftZ fourT1Z) := by
        rw [T1R, smul_smul, ← map_intCast (algebraMap ℚ R) 2, ← map_mul, hq2]
    _ = qR (1 / 8) • (-liftZ fourS8Z * liftZ twoPiZ) := by rw [h]
    _ = -S8R * PiR := by
        rw [S8R, PiR_eq_twoPi, Matrix.neg_mul, Matrix.neg_mul, smul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, qR_mul]
        rw [show ((1 / 4 : ℚ) * (1 / 2)) = 1 / 8 by norm_num]
lemma T1R_orth' : (T1R : Matrix (Fin 8) (Fin 8) R)ᵀ * T1R = 1 := by
  rw [T1R, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← liftZ_transpose, ← liftZ_mul (R := R), z_T1_orth', liftZ_smul, liftZ_one]
  exact qR_sq_smul_z (1 / 4) 16 1 (by norm_num)
lemma T1R_orth : (T1R : Matrix (Fin 8) (Fin 8) R) * T1Rᵀ = 1 := by
  rw [T1R, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← liftZ_transpose, ← liftZ_mul (R := R), z_T1_orth, liftZ_smul, liftZ_one]
  exact qR_sq_smul_z (1 / 4) 16 1 (by norm_num)
lemma PiR_S8R : (PiR : Matrix (Fin 8) (Fin 8) R) * S8R = S8R * PiR := by
  rw [PiR_eq_twoPi, S8R, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← liftZ_mul (R := R), ← liftZ_mul (R := R), z_Pi_S8, smul_smul, smul_smul, mul_comm]
lemma PiR_RevR : (PiR : Matrix (Fin 8) (Fin 8) R) * RevR = RevR * PiR := by
  rw [PiR_eq_twoPi, RevR, Matrix.smul_mul, Matrix.mul_smul, ← liftZ_mul (R := R), ← liftZ_mul (R := R), z_Pi_Rev]
lemma RevR_T1R : (RevR : Matrix (Fin 8) (Fin 8) R) * T1R = T1R * RevR := by
  rw [RevR, T1R, Matrix.mul_smul, Matrix.smul_mul, ← liftZ_mul (R := R), ← liftZ_mul (R := R), z_Rev_T1]
lemma PiRT_RevR : (PiR : Matrix (Fin 8) (Fin 8) R)ᵀ * RevR = RevR * PiRᵀ := by
  calc PiRᵀ * RevR = PiRᵀ * (RevR * (PiR * PiRᵀ)) := by rw [PiR_orth, Matrix.mul_one]
    _ = (PiRᵀ * PiR) * RevR * PiRᵀ := by rw [← Matrix.mul_assoc RevR, ← PiR_RevR]; simp only [Matrix.mul_assoc]
    _ = RevR * PiRᵀ := by rw [PiR_orth', Matrix.one_mul]
lemma S8R_transpose : (S8R : Matrix (Fin 8) (Fin 8) R)ᵀ = S8R := by
  rw [S8R, Matrix.transpose_smul, ← liftZ_transpose, z_S8_symm]

lemma RevR_eq_swap : (RevR : Matrix (Fin 8) (Fin 8) R) =
    Matrix.reindex (finSumFinEquiv (m := 4) (n := 4)) (finSumFinEquiv (m := 4) (n := 4)) (Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) R) 1 1 0) := by
  rw [RevR, z_Rev_swap]
  ext i j; simp only [liftZ, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (finSumFinEquiv (m := 4) (n := 4)).symm i with i | i <;>
    rcases (finSumFinEquiv (m := 4) (n := 4)).symm j with j | j <;> simp [Matrix.one_apply]

lemma RevR_blk44 (A B : Matrix (Fin 4) (Fin 4) R) : RevR * blk44 A B * RevR = blk44 B A := by
  rw [RevR_eq_swap, blk44, swap_conj_blk]
  simp only [Matrix.one_mul, Matrix.mul_one]; rfl

def F_op (G : Fin 3 → Matrix (Fin 4) (Fin 4) R) (a : Fin 3) (c s : R) : Matrix (Fin 4) (Fin 4) R :=
  c • (1 : Matrix (Fin 4) (Fin 4) R) - s • G a
def A_op (G : Fin 3 → Matrix (Fin 4) (Fin 4) R) (c0 s0 c1 s1 c2 s2 : R) : Matrix (Fin 4) (Fin 4) R :=
  F_op G 2 c2 s2 * F_op G 1 c1 s1 * F_op G 0 c0 s0
def B_op (G : Fin 3 → Matrix (Fin 4) (Fin 4) R) (c0 s0 c1 s1 c2 s2 : R) : Matrix (Fin 4) (Fin 4) R :=
  F_op G 0 c0 s0 * F_op G 1 c1 s1 * F_op G 2 c2 s2
def U_L (c0 s0 c1 s1 c2 s2 : R) : Matrix (Fin 8) (Fin 8) R :=
  RevR * blk44 (A_op LR c0 s0 c1 s1 c2 s2) (B_op LR c0 s0 c1 s1 c2 s2) * S8R
def U_L_inv (c0 s0 c1 s1 c2 s2 : R) : Matrix (Fin 8) (Fin 8) R :=
  S8R * blk44 (B_op LR c0 (-s0) c1 (-s1) c2 (-s2)) (A_op LR c0 (-s0) c1 (-s1) c2 (-s2)) * RevR
def U_R (c0 s0 c1 s1 c2 s2 : R) : Matrix (Fin 8) (Fin 8) R :=
  RevR * blk44 (A_op RR c0 s0 c1 s1 c2 s2) (B_op RR c0 s0 c1 s1 c2 s2) * S8R
def U_R_lag (c0 s0 c1 s1 c2 s2 : R) : Matrix (Fin 8) (Fin 8) R :=
  S8R * U_R c0 s0 c1 s1 c2 s2 * S8R

lemma Pi4R_conj_LR (a : Fin 3) : (Pi4R : Matrix (Fin 4) (Fin 4) R) * LR a * Pi4Rᵀ = -RR a := by
  rw [Pi4R, LR, RR, Matrix.transpose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [← liftZ_transpose (R := R), ← liftZ_mul (R := R), ← liftZ_mul (R := R), z_Pi4_LR a, liftZ_smul]
  rw [smul_smul, smul_smul, ← map_intCast (algebraMap ℚ R) (-4), ← map_mul, ← map_mul]
  have hq : ((1 / 2 : ℚ) * (1 / 2) * ((-4 : ℤ) : ℚ)) = -1 := by norm_num
  rw [hq, map_neg, map_one, neg_one_smul]

lemma Pi4_conj_F (a : Fin 3) (c s : R) : Pi4R * F_op LR a c s * Pi4Rᵀ = F_op RR a c (-s) := by
  have hc : (Pi4R : Matrix (Fin 4) (Fin 4) R) * LR a * Pi4Rᵀ = -RR a := Pi4R_conj_LR (R := R) a
  simp only [F_op, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Pi4R_orth, hc, smul_neg, sub_neg_eq_add]
  simp [sub_eq_add_neg]

lemma Pi4_conj_A (c0 s0 c1 s1 c2 s2 : R) : Pi4R * A_op LR c0 s0 c1 s1 c2 s2 * Pi4Rᵀ = A_op RR c0 (-s0) c1 (-s1) c2 (-s2) := by
  simp only [A_op]
  calc Pi4R * (F_op LR 2 c2 s2 * F_op LR 1 c1 s1 * F_op LR 0 c0 s0) * Pi4Rᵀ
      = (Pi4R * F_op LR 2 c2 s2 * Pi4Rᵀ) * (Pi4R * F_op LR 1 c1 s1 * Pi4Rᵀ) * (Pi4R * F_op LR 0 c0 s0 * Pi4Rᵀ) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pi4Rᵀ Pi4R, Pi4R_orth', Matrix.one_mul]
        rw [← Matrix.mul_assoc Pi4Rᵀ Pi4R, Pi4R_orth', Matrix.one_mul]
    _ = _ := by rw [Pi4_conj_F, Pi4_conj_F, Pi4_conj_F]

lemma Pi4_conj_B (c0 s0 c1 s1 c2 s2 : R) : Pi4R * B_op LR c0 s0 c1 s1 c2 s2 * Pi4Rᵀ = B_op RR c0 (-s0) c1 (-s1) c2 (-s2) := by
  simp only [B_op]
  calc Pi4R * (F_op LR 0 c0 s0 * F_op LR 1 c1 s1 * F_op LR 2 c2 s2) * Pi4Rᵀ
      = (Pi4R * F_op LR 0 c0 s0 * Pi4Rᵀ) * (Pi4R * F_op LR 1 c1 s1 * Pi4Rᵀ) * (Pi4R * F_op LR 2 c2 s2 * Pi4Rᵀ) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Pi4Rᵀ Pi4R, Pi4R_orth', Matrix.one_mul]
        rw [← Matrix.mul_assoc Pi4Rᵀ Pi4R, Pi4R_orth', Matrix.one_mul]
    _ = _ := by rw [Pi4_conj_F, Pi4_conj_F, Pi4_conj_F]

lemma F_op_LR_inv (a : Fin 3) (c s : R) (hcs : c^2 + s^2 = 1) :
    F_op LR a c s * F_op LR a c (-s) = 1 ∧ F_op LR a c (-s) * F_op LR a c s = 1 := by
  have hGa : (LR (R := R) a : Matrix (Fin 4) (Fin 4) R) * LR a = -1 := by rw [LR, ← liftZ_mul (R := R), (z_LR_alg a).1, liftZ_neg (R := R), liftZ_one (R := R)]
  constructor <;> {
    simp only [F_op, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hGa]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply, smul_eq_mul]
    linear_combination (if i = j then (1 : R) else 0) * hcs }

theorem lagged_R_is_L_inv_conj (c0 s0 c1 s1 c2 s2 : R)
    (h0 : c0^2 + s0^2 = 1) (h1 : c1^2 + s1^2 = 1) (h2 : c2^2 + s2^2 = 1) :
    U_L c0 s0 c1 s1 c2 s2 * U_L_inv c0 s0 c1 s1 c2 s2 = 1 ∧
    PiR * U_L c0 s0 c1 s1 c2 s2 * PiRᵀ = U_R c0 (-s0) c1 (-s1) c2 (-s2) ∧
    U_R_lag c0 s0 c1 s1 c2 s2 = PiR * U_L_inv c0 s0 c1 s1 c2 s2 * PiRᵀ := by
  have hF0 := F_op_LR_inv (R := R) 0 c0 s0 h0
  have hF1 := F_op_LR_inv (R := R) 1 c1 s1 h1
  have hF2 := F_op_LR_inv (R := R) 2 c2 s2 h2
  have hAB : A_op LR c0 s0 c1 s1 c2 s2 * B_op LR c0 (-s0) c1 (-s1) c2 (-s2) = 1 ∧
      B_op LR c0 s0 c1 s1 c2 s2 * A_op LR c0 (-s0) c1 (-s1) c2 (-s2) = 1 := by
    constructor <;> simp only [A_op, B_op, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc (F_op LR 0 c0 s0), hF0.1, Matrix.one_mul, ← Matrix.mul_assoc (F_op LR 1 c1 s1), hF1.1, Matrix.one_mul, hF2.1]
    · rw [← Matrix.mul_assoc (F_op LR 2 c2 s2), hF2.1, Matrix.one_mul, ← Matrix.mul_assoc (F_op LR 1 c1 s1), hF1.1, Matrix.one_mul, hF0.1]
  have hBA : B_op LR c0 (-s0) c1 (-s1) c2 (-s2) * A_op LR c0 s0 c1 s1 c2 s2 = 1 ∧
      A_op LR c0 (-s0) c1 (-s1) c2 (-s2) * B_op LR c0 s0 c1 s1 c2 s2 = 1 := by
    constructor <;> simp only [A_op, B_op, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc (F_op LR 2 c2 (-s2)), hF2.2, Matrix.one_mul, ← Matrix.mul_assoc (F_op LR 1 c1 (-s1)), hF1.2, Matrix.one_mul, hF0.2]
    · rw [← Matrix.mul_assoc (F_op LR 0 c0 (-s0)), hF0.2, Matrix.one_mul, ← Matrix.mul_assoc (F_op LR 1 c1 (-s1)), hF1.2, Matrix.one_mul, hF2.2]
  have hinv := (hand_step_inv RevR S8R (A_op LR c0 s0 c1 s1 c2 s2) (B_op LR c0 s0 c1 s1 c2 s2)
    (B_op LR c0 (-s0) c1 (-s1) c2 (-s2)) (A_op LR c0 (-s0) c1 (-s1) c2 (-s2)) S8R_sq RevR_sq hAB.1 hAB.2 hBA.1 hBA.2).1
  refine ⟨hinv, ?_, ?_⟩
  · calc PiR * U_L c0 s0 c1 s1 c2 s2 * PiRᵀ
        = (PiR * RevR) * blk44 (A_op LR c0 s0 c1 s1 c2 s2) (B_op LR c0 s0 c1 s1 c2 s2) * (S8R * PiRᵀ) := by
          simp only [U_L, Matrix.mul_assoc]
      _ = RevR * (PiR * blk44 (A_op LR c0 s0 c1 s1 c2 s2) (B_op LR c0 s0 c1 s1 c2 s2) * PiRᵀ) * S8R := by
          rw [PiR_RevR (R := R)]; have : (S8R : Matrix (Fin 8) (Fin 8) R) * PiRᵀ = PiRᵀ * S8R := by
            calc S8R * PiRᵀ = PiRᵀ * (PiR * S8R) * PiRᵀ := by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc PiRᵀ PiR, PiR_orth' (R := R), Matrix.one_mul]
              _ = PiRᵀ * S8R := by rw [PiR_S8R (R := R)]; simp only [Matrix.mul_assoc, PiR_orth (R := R), Matrix.mul_one]
          rw [this]; simp only [Matrix.mul_assoc]
      _ = RevR * blk44 (A_op RR c0 (-s0) c1 (-s1) c2 (-s2)) (B_op RR c0 (-s0) c1 (-s1) c2 (-s2)) * S8R := by
          rw [PiR_eq_blk, blk44_transpose, blk44_mul, blk44_mul, Pi4_conj_A, Pi4_conj_B]
      _ = U_R c0 (-s0) c1 (-s1) c2 (-s2) := rfl
  · have hblk_conj : PiR * blk44 (B_op LR c0 (-s0) c1 (-s1) c2 (-s2)) (A_op LR c0 (-s0) c1 (-s1) c2 (-s2)) * PiRᵀ =
        blk44 (B_op RR c0 s0 c1 s1 c2 s2) (A_op RR c0 s0 c1 s1 c2 s2) := by
      rw [PiR_eq_blk, blk44_transpose, blk44_mul, blk44_mul, Pi4_conj_B, Pi4_conj_A]
      simp only [neg_neg]
    calc U_R_lag c0 s0 c1 s1 c2 s2
        = S8R * RevR * blk44 (A_op RR c0 s0 c1 s1 c2 s2) (B_op RR c0 s0 c1 s1 c2 s2) := by
          rw [U_R_lag, U_R]; exact (lagged_block_eq RevR S8R _ _ S8R_sq S8R_RevR.symm).1
      _ = S8R * (RevR * (RevR * blk44 (B_op RR c0 s0 c1 s1 c2 s2) (A_op RR c0 s0 c1 s1 c2 s2) * RevR)) := by
          rw [RevR_blk44]; simp only [Matrix.mul_assoc]
      _ = S8R * blk44 (B_op RR c0 s0 c1 s1 c2 s2) (A_op RR c0 s0 c1 s1 c2 s2) * RevR := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc RevR RevR, RevR_sq, Matrix.one_mul]
      _ = S8R * (PiR * blk44 (B_op LR c0 (-s0) c1 (-s1) c2 (-s2)) (A_op LR c0 (-s0) c1 (-s1) c2 (-s2)) * PiRᵀ) * RevR := by
          rw [hblk_conj]
      _ = PiR * U_L_inv c0 s0 c1 s1 c2 s2 * PiRᵀ := by
          simp only [U_L_inv, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S8R PiR, ← PiR_S8R (R := R), Matrix.mul_assoc]
          rw [PiRT_RevR (R := R)]

def Mm (cm sm iu : R) : Matrix (Fin 16) (Fin 16) R := cm • 1 - (iu * sm) • X16R
def MmPi (cm sm iu : R) : Matrix (Fin 16) (Fin 16) R := cm • 1 - (iu * sm) • XpiR
def MmStd (cm sm iu : R) : Matrix (Fin 16) (Fin 16) R := cm • 1 - (iu * sm) • XstdR
def W_lag (cm sm iu c0 s0 c1 s1 c2 s2 : R) : Matrix (Fin 16) (Fin 16) R :=
  Mm cm sm iu * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_R_lag c0 s0 c1 s1 c2 s2)

lemma X16_blk_S8 : blk8 (1 : Matrix (Fin 8) (Fin 8) R) S8R * X16R * blk8 1 S8R = XpiR := by
  have h4 : qR (1 / 4) * ((4 : ℤ) : R) = 1 := by rw [← map_intCast (algebraMap ℚ R) 4, ← map_mul]; norm_num
  have hb : blk8 (1 : Matrix (Fin 8) (Fin 8) R) S8R = qR (1 / 4) • liftZ (blk8 ((4 : ℤ) • 1) fourS8Z) := by
    rw [liftZ_blk8, liftZ_smul, liftZ_one, S8R]
    ext i j; simp only [blk8, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rcases (finSumFinEquiv (m := 8) (n := 8)).symm i with i | i <;> rcases (finSumFinEquiv (m := 8) (n := 8)).symm j with j | j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Matrix.smul_apply, smul_eq_mul]
    · rw [← mul_assoc, h4, one_mul]
  have hz := congrArg (liftZ (R := R)) z_X16_blk_S8
  rw [liftZ_mul (R := R), liftZ_mul (R := R), liftZ_smul] at hz
  have hq64 : ((1 / 4 : ℚ) * ((1 / 4) * (1 / 4))) = 1 / 64 := by norm_num
  have hq32 : ((1 / 64 : ℚ) * (32 : ℤ)) = 1 / 2 := by norm_num
  calc blk8 1 S8R * X16R * blk8 1 S8R
      = qR (1 / 64) • (liftZ (blk8 ((4 : ℤ) • 1) fourS8Z) * liftZ fourX16Z * liftZ (blk8 ((4 : ℤ) • 1) fourS8Z)) := by
        rw [hb, X16R]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, qR_mul]; rw [hq64]
    _ = qR (1 / 64) • ((32 : ℤ) : R) • liftZ twoXpiZ := by rw [hz]
    _ = XpiR := by rw [XpiR, smul_smul, ← map_intCast (algebraMap ℚ R) 32, qR_mul, hq32]

lemma X16_blk_T1 : blk8 (1 : Matrix (Fin 8) (Fin 8) R) (-T1Rᵀ) * X16R * blk8 1 (-T1R) = -XstdR := by
  have h4 : qR (1 / 4) * ((4 : ℤ) : R) = 1 := by rw [← map_intCast (algebraMap ℚ R) 4, ← map_mul]; norm_num
  have hb : blk8 (1 : Matrix (Fin 8) (Fin 8) R) (-T1R) = qR (1 / 4) • liftZ (blk8 ((4 : ℤ) • 1) (-fourT1Z)) := by
    rw [liftZ_blk8, liftZ_smul, liftZ_one, liftZ_neg, T1R]
    ext i j; simp only [blk8, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rcases (finSumFinEquiv (m := 8) (n := 8)).symm i with i | i <;> rcases (finSumFinEquiv (m := 8) (n := 8)).symm j with j | j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    · rw [← mul_assoc, h4, one_mul]
    · ring
  have hbT : blk8 (1 : Matrix (Fin 8) (Fin 8) R) (-T1Rᵀ) = (blk8 (1 : Matrix (Fin 8) (Fin 8) R) (-T1R))ᵀ := by
    rw [blk8_transpose, Matrix.transpose_one, Matrix.transpose_neg]
  have hz := congrArg (liftZ (R := R)) z_X16_blk_T1
  rw [liftZ_mul (R := R), liftZ_mul (R := R), liftZ_transpose, liftZ_smul] at hz
  have hq64 : ((1 / 4 : ℚ) * ((1 / 4) * (1 / 4))) = 1 / 64 := by norm_num
  have hqm : ((1 / 64 : ℚ) * ((-64 : ℤ) : ℚ)) = -1 := by norm_num
  calc blk8 1 (-T1Rᵀ) * X16R * blk8 1 (-T1R)
      = qR (1 / 64) • ((liftZ (blk8 ((4 : ℤ) • 1) (-fourT1Z)))ᵀ * liftZ fourX16Z * liftZ (blk8 ((4 : ℤ) • 1) (-fourT1Z))) := by
        rw [hbT, hb, X16R, Matrix.transpose_smul]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, qR_mul]; rw [hq64]
    _ = qR (1 / 64) • ((-64 : ℤ) : R) • liftZ XstdZ := by rw [hz]
    _ = -XstdR := by rw [XstdR, smul_smul, ← map_intCast (algebraMap ℚ R) (-64), qR_mul, hqm, map_neg, map_one, neg_one_smul]

lemma X16_sq : (X16R : Matrix (Fin 16) (Fin 16) R) * X16R = 1 := by
  rw [X16R, Matrix.smul_mul, Matrix.mul_smul, ← liftZ_mul (R := R), z_X16_sq, liftZ_smul, liftZ_one]
  exact qR_sq_smul_z (1 / 4) 16 1 (by norm_num)

lemma X16_eq_swap : (X16R : Matrix (Fin 16) (Fin 16) R) =
    Matrix.reindex (finSumFinEquiv (m := 8) (n := 8)) (finSumFinEquiv (m := 8) (n := 8)) (Matrix.fromBlocks (0 : Matrix (Fin 8) (Fin 8) R) T1Rᵀ T1R 0) := by
  have h4 : fourX16Z = swap8Z 0 fourT1Zᵀ fourT1Z 0 := rfl
  rw [X16R, h4, swap8Z, T1R]
  ext i j; simp only [liftZ, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rcases (finSumFinEquiv (m := 8) (n := 8)).symm i with i | i <;>
    rcases (finSumFinEquiv (m := 8) (n := 8)).symm j with j | j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  · simp only [map_zero, mul_zero]
  · simp only [Matrix.map_apply, mul_comm]
  · simp only [Matrix.map_apply]
  · simp only [map_zero, mul_zero]

theorem lagged_step_equiv_Pi (cm sm iu c0 s0 c1 s1 c2 s2 : R)
    (h0 : c0^2 + s0^2 = 1) (h1 : c1^2 + s1^2 = 1) (h2 : c2^2 + s2^2 = 1) :
    blk8 1 S8R * W_lag cm sm iu c0 s0 c1 s1 c2 s2 * blk8 1 S8R =
      MmPi cm sm iu * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_R c0 s0 c1 s1 c2 s2) ∧
    blk8 1 (-T1Rᵀ) * W_lag cm sm iu c0 s0 c1 s1 c2 s2 * blk8 1 (-T1R) =
      (cm • 1 + (iu * sm) • XstdR) * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_L c0 (-s0) c1 (-s1) c2 (-s2)) := by
  have hb1 : blk8 (1 : Matrix (Fin 8) (Fin 8) R) S8R * blk8 1 S8R = 1 := by
    rw [blk8_mul, Matrix.one_mul, S8R_sq, blk8_one]
  have hb2 : blk8 (1 : Matrix (Fin 8) (Fin 8) R) (-T1Rᵀ) * blk8 1 (-T1R) = 1 := by
    rw [blk8_mul, Matrix.one_mul, neg_mul_neg, T1R_orth', blk8_one]
  have hb2' : blk8 (1 : Matrix (Fin 8) (Fin 8) R) (-T1R) * blk8 1 (-T1Rᵀ) = 1 := by
    rw [blk8_mul, Matrix.one_mul, neg_mul_neg, T1R_orth, blk8_one]
  constructor
  · calc blk8 1 S8R * (Mm cm sm iu * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_R_lag c0 s0 c1 s1 c2 s2)) * blk8 1 S8R
        = (blk8 1 S8R * Mm cm sm iu * blk8 1 S8R) * (blk8 1 S8R * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_R_lag c0 s0 c1 s1 c2 s2) * blk8 1 S8R) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (blk8 1 S8R) (blk8 1 S8R), hb1, Matrix.one_mul]
      _ = MmPi cm sm iu * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_R c0 s0 c1 s1 c2 s2) := by
          congr 1
          · simp only [Mm, MmPi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hb1, X16_blk_S8]
          · rw [blk8_mul, blk8_mul, Matrix.one_mul, Matrix.mul_one, U_R_lag]
            congr 1; simp only [Matrix.mul_assoc, S8R_sq, Matrix.mul_one]
            rw [← Matrix.mul_assoc S8R S8R, S8R_sq, Matrix.one_mul]
  · have hPi_L := (lagged_R_is_L_inv_conj c0 (-s0) c1 (-s1) c2 (-s2) (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)).2.1
    simp only [neg_neg] at hPi_L
    have hconj_R : (-T1Rᵀ) * U_R_lag c0 s0 c1 s1 c2 s2 * (-T1R) = U_L c0 (-s0) c1 (-s1) c2 (-s2) := by
      have hnegT : (-T1R : Matrix (Fin 8) (Fin 8) R) = S8R * PiR := by rw [T1R_eq, Matrix.neg_mul, neg_neg]
      have hnegTt : (-T1Rᵀ : Matrix (Fin 8) (Fin 8) R) = PiRᵀ * S8R := by
        rw [← Matrix.transpose_neg, hnegT, Matrix.transpose_mul, S8R_transpose]
      calc (-T1Rᵀ) * U_R_lag c0 s0 c1 s1 c2 s2 * (-T1R)
          = (PiRᵀ * S8R) * (S8R * U_R c0 s0 c1 s1 c2 s2 * S8R) * (S8R * PiR) := by rw [hnegTt, hnegT]; rfl
        _ = PiRᵀ * U_R c0 s0 c1 s1 c2 s2 * PiR := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc S8R S8R, S8R_sq, Matrix.one_mul]
            rw [← Matrix.mul_assoc S8R S8R, S8R_sq, Matrix.one_mul]
        _ = PiRᵀ * (PiR * U_L c0 (-s0) c1 (-s1) c2 (-s2) * PiRᵀ) * PiR := by rw [hPi_L]
        _ = U_L c0 (-s0) c1 (-s1) c2 (-s2) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc PiRᵀ PiR, PiR_orth', Matrix.one_mul, Matrix.mul_one]
    calc blk8 1 (-T1Rᵀ) * (Mm cm sm iu * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_R_lag c0 s0 c1 s1 c2 s2)) * blk8 1 (-T1R)
        = (blk8 1 (-T1Rᵀ) * Mm cm sm iu * blk8 1 (-T1R)) * (blk8 1 (-T1Rᵀ) * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_R_lag c0 s0 c1 s1 c2 s2) * blk8 1 (-T1R)) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (blk8 1 (-T1R)) (blk8 1 (-T1Rᵀ)), hb2', Matrix.one_mul]
      _ = (cm • 1 + (iu * sm) • XstdR) * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_L c0 (-s0) c1 (-s1) c2 (-s2)) := by
          congr 1
          · simp only [Mm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hb2, X16_blk_T1, smul_neg, sub_neg_eq_add]
          · rw [blk8_mul, blk8_mul, Matrix.one_mul, Matrix.mul_one, hconj_R]

theorem lagged_parity_X16 (cm sm iu c0 s0 c1 s1 c2 s2 : R)
    (h0 : c0^2 + s0^2 = 1) (h1 : c1^2 + s1^2 = 1) (h2 : c2^2 + s2^2 = 1) :
    X16R * W_lag cm sm iu c0 s0 c1 s1 c2 s2 * X16R = W_lag cm sm iu c0 (-s0) c1 (-s1) c2 (-s2) := by
  have hM : X16R * Mm cm sm iu = Mm cm sm iu * X16R := by
    simp only [Mm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  have hPiL := (lagged_R_is_L_inv_conj c0 s0 c1 s1 c2 s2 h0 h1 h2).2.1
  have hPiLm := (lagged_R_is_L_inv_conj c0 (-s0) c1 (-s1) c2 (-s2) (by linear_combination h0) (by linear_combination h1) (by linear_combination h2)).2.1
  simp only [neg_neg] at hPiLm
  have hTt : (T1R : Matrix (Fin 8) (Fin 8) R)ᵀ = -PiRᵀ * S8R := by
    rw [T1R_eq, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul, S8R_transpose, Matrix.neg_mul]
  have hX1 : T1Rᵀ * U_R_lag c0 s0 c1 s1 c2 s2 * T1R = U_L c0 (-s0) c1 (-s1) c2 (-s2) := by
    calc T1Rᵀ * U_R_lag c0 s0 c1 s1 c2 s2 * T1R
        = (-PiRᵀ * S8R) * (S8R * U_R c0 s0 c1 s1 c2 s2 * S8R) * (-S8R * PiR) := by rw [hTt, T1R_eq]; rfl
      _ = PiRᵀ * U_R c0 s0 c1 s1 c2 s2 * PiR := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S8R S8R, S8R_sq, Matrix.one_mul]
          rw [← Matrix.mul_assoc S8R S8R, S8R_sq, Matrix.one_mul]
      _ = U_L c0 (-s0) c1 (-s1) c2 (-s2) := by
          rw [← hPiLm]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc PiRᵀ PiR, PiR_orth', Matrix.one_mul, Matrix.mul_one]
  have hX2 : T1R * U_L c0 s0 c1 s1 c2 s2 * T1Rᵀ = U_R_lag c0 (-s0) c1 (-s1) c2 (-s2) := by
    calc T1R * U_L c0 s0 c1 s1 c2 s2 * T1Rᵀ
        = (-S8R * PiR) * U_L c0 s0 c1 s1 c2 s2 * (-PiRᵀ * S8R) := by rw [hTt, T1R_eq]
      _ = S8R * (PiR * U_L c0 s0 c1 s1 c2 s2 * PiRᵀ) * S8R := by simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = U_R_lag c0 (-s0) c1 (-s1) c2 (-s2) := by rw [hPiL]; rfl
  have hX_blk : X16R * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_R_lag c0 s0 c1 s1 c2 s2) * X16R =
      blk8 (U_L c0 (-s0) c1 (-s1) c2 (-s2)) (U_R_lag c0 (-s0) c1 (-s1) c2 (-s2)) := by
    rw [X16_eq_swap, blk8, swap_conj_blk, hX1, hX2]; rfl
  calc X16R * (Mm cm sm iu * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_R_lag c0 s0 c1 s1 c2 s2)) * X16R
      = Mm cm sm iu * (X16R * blk8 (U_L c0 s0 c1 s1 c2 s2) (U_R_lag c0 s0 c1 s1 c2 s2) * X16R) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc X16R (Mm cm sm iu), hM]; simp only [Matrix.mul_assoc]
    _ = W_lag cm sm iu c0 (-s0) c1 (-s1) c2 (-s2) := by rw [hX_blk, W_lag]

lemma F_op_LR_det (a : Fin 3) (c s : R) (hcs : c^2 + s^2 = 1) : (F_op LR a c s).det = 1 := by
  have hp : (F_op LR a c s).det = (c^2 + s^2)^2 := by
    fin_cases a <;> {
      rw [det4x4_eq]
      simp only [F_op, LR, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        liftZ, Matrix.map, Matrix.of_apply, Int.coe_castRingHom, LZ]
      simp [Fin.isValue]; ring }
  rw [hp, hcs, one_pow]

lemma F_op_RR_det (a : Fin 3) (c s : R) (hcs : c^2 + s^2 = 1) : (F_op RR a c s).det = 1 := by
  have hp : (F_op RR a c s).det = (c^2 + s^2)^2 := by
    fin_cases a <;> {
      rw [det4x4_eq]
      simp only [F_op, RR, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        liftZ, Matrix.map, Matrix.of_apply, Int.coe_castRingHom, RZ]
      simp [Fin.isValue]; ring }
  rw [hp, hcs, one_pow]

def B_1d (cm sm iu c0 s0 : R) (k : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  match k with
  | 0 => (cm * c0) • liftZ Bcc0Z + (cm * s0) • liftZ Bcs0Z + (iu * sm * c0) • liftZ Bsc0Z + (iu * sm * s0) • liftZ Bss0Z
  | 1 => (cm * c0) • liftZ Bcc1Z + (cm * s0) • liftZ Bcs1Z + (iu * sm * c0) • liftZ Bsc1Z + (iu * sm * s0) • liftZ Bss1Z
  | 2 => (cm * c0) • liftZ Bcc2Z + (cm * s0) • liftZ Bcs2Z + (iu * sm * c0) • liftZ Bsc2Z + (iu * sm * s0) • liftZ Bss2Z
  | 3 => (cm * c0) • liftZ Bcc3Z + (cm * s0) • liftZ Bcs3Z + (iu * sm * c0) • liftZ Bsc3Z + (iu * sm * s0) • liftZ Bss3Z

lemma W_lag_1d_decomp (cm sm iu c0 s0 : R) :
    W_lag cm sm iu c0 s0 1 0 1 0 =
      (qR (1 / 4) * cm * c0) • liftZ fourMccZ + (qR (1 / 4) * cm * s0) • liftZ fourMcsZ +
      (qR (1 / 4) * iu * sm * c0) • liftZ fourMscZ + (qR (1 / 4) * iu * sm * s0) • liftZ fourMssZ := by
  have hF1 : ∀ G : Fin 3 → Matrix (Fin 4) (Fin 4) R, ∀ a, F_op G a 1 0 = 1 := by
    intro G a; simp [F_op]
  have hblk_lin : ∀ (s : R) (X : Matrix (Fin 4) (Fin 4) R), blk44 (c0 • (1 : Matrix (Fin 4) (Fin 4) R) - s • X) (c0 • 1 - s • X) =
      c0 • (1 : Matrix (Fin 8) (Fin 8) R) + s • blk44 (-X) (-X) := by
    intro s X
    rw [sub_eq_add_neg, show -(s • X) = s • (-X) from (smul_neg s X).symm, blk44_add, blk44_smul, blk44_smul, blk44_one]
  have hUL : U_L c0 s0 1 0 1 0 = (qR (1 / 4) * c0) • liftZ (RevZ * fourS8Z) + (qR (1 / 4) * s0) • liftZ (RevZ * blk44 (-LZ 0) (-LZ 0) * fourS8Z) := by
    simp only [U_L, A_op, B_op, hF1, Matrix.one_mul, Matrix.mul_one]
    simp only [F_op]; rw [hblk_lin]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [RevR, S8R, LR, ← liftZ_neg (R := R), ← liftZ_blk44 (R := R)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← liftZ_mul (R := R), smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hUR : U_R_lag c0 s0 1 0 1 0 = (qR (1 / 64) * c0) • liftZ (fourS8Z * (RevZ * fourS8Z) * fourS8Z) + (qR (1 / 64) * s0) • liftZ (fourS8Z * (RevZ * blk44 (-RZ 0) (-RZ 0) * fourS8Z) * fourS8Z) := by
    simp only [U_R_lag, U_R, A_op, B_op, hF1, Matrix.one_mul, Matrix.mul_one]
    simp only [F_op]; rw [hblk_lin]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [RevR, S8R, RR, ← liftZ_neg (R := R), ← liftZ_blk44 (R := R)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← liftZ_mul (R := R)]
    have hq64 : qR (1 / 4) * (qR (1 / 4) * qR (1 / 4)) = qR (1 / 64) := by rw [qR_mul, qR_mul]; norm_num
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; rw [← hq64]; ring
  have hcc : blk8 (liftZ (R := R) (RevZ * fourS8Z)) (qR (1 / 16) • liftZ (fourS8Z * (RevZ * fourS8Z) * fourS8Z)) = liftZ fourMccZ := by
    have h := congrArg (liftZ (R := R)) z_Mcc_def
    rw [liftZ_smul, liftZ_blk8, liftZ_smul] at h
    have h16 : qR (1 / 16) * ((16 : ℤ) : R) = 1 := by rw [← map_intCast (algebraMap ℚ R) 16, ← map_mul]; norm_num
    ext i j; have hij := congrFun (congrFun h i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
    have hc : (blk8 (liftZ (R := R) (RevZ * fourS8Z)) (qR (1 / 16) • liftZ (fourS8Z * (RevZ * fourS8Z) * fourS8Z))) i j =
        (qR (1 / 16) * (blk8 (((16 : ℤ) : R) • liftZ (RevZ * fourS8Z)) (liftZ (fourS8Z * (RevZ * fourS8Z) * fourS8Z))) i j) := by
      simp only [blk8, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases (finSumFinEquiv (m := 8) (n := 8)).symm i with i | i <;> rcases (finSumFinEquiv (m := 8) (n := 8)).symm j with j | j <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Matrix.smul_apply, smul_eq_mul]
      · rw [← mul_assoc, h16, one_mul]
    rw [hc, ← hij, ← mul_assoc, h16, one_mul]
  have hcs : blk8 (liftZ (R := R) (RevZ * blk44 (-LZ 0) (-LZ 0) * fourS8Z)) (qR (1 / 16) • liftZ (fourS8Z * (RevZ * blk44 (-RZ 0) (-RZ 0) * fourS8Z) * fourS8Z)) = liftZ fourMcsZ := by
    have h := congrArg (liftZ (R := R)) z_Mcs_def
    rw [liftZ_smul, liftZ_blk8, liftZ_smul] at h
    have h16 : qR (1 / 16) * ((16 : ℤ) : R) = 1 := by rw [← map_intCast (algebraMap ℚ R) 16, ← map_mul]; norm_num
    ext i j; have hij := congrFun (congrFun h i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
    have hc : (blk8 (liftZ (R := R) (RevZ * blk44 (-LZ 0) (-LZ 0) * fourS8Z)) (qR (1 / 16) • liftZ (fourS8Z * (RevZ * blk44 (-RZ 0) (-RZ 0) * fourS8Z) * fourS8Z))) i j =
        (qR (1 / 16) * (blk8 (((16 : ℤ) : R) • liftZ (RevZ * blk44 (-LZ 0) (-LZ 0) * fourS8Z)) (liftZ (fourS8Z * (RevZ * blk44 (-RZ 0) (-RZ 0) * fourS8Z) * fourS8Z))) i j) := by
      simp only [blk8, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases (finSumFinEquiv (m := 8) (n := 8)).symm i with i | i <;> rcases (finSumFinEquiv (m := 8) (n := 8)).symm j with j | j <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Matrix.smul_apply, smul_eq_mul]
      · rw [← mul_assoc, h16, one_mul]
    rw [hc, ← hij, ← mul_assoc, h16, one_mul]
  have hblk_comb : blk8 (U_L c0 s0 1 0 1 0) (U_R_lag c0 s0 1 0 1 0) = (qR (1 / 4) * c0) • liftZ fourMccZ + (qR (1 / 4) * s0) • liftZ fourMcsZ := by
    rw [hUL, hUR, blk8_add, ← hcc, ← hcs]
    have hq : qR (1 / 64) = qR (1 / 4) * qR (1 / 16) := by rw [qR_mul]; norm_num
    ext i j; simp only [blk8, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases (finSumFinEquiv (m := 8) (n := 8)).symm i with i | i <;> rcases (finSumFinEquiv (m := 8) (n := 8)).symm j with j | j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, add_zero, zero_add, mul_zero, Matrix.smul_apply, smul_eq_mul, hq] <;> ring
  have hsc : liftZ (R := R) fourX16Z * liftZ fourMccZ = (-4 : R) • liftZ fourMscZ := by
    have h := congrArg (liftZ (R := R)) z_Msc_def
    rw [liftZ_smul, liftZ_mul (R := R), liftZ_neg, Matrix.neg_mul] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_ofNat] at hij ⊢; linear_combination hij
  have hss : liftZ (R := R) fourX16Z * liftZ fourMcsZ = (-4 : R) • liftZ fourMssZ := by
    have h := congrArg (liftZ (R := R)) z_Mss_def
    rw [liftZ_smul, liftZ_mul (R := R), liftZ_neg, Matrix.neg_mul] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_ofNat] at hij ⊢; linear_combination hij
  rw [W_lag, hblk_comb, Mm, X16R, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hsc, hss, smul_smul]
  have hm4 : (qR (1 / 4) * (-4 : R)) = -1 := by
    rw [show (-4 : R) = qR (-4 : ℚ) from by rw [map_neg, map_ofNat], qR_mul]
    have hq : ((1 / 4 : ℚ) * (-4 : ℚ)) = -1 := by norm_num
    rw [hq, map_neg, map_one]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hm4c : iu * sm * qR (1 / 4) * -4 = -(iu * sm) := by rw [mul_assoc (iu * sm), hm4]; ring
  have hm4s : qR (1 / 4) * c0 * (iu * sm * qR (1 / 4) * -4) = -(qR (1 / 4) * iu * sm * c0) := by rw [hm4c]; ring
  have hm4s2 : qR (1 / 4) * s0 * (iu * sm * qR (1 / 4) * -4) = -(qR (1 / 4) * iu * sm * s0) := by rw [hm4c]; ring
  rw [hm4s, hm4s2]; ring

lemma P16_conj_W1d (cm sm iu c0 s0 : R) :
    P16invR * W_lag cm sm iu c0 s0 1 0 1 0 * P16R =
      block16 (B_1d cm sm iu c0 s0 0) (B_1d cm sm iu c0 s0 1) (B_1d cm sm iu c0 s0 2) (B_1d cm sm iu c0 s0 3) := by
  rw [W_lag_1d_decomp]
  simp only [Matrix.mul_add, Matrix.add_mul]
  have hconj : ∀ (M : Matrix (Fin 16) (Fin 16) ℤ) (B0 B1 B2 B3 : Matrix (Fin 4) (Fin 4) ℤ),
      eightP16invZ * M * P16Z = (32 : ℤ) • block16 B0 B1 B2 B3 →
      P16invR * (qR (1 / 4) • liftZ (R := R) M) * P16R = block16 (liftZ (R := R) B0) (liftZ (R := R) B1) (liftZ (R := R) B2) (liftZ (R := R) B3) := by
    intro M B0 B1 B2 B3 h
    have hz := congrArg (liftZ (R := R)) h
    rw [liftZ_mul (R := R), liftZ_mul (R := R), liftZ_smul, liftZ_block16] at hz
    rw [P16invR, P16R]; simp only [Matrix.smul_mul, Matrix.mul_smul, hz, smul_smul]
    have hq : qR (1 / 4) * qR (1 / 8) * ((32 : ℤ) : R) = 1 := by
      rw [← map_intCast (algebraMap ℚ R) 32, ← map_mul, ← map_mul]; norm_num
    rw [hq, one_smul]
  have hcc := hconj fourMccZ Bcc0Z Bcc1Z Bcc2Z Bcc3Z z_Mcc_blk
  have hcs := hconj fourMcsZ Bcs0Z Bcs1Z Bcs2Z Bcs3Z z_Mcs_blk
  have hsc := hconj fourMscZ Bsc0Z Bsc1Z Bsc2Z Bsc3Z z_Msc_blk
  have hss := hconj fourMssZ Bss0Z Bss1Z Bss2Z Bss3Z z_Mss_blk
  have hs1 : P16invR * ((qR (1 / 4) * cm * c0) • liftZ (R := R) fourMccZ) * P16R = (cm * c0) • (P16invR * (qR (1 / 4) • liftZ fourMccZ) * P16R) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1; ring
  have hs2 : P16invR * ((qR (1 / 4) * cm * s0) • liftZ (R := R) fourMcsZ) * P16R = (cm * s0) • (P16invR * (qR (1 / 4) • liftZ fourMcsZ) * P16R) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1; ring
  have hs3 : P16invR * ((qR (1 / 4) * iu * sm * c0) • liftZ (R := R) fourMscZ) * P16R = (iu * sm * c0) • (P16invR * (qR (1 / 4) • liftZ fourMscZ) * P16R) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1; ring
  have hs4 : P16invR * ((qR (1 / 4) * iu * sm * s0) • liftZ (R := R) fourMssZ) * P16R = (iu * sm * s0) • (P16invR * (qR (1 / 4) • liftZ fourMssZ) * P16R) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1; ring
  rw [hs1, hs2, hs3, hs4, hcc, hcs, hsc, hss]
  simp only [block16, ← blk44_smul, ← blk8_smul, ← blk44_add, ← blk8_add, B_1d]

lemma det_B0 (cm sm iu c0 s0 lam : R) (hiu : iu^2 = -1) (hm : cm^2 + sm^2 = 1) (h0 : c0^2 + s0^2 = 1) :
    (lam • 1 - B_1d cm sm iu c0 s0 0).det = lam^4 + (4 * c0^2 * sm^2 - 2) * lam^2 + 1 := by
  have hraw : (lam • 1 - B_1d cm sm iu c0 s0 0).det =
      (c0^2 + s0^2)^2 * (cm^2 - iu^2 * sm^2)^2 - 2 * lam^2 * ((c0^2 + s0^2) * cm^2 + (c0^2 - s0^2) * iu^2 * sm^2) + lam^4 := by
    rw [det4x4_eq]
    simp only [B_1d, Bcc0Z, Bcs0Z, Bsc0Z, Bss0Z, liftZ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map, Matrix.of_apply, Int.coe_castRingHom, smul_eq_mul]
    simp [Fin.isValue]; ring
  have hs : s0^2 = 1 - c0^2 := by linear_combination h0
  rw [hraw, h0, hiu]; simp only [one_pow, neg_mul, sub_neg_eq_add, one_mul]
  rw [hm, hs]; linear_combination -(2 * lam^2) * hm

lemma det_B1 (cm sm iu c0 s0 lam : R) (hiu : iu^2 = -1) (hm : cm^2 + sm^2 = 1) (h0 : c0^2 + s0^2 = 1) :
    (lam • 1 - B_1d cm sm iu c0 s0 1).det = (lam^2 + 2 * cm * c0 * lam + 1)^2 := by
  have hraw : (lam • 1 - B_1d cm sm iu c0 s0 1).det =
      ((c0^2 + s0^2) * (cm^2 - iu^2 * sm^2) + 2 * c0 * cm * lam + lam^2)^2 := by
    rw [det4x4_eq]
    simp only [B_1d, Bcc1Z, Bcs1Z, Bsc1Z, Bss1Z, liftZ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map, Matrix.of_apply, Int.coe_castRingHom, smul_eq_mul]
    simp [Fin.isValue]; ring
  rw [hraw, h0, hiu]; simp only [neg_mul, sub_neg_eq_add, one_mul]; rw [hm]; ring

lemma det_B2 (cm sm iu c0 s0 lam : R) (hiu : iu^2 = -1) (hm : cm^2 + sm^2 = 1) (h0 : c0^2 + s0^2 = 1) :
    (lam • 1 - B_1d cm sm iu c0 s0 2).det = (lam^2 - 2 * cm * c0 * lam + 1)^2 := by
  have hraw : (lam • 1 - B_1d cm sm iu c0 s0 2).det =
      ((c0^2 + s0^2) * (cm^2 - iu^2 * sm^2) - 2 * c0 * cm * lam + lam^2)^2 := by
    rw [det4x4_eq]
    simp only [B_1d, Bcc2Z, Bcs2Z, Bsc2Z, Bss2Z, liftZ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map, Matrix.of_apply, Int.coe_castRingHom, smul_eq_mul]
    simp [Fin.isValue]; ring
  rw [hraw, h0, hiu]; simp only [neg_mul, sub_neg_eq_add, one_mul]; rw [hm]; ring

lemma det_B3 (cm sm iu c0 s0 lam : R) (hiu : iu^2 = -1) (hm : cm^2 + sm^2 = 1) (h0 : c0^2 + s0^2 = 1) :
    (lam • 1 - B_1d cm sm iu c0 s0 3).det = (lam^2 - 2 * cm * c0 * lam + 1)^2 := by
  have hraw : (lam • 1 - B_1d cm sm iu c0 s0 3).det =
      ((c0^2 + s0^2) * (cm^2 - iu^2 * sm^2) - 2 * c0 * cm * lam + lam^2)^2 := by
    rw [det4x4_eq]
    simp only [B_1d, Bcc3Z, Bcs3Z, Bsc3Z, Bss3Z, liftZ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map, Matrix.of_apply, Int.coe_castRingHom, smul_eq_mul]
    simp [Fin.isValue]; ring
  rw [hraw, h0, hiu]; simp only [neg_mul, sub_neg_eq_add, one_mul]; rw [hm]; ring

theorem charpoly_1d_exact (cm sm iu c0 s0 lam : R)
    (hiu : iu^2 = -1) (hm : cm^2 + sm^2 = 1) (h0 : c0^2 + s0^2 = 1) :
    (lam • (1 : Matrix (Fin 16) (Fin 16) R) - W_lag cm sm iu c0 s0 1 0 1 0).det =
      (lam^4 + (4 * c0^2 * sm^2 - 2) * lam^2 + 1) *
      (lam^2 + 2 * cm * c0 * lam + 1)^2 *
      (lam^2 - 2 * cm * c0 * lam + 1)^4 := by
  have hP : (P16invR : Matrix (Fin 16) (Fin 16) R) * P16R = 1 := by
    rw [P16invR, P16R, Matrix.smul_mul, ← liftZ_mul (R := R), z_P16_inv, liftZ_smul, liftZ_one]
    exact qR_smul_z (1 / 8) 8 1 (by norm_num)
  have hconj : P16invR * (lam • (1 : Matrix (Fin 16) (Fin 16) R) - W_lag cm sm iu c0 s0 1 0 1 0) * P16R =
      block16 (lam • 1 - B_1d cm sm iu c0 s0 0) (lam • 1 - B_1d cm sm iu c0 s0 1)
              (lam • 1 - B_1d cm sm iu c0 s0 2) (lam • 1 - B_1d cm sm iu c0 s0 3) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP, P16_conj_W1d]
    simp only [block16, ← blk44_one, ← blk8_one, blk8_smul, blk44_smul, blk8_add, blk44_add, sub_eq_add_neg]
    ext i j; simp only [blk8, blk44, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.neg_apply]
    rcases (finSumFinEquiv (m := 8) (n := 8)).symm i with i | i <;>
      rcases (finSumFinEquiv (m := 8) (n := 8)).symm j with j | j <;> simp
    · rcases (finSumFinEquiv (m := 4) (n := 4)).symm i with i | i <;>
        rcases (finSumFinEquiv (m := 4) (n := 4)).symm j with j | j <;> simp
    · rcases (finSumFinEquiv (m := 4) (n := 4)).symm i with i | i <;>
        rcases (finSumFinEquiv (m := 4) (n := 4)).symm j with j | j <;> simp
  rw [← det_conj_eq P16R P16invR _ hP, hconj, block16_det]
  rw [det_B0 cm sm iu c0 s0 lam hiu hm h0, det_B1 cm sm iu c0 s0 lam hiu hm h0,
      det_B2 cm sm iu c0 s0 lam hiu hm h0, det_B3 cm sm iu c0 s0 lam hiu hm h0]
  ring

theorem rest_charpoly_exact (cm sm iu lam : R) (hiu : iu^2 = -1) (hm : cm^2 + sm^2 = 1) :
    (lam • (1 : Matrix (Fin 16) (Fin 16) R) - W_lag cm sm iu 1 0 1 0 1 0).det =
      (lam^2 - 2 * cm * lam + 1)^5 * (lam^2 + 2 * cm * lam + 1)^3 := by
  have h1 := charpoly_1d_exact cm sm iu 1 0 lam hiu hm (by ring)
  rw [h1]
  have hsm : sm^2 = 1 - cm^2 := by linear_combination hm
  rw [hsm]; ring

theorem W_lag_det_one (cm sm iu c0 s0 c1 s1 c2 s2 : R)
    (hiu : iu^2 = -1) (hm : cm^2 + sm^2 = 1)
    (h0 : c0^2 + s0^2 = 1) (h1 : c1^2 + s1^2 = 1) (h2 : c2^2 + s2^2 = 1) :
    (W_lag cm sm iu c0 s0 c1 s1 c2 s2).det = 1 := by
  have hRev_det : (RevR : Matrix (Fin 8) (Fin 8) R).det = 1 := by
    let H : Matrix (Fin 8) (Fin 8) R := liftZ HrevZ
    let Hinv : Matrix (Fin 8) (Fin 8) R := qR (1 / 2) • liftZ HrevZ
    have hH : Hinv * H = 1 := by
      rw [Matrix.smul_mul, ← liftZ_mul (R := R), z_Hrev_sq, liftZ_smul, liftZ_one]
      exact qR_smul_z (1 / 2) 2 1 (by norm_num)
    have hc : Hinv * RevR * H = Matrix.diagonal (fun i => qR (1 / 2) * ((diagRevVec i : ℤ) : R)) := by
      have hz := congrArg (liftZ (R := R)) z_Hrev_diag
      rw [liftZ_mul (R := R), liftZ_mul (R := R)] at hz
      dsimp only [Hinv, H]; rw [RevR, Matrix.smul_mul, Matrix.smul_mul, hz]
      ext i j; simp only [Matrix.smul_apply, liftZ, Matrix.map_apply, Int.coe_castRingHom, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [← det_conj_eq H Hinv RevR hH, hc, Matrix.det_diagonal, Fin.prod_univ_eight]
    simp only [diagRevVec]; simp [Fin.isValue]
    have hp2 : qR (2⁻¹ : ℚ) * (2 : R) = 1 := by
      rw [show (2 : R) = qR 2 from (map_ofNat (algebraMap ℚ R) 2).symm, qR_mul]; norm_num [qR_one]
    simp only [mul_neg, hp2]; norm_num
  have hS8_det : (S8R : Matrix (Fin 8) (Fin 8) R).det = -1 := by
    let Q : Matrix (Fin 8) (Fin 8) R := liftZ Q8Z
    let Qinv : Matrix (Fin 8) (Fin 8) R := qR (1 / 8) • (liftZ Q8Z)ᵀ
    have hQ : Qinv * Q = 1 := by
      rw [Matrix.smul_mul, ← liftZ_transpose, ← liftZ_mul (R := R), z_Q8_orth, liftZ_smul, liftZ_one]
      exact qR_smul_z (1 / 8) 8 1 (by norm_num)
    have hc : Qinv * S8R * Q = Matrix.diagonal (fun i => qR (1 / 32) * ((diagS8Vec i : ℤ) : R)) := by
      have hz := congrArg (liftZ (R := R)) z_Q8_diag
      rw [liftZ_mul (R := R), liftZ_mul (R := R), liftZ_transpose] at hz
      dsimp only [Qinv, Q]; rw [S8R]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (liftZ (R := R) Q8Z)ᵀ, hz]
      ext i j; simp only [Matrix.smul_apply, liftZ, Matrix.map_apply, Int.coe_castRingHom, Matrix.diagonal_apply, smul_eq_mul]
      have hq32 : (qR (1 / 8) * qR (1 / 4)) = qR (1 / 32) := by rw [qR_mul]; norm_num
      split_ifs <;> (try rw [← hq32]) <;> ring
    rw [← det_conj_eq Q Qinv S8R hQ, hc, Matrix.det_diagonal, Fin.prod_univ_eight]
    simp only [diagS8Vec]; simp [Fin.isValue]
    have hp32 : qR (32⁻¹ : ℚ) * (32 : R) = 1 := by
      rw [show (32 : R) = qR 32 from (map_ofNat (algebraMap ℚ R) 32).symm, qR_mul]; norm_num [qR_one]
    simp only [mul_neg, hp32]; norm_num
  have hUL_det : ∀ x0 y0 x1 y1 x2 y2 : R, x0^2 + y0^2 = 1 → x1^2 + y1^2 = 1 → x2^2 + y2^2 = 1 →
      (U_L x0 y0 x1 y1 x2 y2).det = -1 := by
    intro x0 y0 x1 y1 x2 y2 hx0 hx1 hx2
    simp only [U_L, Matrix.det_mul, blk44_det, A_op, B_op, F_op_LR_det 0 x0 y0 hx0, F_op_LR_det 1 x1 y1 hx1, F_op_LR_det 2 x2 y2 hx2, mul_one, hRev_det, hS8_det]; ring
  have hUR_det : ∀ x0 y0 x1 y1 x2 y2 : R, x0^2 + y0^2 = 1 → x1^2 + y1^2 = 1 → x2^2 + y2^2 = 1 →
      (U_R_lag x0 y0 x1 y1 x2 y2).det = -1 := by
    intro x0 y0 x1 y1 x2 y2 hx0 hx1 hx2
    simp only [U_R_lag, U_R, Matrix.det_mul, blk44_det, A_op, B_op, F_op_RR_det 0 x0 y0 hx0, F_op_RR_det 1 x1 y1 hx1, F_op_RR_det 2 x2 y2 hx2, mul_one, hRev_det, hS8_det]; ring
  have hW0_det : (W_lag cm sm iu 1 0 1 0 1 0).det = 1 := by
    have hcp := charpoly_1d_exact cm sm iu 1 0 0 hiu hm (by ring)
    simp only [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin] at hcp
    have hm1 : ((-1 : R) ^ 16) = 1 := by norm_num
    rw [hm1, one_mul] at hcp
    rw [hcp]; ring
  have hMm_det : (Mm cm sm iu).det = 1 := by {
    unfold W_lag at hW0_det
    rw [Matrix.det_mul, blk8_det, hUL_det 1 0 1 0 1 0 (by ring) (by ring) (by ring),
        hUR_det 1 0 1 0 1 0 (by ring) (by ring) (by ring)] at hW0_det
    simpa using hW0_det }
  unfold W_lag
  rw [Matrix.det_mul, blk8_det, hMm_det, hUL_det c0 s0 c1 s1 c2 s2 h0 h1 h2, hUR_det c0 s0 c1 s1 c2 s2 h0 h1 h2]
  ring

theorem second_order_mass_shell {F : Type*} [Field F] [CharZero F] (m q ω : F) :
    (1 - ω^2 / 2) = (1 - m^2 / 2) * (1 - q^2 / 8) → ω^2 = m^2 + q^2 / 4 - m^2 * q^2 / 8 := by
  intro h; linear_combination -2 * h

end LagAlgebra

theorem walk_matrices_identities :
    S8Q * S8Q = 1 ∧ RevQ * RevQ = 1 ∧ S8Q * RevQ = RevQ * S8Q ∧
    Pi4Q * Pi4Qᵀ = 1 ∧ Pi4Qᵀ * Pi4Q = 1 ∧ PiQ * PiQᵀ = 1 ∧ PiQᵀ * PiQ = 1 ∧
    T1Q = -S8Q * PiQ ∧ T1Qᵀ * T1Q = 1 ∧ T1Q * T1Qᵀ = 1 ∧
    (∀ a : Fin 3, Pi4Q * LQ a * Pi4Qᵀ = -RQ a) ∧
    (∀ a : Fin 3, (LQ a) * (LQ a) = -1 ∧ (LQ a)ᵀ = -LQ a ∧ (RQ a) * (RQ a) = -1 ∧ (RQ a)ᵀ = -RQ a) ∧
    PiQ * S8Q = S8Q * PiQ ∧ PiQ * RevQ = RevQ * PiQ ∧ RevQ * T1Q = T1Q * RevQ := by
  refine ⟨S8R_sq (R := ℚ), RevR_sq (R := ℚ), S8R_RevR (R := ℚ), Pi4R_orth (R := ℚ), Pi4R_orth' (R := ℚ),
    PiR_orth (R := ℚ), PiR_orth' (R := ℚ), T1R_eq (R := ℚ), T1R_orth' (R := ℚ), T1R_orth (R := ℚ),
    fun a => Pi4R_conj_LR (R := ℚ) a, fun a => ?_, PiR_S8R (R := ℚ), PiR_RevR (R := ℚ), RevR_T1R (R := ℚ)⟩
  have hz := z_LR_alg a
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j
  · have h := congrFun (congrFun hz.1 i) j; simp only [LQ, liftQ, Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.neg_apply, Matrix.one_apply] at h ⊢; exact_mod_cast h
  · have h := congrFun (congrFun hz.2.1 i) j; simp only [LQ, liftQ, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply, Int.coe_castRingHom] at h ⊢; exact_mod_cast h
  · have h := congrFun (congrFun hz.2.2.1 i) j; simp only [RQ, liftQ, Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.neg_apply, Matrix.one_apply] at h ⊢; exact_mod_cast h
  · have h := congrFun (congrFun hz.2.2.2 i) j; simp only [RQ, liftQ, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply, Int.coe_castRingHom] at h ⊢; exact_mod_cast h

#print axioms lagged_block_eq
#print axioms hand_step_inv
#print axioms walk_matrices_identities
#print axioms lagged_R_is_L_inv_conj
#print axioms lagged_step_equiv_Pi
#print axioms lagged_parity_X16
#print axioms W_lag_det_one
#print axioms charpoly_1d_exact
#print axioms rest_charpoly_exact
#print axioms second_order_mass_shell

end Physics.Tick.TheHandLag

