import Mathlib
import Physics.SpaceTime.E12ParityAndS1WaveBridge
import Physics.Billiard.WebMotion

/-!
# Clean-lattice Physics Core Helpers

**Records:** none
**Shows:**
- Shared utility definitions and algebraic/combinatorial helper lemmas promoted to public declarations for downstream `Physics/Physics/` modules.
**Does not show:**
- No physical claims or comparisons with measured constants appear here; all physics labels denote `shape, not a result`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.Core

open Matrix BigOperators
open scoped Kronecker
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge

/-! ## §0 Fast Boolean-Matrix & Gaussian-Integer Matrix Helpers -/

def matEqBool {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => A i j == B i j

lemma mat_eq_of_bool {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : matEqBool A B = true) : A = B := by
  ext i j
  unfold matEqBool at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i j

def matEqBool2x2 (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) : Bool :=
  (List.finRange 2).all fun i1 => (List.finRange 2).all fun i2 =>
    (List.finRange 2).all fun j1 => (List.finRange 2).all fun j2 =>
      A (i1, i2) (j1, j2) == B (i1, i2) (j1, j2)

lemma mat_eq_of_bool2x2 {A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ}
    (h : matEqBool2x2 A B = true) : A = B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  unfold matEqBool2x2 at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i1 i2 j1 j2

def matAdd16L (A B : Mat16L) : Mat16L :=
  (List.finRange 16).map fun i => (List.finRange 16).map fun j => toMat16 A i j + toMat16 B i j

def matSub16L (A B : Mat16L) : Mat16L :=
  (List.finRange 16).map fun i => (List.finRange 16).map fun j => toMat16 A i j - toMat16 B i j

def matScale16L (c : ℤ) (A : Mat16L) : Mat16L :=
  (List.finRange 16).map fun i => (List.finRange 16).map fun j => c * toMat16 A i j

def diag16L (d : Fin 16 → ℤ) : Mat16L :=
  (List.finRange 16).map fun i => (List.finRange 16).map fun j => if i = j then d i else 0

def zero16L : Mat16L := diag16L (fun _ => 0)

lemma toMat16_matAdd16L (A B : Mat16L) :
    toMat16 (matAdd16L A B) = toMat16 A + toMat16 B := by
  ext i j
  simp [toMat16, matAdd16L]

lemma toMat16_matSub16L (A B : Mat16L) :
    toMat16 (matSub16L A B) = toMat16 A - toMat16 B := by
  ext i j
  simp [toMat16, matSub16L]

lemma toMat16_matScale16L (c : ℤ) (A : Mat16L) :
    toMat16 (matScale16L c A) = c • toMat16 A := by
  ext i j
  simp [toMat16, matScale16L]

lemma toMat16_diag16L (d : Fin 16 → ℤ) :
    toMat16 (diag16L d) = Matrix.diagonal d := by
  ext i j
  by_cases h : i = j <;> simp [toMat16, diag16L, h]

lemma toMat16_zero16L : toMat16 zero16L = 0 := by
  ext i j
  simp [zero16L, toMat16_diag16L]

lemma intCast_matrix_mul_gen {R : Type*} [CommRing R] {l m n : Type*} [Fintype m]
    (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) := by
  ext i j
  simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

lemma intCast_matrix_add_gen {R : Type*} [CommRing R] {m n : Type*}
    (A B : Matrix m n ℤ) :
    (A + B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) + B.map (Int.cast : ℤ → R) := by
  ext i j; simp

lemma intCast_matrix_sub_gen {R : Type*} [CommRing R] {m n : Type*}
    (A B : Matrix m n ℤ) :
    (A - B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) - B.map (Int.cast : ℤ → R) := by
  ext i j; simp

lemma intCast_matrix_neg_gen {R : Type*} [CommRing R] {m n : Type*}
    (A : Matrix m n ℤ) :
    (-A).map (Int.cast : ℤ → R) = -(A.map (Int.cast : ℤ → R)) := by
  ext i j; simp

lemma intCast_matrix_smul_gen {R : Type*} [CommRing R] {m n : Type*}
    (c : ℤ) (A : Matrix m n ℤ) :
    (c • A).map (Int.cast : ℤ → R) = (c : R) • A.map (Int.cast : ℤ → R) := by
  ext i j; simp

lemma intCast_matrix_trans_gen {R : Type*} [CommRing R] {m n : Type*}
    (A : Matrix m n ℤ) :
    Aᵀ.map (Int.cast : ℤ → R) = (A.map (Int.cast : ℤ → R))ᵀ := by
  ext i j; simp

lemma intCast_matrix_conjTranspose_gen {m n : Type*}
    (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℂ))ᴴ = Aᵀ.map (Int.cast : ℤ → ℂ) := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

lemma intCast_matrix_one_gen {R : Type*} [CommRing R] {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℤ).map (Int.cast : ℤ → R) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

lemma intCast_matrix_zero_gen {R : Type*} [CommRing R] {m n : Type*} :
    (0 : Matrix m n ℤ).map (Int.cast : ℤ → R) = 0 := by
  ext i j; simp

lemma intCast_kronecker {R : Type*} [CommRing R] {l m n p : Type*}
    (A : Matrix l m ℤ) (B : Matrix n p ℤ) :
    (A ⊗ₖ B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) ⊗ₖ B.map (Int.cast : ℤ → R) := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩
  simp

def giC {m n : Type*} (Ar Ai : Matrix m n ℤ) : Matrix m n ℂ :=
  Ar.map (Int.cast : ℤ → ℂ) + Complex.I • Ai.map (Int.cast : ℤ → ℂ)

lemma giC_zero {m n : Type*} :
    giC (0 : Matrix m n ℤ) 0 = 0 := by
  simp [giC]

lemma giC_one {m : Type*} [DecidableEq m] :
    giC (1 : Matrix m m ℤ) 0 = 1 := by
  simp [giC]

lemma giC_add {m n : Type*} (Ar Ai Br Bi : Matrix m n ℤ) :
    giC Ar Ai + giC Br Bi = giC (Ar + Br) (Ai + Bi) := by
  simp only [giC, intCast_matrix_add_gen, smul_add]
  abel

lemma giC_sub {m n : Type*} (Ar Ai Br Bi : Matrix m n ℤ) :
    giC Ar Ai - giC Br Bi = giC (Ar - Br) (Ai - Bi) := by
  simp only [giC, intCast_matrix_sub_gen, smul_sub]
  abel

lemma giC_neg {m n : Type*} (Ar Ai : Matrix m n ℤ) :
    -giC Ar Ai = giC (-Ar) (-Ai) := by
  simp only [giC, intCast_matrix_neg_gen, smul_neg]
  abel

lemma giC_smul_int {m n : Type*} (c : ℤ) (Ar Ai : Matrix m n ℤ) :
    (c : ℂ) • giC Ar Ai = giC (c • Ar) (c • Ai) := by
  rw [giC, giC, smul_add, intCast_matrix_smul_gen, intCast_matrix_smul_gen, smul_comm (c : ℂ) Complex.I]

lemma giC_smul_I {m n : Type*} (Ar Ai : Matrix m n ℤ) :
    Complex.I • giC Ar Ai = giC (-Ai) Ar := by
  simp only [giC, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, ← intCast_matrix_neg_gen]
  abel

lemma giC_smul_neg_I {m n : Type*} (Ar Ai : Matrix m n ℤ) :
    (-Complex.I) • giC Ar Ai = giC Ai (-Ar) := by
  rw [neg_smul, giC_smul_I, giC_neg, neg_neg]

lemma giC_mul {l m n : Type*} [Fintype m]
    (Ar Ai : Matrix l m ℤ) (Br Bi : Matrix m n ℤ) :
    giC Ar Ai * giC Br Bi = giC (Ar * Br - Ai * Bi) (Ar * Bi + Ai * Br) := by
  unfold giC
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul, ← intCast_matrix_mul_gen,
    intCast_matrix_sub_gen, intCast_matrix_add_gen, smul_add]
  abel

lemma giC_dag {m n : Type*} (Ar Ai : Matrix m n ℤ) :
    (giC Ar Ai)ᴴ = giC Arᵀ (-Aiᵀ) := by
  unfold giC
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    intCast_matrix_conjTranspose_gen, intCast_matrix_conjTranspose_gen,
    intCast_matrix_neg_gen, neg_smul, ← smul_neg]

lemma giC_trans {m n : Type*} (Ar Ai : Matrix m n ℤ) :
    (giC Ar Ai)ᵀ = giC Arᵀ Aiᵀ := by
  unfold giC
  rw [Matrix.transpose_add, Matrix.transpose_smul,
    intCast_matrix_trans_gen, intCast_matrix_trans_gen]

lemma complex_re_im_conj_mul (a b c d s : ℤ) :
    ((a : ℂ) + Complex.I * ((-b : ℤ) : ℂ)) * ((s : ℂ) * ((c : ℂ) + Complex.I * (d : ℂ))) =
      ((s : ℂ) * ((a : ℂ) * (c : ℂ) + (b : ℂ) * (d : ℂ))) +
      Complex.I * ((s : ℂ) * ((a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ))) := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination -(s : ℂ) * (b : ℂ) * (d : ℂ) * hI2

lemma unitary_cos_sin_herm {m : Type*} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) (h2 : H * H = 1) (c s : ℂ) (hcs : c * c + s * s = 1) :
    (c • 1 + (Complex.I * s) • H) * (c • 1 - (Complex.I * s) • H) = 1 ∧
    (c • 1 - (Complex.I * s) • H) * (c • 1 + (Complex.I * s) • H) = 1 := by
  have hi : (Complex.I * s) * (Complex.I * s) = -(s * s) := by
    calc (Complex.I * s) * (Complex.I * s) = (Complex.I * Complex.I) * (s * s) := by ring
      _ = -(s * s) := by rw [Complex.I_mul_I]; ring
  have hmid : c * (Complex.I * s) = (Complex.I * s) * c := mul_comm _ _
  constructor <;>
  · simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      one_mul, mul_one, h2, hi, hmid, neg_smul]
    calc _ = (c * c) • (1 : Matrix m m ℂ) + (s * s) • 1 := by abel
      _ = (c * c + s * s) • 1 := (add_smul _ _ _).symm
      _ = 1 := by rw [hcs, one_smul]

lemma unitary_cos_sin_skew {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℂ) (h2 : K * K = -1) (c s : ℂ) (hcs : c * c + s * s = 1) :
    (c • 1 - s • K) * (c • 1 + s • K) = 1 ∧
    (c • 1 + s • K) * (c • 1 - s • K) = 1 := by
  have hmid : c * s = s * c := mul_comm _ _
  constructor <;>
  · simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      one_mul, mul_one, h2, hmid, smul_neg]
    calc _ = (c * c) • (1 : Matrix m m ℂ) + (s * s) • 1 := by abel
      _ = (c * c + s * s) • 1 := (add_smul _ _ _).symm
      _ = 1 := by rw [hcs, one_smul]

lemma mul_unitary_left {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, mul_assoc Bᴴ Aᴴ (A * B), ← mul_assoc Aᴴ A B, hA, one_mul, hB]

lemma mul_unitary_right {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℂ}
    (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) : (A * B) * (A * B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, mul_assoc A B (Bᴴ * Aᴴ), ← mul_assoc B Bᴴ Aᴴ, hB, one_mul, hA]


/-! ## §1 Complex Inner Product, Norm, Outer Product, Kronecker & `32D` Word Helpers -/

/-- Complex inner product `∑ i, star (u i) * v i` (conjugate-linear in `u`, linear in `v`). -/
def cInner {n : Type*} [Fintype n] (u v : n → ℂ) : ℂ :=
  ∑ i : n, star (u i) * v i

/-- Squared Euclidean norm `∑ i, ‖u i‖ ^ 2` on `n → ℂ`. -/
noncomputable def cNormSq {n : Type*} [Fintype n] (u : n → ℂ) : ℝ :=
  ∑ i : n, ‖u i‖ ^ 2

/-- Tensor product of complex vectors `(u ⊗ v)(a, b) = u a * v b`. -/
def vecKron {m n : Type*} (u : m → ℂ) (v : n → ℂ) : m × n → ℂ :=
  fun p => u p.1 * v p.2

/-- Complex outer product `(outerC u v) i j = u i * star (v j)`. -/
def outerC {n : Type*} (u v : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => u i * star (v j)

lemma cInner_self_eq {n : Type*} [Fintype n] (u : n → ℂ) :
    cInner u u = ((cNormSq u : ℝ) : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

lemma cNormSq_nonneg {n : Type*} [Fintype n] (u : n → ℂ) : 0 ≤ cNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma cNormSq_pos_of_ne_zero {n : Type*} [Fintype n] {u : n → ℂ} (hu : u ≠ 0) :
    0 < cNormSq u := by
  have hex : ∃ i : n, u i ≠ 0 := by
    by_contra h
    apply hu
    ext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < ‖u i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => sq_nonneg (‖u j‖)) (Finset.mem_univ i))

lemma cNormSq_smul_real {n : Type*} [Fintype n] (r : ℝ) (u : n → ℂ) :
    cNormSq ((r : ℂ) • u) = r ^ 2 * cNormSq u := by
  apply Complex.ofReal_injective
  rw [← cInner_self_eq, Complex.ofReal_mul, Complex.ofReal_pow, ← cInner_self_eq]
  simp only [cInner, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.star_def]
  ring

lemma cInner_conj_symm {n : Type*} [Fintype n] (u v : n → ℂ) :
    cInner v u = star (cInner u v) := by
  simp only [cInner, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma cInner_add_left {n : Type*} [Fintype n] (u₁ u₂ v : n → ℂ) :
    cInner (u₁ + u₂) v = cInner u₁ v + cInner u₂ v := by
  simp only [cInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

lemma cInner_add_right {n : Type*} [Fintype n] (u v₁ v₂ : n → ℂ) :
    cInner u (v₁ + v₂) = cInner u v₁ + cInner u v₂ := by
  simp only [cInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma cInner_sub_left {n : Type*} [Fintype n] (u₁ u₂ v : n → ℂ) :
    cInner (u₁ - u₂) v = cInner u₁ v - cInner u₂ v := by
  simp only [cInner, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]

lemma cInner_sub_right {n : Type*} [Fintype n] (u v₁ v₂ : n → ℂ) :
    cInner u (v₁ - v₂) = cInner u v₁ - cInner u v₂ := by
  simp only [cInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma cInner_neg_right {n : Type*} [Fintype n] (u v : n → ℂ) :
    cInner u (-v) = -cInner u v := by
  simp only [cInner, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma cInner_smul_left {n : Type*} [Fintype n] (a : ℂ) (u v : n → ℂ) :
    cInner (a • u) v = star a * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma cInner_smul_right {n : Type*} [Fintype n] (a : ℂ) (u v : n → ℂ) :
    cInner u (a • v) = a * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma cInner_adjoint {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    cInner (A *ᵥ u) v = cInner u (Aᴴ *ᵥ v) := by
  simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma cInner_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Uᴴ * U = 1) (u v : n → ℂ) :
    cInner (U *ᵥ u) (U *ᵥ v) = cInner u v := by
  rw [cInner_adjoint, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma cNormSq_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : Uᴴ * U = 1) (u : n → ℂ) :
    cNormSq (U *ᵥ u) = cNormSq u := by
  apply Complex.ofReal_injective
  rw [← cInner_self_eq, ← cInner_self_eq, cInner_unitary U hU]

lemma cInner_vecKron {m n : Type*} [Fintype m] [Fintype n]
    (u₁ u₂ : m → ℂ) (v₁ v₂ : n → ℂ) :
    cInner (vecKron u₁ v₁) (vecKron u₂ v₂) = cInner u₁ u₂ * cInner v₁ v₂ := by
  simp only [cInner, vecKron, Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma complex_norm_sq_add (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (star z * w).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma cNormSq_add {n : Type*} [Fintype n] (u v : n → ℂ) :
    cNormSq (u + v) = cNormSq u + cNormSq v + 2 * (cInner u v).re := by
  simp only [cNormSq, cInner, Pi.add_apply, complex_norm_sq_add, Finset.sum_add_distrib,
    ← Finset.mul_sum, Complex.re_sum]

lemma sorkin_pointwise (z₁ z₂ z₃ : ℂ) :
    ‖z₁ + z₂ + z₃‖ ^ 2 - ‖z₁ + z₂‖ ^ 2 - ‖z₁ + z₃‖ ^ 2 - ‖z₂ + z₃‖ ^ 2 +
      ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 = 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_zero,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_add]
  ring

lemma hermitian_sq_eq_zero {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (hAh : Aᴴ = A) (hA2 : A * A = 0) : A = 0 := by
  ext i j
  have hdiag : (A * A) j j = 0 := by rw [hA2]; rfl
  have hsum : ∑ k : n, ‖A k j‖ ^ 2 = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, Complex.ofReal_sum]
    calc ∑ k : n, ((‖A k j‖ ^ 2 : ℝ) : ℂ)
        = ∑ k : n, star (A k j) * A k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
      _ = ∑ k : n, A j k * A k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk := congrFun (congrFun hAh j) k
            simp only [Matrix.conjTranspose_apply] at hk
            rw [hk]
      _ = (A * A) j j := rfl
      _ = 0 := hdiag
  have hle : ‖A i j‖ ^ 2 ≤ ∑ k : n, ‖A k j‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (‖A k j‖)) (Finset.mem_univ i)
  have h0 : ‖A i j‖ ^ 2 = 0 := le_antisymm (hle.trans hsum.le) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

lemma unitary_skew_of_hsin_sq_one {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) (hWu : Wᴴ * W = 1) (hWur : W * Wᴴ = 1)
    (hH2 : ((1 / (2 * Complex.I)) • (W - Wᴴ)) ^ 2 = 1) : Wᴴ = -W := by
  have hsub2 : (W - Wᴴ) * (W - Wᴴ) = (-4 : ℂ) • 1 := by
    have hsq := hH2
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hsq
    have hcoeff : (1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) = -(1 / 4 : ℂ) := by
      calc (1 / (2 * Complex.I)) * (1 / (2 * Complex.I))
          = 1 / (4 * (Complex.I * Complex.I)) := by ring
        _ = -(1 / 4 : ℂ) := by rw [Complex.I_mul_I]; norm_num
    rw [hcoeff] at hsq
    have hmul := congrArg (fun M => (-4 : ℂ) • M) hsq
    simpa [smul_smul] using hmul
  let A : Matrix n n ℂ := W + Wᴴ
  have hAh : Aᴴ = A := by
    simp [A, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hA2 : A * A = 0 := by
    have hexp : A * A = W * W + W * Wᴴ + Wᴴ * W + Wᴴ * Wᴴ := by
      dsimp [A]; simp [Matrix.add_mul, Matrix.mul_add]; abel
    have hexp2 : (W - Wᴴ) * (W - Wᴴ) = W * W - W * Wᴴ - Wᴴ * W + Wᴴ * Wᴴ := by
      simp [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hWur, hWu] at hexp hexp2
    rw [hsub2] at hexp2
    rw [hexp]
    ext i j
    have h1 := congrFun (congrFun hexp2 i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at h1 ⊢
    by_cases hij : i = j
    · simp only [hij, Matrix.one_apply_eq] at h1 ⊢
      linear_combination -h1
    · simp only [Matrix.one_apply_ne hij] at h1 ⊢
      linear_combination -h1
  exact eq_neg_of_add_eq_zero_right (hermitian_sq_eq_zero A hAh hA2)

-- Fast 32D signed-permutation word composition for `(word32_C w)ᴴ = word32_C w`
structure SP32 where
  perm : Fin 32 → Fin 32
  sgn : Fin 32 → ℤ

def spToMat32 (sp : SP32) : Matrix (Fin 32) (Fin 32) ℤ :=
  Matrix.of fun r c => if c = sp.perm r then sp.sgn r else 0

def spId32 : SP32 where
  perm := id
  sgn := fun _ => 1

def spComp32 (a b : SP32) : SP32 where
  perm := fun r => b.perm (a.perm r)
  sgn := fun r => a.sgn r * b.sgn (a.perm r)

lemma T32_xor_lt32 : ∀ (k : Fin 10) (a : Fin 32),
    a.val ^^^ Spinor32AndEuler.T32Mask k < 32 := by
  decide +kernel

def T32_sp (k : Fin 10) : SP32 where
  perm := fun a => ⟨a.val ^^^ Spinor32AndEuler.T32Mask k, T32_xor_lt32 k a⟩
  sgn := fun a => if Spinor32AndEuler.T32Sgn k a then -1 else 1

def word32_sp (w : List (Fin 10)) : SP32 :=
  w.foldl (fun acc k => spComp32 acc (T32_sp k)) spId32

lemma spToMat32_id : spToMat32 spId32 = 1 := by
  ext r c
  by_cases h : c = r
  · subst h; simp [spToMat32, spId32]
  · simp [spToMat32, spId32, h, Ne.symm h]

lemma spToMat32_comp (a b : SP32) :
    spToMat32 (spComp32 a b) = spToMat32 a * spToMat32 b := by
  ext r c
  simp only [spToMat32, spComp32, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (a.perm r)]
  · by_cases h : c = b.perm (a.perm r) <;> simp [h]
  · intro x _ hx
    simp [hx]
  · intro hx; exact (hx (Finset.mem_univ _)).elim

lemma spToMat32_T32 (k : Fin 10) :
    spToMat32 (T32_sp k) = Spinor32AndEuler.T32 k := by
  ext r c
  simp only [spToMat32, T32_sp, Matrix.of_apply, Spinor32AndEuler.T32,
    Spinor32AndEuler.signedPerm32]
  by_cases h : c.val = r.val ^^^ Spinor32AndEuler.T32Mask k
  · have hrc : c = ⟨r.val ^^^ Spinor32AndEuler.T32Mask k, T32_xor_lt32 k r⟩ := Fin.ext h
    simp [h, hrc]
  · have hrc : c ≠ ⟨r.val ^^^ Spinor32AndEuler.T32Mask k, T32_xor_lt32 k r⟩ :=
      fun heq => h (congrArg Fin.val heq)
    simp [h, hrc]

lemma word32_sp_eq (w : List (Fin 10)) :
    spToMat32 (word32_sp w) = w.foldl (fun acc k => acc * Spinor32AndEuler.T32 k) 1 := by
  have hgen : ∀ (l : List (Fin 10)) (acc : SP32),
      spToMat32 (l.foldl (fun a k => spComp32 a (T32_sp k)) acc) =
        l.foldl (fun M k => M * Spinor32AndEuler.T32 k) (spToMat32 acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons k ks ih =>
        intro acc
        simp only [List.foldl_cons, ih, spToMat32_comp, spToMat32_T32]
  simpa [word32_sp, spToMat32_id] using hgen w spId32

def matEqBool32 (A B : Matrix (Fin 32) (Fin 32) ℤ) : Bool :=
  (List.finRange 32).all fun i => (List.finRange 32).all fun j => A i j == B i j

lemma mat_eq_of_bool32 {A B : Matrix (Fin 32) (Fin 32) ℤ}
    (h : matEqBool32 A B = true) : A = B := by
  ext i j
  unfold matEqBool32 at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i j

def matEqBool16 (A B : Matrix (Fin 16) (Fin 16) ℤ) : Bool :=
  (List.finRange 16).all fun i => (List.finRange 16).all fun j => A i j == B i j

lemma mat_eq_of_bool16 {A B : Matrix (Fin 16) (Fin 16) ℤ}
    (h : matEqBool16 A B = true) : A = B := by
  ext i j
  unfold matEqBool16 at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i j

lemma intCast_mat_mul {R : Type*} [CommRing R] {l m n : Type*} [Fintype m]
    (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) := by
  ext i j; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

lemma intCast_mat_one {R : Type*} [CommRing R] {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℤ).map (Int.cast : ℤ → R) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]


/-! ## §2 Shared Expectation, Dispersion, `Fin 12` Sum & `3D` Inner-Product Helpers -/

/-- Expectation value `⟨ψ, A ψ⟩.re` for a Hermitian observable `A`. -/
noncomputable def expVal {n : Type*} [Fintype n] (A : Matrix n n ℂ) (ψ : n → ℂ) : ℝ :=
  (cInner ψ (A *ᵥ ψ)).re

/-- Exact `DwellFlip_8D` squared dispersion `sin^2 k + (cos k * sin μ)^2` at `θ_s = θ_m = 0`. -/
noncomputable def dispSq (k μ : ℝ) : ℝ :=
  Real.sin k ^ 2 + (Real.cos k * Real.sin μ) ^ 2

/-- Centered signed lift `ZMod 12 → ℤ` mapping `{0..6} ↦ {0..6}` and `{7..11} ↦ {-5..-1}`. -/
def zmod12Signed (x : ZMod 12) : ℤ :=
  if x.val ≤ 6 then (x.val : ℤ) else (x.val : ℤ) - 12

/-- Exact integer components `{-1, 0, 1}` of the `12` `FCC12` shifts `fccShifts12`. -/
def fccShiftsZ (e : Fin 12) (i : Fin 3) : ℤ :=
  zmod12Signed (fccShifts12 e i)

lemma sum_univ_12 {α : Type*} [AddCommMonoid α] (f : Fin 12 → α) :
    ∑ e : Fin 12, f e =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + f 11)))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- Euclidean `3`-vector inner product `∑ a : Fin 3, n a * m a`. -/
def dot3R (n m : Fin 3 → ℝ) : ℝ := ∑ a : Fin 3, n a * m a

end Physics.SpaceTime.Core
