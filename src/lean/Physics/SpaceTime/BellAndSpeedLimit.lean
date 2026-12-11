import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.SpinorAndDirac
import Physics.SpaceTime.WebBoostAndDwell

/-!
# Bell-CHSH Bound, Tsirelson `2 sqrt 2` Saturation, and Margolus-Levitin Quantum Speed Limit

**Records:** CRY-097, CRY-100, CRY-170, CRY-183, CRY-426
**Shows:**
- Proves the main results (cInner_self_eq', c Norm Sq nonneg', cInner_add_right', cInner_sub_right', cInner_smul_left', cInner_smul_right', cInner_adjoint', cInner_conj_symm') on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/SpaceTime/BellAndSpeedLimit, Physics/Particles/E8DiscreteGleasonBornRule, Reached/Why3Plus1SpinStatisticsAndEverettLoopholes] is a top-down target specification (continuum.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/SpaceTime/BellAndSpeedLimit] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.BellAndSpeedLimit

open Matrix BigOperators
open scoped Kronecker
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.SpaceTime.Core
  Physics.Particles.SpinorAndDirac
  Physics.SpaceTime.WebBoostAndDwell

/-! ## §0 Common Complex Inner Product and Public `4 x 4` Gaussian-Integer Matrix Helpers -/

private lemma cInner_self_eq' {n : Type*} [Fintype n] (u : n → ℂ) :
    cInner u u = ((cNormSq u : ℝ) : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private lemma cNormSq_nonneg' {n : Type*} [Fintype n] (u : n → ℂ) : 0 ≤ cNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma cInner_add_right' {n : Type*} [Fintype n] (u v₁ v₂ : n → ℂ) :
    cInner u (v₁ + v₂) = cInner u v₁ + cInner u v₂ := by
  simp only [cInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma cInner_sub_right' {n : Type*} [Fintype n] (u v₁ v₂ : n → ℂ) :
    cInner u (v₁ - v₂) = cInner u v₁ - cInner u v₂ := by
  simp only [cInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma cInner_smul_left' {n : Type*} [Fintype n] (a : ℂ) (u v : n → ℂ) :
    cInner (a • u) v = star a * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma cInner_smul_right' {n : Type*} [Fintype n] (a : ℂ) (u v : n → ℂ) :
    cInner u (a • v) = a * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma cInner_adjoint' {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    cInner (A *ᵥ u) v = cInner u (Aᴴ *ᵥ v) := by
  simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma cInner_conj_symm' {n : Type*} [Fintype n] (u v : n → ℂ) :
    cInner v u = star (cInner u v) := by
  simp only [cInner, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma cInner_herm_real' {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (hAh : Aᴴ = A) (ψ : n → ℂ) :
    cInner ψ (A *ᵥ ψ) = ((expVal A ψ : ℝ) : ℂ) := by
  have hconj : star (cInner ψ (A *ᵥ ψ)) = cInner ψ (A *ᵥ ψ) := by
    rw [← cInner_conj_symm', cInner_adjoint' A ψ ψ, hAh]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢
    linarith


private lemma intCast_mat_mul' {R : Type*} [CommRing R] {l m n : Type*} [Fintype m]
    (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) := by
  ext i j; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

private lemma intCast_mat_add' {R : Type*} [CommRing R] {m n : Type*}
    (A B : Matrix m n ℤ) :
    (A + B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) + B.map (Int.cast : ℤ → R) := by
  ext i j; simp

private lemma intCast_mat_sub' {R : Type*} [CommRing R] {m n : Type*}
    (A B : Matrix m n ℤ) :
    (A - B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) - B.map (Int.cast : ℤ → R) := by
  ext i j; simp

private lemma intCast_mat_neg' {R : Type*} [CommRing R] {m n : Type*}
    (A : Matrix m n ℤ) :
    (-A).map (Int.cast : ℤ → R) = -(A.map (Int.cast : ℤ → R)) := by
  ext i j; simp

private lemma intCast_mat_one' {R : Type*} [CommRing R] {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℤ).map (Int.cast : ℤ → R) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

private lemma intCast_mat_zero' {R : Type*} [CommRing R] {m n : Type*} :
    (0 : Matrix m n ℤ).map (Int.cast : ℤ → R) = 0 := by
  ext i j; simp

private lemma intCast_mat_conjTranspose' {m n : Type*} (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℂ))ᴴ = Aᵀ.map (Int.cast : ℤ → ℂ) := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

def giC3 {m n : Type*} (Ar Ai : Matrix m n ℤ) : Matrix m n ℂ :=
  Ar.map (Int.cast : ℤ → ℂ) + Complex.I • Ai.map (Int.cast : ℤ → ℂ)

lemma giC3_one {m : Type*} [DecidableEq m] : giC3 (1 : Matrix m m ℤ) 0 = 1 := by
  simp [giC3]

lemma giC3_neg {m n : Type*} (Ar Ai : Matrix m n ℤ) :
    -giC3 Ar Ai = giC3 (-Ar) (-Ai) := by
  simp only [giC3, intCast_mat_neg', smul_neg]; abel

lemma giC3_smul_int {m n : Type*} (c : ℤ) (Ar Ai : Matrix m n ℤ) :
    (c : ℂ) • giC3 Ar Ai = giC3 (c • Ar) (c • Ai) := by
  ext i j; simp [giC3]; ring

lemma giC3_smul_I {m n : Type*} (Ar Ai : Matrix m n ℤ) :
    Complex.I • giC3 Ar Ai = giC3 (-Ai) Ar := by
  simp only [giC3, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, ← intCast_mat_neg']
  abel

lemma giC3_mul {l m n : Type*} [Fintype m]
    (Ar Ai : Matrix l m ℤ) (Br Bi : Matrix m n ℤ) :
    giC3 Ar Ai * giC3 Br Bi = giC3 (Ar * Br - Ai * Bi) (Ar * Bi + Ai * Br) := by
  unfold giC3
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul, ← intCast_mat_mul',
    intCast_mat_sub', intCast_mat_add', smul_add]
  abel

lemma giC3_dag {m n : Type*} (Ar Ai : Matrix m n ℤ) :
    (giC3 Ar Ai)ᴴ = giC3 Arᵀ (-Aiᵀ) := by
  unfold giC3
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    intCast_mat_conjTranspose', intCast_mat_conjTranspose', intCast_mat_neg', neg_smul, ← smul_neg]

def matI2_3 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, 1]]
def matSXZ_3 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![1, 0]]
def matSZZ_3 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, -1]]
def matJ2_3 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, 0]]

lemma t11_4_eq_giC3 : t11_4 = giC3 0 (matSZZ_3 ⊗ₖ matSZZ_3) := rfl
lemma t12_4_eq_giC3 : t12_4 = giC3 0 (matSXZ_3 ⊗ₖ matI2_3) := rfl
lemma gamma5_4_eq_giC3 : gamma5_4 = -(giC3 0 (matSXZ_3 ⊗ₖ matJ2_3)) := rfl

lemma matEq2x2_of_bool {A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ}
    (h : ((List.finRange 2).all fun i1 => (List.finRange 2).all fun i2 =>
      (List.finRange 2).all fun j1 => (List.finRange 2).all fun j2 =>
        A (i1, i2) (j1, j2) == B (i1, i2) (j1, j2)) = true) : A = B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i1 i2 j1 j2

lemma giC3_eq_of_bool {Ar Ai Br Bi : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ}
    (hr : ((List.finRange 2).all fun i1 => (List.finRange 2).all fun i2 =>
      (List.finRange 2).all fun j1 => (List.finRange 2).all fun j2 =>
        Ar (i1, i2) (j1, j2) == Br (i1, i2) (j1, j2)) = true)
    (hi : ((List.finRange 2).all fun i1 => (List.finRange 2).all fun i2 =>
      (List.finRange 2).all fun j1 => (List.finRange 2).all fun j2 =>
        Ai (i1, i2) (j1, j2) == Bi (i1, i2) (j1, j2)) = true) :
    giC3 Ar Ai = giC3 Br Bi := by
  rw [matEq2x2_of_bool hr, matEq2x2_of_bool hi]


/-! ## §4 Bell-CHSH Classical Bound (`<= 2`), Tsirelson SOS Bound (`<= 2 sqrt 2`), and `E_{12}` Spin Singlet Saturation (`CRY-097`, `CRY-100`) -/

/-- Weighted classical local hidden-variable correlation `∑ λ, p λ * A λ * B λ`. -/
def lhvCorr {Λ : Type*} [Fintype Λ] (p A B : Λ → ℝ) : ℝ :=
  ∑ l : Λ, p l * A l * B l

/-- CHSH Bell operator `S = A0 B0 + A0 B1 + A1 B0 - A1 B1`. -/
def chshOp {n : Type*} [Fintype n] (A0 A1 B0 B1 : Matrix n n ℂ) : Matrix n n ℂ :=
  A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1

private lemma chsh_pointwise_bound {a0 a1 b0 b1 : ℝ}
    (ha0 : |a0| ≤ 1) (ha1 : |a1| ≤ 1) (hb0 : |b0| ≤ 1) (hb1 : |b1| ≤ 1) :
    |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| ≤ 2 := by
  have hb01 : |b0 + b1| + |b0 - b1| ≤ 2 := by
    rw [abs_le] at hb0 hb1
    rcases le_total 0 (b0 + b1) with h1 | h1 <;> rcases le_total 0 (b0 - b1) with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
    · rw [abs_of_nonneg h1, abs_of_nonpos h2]; linarith
    · rw [abs_of_nonpos h1, abs_of_nonneg h2]; linarith
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith
  have heq : a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 = a0 * (b0 + b1) + a1 * (b0 - b1) := by ring
  rw [heq]
  calc |a0 * (b0 + b1) + a1 * (b0 - b1)|
      ≤ |a0 * (b0 + b1)| + |a1 * (b0 - b1)| := abs_add_le _ _
    _ = |a0| * |b0 + b1| + |a1| * |b0 - b1| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |b0 + b1| + 1 * |b0 - b1| := by
        refine add_le_add (mul_le_mul_of_nonneg_right ha0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _))
    _ = |b0 + b1| + |b0 - b1| := by ring
    _ ≤ 2 := hb01

private lemma chsh_lhv_bound {Λ : Type*} [Fintype Λ] (p A0 A1 B0 B1 : Λ → ℝ)
    (hp : ∀ l, 0 ≤ p l) (hsum : ∑ l, p l = 1)
    (hA0 : ∀ l, |A0 l| ≤ 1) (hA1 : ∀ l, |A1 l| ≤ 1)
    (hB0 : ∀ l, |B0 l| ≤ 1) (hB1 : ∀ l, |B1 l| ≤ 1) :
    |lhvCorr p A0 B0 + lhvCorr p A0 B1 + lhvCorr p A1 B0 - lhvCorr p A1 B1| ≤ 2 := by
  have hid : lhvCorr p A0 B0 + lhvCorr p A0 B1 + lhvCorr p A1 B0 - lhvCorr p A1 B1 =
      ∑ l : Λ, p l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l) := by
    unfold lhvCorr
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hid]
  calc |∑ l : Λ, p l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)|
      ≤ ∑ l : Λ, |p l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Λ, p l * |A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l| := by
        refine Finset.sum_congr rfl fun l _ => by rw [abs_mul, abs_of_nonneg (hp l)]
    _ ≤ ∑ l : Λ, p l * 2 := by
        refine Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (chsh_pointwise_bound (hA0 l) (hA1 l) (hB0 l) (hB1 l)) (hp l)
    _ = 2 := by rw [← Finset.sum_mul, hsum, one_mul]

private lemma tsirelson_sq_and_sos {n : Type*} [Fintype n] [DecidableEq n]
    (A0 A1 B0 B1 : Matrix n n ℂ)
    (hA0h : A0ᴴ = A0) (hA1h : A1ᴴ = A1) (hB0h : B0ᴴ = B0) (hB1h : B1ᴴ = B1)
    (hA0sq : A0 * A0 = 1) (hA1sq : A1 * A1 = 1) (hB0sq : B0 * B0 = 1) (hB1sq : B1 * B1 = 1)
    (h00 : A0 * B0 = B0 * A0) (h01 : A0 * B1 = B1 * A0)
    (h10 : A1 * B0 = B0 * A1) (h11 : A1 * B1 = B1 * A1) :
    let S := chshOp A0 A1 B0 B1
    Sᴴ = S ∧
    S * S = (4 : ℂ) • 1 - (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) ∧
    (∀ ψ : n → ℂ, |expVal S ψ| ≤ 2 * Real.sqrt 2 * cNormSq ψ ∧
      ‖cInner ψ (S *ᵥ ψ)‖ ≤ 2 * Real.sqrt 2 * cNormSq ψ) := by
  intro S
  have hSh : Sᴴ = S := by
    dsimp only [S, chshOp]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hA0h, hA1h, hB0h, hB1h, ← h00, ← h01, ← h10, ← h11]
  let P := B0 + B1
  let Q := B0 - B1
  have hA0P : A0 * P = P * A0 := by
    dsimp only [P]; rw [Matrix.mul_add, Matrix.add_mul, h00, h01]
  have hA1P : A1 * P = P * A1 := by
    dsimp only [P]; rw [Matrix.mul_add, Matrix.add_mul, h10, h11]
  have hA0Q : A0 * Q = Q * A0 := by
    dsimp only [Q]; rw [Matrix.mul_sub, Matrix.sub_mul, h00, h01]
  have hA1Q : A1 * Q = Q * A1 := by
    dsimp only [Q]; rw [Matrix.mul_sub, Matrix.sub_mul, h10, h11]
  have hPh : Pᴴ = P := by dsimp only [P]; rw [Matrix.conjTranspose_add, hB0h, hB1h]
  have hQh : Qᴴ = Q := by dsimp only [Q]; rw [Matrix.conjTranspose_sub, hB0h, hB1h]
  have hS_PQ : S = A0 * P + A1 * Q := by
    dsimp only [S, chshOp, P, Q]
    rw [Matrix.mul_add, Matrix.mul_sub]
    abel
  have hP2 : P * P = (2 : ℂ) • 1 + (B0 * B1 + B1 * B0) := by
    dsimp only [P]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hB0sq, hB1sq]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hQ2 : Q * Q = (2 : ℂ) • 1 - (B0 * B1 + B1 * B0) := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hB0sq, hB1sq]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPQ : P * Q = -(B0 * B1 - B1 * B0) := by
    dsimp only [P, Q]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hB0sq, hB1sq]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]; ring
  have hQP : Q * P = B0 * B1 - B1 * B0 := by
    dsimp only [P, Q]
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hB0sq, hB1sq]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  have hSS : S * S = (4 : ℂ) • 1 - (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) := by
    have t1 : (A0 * P) * (A0 * P) = P * P := by
      calc (A0 * P) * (A0 * P) = A0 * (P * A0) * P := by simp only [Matrix.mul_assoc]
        _ = (A0 * A0) * (P * P) := by rw [← hA0P]; simp only [Matrix.mul_assoc]
        _ = P * P := by rw [hA0sq, Matrix.one_mul]
    have t2 : (A0 * P) * (A1 * Q) = (A0 * A1) * (P * Q) := by
      calc (A0 * P) * (A1 * Q) = A0 * (P * A1) * Q := by simp only [Matrix.mul_assoc]
        _ = (A0 * A1) * (P * Q) := by rw [← hA1P]; simp only [Matrix.mul_assoc]
    have t3 : (A1 * Q) * (A0 * P) = (A1 * A0) * (Q * P) := by
      calc (A1 * Q) * (A0 * P) = A1 * (Q * A0) * P := by simp only [Matrix.mul_assoc]
        _ = (A1 * A0) * (Q * P) := by rw [← hA0Q]; simp only [Matrix.mul_assoc]
    have t4 : (A1 * Q) * (A1 * Q) = Q * Q := by
      calc (A1 * Q) * (A1 * Q) = A1 * (Q * A1) * Q := by simp only [Matrix.mul_assoc]
        _ = (A1 * A1) * (Q * Q) := by rw [← hA1Q]; simp only [Matrix.mul_assoc]
        _ = Q * Q := by rw [hA1sq, Matrix.one_mul]
    calc S * S = (A0 * P + A1 * Q) * (A0 * P + A1 * Q) := by rw [hS_PQ]
      _ = (A0 * P) * (A0 * P) + (A0 * P) * (A1 * Q) + ((A1 * Q) * (A0 * P) + (A1 * Q) * (A1 * Q)) := by
          rw [Matrix.add_mul (A0 * P) (A1 * Q), Matrix.mul_add (A0 * P), Matrix.mul_add (A1 * Q)]
      _ = P * P + (A0 * A1) * (P * Q) + ((A1 * A0) * (Q * P) + Q * Q) := by rw [t1, t2, t3, t4]
      _ = (4 : ℂ) • 1 - (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) := by
          rw [hP2, hQ2, hPQ, hQP, Matrix.mul_neg, Matrix.sub_mul]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
          ring
  have hsos_pos : ∀ (c : ℂ), (c : ℂ) * c = (1 / 2 : ℂ) → star c = c →
      let C0 := A0 - c • P
      let C1 := A1 - c • Q
      c • (C0ᴴ * C0 + C1ᴴ * C1) = (4 * c) • (1 : Matrix n n ℂ) - S := by
    intro c hc2 hcs C0 C1
    have hC0 : C0 * C0 = 1 - (2 * c) • (A0 * P) + (1 / 2 : ℂ) • (P * P) := by
      dsimp only [C0]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA0sq, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, hA0P]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hC1 : C1 * C1 = 1 - (2 * c) • (A1 * Q) + (1 / 2 : ℂ) • (Q * Q) := by
      dsimp only [C1]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA1sq, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, hA1Q]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hC0h : C0ᴴ = C0 := by
      dsimp only [C0]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA0h, hPh, hcs]
    have hC1h : C1ᴴ = C1 := by
      dsimp only [C1]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA1h, hQh, hcs]
    rw [hC0h, hC1h, hC0, hC1, hP2, hQ2, hS_PQ]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination -2 * ((A0 * P) i j + (A1 * Q) i j) * hc2
  have hc_val : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hnc_val : ((-((1 / Real.sqrt 2 : ℝ) : ℂ))) * (-((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [neg_mul_neg, hc_val]
  have hc_star : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hnc_star : star (-((1 / Real.sqrt 2 : ℝ) : ℂ)) = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [star_neg, hc_star]
  have h4c : 4 * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    push_cast
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    field_simp [hs2]
    rw [sq, hsq]; ring
  have hQuadNonneg : ∀ (M : Matrix n n ℂ) (ψ : n → ℂ),
      (cInner ψ ((Mᴴ * M) *ᵥ ψ)).re = cNormSq (M *ᵥ ψ) := by
    intro M ψ
    rw [← Matrix.mulVec_mulVec, ← cInner_adjoint' M, cInner_self_eq', Complex.ofReal_re]
  refine ⟨hSh, hSS, fun ψ => ?_⟩
  have hpos1 := hsos_pos ((1 / Real.sqrt 2 : ℝ) : ℂ) hc_val hc_star
  have hpos2 := hsos_pos (-((1 / Real.sqrt 2 : ℝ) : ℂ)) hnc_val hnc_star
  have hsub_nn : 0 ≤ 2 * Real.sqrt 2 * cNormSq ψ - expVal S ψ := by
    set C0 := A0 - ((1 / Real.sqrt 2 : ℝ) : ℂ) • P
    set C1 := A1 - ((1 / Real.sqrt 2 : ℝ) : ℂ) • Q
    have hid := congrArg (fun M => (cInner ψ (M *ᵥ ψ)).re) hpos1
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, cInner_smul_right', cInner_add_right',
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, hQuadNonneg C0 ψ, hQuadNonneg C1 ψ] at hid
    have hrhs : (cInner ψ (((4 * ((1 / Real.sqrt 2 : ℝ) : ℂ)) • (1 : Matrix n n ℂ) - S) *ᵥ ψ)).re =
        2 * Real.sqrt 2 * cNormSq ψ - expVal S ψ := by
      rw [h4c, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cInner_sub_right',
        cInner_smul_right', cInner_self_eq', ← Complex.ofReal_mul, Complex.sub_re,
        Complex.ofReal_re]
      rfl
    rw [hrhs] at hid
    have hs2nn : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    rw [← hid]
    exact mul_nonneg hs2nn (add_nonneg (cNormSq_nonneg' _) (cNormSq_nonneg' _))
  have hadd_nn : 0 ≤ 2 * Real.sqrt 2 * cNormSq ψ + expVal S ψ := by
    set D0 := A0 - (-((1 / Real.sqrt 2 : ℝ) : ℂ)) • P
    set D1 := A1 - (-((1 / Real.sqrt 2 : ℝ) : ℂ)) • Q
    have hid := congrArg (fun M => (cInner ψ (M *ᵥ ψ)).re) hpos2
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, cInner_smul_right', cInner_add_right'] at hid
    have hre_l : ((-((1 / Real.sqrt 2 : ℝ) : ℂ)) * (cInner ψ ((D0ᴴ * D0) *ᵥ ψ) +
        cInner ψ ((D1ᴴ * D1) *ᵥ ψ))).re =
        -(1 / Real.sqrt 2) * (cNormSq (D0 *ᵥ ψ) + cNormSq (D1 *ᵥ ψ)) := by
      rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.add_re, hQuadNonneg D0 ψ, hQuadNonneg D1 ψ]
      ring
    have hrhs : (cInner ψ (((4 * (-((1 / Real.sqrt 2 : ℝ) : ℂ))) • (1 : Matrix n n ℂ) - S) *ᵥ ψ)).re =
        -(2 * Real.sqrt 2 * cNormSq ψ + expVal S ψ) := by
      rw [show 4 * (-((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((-(2 * Real.sqrt 2) : ℝ) : ℂ) by
            rw [mul_neg, h4c, Complex.ofReal_neg],
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        cInner_sub_right', cInner_smul_right', cInner_self_eq', ← Complex.ofReal_mul,
        Complex.sub_re, Complex.ofReal_re]
      unfold expVal
      ring
    rw [hre_l, hrhs] at hid
    have hs2nn : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    have hprod : 0 ≤ (1 / Real.sqrt 2) * (cNormSq (D0 *ᵥ ψ) + cNormSq (D1 *ᵥ ψ)) :=
      mul_nonneg hs2nn (add_nonneg (cNormSq_nonneg' _) (cNormSq_nonneg' _))
    linarith
  have habs : |expVal S ψ| ≤ 2 * Real.sqrt 2 * cNormSq ψ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hnorm : ‖cInner ψ (S *ᵥ ψ)‖ ≤ 2 * Real.sqrt 2 * cNormSq ψ := by
    rw [cInner_herm_real' S hSh ψ, Complex.norm_real, Real.norm_eq_abs]
    exact habs
  exact ⟨habs, hnorm⟩


private def W_chiral_re : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun r c => match 2 * r.1.val + r.2.val, 2 * c.1.val + c.2.val with
    | 1, 0 => 1 | 1, 2 => 1 | 3, 1 => -1 | 3, 3 => -1 | _, _ => 0

private def W_chiral_im : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun r c => match 2 * r.1.val + r.2.val, 2 * c.1.val + c.2.val with
    | 0, 1 => -1 | 0, 3 => 1 | 2, 0 => 1 | 2, 2 => -1 | _, _ => 0

/-- Chiral Weyl change-of-basis unitary `W_chiral` diagonalizing `gamma5_4` and bringing `(2 i) J_su2 a`
simultaneously into `I_2 ⊗ σ_a` on both `L` and `R` Weyl subspaces. -/
noncomputable def W_chiral : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • giC3 W_chiral_re W_chiral_im

/-- Left-Weyl `2 x 2` Pauli block (`0 => σ_3`, `1 => σ_1`, `2 => σ_2`) extracted directly from
`Physics.Physics.SpinorAndDirac`'s `E_{12}` `J_su2 a`. -/
noncomputable def weylPauli2 (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (W_chiralᴴ * ((2 * Complex.I) • J_su2 a) * W_chiral) (0, i) (0, j)

/-- Planar `X-Z` Pauli observable `σ(θ) = cos θ σ_3 + sin θ σ_1` on `ℂ^2` from `weylPauli2`. -/
noncomputable def sigXZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • weylPauli2 0 + (Real.sin θ : ℂ) • weylPauli2 1

/-- Normalized `ℂ^2 ⊗ ℂ^2` spin singlet `ψ_singlet = (1 / √2) (|0,1⟩ - |1,0⟩)`. -/
noncomputable def psiSinglet : Fin 2 × Fin 2 → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Pi.single (0, 1) 1 - Pi.single (1, 0) 1)

private lemma two_I_mul_J_su2_eq_giC3 (a : Fin 3) :
    ((2 * Complex.I) • J_su2 a) =
      match a with
      | 0 => giC3 (-(matSZZ_3 ⊗ₖ matSZZ_3)) 0
      | 1 => giC3 (-(matSXZ_3 ⊗ₖ matI2_3)) 0
      | 2 => giC3 0 (-(matSZZ_3 ⊗ₖ matSZZ_3) * (matSXZ_3 ⊗ₖ matI2_3)) := by
  have hcancel : ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (2 * Complex.I) • ((1 / 2 : ℂ) • X) = Complex.I • X := fun X => by
    rw [smul_smul]; congr 1; ring
  fin_cases a
  · simp only [J_su2, hcancel, t11_4_eq_giC3, giC3_smul_I]
  · simp only [J_su2, hcancel, t12_4_eq_giC3, giC3_smul_I]
  · simp only [J_su2, hcancel, t11_4_eq_giC3, t12_4_eq_giC3, giC3_mul, giC3_smul_I,
      Matrix.zero_mul, Matrix.mul_zero, zero_sub, add_zero, neg_zero]
    exact giC3_eq_of_bool (Br := 0) (Bi := -(matSZZ_3 ⊗ₖ matSZZ_3) * (matSXZ_3 ⊗ₖ matI2_3))
      (by decide) (by decide)

lemma W_chiral_unitary_and_pauli :
    W_chiralᴴ * W_chiral = 1 ∧
    W_chiral * W_chiralᴴ = 1 ∧
    W_chiralᴴ * gamma5_4 * W_chiral = giC3 (matSZZ_3 ⊗ₖ matI2_3) 0 ∧
    W_chiralᴴ * ((2 * Complex.I) • J_su2 0) * W_chiral = giC3 (matI2_3 ⊗ₖ matSZZ_3) 0 ∧
    W_chiralᴴ * ((2 * Complex.I) • J_su2 1) * W_chiral = giC3 (matI2_3 ⊗ₖ matSXZ_3) 0 ∧
    W_chiralᴴ * ((2 * Complex.I) • J_su2 2) * W_chiral = giC3 0 (matI2_3 ⊗ₖ matJ2_3) ∧
    weylPauli2 0 = matSZZ_3.map (Int.cast : ℤ → ℂ) ∧
    weylPauli2 1 = matSXZ_3.map (Int.cast : ℤ → ℂ) ∧
    weylPauli2 2 = Complex.I • matJ2_3.map (Int.cast : ℤ → ℂ) := by
  have hc2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hc_star : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hhalf2 : ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ,
      ((1 / 2 : ℂ) • giC3 ((2 : ℤ) • X) 0) = giC3 X 0 := by
    intro X
    have h0 : (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) = (2 : ℤ) • 0 := (smul_zero _).symm
    rw [h0, ← giC3_smul_int 2 X 0, smul_smul]; norm_num
  have hhalf2i : ∀ Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ,
      ((1 / 2 : ℂ) • giC3 0 ((2 : ℤ) • Y)) = giC3 0 Y := by
    intro Y
    have h0 : (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) = (2 : ℤ) • 0 := (smul_zero _).symm
    rw [h0, ← giC3_smul_int 2 0 Y, smul_smul]; norm_num
  have hconjScale : ∀ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      W_chiralᴴ * M * W_chiral =
        (1 / 2 : ℂ) • ((giC3 W_chiral_re W_chiral_im)ᴴ * M * giC3 W_chiral_re W_chiral_im) := by
    intro M
    unfold W_chiral
    rw [Matrix.conjTranspose_smul, hc_star, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, hc2]
  have hWu1 : W_chiralᴴ * W_chiral = 1 := by
    unfold W_chiral
    rw [Matrix.conjTranspose_smul, hc_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2,
      giC3_dag, giC3_mul,
      giC3_eq_of_bool (Br := (2 : ℤ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ)) (Bi := 0)
        (by decide) (by decide),
      hhalf2 1, giC3_one]
  have hWu2 : W_chiral * W_chiralᴴ = 1 := by
    unfold W_chiral
    rw [Matrix.conjTranspose_smul, hc_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2,
      giC3_dag, giC3_mul,
      giC3_eq_of_bool (Br := (2 : ℤ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ)) (Bi := 0)
        (by decide) (by decide),
      hhalf2 1, giC3_one]
  have hg5 : W_chiralᴴ * gamma5_4 * W_chiral = giC3 (matSZZ_3 ⊗ₖ matI2_3) 0 := by
    rw [hconjScale, gamma5_4_eq_giC3, giC3_neg, giC3_dag, giC3_mul, giC3_mul,
      giC3_eq_of_bool (Br := (2 : ℤ) • (matSZZ_3 ⊗ₖ matI2_3)) (Bi := 0) (by decide) (by decide),
      hhalf2 (matSZZ_3 ⊗ₖ matI2_3)]
  have hj0 : W_chiralᴴ * ((2 * Complex.I) • J_su2 0) * W_chiral = giC3 (matI2_3 ⊗ₖ matSZZ_3) 0 := by
    rw [hconjScale, two_I_mul_J_su2_eq_giC3 0, giC3_dag, giC3_mul, giC3_mul,
      giC3_eq_of_bool (Br := (2 : ℤ) • (matI2_3 ⊗ₖ matSZZ_3)) (Bi := 0) (by decide) (by decide),
      hhalf2 (matI2_3 ⊗ₖ matSZZ_3)]
  have hj1 : W_chiralᴴ * ((2 * Complex.I) • J_su2 1) * W_chiral = giC3 (matI2_3 ⊗ₖ matSXZ_3) 0 := by
    rw [hconjScale, two_I_mul_J_su2_eq_giC3 1, giC3_dag, giC3_mul, giC3_mul,
      giC3_eq_of_bool (Br := (2 : ℤ) • (matI2_3 ⊗ₖ matSXZ_3)) (Bi := 0) (by decide) (by decide),
      hhalf2 (matI2_3 ⊗ₖ matSXZ_3)]
  have hj2 : W_chiralᴴ * ((2 * Complex.I) • J_su2 2) * W_chiral = giC3 0 (matI2_3 ⊗ₖ matJ2_3) := by
    rw [hconjScale, two_I_mul_J_su2_eq_giC3 2, giC3_dag, giC3_mul, giC3_mul,
      giC3_eq_of_bool (Br := 0) (Bi := (2 : ℤ) • (matI2_3 ⊗ₖ matJ2_3)) (by decide) (by decide),
      hhalf2i (matI2_3 ⊗ₖ matJ2_3)]
  have hp0 : weylPauli2 0 = matSZZ_3.map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp only [weylPauli2, Matrix.of_apply, hj0, giC3, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.zero_apply, Int.cast_zero, smul_zero, add_zero, Matrix.kronecker_apply]
    have h00 : matI2_3 0 0 = 1 := rfl
    simp [h00]
  have hp1 : weylPauli2 1 = matSXZ_3.map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp only [weylPauli2, Matrix.of_apply, hj1, giC3, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.zero_apply, Int.cast_zero, smul_zero, add_zero, Matrix.kronecker_apply]
    have h00 : matI2_3 0 0 = 1 := rfl
    simp [h00]
  have hp2 : weylPauli2 2 = Complex.I • matJ2_3.map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp only [weylPauli2, Matrix.of_apply, hj2, giC3, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.zero_apply, Int.cast_zero, zero_add, Matrix.kronecker_apply]
    have h00 : matI2_3 0 0 = 1 := rfl
    simp [h00]
  exact ⟨hWu1, hWu2, hg5, hj0, hj1, hj2, hp0, hp1, hp2⟩

private lemma sigXZ_laws (θ : ℝ) :
    (sigXZ θ)ᴴ = sigXZ θ ∧ sigXZ θ * sigXZ θ = 1 := by
  obtain ⟨_, _, _, _, _, _, hp0, hp1, _⟩ := W_chiral_unitary_and_pauli
  have hz_h : (weylPauli2 0)ᴴ = weylPauli2 0 := by
    rw [hp0, intCast_mat_conjTranspose']; congr 1; exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  have hx_h : (weylPauli2 1)ᴴ = weylPauli2 1 := by
    rw [hp1, intCast_mat_conjTranspose']; congr 1; exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  have hz2 : weylPauli2 0 * weylPauli2 0 = 1 := by
    rw [hp0, ← intCast_mat_mul', ← intCast_mat_one']
    congr 1; exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> decide
  have hx2 : weylPauli2 1 * weylPauli2 1 = 1 := by
    rw [hp1, ← intCast_mat_mul', ← intCast_mat_one']
    congr 1; exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> decide
  have hzx : weylPauli2 0 * weylPauli2 1 + weylPauli2 1 * weylPauli2 0 = 0 := by
    rw [hp0, hp1, ← intCast_mat_mul', ← intCast_mat_mul', ← intCast_mat_add', ← intCast_mat_zero']
    congr 1; exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> decide
  have hSh : (sigXZ θ)ᴴ = sigXZ θ := by
    unfold sigXZ
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hz_h, hx_h]
  have hS2 : sigXZ θ * sigXZ θ = 1 := by
    unfold sigXZ
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
      hz2, hx2]
    have hanti : ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • (weylPauli2 0 * weylPauli2 1) +
        ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • (weylPauli2 1 * weylPauli2 0) = 0 := by
      rw [mul_comm (Real.sin θ : ℂ) (Real.cos θ : ℂ), ← smul_add, hzx, smul_zero]
    have hcs : ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    calc ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • (weylPauli2 0 * weylPauli2 1) +
          (((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • (weylPauli2 1 * weylPauli2 0) +
          ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • 1)
        = (((Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • 1) +
          (((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) • (weylPauli2 0 * weylPauli2 1) +
          ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • (weylPauli2 1 * weylPauli2 0)) := by
            rw [add_smul]; abel
      _ = 1 := by rw [hcs, one_smul, hanti, add_zero]
  exact ⟨hSh, hS2⟩

private lemma psiSinglet_corr (θ φ : ℝ) :
    cNormSq psiSinglet = 1 ∧
    expVal ((sigXZ θ) ⊗ₖ (sigXZ φ)) psiSinglet = -Real.cos (θ - φ) := by
  obtain ⟨_, _, _, _, _, _, hp0, hp1, _⟩ := W_chiral_unitary_and_pauli
  have h00 : psiSinglet (0, 0) = 0 := by simp [psiSinglet]
  have h01 : psiSinglet (0, 1) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [psiSinglet]
  have h10 : psiSinglet (1, 0) = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [psiSinglet]
  have h11 : psiSinglet (1, 1) = 0 := by simp [psiSinglet]
  have hssC : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hc_star : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hnorm : cNormSq psiSinglet = 1 := by
    apply Complex.ofReal_injective
    rw [← cInner_self_eq', Complex.ofReal_one]
    unfold cInner
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [h00, h01, h10, h11, star_zero, zero_mul, star_neg, hc_star]
    calc (0 + ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          (-((1 / Real.sqrt 2 : ℝ) : ℂ) * -((1 / Real.sqrt 2 : ℝ) : ℂ) + 0)
        = (1 / 2 : ℂ) + (1 / 2 : ℂ) := by rw [neg_mul_neg, hssC]; ring
      _ = 1 := by norm_num
  have hsig_val : ∀ (α : ℝ),
      sigXZ α 0 0 = (Real.cos α : ℂ) ∧ sigXZ α 0 1 = (Real.sin α : ℂ) ∧
      sigXZ α 1 0 = (Real.sin α : ℂ) ∧ sigXZ α 1 1 = -(Real.cos α : ℂ) := by
    intro α
    unfold sigXZ
    rw [hp0, hp1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [matSZZ_3, matSXZ_3, Matrix.map]
  obtain ⟨a00, a01, a10, a11⟩ := hsig_val θ
  obtain ⟨b00, b01, b10, b11⟩ := hsig_val φ
  have hexp : expVal ((sigXZ θ) ⊗ₖ (sigXZ φ)) psiSinglet = -Real.cos (θ - φ) := by
    unfold expVal cInner
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kronecker_apply, h00, h01, h10, h11, a00, a01, a10, a11, b00, b01, b10, b11,
      star_zero, zero_mul, mul_zero, add_zero, zero_add, star_neg, hc_star]
    have htrig : -(Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) = -Real.cos (θ - φ) := by
      rw [Real.cos_sub]
    have hmain : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((Real.cos θ : ℂ) * -(Real.cos φ : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
            (Real.sin θ : ℂ) * (Real.sin φ : ℂ) * -((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          -((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((Real.sin θ : ℂ) * (Real.sin φ : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
            -(Real.cos θ : ℂ) * (Real.cos φ : ℂ) * -((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        ((-Real.cos (θ - φ) : ℝ) : ℂ) := by
      rw [← htrig]
      calc _ = -((((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ))) *
            ((Real.cos θ : ℂ) * (Real.cos φ : ℂ) + (Real.sin θ : ℂ) * (Real.sin φ : ℂ)) := by ring
        _ = -(((1 / 2 : ℂ) + (1 / 2 : ℂ))) *
            ((Real.cos θ : ℂ) * (Real.cos φ : ℂ) + (Real.sin θ : ℂ) * (Real.sin φ : ℂ)) := by rw [hssC]
        _ = ((-(Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) : ℝ) : ℂ) := by
            push_cast; ring
    rw [hmain, Complex.ofReal_re]
  exact ⟨hnorm, hexp⟩

/-- **Headline Theorem 4 (`CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2`, `CRY-097`, `CRY-100`, `shape, not a result`):**
1. **Classical Local Hidden-Variable Bound (`<= 2`, `CRY-100`):** For any finite hidden-variable space
   `Λ`, normalized weights `p`, and local response functions `A0, A1, B0, B1 : Λ → ℝ` in `[-1, 1]`,
   `|E(A0, B0) + E(A0, B1) + E(A1, B0) - E(A1, B1)| <= 2`.
2. **Tsirelson Quantum Bound (`<= 2 sqrt 2`):** On any finite-dimensional Hilbert space `n → ℂ` and ANY
   commuting Hermitian involutions `A0, A1, B0, B1`, proves the exact commutator identity
   `S^2 = 4 • 1 - (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0)` and the SOS bound
   `|⟨ψ, S ψ⟩| <= 2 * Real.sqrt 2 * cNormSq ψ` (zero spectral theorem needed).
3. **Exact `E_{12}` Crystal Spin Singlet Saturation (`2 sqrt 2 > 2`, `CRY-097`):** Extracts standard Pauli
   matrices `(σ_3, σ_1, σ_2)` directly from `E_{12}` `J_su2 0, 1, 2` via chiral unitary `W_chiral`,
   proves the normalized singlet correlation `⟨ψ_singlet, (σ(θ) ⊗ σ(φ)) ψ_singlet⟩ = -cos(θ - φ)`,
   and evaluates CHSH at `(0, pi/2, -3*pi/4, 3*pi/4)` to exact `2 * Real.sqrt 2 > 2` (and at
   `(0, pi/2, pi/4, -pi/4)` to `-(2 * Real.sqrt 2)` with `|⟨S⟩| = 2 * Real.sqrt 2 > 2`). -/
theorem CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2 :
    (∀ {Λ : Type} [Fintype Λ] (p A0 A1 B0 B1 : Λ → ℝ),
      (∀ l, 0 ≤ p l) → ∑ l, p l = 1 →
      (∀ l, |A0 l| ≤ 1) → (∀ l, |A1 l| ≤ 1) → (∀ l, |B0 l| ≤ 1) → (∀ l, |B1 l| ≤ 1) →
      |lhvCorr p A0 B0 + lhvCorr p A0 B1 + lhvCorr p A1 B0 - lhvCorr p A1 B1| ≤ 2) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] (A0 A1 B0 B1 : Matrix n n ℂ),
      A0ᴴ = A0 → A1ᴴ = A1 → B0ᴴ = B0 → B1ᴴ = B1 →
      A0 * A0 = 1 → A1 * A1 = 1 → B0 * B0 = 1 → B1 * B1 = 1 →
      A0 * B0 = B0 * A0 → A0 * B1 = B1 * A0 → A1 * B0 = B0 * A1 → A1 * B1 = B1 * A1 →
      let S := chshOp A0 A1 B0 B1
      Sᴴ = S ∧
      S * S = (4 : ℂ) • 1 - (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) ∧
      (∀ ψ : n → ℂ, |expVal S ψ| ≤ 2 * Real.sqrt 2 * cNormSq ψ ∧
        ‖cInner ψ (S *ᵥ ψ)‖ ≤ 2 * Real.sqrt 2 * cNormSq ψ)) ∧
    ((W_chiralᴴ * W_chiral = 1 ∧ W_chiral * W_chiralᴴ = 1 ∧
      W_chiralᴴ * gamma5_4 * W_chiral = giC3 (matSZZ_3 ⊗ₖ matI2_3) 0 ∧
      weylPauli2 0 = ![![(1 : ℂ), 0], ![0, -1]] ∧
      weylPauli2 1 = ![![(0 : ℂ), 1], ![1, 0]] ∧
      weylPauli2 2 = ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]]) ∧
      cNormSq psiSinglet = 1 ∧
      (∀ θ φ : ℝ,
        let A := (sigXZ θ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
        let B := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (sigXZ φ)
        Aᴴ = A ∧ A * A = 1 ∧ Bᴴ = B ∧ B * B = 1 ∧ A * B = B * A) ∧
      (∀ θ φ : ℝ, expVal ((sigXZ θ) ⊗ₖ (sigXZ φ)) psiSinglet = -Real.cos (θ - φ)) ∧
      (let A0 := (sigXZ 0) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
       let A1 := (sigXZ (Real.pi / 2)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
       let B0 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (sigXZ (-3 * Real.pi / 4))
       let B1 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (sigXZ (3 * Real.pi / 4))
       expVal (chshOp A0 A1 B0 B1) psiSinglet = 2 * Real.sqrt 2 ∧
       2 < expVal (chshOp A0 A1 B0 B1) psiSinglet) ∧
      (let A0 := (sigXZ 0) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
       let A1 := (sigXZ (Real.pi / 2)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
       let B0 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (sigXZ (Real.pi / 4))
       let B1 := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (sigXZ (-Real.pi / 4))
       expVal (chshOp A0 A1 B0 B1) psiSinglet = -(2 * Real.sqrt 2) ∧
       |expVal (chshOp A0 A1 B0 B1) psiSinglet| = 2 * Real.sqrt 2)) := by
  obtain ⟨hW1, hW2, hg5, _, _, _, hp0, hp1, hp2⟩ := W_chiral_unitary_and_pauli
  have hP0 : weylPauli2 0 = ![![(1 : ℂ), 0], ![0, -1]] := by
    rw [hp0]; ext i j; fin_cases i <;> fin_cases j <;> simp [matSZZ_3, Matrix.map]
  have hP1 : weylPauli2 1 = ![![(0 : ℂ), 1], ![1, 0]] := by
    rw [hp1]; ext i j; fin_cases i <;> fin_cases j <;> simp [matSXZ_3, Matrix.map]
  have hP2 : weylPauli2 2 = ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]] := by
    rw [hp2]; ext i j; fin_cases i <;> fin_cases j <;> simp [matJ2_3, Matrix.map]
  have hAB_corr : ∀ θ φ : ℝ,
      expVal (((sigXZ θ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (sigXZ φ))) psiSinglet = -Real.cos (θ - φ) := by
    intro θ φ
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    exact (psiSinglet_corr θ φ).2
  have hts_lin : ∀ (M1 M2 M3 M4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : Fin 2 × Fin 2 → ℂ),
      expVal (M1 + M2 + M3 - M4) ψ = expVal M1 ψ + expVal M2 ψ + expVal M3 ψ - expVal M4 ψ := by
    intro M1 M2 M3 M4 ψ
    unfold expVal
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, cInner_sub_right', cInner_add_right',
      Complex.sub_re, Complex.add_re]
  have h2lt : (2 : ℝ) < 2 * Real.sqrt 2 := by
    have hlt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hpi34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hpi54 : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_four]
  refine ⟨fun p A0 A1 B0 B1 hp hs ha0 ha1 hb0 hb1 => chsh_lhv_bound p A0 A1 B0 B1 hp hs ha0 ha1 hb0 hb1,
    fun A0 A1 B0 B1 => tsirelson_sq_and_sos A0 A1 B0 B1,
    ⟨⟨hW1, hW2, hg5, hP0, hP1, hP2⟩, (psiSinglet_corr 0 0).1, ?_,
      fun θ φ => (psiSinglet_corr θ φ).2, ?_, ?_⟩⟩
  · intro θ φ
    obtain ⟨hTh, hT2⟩ := sigXZ_laws θ
    obtain ⟨hPh, hP2⟩ := sigXZ_laws φ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_kronecker, hTh, Matrix.conjTranspose_one]
    · rw [← Matrix.mul_kronecker_mul, hT2, Matrix.one_mul, Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPh]
    · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP2, Matrix.one_kronecker_one]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.one_mul, Matrix.mul_one]
  · intro A0 A1 B0 B1
    dsimp only [chshOp]
    rw [hts_lin, hAB_corr, hAB_corr, hAB_corr, hAB_corr]
    have c1 : -Real.cos (0 - (-3 * Real.pi / 4)) = Real.sqrt 2 / 2 := by
      rw [show (0 : ℝ) - (-3 * Real.pi / 4) = 3 * Real.pi / 4 by ring, hpi34]; ring
    have c2 : -Real.cos (0 - 3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show (0 : ℝ) - 3 * Real.pi / 4 = -(3 * Real.pi / 4) by ring, Real.cos_neg, hpi34]; ring
    have c3 : -Real.cos (Real.pi / 2 - (-3 * Real.pi / 4)) = Real.sqrt 2 / 2 := by
      rw [show Real.pi / 2 - (-3 * Real.pi / 4) = 5 * Real.pi / 4 by ring, hpi54]; ring
    have c4 : -Real.cos (Real.pi / 2 - 3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show Real.pi / 2 - 3 * Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
    rw [c1, c2, c3, c4]
    refine ⟨by ring, ?_⟩
    nlinarith [h2lt]
  · intro A0 A1 B0 B1
    dsimp only [chshOp]
    rw [hts_lin, hAB_corr, hAB_corr, hAB_corr, hAB_corr]
    have c1 : -Real.cos (0 - Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
    have c2 : -Real.cos (0 - (-Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
      rw [show (0 : ℝ) - (-Real.pi / 4) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have c3 : -Real.cos (Real.pi / 2 - Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have c4 : -Real.cos (Real.pi / 2 - (-Real.pi / 4)) = Real.sqrt 2 / 2 := by
      rw [show Real.pi / 2 - (-Real.pi / 4) = 3 * Real.pi / 4 by ring, hpi34]; ring
    rw [c1, c2, c3, c4]
    have heq : -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) - Real.sqrt 2 / 2 =
        -(2 * Real.sqrt 2) := by ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    exact ⟨rfl, rfl⟩

/-! ## §5 Margolus-Levitin Quantum Speed Limit (`CRY-183`), `E_{12}` Spin Saturation, and `W_8d`/`Hsin_8d` Shifted Spectrum -/

private lemma ml_cos_ineq : ∀ x : ℝ, 0 ≤ x →
    Real.cos x ≥ 1 - (2 / Real.pi) * (x + Real.sin x) := by
  intro x hx
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  by_cases hge : Real.pi ≤ x
  · let g (t : ℝ) : ℝ := t + Real.sin t
    have hgd : ∀ t : ℝ, 0 ≤ deriv g t := by
      intro t
      have hd : deriv g t = 1 + Real.cos t := by simp (disch := fun_prop) [g]
      rw [hd]
      linarith [Real.neg_one_le_cos t]
    have hg_mono : Monotone g := monotone_of_deriv_nonneg (by fun_prop) hgd
    have hgp : g Real.pi ≤ g x := hg_mono hge
    simp only [g, Real.sin_pi, add_zero] at hgp
    have hmul : (2 / Real.pi) * Real.pi ≤ (2 / Real.pi) * (x + Real.sin x) :=
      mul_le_mul_of_nonneg_left hgp (by positivity)
    have h2 : (2 / Real.pi) * Real.pi = 2 := by field_simp [hpi.ne']
    rw [h2] at hmul
    linarith [Real.neg_one_le_cos x]
  · have hlt_pi : x < Real.pi := lt_of_not_ge hge
    let f (t : ℝ) : ℝ := Real.cos t + (2 / Real.pi) * (t + Real.sin t) - 1
    have hf_cont : Continuous f := by fun_prop
    have hf_diff : Differentiable ℝ f := by fun_prop
    have hderiv : ∀ t : ℝ, deriv f t =
        2 * Real.cos (t / 2) * ((2 / Real.pi) * Real.cos (t / 2) - Real.sin (t / 2)) := by
      intro t
      have hd1 : deriv f t = -Real.sin t + (2 / Real.pi) * (1 + Real.cos t) := by
        simp (disch := fun_prop) [f]
      have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have h := Real.sin_two_mul (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h
        exact h
      have hc : 1 + Real.cos t = 2 * Real.cos (t / 2) ^ 2 := by
        have h := Real.cos_two_mul (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h
        linarith
      rw [hd1, hs, hc]
      ring
    let u0 : ℝ := Real.arctan (2 / Real.pi)
    let x0 : ℝ := 2 * u0
    have hu0_pos : 0 < u0 := Real.arctan_pos.mpr (by positivity)
    have hu0_lt : u0 < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hu0_mem : u0 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hu0_lt⟩
    have htan_u0 : Real.tan u0 = 2 / Real.pi := Real.tan_arctan _
    by_cases hx0 : x ≤ x0
    · have hmono : MonotoneOn f (Set.Icc 0 x0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x0) hf_cont.continuousOn
          hf_diff.differentiableOn fun t ht => ?_
        rw [interior_Icc] at ht
        have ht_mem : t / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [ht.1], by linarith [ht.2, hu0_lt]⟩
        have hcos_pos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ht_mem
        have htan_le : Real.tan (t / 2) ≤ 2 / Real.pi := by
          rw [← htan_u0]
          exact (Real.strictMonoOn_tan.monotoneOn) ht_mem hu0_mem (by linarith [ht.2])
        rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos] at htan_le
        rw [hderiv t]
        exact mul_nonneg (by positivity) (by linarith)
      have hf0 : 0 ≤ f x := by
        have h0x := hmono ⟨le_rfl, by linarith⟩ ⟨hx, hx0⟩ hx
        simpa [f, Real.cos_zero, Real.sin_zero] using h0x
      dsimp only [f] at hf0
      linarith
    · have hx0_lt : x0 < x := lt_of_not_ge hx0
      have hanti : AntitoneOn f (Set.Icc x0 Real.pi) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x0 Real.pi) hf_cont.continuousOn
          hf_diff.differentiableOn fun t ht => ?_
        rw [interior_Icc] at ht
        have ht_mem : t / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [ht.1, hu0_pos], by linarith [ht.2]⟩
        have hcos_pos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ht_mem
        have htan_ge : 2 / Real.pi ≤ Real.tan (t / 2) := by
          rw [← htan_u0]
          exact (Real.strictMonoOn_tan.monotoneOn) hu0_mem ht_mem (by linarith [ht.1])
        rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos] at htan_ge
        rw [hderiv t]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hfpi : f Real.pi ≤ f x := hanti ⟨hx0_lt.le, hlt_pi.le⟩ ⟨by linarith [hu0_lt], le_rfl⟩ hlt_pi.le
      have hfpi0 : f Real.pi = 0 := by
        dsimp only [f]
        rw [Real.cos_pi, Real.sin_pi, add_zero]
        have hmul : (2 / Real.pi) * Real.pi = 2 := by field_simp [hpi.ne']
        linarith
      rw [hfpi0] at hfpi
      dsimp only [f] at hfpi
      linarith

/-- Discrete finite-eigenbasis survival amplitude `∑ k, p k * exp(-i * t * E k)`. -/
noncomputable def mlSurvAmp {n : ℕ} (p E : Fin n → ℝ) (t : ℝ) : ℂ :=
  ∑ k : Fin n, (p k : ℂ) * Complex.exp (-((t * E k : ℝ) : ℂ) * Complex.I)

/-- Mean energy `∑ k, p k * E k` in a finite-eigenbasis state. -/
def mlMeanEnergy {n : ℕ} (p E : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, p k * E k

/-- `E_{12}` spin-`1/2` Hamiltonian `H_spin E0 = (E0 / 2) (I - σ_3)` built from `weylPauli2 0`. -/
noncomputable def H_spin_E12 (E0 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((E0 / 2 : ℝ) : ℂ) • (1 - weylPauli2 0)

/-- Time-evolution unitary of `H_spin_E12 E0` (`diag(1, exp(-i t E0))`). -/
noncomputable def U_spin_E12 (E0 t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, Complex.exp (-((t * E0 : ℝ) : ℂ) * Complex.I)]

/-- Normalized equal-weight superposition `(1 / √2) (|0⟩ + |1⟩)` on `ℂ^2`. -/
noncomputable def psiSpinHalfEq : Fin 2 → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • ![1, 1]

/-- **Headline Theorem 5 (`CleanCrystal_MargolusLevitin_Bound_And_E12Spin_Saturation`, `CRY-183`, `shape, not a result`):**
1. **Elementary Trigonometric Bound:** `Real.cos x >= 1 - (2 / Real.pi) * (x + Real.sin x)` for all `0 <= x`.
2. **Discrete Finite-Eigenbasis Margolus-Levitin Theorem:** For any finite eigenbasis `Fin n` with
   `0 <= E k`, `0 <= p k`, `∑ p k = 1`, and `0 <= t`, the survival amplitude `A(t) = mlSurvAmp p E t`
   satisfies `A(t).re >= 1 - (2 / Real.pi) * (t * Ebar) + (2 / Real.pi) * A(t).im`, hence whenever
   `A(t) = 0` (exact orthogonalization), `t * mlMeanEnergy p E >= Real.pi / 2`.
3. **Exact `E_{12}` Spin-`1/2` Saturation:** On `H_spin_E12 E0` (`E0 > 0`, eigenvalues `{0, E0}`) and
   `psiSpinHalfEq` (`Ebar = E0 / 2`), `U_spin_E12 E0 (pi / E0) *ᵥ psiSpinHalfEq` is strictly orthogonal
   to `psiSpinHalfEq` (`A(pi / E0) = 0`) with `(pi / E0) * (E0 / 2) = Real.pi / 2`.
4. **Shifted Nonnegative Eigenbasis Link to `W_8d` / `Hsin_8d`:** Shifting `Hsin_8d` by ground energy
   `+λ • 1` (`λ = sqrt((cos th_s sin k)^2 + (cos th_m cos k sin mu)^2)`) gives a nonnegative two-level
   operator `H_8d_pos` with exact eigenvalues `{0, 2 λ}` (`H_8d_pos * (H_8d_pos - 2λ • 1) = 0`) whose
   equal superposition achieves `t_orth * Ebar = Real.pi / 2` for `λ > 0`. -/
theorem CleanCrystal_MargolusLevitin_Bound_And_E12Spin_Saturation :
    (∀ x : ℝ, 0 ≤ x → Real.cos x ≥ 1 - (2 / Real.pi) * (x + Real.sin x)) ∧
    (∀ (n : ℕ) (p E : Fin n → ℝ) (t : ℝ),
      (∀ k, 0 ≤ p k) → ∑ k, p k = 1 → (∀ k, 0 ≤ E k) → 0 ≤ t →
      (mlSurvAmp p E t).re ≥
        1 - (2 / Real.pi) * (t * mlMeanEnergy p E) + (2 / Real.pi) * (mlSurvAmp p E t).im ∧
      (mlSurvAmp p E t = 0 → t * mlMeanEnergy p E ≥ Real.pi / 2)) ∧
    (∀ E0 : ℝ, 0 < E0 →
      cNormSq psiSpinHalfEq = 1 ∧
      H_spin_E12 E0 *ᵥ ![1, 0] = 0 ∧
      H_spin_E12 E0 *ᵥ ![0, 1] = (E0 : ℂ) • ![0, 1] ∧
      expVal (H_spin_E12 E0) psiSpinHalfEq = E0 / 2 ∧
      (∀ t : ℝ, cInner psiSpinHalfEq (U_spin_E12 E0 t *ᵥ psiSpinHalfEq) =
        mlSurvAmp ![1 / 2, 1 / 2] ![0, E0] t) ∧
      cInner psiSpinHalfEq (U_spin_E12 E0 (Real.pi / E0) *ᵥ psiSpinHalfEq) = 0 ∧
      mlSurvAmp ![1 / 2, 1 / 2] ![0, E0] (Real.pi / E0) = 0 ∧
      (Real.pi / E0) * (E0 / 2) = Real.pi / 2) ∧
    (∀ (k μ θs θm : ℝ),
      let lam := Real.sqrt ((Real.cos θs * Real.sin k) ^ 2 + (Real.cos θm * Real.cos k * Real.sin μ) ^ 2)
      let H := Hsin_8d k μ θs θm
      let H_pos := H + (lam : ℂ) • 1
      0 ≤ lam ∧
      H_posᴴ = H_pos ∧
      H_pos * (H_pos - ((2 * lam : ℝ) : ℂ) • 1) = 0 ∧
      (∀ (v : Fin 8 → ℂ), H *ᵥ v = (lam : ℂ) • v →
        H_pos *ᵥ v = ((2 * lam : ℝ) : ℂ) • v ∧
        H_pos *ᵥ (C8_u *ᵥ v) = 0 ∧
        (0 < lam → cInner v (C8_u *ᵥ v) = 0)) ∧
      (0 < lam → mlSurvAmp ![1 / 2, 1 / 2] ![0, 2 * lam] (Real.pi / (2 * lam)) = 0 ∧
        (Real.pi / (2 * lam)) * mlMeanEnergy ![1 / 2, 1 / 2] ![0, 2 * lam] = Real.pi / 2)) := by
  have hML : ∀ (n : ℕ) (p E : Fin n → ℝ) (t : ℝ),
      (∀ k, 0 ≤ p k) → ∑ k, p k = 1 → (∀ k, 0 ≤ E k) → 0 ≤ t →
      (mlSurvAmp p E t).re ≥
        1 - (2 / Real.pi) * (t * mlMeanEnergy p E) + (2 / Real.pi) * (mlSurvAmp p E t).im ∧
      (mlSurvAmp p E t = 0 → t * mlMeanEnergy p E ≥ Real.pi / 2) := by
    intro n p E t hp hsum hE ht
    have hre : (mlSurvAmp p E t).re = ∑ k : Fin n, p k * Real.cos (t * E k) := by
      unfold mlSurvAmp
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show -((t * E k : ℝ) : ℂ) * Complex.I = ((-(t * E k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      ring
    have him : (mlSurvAmp p E t).im = -∑ k : Fin n, p k * Real.sin (t * E k) := by
      unfold mlSurvAmp
      rw [Complex.im_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show -((t * E k : ℝ) : ℂ) * Complex.I = ((-(t * E k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    have hpt : ∀ k : Fin n, p k * Real.cos (t * E k) ≥
        p k * (1 - (2 / Real.pi) * (t * E k + Real.sin (t * E k))) := fun k =>
      mul_le_mul_of_nonneg_left (ml_cos_ineq (t * E k) (mul_nonneg ht (hE k))) (hp k)
    have hsum_ineq := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
    have hrhs_eq : (∑ k : Fin n, p k * (1 - (2 / Real.pi) * (t * E k + Real.sin (t * E k)))) =
        1 - (2 / Real.pi) * (t * mlMeanEnergy p E) + (2 / Real.pi) * (mlSurvAmp p E t).im := by
      have hterm : ∀ k : Fin n, p k * (1 - (2 / Real.pi) * (t * E k + Real.sin (t * E k))) =
          p k - (2 / Real.pi) * t * (p k * E k) - (2 / Real.pi) * (p k * Real.sin (t * E k)) := by
        intro k; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
      unfold mlMeanEnergy
      rw [him]
      ring
    rw [← hre] at hsum_ineq
    rw [hrhs_eq] at hsum_ineq
    refine ⟨hsum_ineq, fun hz => ?_⟩
    rw [hz, Complex.zero_re, Complex.zero_im, mul_zero, add_zero] at hsum_ineq
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hm : 1 ≤ (2 / Real.pi) * (t * mlMeanEnergy p E) := by linarith
    have hm2 : Real.pi / 2 * 1 ≤ Real.pi / 2 * ((2 / Real.pi) * (t * mlMeanEnergy p E)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have hcancel : Real.pi / 2 * ((2 / Real.pi) * (t * mlMeanEnergy p E)) = t * mlMeanEnergy p E := by
      field_simp [hpi.ne']
    linarith
  obtain ⟨_, _, _, _, _, _, hp0, _, _⟩ := W_chiral_unitary_and_pauli
  have hP0 : weylPauli2 0 = ![![(1 : ℂ), 0], ![0, -1]] := by
    rw [hp0]; ext i j; fin_cases i <;> fin_cases j <;> simp [matSZZ_3, Matrix.map]
  refine ⟨ml_cos_ineq, hML, ?_, ?_⟩
  · intro E0 hE0
    have hssC : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hc_star : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hnorm : cNormSq psiSpinHalfEq = 1 := by
      apply Complex.ofReal_injective
      rw [← cInner_self_eq', Complex.ofReal_one]
      unfold cInner psiSpinHalfEq
      rw [Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, hc_star]
      calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
          = (1 / 2 : ℂ) + (1 / 2 : ℂ) := by rw [hssC]
        _ = 1 := by norm_num
    have hH_val : H_spin_E12 E0 = ![![(0 : ℂ), 0], ![0, (E0 : ℂ)]] := by
      unfold H_spin_E12
      rw [hP0]
      ext i j
      fin_cases i <;> fin_cases j <;>
        (change ((E0 / 2 : ℝ) : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) _ _ - (![![(1 : ℂ), 0], ![0, -1]]) _ _) = _;
         simp [Matrix.one_apply]; try ring)
    have he0 : H_spin_E12 E0 *ᵥ ![1, 0] = 0 := by
      ext i; fin_cases i <;> simp [hH_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have he1 : H_spin_E12 E0 *ᵥ ![0, 1] = (E0 : ℂ) • ![0, 1] := by
      ext i; fin_cases i <;> simp [hH_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hsplit : (![1, 1] : Fin 2 → ℂ) = ![1, 0] + ![0, 1] := by
      ext i; fin_cases i <;> simp
    have hexp : expVal (H_spin_E12 E0) psiSpinHalfEq = E0 / 2 := by
      have hact : H_spin_E12 E0 *ᵥ psiSpinHalfEq =
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (E0 : ℂ)) • ![0, 1] := by
        unfold psiSpinHalfEq
        rw [hsplit, Matrix.mulVec_smul, Matrix.mulVec_add, he0, zero_add, he1, smul_smul]
      unfold expVal
      rw [hact]
      unfold cInner psiSpinHalfEq
      rw [Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, mul_one, add_zero, zero_add, hc_star]
      rw [show ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (E0 : ℂ)) =
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (E0 : ℂ) by ring,
        hssC, show (1 / 2 : ℂ) * (E0 : ℂ) = ((E0 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have hsurv : ∀ t : ℝ, cInner psiSpinHalfEq (U_spin_E12 E0 t *ᵥ psiSpinHalfEq) =
        mlSurvAmp ![1 / 2, 1 / 2] ![0, E0] t := by
      intro t
      unfold cInner psiSpinHalfEq U_spin_E12 mlSurvAmp
      simp only [Fin.sum_univ_two, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Complex.ofReal_zero, neg_zero,
        zero_mul, Complex.exp_zero, mul_one, one_mul, Complex.star_def, Complex.conj_ofReal]
      have hss : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
      rw [hhalf, ← hss]
      ring
    have horth : mlSurvAmp ![1 / 2, 1 / 2] ![0, E0] (Real.pi / E0) = 0 := by
      unfold mlSurvAmp
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
        Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [show (Real.pi / E0 * E0 : ℝ) = Real.pi by field_simp [hE0.ne'],
        show -(Real.pi : ℂ) * Complex.I = -(Real.pi * Complex.I) by ring, Complex.exp_neg_pi_mul_I]
      norm_num
    have hc_orth : cInner psiSpinHalfEq (U_spin_E12 E0 (Real.pi / E0) *ᵥ psiSpinHalfEq) = 0 := by
      rw [hsurv, horth]
    have hsat : (Real.pi / E0) * (E0 / 2) = Real.pi / 2 := by field_simp [hE0.ne']
    exact ⟨hnorm, he0, he1, hexp, hsurv, hc_orth, horth, hsat⟩
  · intro k μ θs θm lam H H_pos
    have hD8 := DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 k μ θs θm
    rcases hD8 with ⟨_, _, _, hH2, _, _, _, _, _, hCu_eig, _⟩
    have hlam_nn : 0 ≤ lam := Real.sqrt_nonneg _
    have hlam_sq : lam ^ 2 =
        (Real.cos θs * Real.sin k) ^ 2 + (Real.cos θm * Real.cos k * Real.sin μ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hH_herm : Hᴴ = H := by
      dsimp only [H]
      unfold Hsin_8d
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
      have hsc : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
        rw [Complex.star_def, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I]
        field_simp [Complex.I_ne_zero]
      rw [hsc, neg_smul, ← smul_neg, neg_sub]
    have hHpos_herm : H_posᴴ = H_pos := by
      dsimp only [H_pos]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal, hH_herm]
    have hH2_lam : H ^ 2 = ((lam ^ 2 : ℝ) : ℂ) • 1 := by
      rw [hlam_sq]; exact hH2
    have hmin : H_pos * (H_pos - ((2 * lam : ℝ) : ℂ) • 1) = 0 := by
      dsimp only [H_pos]
      have h1 : H + (lam : ℂ) • 1 - ((2 * lam : ℝ) : ℂ) • 1 = H - (lam : ℂ) • 1 := by
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
        module
      rw [h1]
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, ← sq, hH2_lam, Complex.ofReal_pow]
      module
    refine ⟨hlam_nn, hHpos_herm, hmin, ?_, ?_⟩
    · intro v hv
      have hp1 : H_pos *ᵥ v = ((2 * lam : ℝ) : ℂ) • v := by
        dsimp only [H_pos]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv]
        ext i; simp [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      have hp2 : H_pos *ᵥ (C8_u *ᵥ v) = 0 := by
        dsimp only [H_pos]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hCu_eig lam v hv]
        ext i; simp
      refine ⟨hp1, hp2, fun hlam_pos => ?_⟩
      have he1 : cInner v (H *ᵥ (C8_u *ᵥ v)) = ((-lam : ℝ) : ℂ) * cInner v (C8_u *ᵥ v) := by
        rw [hCu_eig lam v hv, cInner_smul_right']
      have he2 : cInner v (H *ᵥ (C8_u *ᵥ v)) = (lam : ℂ) * cInner v (C8_u *ᵥ v) := by
        calc cInner v (H *ᵥ (C8_u *ᵥ v))
            = cInner v (Hᴴ *ᵥ (C8_u *ᵥ v)) := by rw [hH_herm]
          _ = cInner (H *ᵥ v) (C8_u *ᵥ v) := (cInner_adjoint' H v (C8_u *ᵥ v)).symm
          _ = (lam : ℂ) * cInner v (C8_u *ᵥ v) := by
              rw [hv, cInner_smul_left', Complex.star_def, Complex.conj_ofReal]
      have hzero : ((2 * lam : ℝ) : ℂ) * cInner v (C8_u *ᵥ v) = 0 := by
        have hid := he1.symm.trans he2
        push_cast at hid ⊢
        linear_combination -hid
      exact (mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith))
    · intro hlam_pos
      have horth : mlSurvAmp ![1 / 2, 1 / 2] ![0, 2 * lam] (Real.pi / (2 * lam)) = 0 := by
        unfold mlSurvAmp
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
          Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [show (Real.pi / (2 * lam) * (2 * lam) : ℝ) = Real.pi by field_simp [hlam_pos.ne'],
          show -(Real.pi : ℂ) * Complex.I = -(Real.pi * Complex.I) by ring, Complex.exp_neg_pi_mul_I]
        norm_num
      have hmean : mlMeanEnergy ![1 / 2, 1 / 2] ![0, 2 * lam] = lam := by
        unfold mlMeanEnergy
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      refine ⟨horth, ?_⟩
      rw [hmean]
      field_simp [hlam_pos.ne']


/-! ## Axiom check -/

#print axioms CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2
#print axioms CleanCrystal_MargolusLevitin_Bound_And_E12Spin_Saturation

end Physics.SpaceTime.BellAndSpeedLimit
