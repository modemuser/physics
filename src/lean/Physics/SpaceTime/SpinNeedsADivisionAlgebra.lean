import Mathlib
import Physics.E8.Basic

/-!
# Spin needs a division algebra: the Radon–Hurwitz step on `ℝⁿ` (Part J1)

**Records:** CRY-877
**Shows:**
- §0 Definition `HasAnticommutingComplexStructures n`.
- §1 **Exhibitions (`n = 1, 2, 4, 8`):**
- `hasAnticommuting_one`: vacuous (`Fin 0` empty).
- `hasAnticommuting_two`: `complexLInt` (`2 × 2` matrix of `i`), verified by `decide +kernel` and cast to `ℝ`.
- `hasAnticommuting_four`: `quatLInt` (`4 × 4` quaternion left-multiplication matrices for `i, j, k`), verified by `decide +kernel` and cast to `ℝ`.
**Does not show:**
- Standard real matrix ring `Matrix (Fin n) (Fin n) ℝ` and the real quaternion division ring `ℍ[ℝ]` from Mathlib.
- General Radon–Hurwitz numbers `ρ(n)` for arbitrary pairs `(k, n)` (only the full `(n - 1)`-tuple step `HasAnticommutingComplexStructures n` is needed and proved here).
- Construction of the directional lattice walks in `d = 1..8` (queue item J2).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.SpinNeedsADivisionAlgebra

open Matrix
open scoped Quaternion

/-! ## §0 Definition -/

/-- Existence of `n - 1` pairwise anticommuting real `n × n` matrices each squaring to `-1`. -/
def HasAnticommutingComplexStructures (n : ℕ) : Prop :=
  ∃ L : Fin (n - 1) → Matrix (Fin n) (Fin n) ℝ,
    (∀ a, L a * L a = -1) ∧ (∀ a b, a ≠ b → L a * L b = -(L b * L a))

/-! ## §1 Exhibitions for `n = 1, 2, 4, 8` -/

private lemma hasAnticommuting_of_int {n : ℕ}
    (L : Fin (n - 1) → Matrix (Fin n) (Fin n) ℤ)
    (hsq : ∀ a, L a * L a = -1)
    (hanti : ∀ a b, a ≠ b → L a * L b = -(L b * L a)) :
    HasAnticommutingComplexStructures n := by
  let φ : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  refine ⟨fun a => φ (L a), fun a => ?_, fun a b hab => ?_⟩
  · rw [← φ.map_mul, hsq a, φ.map_neg, φ.map_one]
  · rw [← φ.map_mul, hanti a b hab, φ.map_neg, φ.map_mul]

/-- `n = 1` holds vacuously (`Fin 0` is empty). -/
theorem hasAnticommuting_one : HasAnticommutingComplexStructures 1 :=
  ⟨fun a => absurd a.isLt (by omega),
   fun a => absurd a.isLt (by omega),
   fun a => absurd a.isLt (by omega)⟩

/-- Integer `2 × 2` matrix representing left multiplication by `i` on `ℂ ≃ ℝ²`. -/
def complexLInt : Fin 1 → Matrix (Fin 2) (Fin 2) ℤ := ![
  !![(0 : ℤ), -1;
      1,       0]]

theorem complexLInt_sq (a : Fin 1) : complexLInt a * complexLInt a = -1 := by
  fin_cases a
  decide +kernel

theorem complexLInt_anti (a b : Fin 1) (hab : a ≠ b) :
    complexLInt a * complexLInt b = -(complexLInt b * complexLInt a) := by
  fin_cases a
  fin_cases b
  exact absurd rfl hab

/-- `n = 2`: `1` complex structure on `ℝ²`. -/
theorem hasAnticommuting_two : HasAnticommutingComplexStructures 2 :=
  hasAnticommuting_of_int complexLInt complexLInt_sq complexLInt_anti

/-- Integer `4 × 4` matrices representing left multiplication by `i, j, k` on `ℍ ≃ ℝ⁴`. -/
def quatLInt : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ := ![
  !![(0 : ℤ), -1,  0,  0;
      1,       0,  0,  0;
      0,       0,  0, -1;
      0,       0,  1,  0],
  !![(0 : ℤ),  0, -1,  0;
      0,       0,  0,  1;
      1,       0,  0,  0;
      0,      -1,  0,  0],
  !![(0 : ℤ),  0,  0, -1;
      0,       0, -1,  0;
      0,       1,  0,  0;
      1,       0,  0,  0]]

theorem quatLInt_sq (a : Fin 3) : quatLInt a * quatLInt a = -1 := by
  fin_cases a <;> decide +kernel

private theorem quatLInt_anti_lt (a b : Fin 3) (hab : a < b) :
    quatLInt a * quatLInt b = -(quatLInt b * quatLInt a) := by
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide +kernel

theorem quatLInt_anti (a b : Fin 3) (hab : a ≠ b) :
    quatLInt a * quatLInt b = -(quatLInt b * quatLInt a) := by
  rcases lt_trichotomy a b with h | h | h
  · exact quatLInt_anti_lt a b h
  · exact absurd h hab
  · have h' := congrArg Neg.neg (quatLInt_anti_lt b a h)
    simp only [neg_neg] at h'
    exact h'.symm

/-- `n = 4`: `3` anticommuting complex structures on `ℝ⁴`. -/
theorem hasAnticommuting_four : HasAnticommutingComplexStructures 4 :=
  hasAnticommuting_of_int quatLInt quatLInt_sq quatLInt_anti

/-- Integer `8 × 8` matrices representing left multiplication by the seven Cayley–Dickson
octonion imaginary units `e₁ .. e₇` on `𝕆 ≃ ℝ⁸` (Fano triples
`(1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)`). -/
def octLInt : Fin 7 → Matrix (Fin 8) (Fin 8) ℤ := ![
  !![(0 : ℤ), -1,  0,  0,  0,  0,  0,  0;
      1,       0,  0,  0,  0,  0,  0,  0;
      0,       0,  0, -1,  0,  0,  0,  0;
      0,       0,  1,  0,  0,  0,  0,  0;
      0,       0,  0,  0,  0, -1,  0,  0;
      0,       0,  0,  0,  1,  0,  0,  0;
      0,       0,  0,  0,  0,  0,  0,  1;
      0,       0,  0,  0,  0,  0, -1,  0],
  !![(0 : ℤ),  0, -1,  0,  0,  0,  0,  0;
      0,       0,  0,  1,  0,  0,  0,  0;
      1,       0,  0,  0,  0,  0,  0,  0;
      0,      -1,  0,  0,  0,  0,  0,  0;
      0,       0,  0,  0,  0,  0, -1,  0;
      0,       0,  0,  0,  0,  0,  0, -1;
      0,       0,  0,  0,  1,  0,  0,  0;
      0,       0,  0,  0,  0,  1,  0,  0],
  !![(0 : ℤ),  0,  0, -1,  0,  0,  0,  0;
      0,       0, -1,  0,  0,  0,  0,  0;
      0,       1,  0,  0,  0,  0,  0,  0;
      1,       0,  0,  0,  0,  0,  0,  0;
      0,       0,  0,  0,  0,  0,  0, -1;
      0,       0,  0,  0,  0,  0,  1,  0;
      0,       0,  0,  0,  0, -1,  0,  0;
      0,       0,  0,  0,  1,  0,  0,  0],
  !![(0 : ℤ),  0,  0,  0, -1,  0,  0,  0;
      0,       0,  0,  0,  0,  1,  0,  0;
      0,       0,  0,  0,  0,  0,  1,  0;
      0,       0,  0,  0,  0,  0,  0,  1;
      1,       0,  0,  0,  0,  0,  0,  0;
      0,      -1,  0,  0,  0,  0,  0,  0;
      0,       0, -1,  0,  0,  0,  0,  0;
      0,       0,  0, -1,  0,  0,  0,  0],
  !![(0 : ℤ),  0,  0,  0,  0, -1,  0,  0;
      0,       0,  0,  0, -1,  0,  0,  0;
      0,       0,  0,  0,  0,  0,  0,  1;
      0,       0,  0,  0,  0,  0, -1,  0;
      0,       1,  0,  0,  0,  0,  0,  0;
      1,       0,  0,  0,  0,  0,  0,  0;
      0,       0,  0,  1,  0,  0,  0,  0;
      0,       0, -1,  0,  0,  0,  0,  0],
  !![(0 : ℤ),  0,  0,  0,  0,  0, -1,  0;
      0,       0,  0,  0,  0,  0,  0, -1;
      0,       0,  0,  0, -1,  0,  0,  0;
      0,       0,  0,  0,  0,  1,  0,  0;
      0,       0,  1,  0,  0,  0,  0,  0;
      0,       0,  0, -1,  0,  0,  0,  0;
      1,       0,  0,  0,  0,  0,  0,  0;
      0,       1,  0,  0,  0,  0,  0,  0],
  !![(0 : ℤ),  0,  0,  0,  0,  0,  0, -1;
      0,       0,  0,  0,  0,  0,  1,  0;
      0,       0,  0,  0,  0, -1,  0,  0;
      0,       0,  0,  0, -1,  0,  0,  0;
      0,       0,  0,  1,  0,  0,  0,  0;
      0,       0,  1,  0,  0,  0,  0,  0;
      0,      -1,  0,  0,  0,  0,  0,  0;
      1,       0,  0,  0,  0,  0,  0,  0]]

theorem octLInt_sq (a : Fin 7) : octLInt a * octLInt a = -1 := by
  fin_cases a <;> decide +kernel

private theorem octLInt_anti_lt (a b : Fin 7) (hab : a < b) :
    octLInt a * octLInt b = -(octLInt b * octLInt a) := by
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide +kernel

theorem octLInt_anti (a b : Fin 7) (hab : a ≠ b) :
    octLInt a * octLInt b = -(octLInt b * octLInt a) := by
  rcases lt_trichotomy a b with h | h | h
  · exact octLInt_anti_lt a b h
  · exact absurd h hab
  · have h' := congrArg Neg.neg (octLInt_anti_lt b a h)
    simp only [neg_neg] at h'
    exact h'.symm

/-- `n = 8`: `7` anticommuting complex structures on `ℝ⁸`. -/
theorem hasAnticommuting_eight : HasAnticommutingComplexStructures 8 :=
  hasAnticommuting_of_int octLInt octLInt_sq octLInt_anti

/-! ## §2 Odd dimensions `n ≥ 3` are impossible -/

/-- No odd-dimensional real space `ℝⁿ` (`n ≥ 2`, hence `n ≥ 3`) admits even one matrix
squaring to `-1`, since `(det A) ^ 2 = det (-1) = (-1) ^ n = -1 < 0`. -/
theorem odd_impossible {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (hL : HasAnticommutingComplexStructures n) : False := by
  obtain ⟨L, hsq, _⟩ := hL
  let A : Matrix (Fin n) (Fin n) ℝ := L ⟨0, by omega⟩
  have hdet : A.det ^ 2 = (-1 : ℝ) ^ n := by
    calc A.det ^ 2 = A.det * A.det := sq A.det
      _ = (A * A).det := (Matrix.det_mul A A).symm
      _ = (-1 : Matrix (Fin n) (Fin n) ℝ).det := by rw [hsq ⟨0, by omega⟩]
      _ = (-1 : ℝ) ^ Fintype.card (Fin n) * (1 : Matrix (Fin n) (Fin n) ℝ).det :=
          Matrix.det_neg 1
      _ = (-1 : ℝ) ^ n := by simp [Matrix.det_one]
  rw [hodd.neg_one_pow] at hdet
  have hnonneg : (0 : ℝ) ≤ A.det ^ 2 := sq_nonneg A.det
  linarith

/-! ## §3 Quaternionic module obstruction: `4 ∣ n` for `n ≥ 3` -/

private def quatMat {n : ℕ} (I J : Matrix (Fin n) (Fin n) ℝ) (q : ℍ[ℝ]) :
    Matrix (Fin n) (Fin n) ℝ :=
  q.re • (1 : Matrix (Fin n) (Fin n) ℝ) + q.imI • I + q.imJ • J + q.imK • (I * J)

private lemma quatMat_zero {n : ℕ} (I J : Matrix (Fin n) (Fin n) ℝ) :
    quatMat I J 0 = 0 := by
  simp [quatMat]

private lemma quatMat_one {n : ℕ} (I J : Matrix (Fin n) (Fin n) ℝ) :
    quatMat I J 1 = 1 := by
  simp [quatMat]

private lemma quatMat_add {n : ℕ} (I J : Matrix (Fin n) (Fin n) ℝ) (p q : ℍ[ℝ]) :
    quatMat I J (p + q) = quatMat I J p + quatMat I J q := by
  simp only [quatMat, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, add_smul]
  abel

private lemma quatMat_smul {n : ℕ} (I J : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (q : ℍ[ℝ]) :
    quatMat I J (r • q) = r • quatMat I J q := by
  simp only [quatMat, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, smul_eq_mul, smul_add, smul_smul]

private lemma quatMat_mul {n : ℕ} {I J : Matrix (Fin n) (Fin n) ℝ}
    (hI2 : I * I = -1) (hJ2 : J * J = -1) (hIJ : I * J = -(J * I))
    (p q : ℍ[ℝ]) :
    quatMat I J (p * q) = quatMat I J p * quatMat I J q := by
  let K : Matrix (Fin n) (Fin n) ℝ := I * J
  have hJI : J * I = -K := by
    have h := congrArg Neg.neg hIJ
    simpa [K] using h.symm
  have hKI : K * I = J := by
    calc K * I = I * (J * I) := Matrix.mul_assoc I J I
      _ = I * (-K) := by rw [hJI]
      _ = -(I * (I * J)) := mul_neg I K
      _ = -((I * I) * J) := by rw [Matrix.mul_assoc]
      _ = J := by rw [hI2, neg_mul, one_mul, neg_neg]
  have hIK : I * K = -J := by
    calc I * K = (I * I) * J := (Matrix.mul_assoc I I J).symm
      _ = -J := by rw [hI2, neg_mul, one_mul]
  have hKJ : K * J = -I := by
    calc K * J = I * (J * J) := Matrix.mul_assoc I J J
      _ = -I := by rw [hJ2, mul_neg, mul_one]
  have hJK : J * K = I := by
    calc J * K = (J * I) * J := (Matrix.mul_assoc J I J).symm
      _ = (-K) * J := by rw [hJI]
      _ = -(K * J) := neg_mul K J
      _ = I := by rw [hKJ, neg_neg]
  have hKK : K * K = -1 := by
    calc K * K = I * (J * K) := Matrix.mul_assoc I J K
      _ = I * I := by rw [hJK]
      _ = -1 := hI2
  symm
  show quatMat I J p * quatMat I J q = quatMat I J (p * q)
  simp only [quatMat, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  change (p.re • (1 : Matrix (Fin n) (Fin n) ℝ) + p.imI • I + p.imJ • J + p.imK • K) *
      (q.re • (1 : Matrix (Fin n) (Fin n) ℝ) + q.imI • I + q.imJ • J + q.imK • K) =
    (p.re * q.re - p.imI * q.imI - p.imJ * q.imJ - p.imK * q.imK) •
        (1 : Matrix (Fin n) (Fin n) ℝ) +
      (p.re * q.imI + p.imI * q.re + p.imJ * q.imK - p.imK * q.imJ) • I +
      (p.re * q.imJ - p.imI * q.imK + p.imJ * q.re + p.imK * q.imI) • J +
      (p.re * q.imK + p.imI * q.imJ - p.imJ * q.imI + p.imK * q.re) • K
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    hI2, hJ2, hJI, hKI, hIK, hKJ, hJK, hKK]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- For every `n ≥ 3`, a family of `n - 1 ≥ 2` anticommuting complex structures makes `ℝⁿ` a
`ℍ[ℝ]`-vector space via `(q.re + q.imI L₀ + q.imJ L₁ + q.imK L₀ L₁) *ᵥ v`, so `4 ∣ n`. -/
theorem four_dvd_of_ge_three {n : ℕ} (hn : 3 ≤ n)
    (hL : HasAnticommutingComplexStructures n) : 4 ∣ n := by
  obtain ⟨L, hsq, hanti⟩ := hL
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let i1 : Fin (n - 1) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let I : Matrix (Fin n) (Fin n) ℝ := L i0
  let J : Matrix (Fin n) (Fin n) ℝ := L i1
  have hI2 : I * I = -1 := hsq i0
  have hJ2 : J * J = -1 := hsq i1
  have hIJ : I * J = -(J * I) := hanti i0 i1 hne
  let : Module ℍ[ℝ] (Fin n → ℝ) :=
    { smul := fun q v => quatMat I J q *ᵥ v
      one_smul := fun v => by
        change quatMat I J 1 *ᵥ v = v
        rw [quatMat_one, Matrix.one_mulVec]
      mul_smul := fun p q v => by
        change quatMat I J (p * q) *ᵥ v = quatMat I J p *ᵥ (quatMat I J q *ᵥ v)
        rw [quatMat_mul hI2 hJ2 hIJ, Matrix.mulVec_mulVec]
      smul_zero := fun q => by
        change quatMat I J q *ᵥ 0 = 0
        exact Matrix.mulVec_zero _
      smul_add := fun q u v => by
        change quatMat I J q *ᵥ (u + v) = quatMat I J q *ᵥ u + quatMat I J q *ᵥ v
        exact Matrix.mulVec_add _ _ _
      add_smul := fun p q v => by
        change quatMat I J (p + q) *ᵥ v = quatMat I J p *ᵥ v + quatMat I J q *ᵥ v
        rw [quatMat_add, Matrix.add_mulVec]
      zero_smul := fun v => by
        change quatMat I J 0 *ᵥ v = 0
        rw [quatMat_zero, Matrix.zero_mulVec] }
  let : IsScalarTower ℝ ℍ[ℝ] (Fin n → ℝ) :=
    ⟨fun r q v => by
      change quatMat I J (r • q) *ᵥ v = r • (quatMat I J q *ᵥ v)
      rw [quatMat_smul, Matrix.smul_mulVec]⟩
  have hdvd : Module.finrank ℝ ℍ[ℝ] ∣ Module.finrank ℝ (Fin n → ℝ) :=
    Module.finrank_dvd_finrank_right ℝ ℍ[ℝ] (Fin n → ℝ)
  rw [Quaternion.finrank_eq_four, Module.finrank_fin_fun ℝ] at hdvd
  exact hdvd

/-- `n = 6` (`5` anticommuting complex structures on `ℝ⁶`) is impossible since `4 ∤ 6`. -/
theorem six_impossible : ¬ HasAnticommutingComplexStructures 6 := fun h => by
  have hdvd := four_dvd_of_ge_three (by omega) h
  omega

/-- Every `n = 4 * k + 2` with `k ≥ 1` (`n ≥ 6`) is impossible since `4 ∤ 4 * k + 2`. -/
theorem mod_four_eq_two_impossible {k : ℕ} (hk : 1 ≤ k) :
    ¬ HasAnticommutingComplexStructures (4 * k + 2) := fun h => by
  have hdvd := four_dvd_of_ge_three (by omega) h
  omega

/-! ## §4 Dimension-counting obstruction: `2 ^ (n - 2) ≤ n ^ 2`, ruling out `n ≥ 9` -/

private def prefixProd {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (f : ℕ → Bool) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | j + 1 => if f j then prefixProd M f j * M j else prefixProd M f j

private def prefixRev {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (f : ℕ → Bool) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | j + 1 => if f j then (-M j) * prefixRev M f j else prefixRev M f j

private lemma prefixRev_mul_prefixProd {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (f : ℕ → Bool) :
    ∀ j : ℕ, (∀ i < j, M i * M i = -1) → prefixRev M f j * prefixProd M f j = 1
  | 0, _ => by simp [prefixRev, prefixProd]
  | j + 1, hsq => by
      have ih := prefixRev_mul_prefixProd M f j (fun i hi => hsq i (Nat.lt_succ_of_lt hi))
      dsimp only [prefixRev, prefixProd]
      by_cases hfj : f j = true
      · simp only [hfj, ↓reduceIte]
        calc ((-M j) * prefixRev M f j) * (prefixProd M f j * M j)
            = (-M j) * ((prefixRev M f j * prefixProd M f j) * M j) := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc]
          _ = (-M j) * (1 * M j) := by rw [ih]
          _ = -(M j * M j) := by rw [one_mul, neg_mul]
          _ = 1 := by rw [hsq j (Nat.lt_succ_self j), neg_neg]
      · simp [hfj]
        exact ih

private lemma mul_prefixProd {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (s : ℕ → ℝ) (f : ℕ → Bool) :
    ∀ j : ℕ, (∀ i < j, A * M i = s i • (M i * A)) →
      A * prefixProd M f j =
        (∏ i ∈ Finset.range j, if f i then s i else 1) • (prefixProd M f j * A)
  | 0, _ => by simp [prefixProd]
  | j + 1, hcomm => by
      have ih := mul_prefixProd M A s f j (fun i hi => hcomm i (Nat.lt_succ_of_lt hi))
      dsimp only [prefixProd]
      rw [Finset.prod_range_succ]
      by_cases hfj : f j = true
      · simp only [hfj, ↓reduceIte]
        calc A * (prefixProd M f j * M j)
            = (A * prefixProd M f j) * M j := (Matrix.mul_assoc _ _ _).symm
          _ = ((∏ i ∈ Finset.range j, if f i then s i else 1) • (prefixProd M f j * A)) *
                M j := by rw [ih]
          _ = (∏ i ∈ Finset.range j, if f i then s i else 1) •
                (prefixProd M f j * (A * M j)) := by
              rw [Matrix.smul_mul, Matrix.mul_assoc]
          _ = (∏ i ∈ Finset.range j, if f i then s i else 1) •
                (prefixProd M f j * (s j • (M j * A))) := by
              rw [hcomm j (Nat.lt_succ_self j)]
          _ = ((∏ i ∈ Finset.range j, if f i then s i else 1) * s j) •
                ((prefixProd M f j * M j) * A) := by
              rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      · simp [hfj]
        exact ih

private lemma mul_prefixRev {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (s : ℕ → ℝ) (f : ℕ → Bool) :
    ∀ j : ℕ, (∀ i < j, A * M i = s i • (M i * A)) →
      A * prefixRev M f j =
        (∏ i ∈ Finset.range j, if f i then s i else 1) • (prefixRev M f j * A)
  | 0, _ => by simp [prefixRev]
  | j + 1, hcomm => by
      have ih := mul_prefixRev M A s f j (fun i hi => hcomm i (Nat.lt_succ_of_lt hi))
      dsimp only [prefixRev]
      rw [Finset.prod_range_succ]
      by_cases hfj : f j = true
      · simp only [hfj, ↓reduceIte]
        calc A * ((-M j) * prefixRev M f j)
            = (-(A * M j)) * prefixRev M f j := by rw [← Matrix.mul_assoc, mul_neg]
          _ = (-(s j • (M j * A))) * prefixRev M f j := by
              rw [hcomm j (Nat.lt_succ_self j)]
          _ = (s j • ((-M j) * A)) * prefixRev M f j := by
              rw [← smul_neg, ← neg_mul]
          _ = s j • ((-M j) * (A * prefixRev M f j)) := by
              rw [Matrix.smul_mul, Matrix.mul_assoc]
          _ = s j • ((-M j) *
                ((∏ i ∈ Finset.range j, if f i then s i else 1) • (prefixRev M f j * A))) := by
              rw [ih]
          _ = (s j * ∏ i ∈ Finset.range j, if f i then s i else 1) •
                (((-M j) * prefixRev M f j) * A) := by
              rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          _ = ((∏ i ∈ Finset.range j, if f i then s i else 1) * s j) •
                (((-M j) * prefixRev M f j) * A) := by
              rw [mul_comm (s j)]
      · simp [hfj]
        exact ih

private lemma trace_zero_of_anticomm {n : ℕ}
    (A X : Matrix (Fin n) (Fin n) ℝ)
    (hA2 : A * A = -1) (hAX : A * X = -(X * A)) : X.trace = 0 := by
  have htr : X.trace = -X.trace := by
    calc X.trace = (1 * X).trace := by rw [one_mul]
      _ = (((-A) * A) * X).trace := by rw [neg_mul, hA2, neg_neg]
      _ = ((-A) * (A * X)).trace := by rw [Matrix.mul_assoc]
      _ = ((A * X) * (-A)).trace := Matrix.trace_mul_comm (-A) (A * X)
      _ = ((-(X * A)) * (-A)).trace := by rw [hAX]
      _ = (X * (A * A)).trace := by rw [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
      _ = (-X).trace := by rw [hA2, mul_neg, mul_one]
      _ = -X.trace := Matrix.trace_neg X
  linarith

/-- For `n ≥ 3`, the `2 ^ (n - 2)` ordered subset products of `{L 0, ..., L (n - 3)}` are
linearly independent in `Matrix (Fin n) (Fin n) ℝ`, so `2 ^ (n - 2) ≤ n ^ 2`. -/
theorem two_pow_le_sq_of_ge_three {n : ℕ} (hn : 3 ≤ n)
    (hL : HasAnticommutingComplexStructures n) : 2 ^ (n - 2) ≤ n ^ 2 := by
  obtain ⟨L, hsq, hanti⟩ := hL
  let k : ℕ := n - 2
  let M : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun i => if h : i < n - 1 then L ⟨i, h⟩ else 0
  let Z : Matrix (Fin n) (Fin n) ℝ := L ⟨k, by omega⟩
  have hM2 : ∀ i < k, M i * M i = -1 := by
    intro i hi
    have hi' : i < n - 1 := by omega
    simp only [M, hi', ↓reduceDIte]
    exact hsq ⟨i, hi'⟩
  have hMM : ∀ i j, i < k → j < k → i ≠ j → M i * M j = -(M j * M i) := by
    intro i j hi hj hij
    have hi' : i < n - 1 := by omega
    have hj' : j < n - 1 := by omega
    simp only [M, hi', hj', ↓reduceDIte]
    exact hanti ⟨i, hi'⟩ ⟨j, hj'⟩ (fun h => hij (congrArg Fin.val h))
  have hZ2 : Z * Z = -1 := hsq ⟨k, by omega⟩
  have hZM : ∀ i < k, Z * M i = -(M i * Z) := by
    intro i hi
    have hi' : i < n - 1 := by omega
    simp only [M, hi', ↓reduceDIte]
    exact hanti ⟨k, by omega⟩ ⟨i, hi'⟩ (fun h => by
      have hv : k = i := congrArg Fin.val h
      omega)
  let extBool (f : Fin k → Bool) : ℕ → Bool :=
    fun i => if h : i < k then f ⟨i, h⟩ else false
  let P (f : Fin k → Bool) : Matrix (Fin n) (Fin n) ℝ := prefixProd M (extBool f) k
  let R (f : Fin k → Bool) : Matrix (Fin n) (Fin n) ℝ := prefixRev M (extBool f) k
  have hR_mul_self : ∀ f : Fin k → Bool, R f * P f = 1 :=
    fun f => prefixRev_mul_prefixProd M (extBool f) k hM2
  have hR_mul_ne : ∀ f g : Fin k → Bool, f ≠ g → (R f * P g).trace = 0 := by
    intro f g hfg
    let ef := extBool f
    let eg := extBool g
    let diff : Finset ℕ := (Finset.range k).filter (fun i => ef i ≠ eg i)
    have hdiff_pos : 0 < diff.card := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hfg
      refine Finset.card_pos.mpr ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.isLt, ?_⟩⟩
      simp only [ef, eg, extBool, x.isLt, ↓reduceDIte]
      exact hx
    have hcomm_prod :
        ∀ (A : Matrix (Fin n) (Fin n) ℝ) (s : ℕ → ℝ),
          (∀ i < k, A * M i = s i • (M i * A)) →
          (∀ i < k, s i * s i = 1) →
          A * (R f * P g) =
            (∏ i ∈ Finset.range k, if ef i = eg i then (1 : ℝ) else s i) •
              ((R f * P g) * A) := by
      intro A s hcomm hs
      have h1 := mul_prefixRev M A s ef k hcomm
      have h2 := mul_prefixProd M A s eg k hcomm
      have hprod_eq :
          (∏ i ∈ Finset.range k, if ef i then s i else 1) *
            (∏ i ∈ Finset.range k, if eg i then s i else 1) =
            ∏ i ∈ Finset.range k, if ef i = eg i then (1 : ℝ) else s i := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hs1 := hs i (Finset.mem_range.mp hi)
        cases ef i <;> cases eg i <;> simp [hs1]
      calc A * (R f * P g)
          = (A * R f) * P g := (Matrix.mul_assoc _ _ _).symm
        _ = ((∏ i ∈ Finset.range k, if ef i then s i else 1) • (R f * A)) * P g := by
              rw [show R f = prefixRev M ef k from rfl, h1]
        _ = (∏ i ∈ Finset.range k, if ef i then s i else 1) • (R f * (A * P g)) := by
              rw [Matrix.smul_mul, Matrix.mul_assoc]
        _ = (∏ i ∈ Finset.range k, if ef i then s i else 1) •
              (R f * ((∏ i ∈ Finset.range k, if eg i then s i else 1) • (P g * A))) := by
              rw [show P g = prefixProd M eg k from rfl, h2]
        _ = ((∏ i ∈ Finset.range k, if ef i then s i else 1) *
                (∏ i ∈ Finset.range k, if eg i then s i else 1)) • ((R f * P g) * A) := by
              rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = (∏ i ∈ Finset.range k, if ef i = eg i then (1 : ℝ) else s i) •
              ((R f * P g) * A) := by rw [hprod_eq]
    have hG_eval :
        (∏ i ∈ Finset.range k, if ef i = eg i then (1 : ℝ) else -1) =
          (-1 : ℝ) ^ diff.card := by
      have hcongr :
          (∏ i ∈ Finset.range k, if ef i = eg i then (1 : ℝ) else -1) =
            ∏ i ∈ Finset.range k, if ef i ≠ eg i then (-1 : ℝ) else 1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases h : ef i = eg i <;> simp [h]
      rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
    rcases Nat.mod_two_eq_zero_or_one diff.card with hpar | hpar
    · obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp hdiff_pos
      have ha_range : a ∈ Finset.range k := (Finset.mem_filter.mp ha_mem).1
      have ha_lt : a < k := Finset.mem_range.mp ha_range
      have ha_ne : ef a ≠ eg a := (Finset.mem_filter.mp ha_mem).2
      let s : ℕ → ℝ := fun i => if i = a then 1 else -1
      have hcommM : ∀ i < k, M a * M i = s i • (M i * M a) := by
        intro i hi
        by_cases hia : i = a
        · subst hia; simp [s]
        · have hai : a ≠ i := Ne.symm hia
          simp [s, hia, hMM a i ha_lt hi hai]
      have hs : ∀ i < k, s i * s i = 1 := fun i _ => by
        by_cases hia : i = a <;> simp [s, hia]
      have hAX := hcomm_prod (M a) s hcommM hs
      let F : ℕ → ℝ := fun i => if ef i = eg i then 1 else s i
      let G : ℕ → ℝ := fun i => if ef i = eg i then 1 else -1
      have hFa : F a = 1 := by simp [F, s, ha_ne]
      have hGa : G a = -1 := by simp [G, ha_ne]
      have hrest :
          ∏ i ∈ (Finset.range k).erase a, F i =
            ∏ i ∈ (Finset.range k).erase a, G i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hia : i ≠ a := Finset.ne_of_mem_erase hi
        simp [F, G, s, hia]
      have hF_eq : ∏ i ∈ Finset.range k, F i = -(∏ i ∈ Finset.range k, G i) := by
        calc ∏ i ∈ Finset.range k, F i
            = F a * ∏ i ∈ (Finset.range k).erase a, F i :=
                (Finset.mul_prod_erase (Finset.range k) F ha_range).symm
          _ = 1 * ∏ i ∈ (Finset.range k).erase a, G i := by rw [hFa, hrest]
          _ = -((-1 : ℝ) * ∏ i ∈ (Finset.range k).erase a, G i) := by ring
          _ = -(G a * ∏ i ∈ (Finset.range k).erase a, G i) := by rw [← hGa]
          _ = -(∏ i ∈ Finset.range k, G i) := by
                rw [Finset.mul_prod_erase (Finset.range k) G ha_range]
      have hev : Even diff.card := ⟨diff.card / 2, by omega⟩
      have hsign : (∏ i ∈ Finset.range k, if ef i = eg i then (1 : ℝ) else s i) = -1 := by
        change ∏ i ∈ Finset.range k, F i = -1
        rw [hF_eq]
        change -(∏ i ∈ Finset.range k, if ef i = eg i then (1 : ℝ) else -1) = -1
        rw [hG_eval, hev.neg_one_pow]
      rw [hsign, neg_one_smul] at hAX
      exact trace_zero_of_anticomm (M a) (R f * P g) (hM2 a ha_lt) hAX
    · have hcommZ : ∀ i < k, Z * M i = (-1 : ℝ) • (M i * Z) := by
        intro i hi
        rw [neg_one_smul]
        exact hZM i hi
      have hAX := hcomm_prod Z (fun _ => (-1 : ℝ)) hcommZ (fun _ _ => by norm_num)
      have hod : Odd diff.card := ⟨diff.card / 2, by omega⟩
      have hsign : (∏ i ∈ Finset.range k, if ef i = eg i then (1 : ℝ) else (-1 : ℝ)) = -1 := by
        rw [hG_eval, hod.neg_one_pow]
      rw [hsign, neg_one_smul] at hAX
      exact trace_zero_of_anticomm Z (R f * P g) hZ2 hAX
  have hli : LinearIndependent ℝ P := by
    rw [Fintype.linearIndependent_iff]
    intro c hc f
    have hmul : R f * (∑ g : Fin k → Bool, c g • P g) = 0 := by rw [hc, mul_zero]
    rw [Finset.mul_sum] at hmul
    have htr : (∑ g : Fin k → Bool, c g * (R f * P g).trace) = 0 := by
      have h0 := congrArg Matrix.trace hmul
      rw [Matrix.trace_zero, Matrix.trace_sum] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hsingle : (∑ g : Fin k → Bool, c g * (R f * P g).trace) = c f * (n : ℝ) := by
      calc (∑ g : Fin k → Bool, c g * (R f * P g).trace)
          = c f * (R f * P f).trace :=
            Finset.sum_eq_single f
              (fun g _ hgf => by rw [hR_mul_ne f g hgf.symm, mul_zero])
              (fun hf => absurd (Finset.mem_univ f) hf)
        _ = c f * (n : ℝ) := by rw [hR_mul_self f, Matrix.trace_one, Fintype.card_fin]
    rw [hsingle] at htr
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp htr).resolve_right hn0
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  rw [Module.finrank_matrix ℝ ℝ (Fin n) (Fin n), Module.finrank_self ℝ,
    Fintype.card_fin, mul_one, ← sq] at hcard
  exact hcard

private lemma two_pow_sub_two_gt_sq (n : ℕ) (hn : 9 ≤ n) : n ^ 2 < 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by
        have h3 : 2 * m + 1 ≤ m * m := by
          have : 3 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
          omega
        calc (m + 1) ^ 2 = m * m + (2 * m + 1) := by ring
          _ ≤ m * m + m * m := Nat.add_le_add_left h3 _
          _ = 2 * m ^ 2 := by ring
      have hexp : 2 ^ (m + 1 - 2) = 2 * 2 ^ (m - 2) := by
        rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ, mul_comm]
      omega

/-- No dimension `n ≥ 9` admits `n - 1` pairwise anticommuting complex structures on `ℝⁿ`. -/
theorem ge_nine_impossible {n : ℕ} (hn : 9 ≤ n) :
    ¬ HasAnticommutingComplexStructures n := fun hL => by
  have hle := two_pow_le_sq_of_ge_three (by omega) hL
  have hgt := two_pow_sub_two_gt_sq n hn
  omega

/-! ## §5 Exact Radon–Hurwitz step classification -/

/-- **Main theorem (Radon–Hurwitz step):** for every `n ≥ 1`, there exist `n - 1` pairwise
anticommuting real `n × n` matrices each squaring to `-1` if and only if `n ∈ {1, 2, 4, 8}`. -/
theorem radon_hurwitz_step :
    ∀ n : ℕ, 1 ≤ n →
      (HasAnticommutingComplexStructures n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) := by
  intro n hn
  constructor
  · intro hL
    by_cases h1 : n = 1
    · exact Or.inl h1
    by_cases h2 : n = 2
    · exact Or.inr (Or.inl h2)
    have h3 : 3 ≤ n := by omega
    have hdvd : 4 ∣ n := four_dvd_of_ge_three h3 hL
    have hlt9 : n < 9 := by
      by_contra hnot
      exact ge_nine_impossible (Nat.le_of_not_lt hnot) hL
    rcases hdvd with ⟨q, rfl⟩
    omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact hasAnticommuting_one
    · exact hasAnticommuting_two
    · exact hasAnticommuting_four
    · exact hasAnticommuting_eight

end Physics.SpaceTime.SpinNeedsADivisionAlgebra
