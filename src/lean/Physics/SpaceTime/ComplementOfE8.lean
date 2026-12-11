import Mathlib
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.SpaceTime.ComplementSpannedByLinks

/-!
# The Complement of `E_8` in `E_n` (`n = 10..16`) (`ComplementOfE8`)

**Records:** CRY-1598
**Shows:**
- Proves the main results (changeUA_det, diagCong_det_ne_zero, check_n10, check_n11, check_n12, check_n13, check_n14, check_n15) on the module's objects.
**Does not show:**
- Integer saturation `E_8^⊥ = span_ℤ(compBasis n)` for `n ≠ 12` (`ComplementSpannedByLinks` proves saturation for `n = 12`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ComplementOfE8

open Matrix Physics.E8.Storeys
open Physics.Particles.E10126AndE11E12GravityLine
  (cartanE pairE pairE_symm nrmE eVec e8PerpBasis G_E8perp)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink nLink_orth_E8 nLink_null)
open Physics.SpaceTime.ComplementSpannedByLinks (E8Perp complement_finrank complement_det)

/-- Null vector `δ = θ + α_9` inside `E_n` (`n ≥ 9`), orthogonal to all `8` `E_8` simple roots. -/
def deltaN (n : ℕ) : Fin n → ℤ :=
  fun i => if h : i.val < 8 then θ ⟨i.val, h⟩ else if i.val = 8 then 1 else 0

/-- Second null vector `δ' = α_{10} + δ` inside `E_n` (`n ≥ 10`). -/
def deltaPrimeN (n : ℕ) (hn : 10 ≤ n) : Fin n → ℤ :=
  deltaN n + eVec n ⟨9, by omega⟩

/-- Raw basis `(δ, α_{10}, ..., α_n)` of the `(n - 8)` complement directions in `E_n`. -/
def compBasis (n : ℕ) (j : Fin (n - 8)) : Fin n → ℤ :=
  if j.val = 0 then deltaN n
  else eVec n ⟨8 + j.val, by have := j.isLt; omega⟩

/-- Hyperbolic-plus-`A_{n-10}` basis `(δ, δ', α_{11} - δ, α_{12}, ..., α_n)`. -/
def uaBasis (n : ℕ) (j : Fin (n - 8)) : Fin n → ℤ :=
  if h0 : j.val = 0 then deltaN n
  else if h1 : j.val = 1 then deltaN n + eVec n ⟨9, by have := j.isLt; omega⟩
  else if h2 : j.val = 2 then eVec n ⟨10, by have := j.isLt; omega⟩ - deltaN n
  else eVec n ⟨8 + j.val, by have := j.isLt; omega⟩

/-- Explicit lower-triangular determinant-`1` integer change-of-basis matrix from `compBasis n`
    to `uaBasis n`. -/
def changeUA (n : ℕ) : Matrix (Fin (n - 8)) (Fin (n - 8)) ℤ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if i.val = 1 ∧ j.val = 0 then 1
    else if i.val = 2 ∧ j.val = 0 then -1
    else 0

theorem changeUA_det (n : ℕ) : (changeUA n).det = 1 := by
  have hup : (changeUA n)ᵀ.IsUpperTriangular := by
    intro i j hij
    change changeUA n j i = 0
    have hlt : j.val < i.val := hij
    have hne : j ≠ i := Fin.ne_of_lt hlt
    have hji : ¬ (j.val = 1 ∧ i.val = 0) := by omega
    have hji2 : ¬ (j.val = 2 ∧ i.val = 0) := by omega
    simp [changeUA, hne, hji, hji2]
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hup]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [Matrix.transpose_apply, changeUA]

/-- Gram matrix of `compBasis n` inside `cartanE n`. -/
def gramComp (n : ℕ) : Matrix (Fin (n - 8)) (Fin (n - 8)) ℤ :=
  Matrix.of fun i j => pairE n (compBasis n i) (compBasis n j)

/-- Gram matrix of `uaBasis n` inside `cartanE n`. -/
def gramUA (n : ℕ) : Matrix (Fin (n - 8)) (Fin (n - 8)) ℤ :=
  Matrix.of fun i j => pairE n (uaBasis n i) (uaBasis n j)

/-- Canonical block matrix `U ⊕ CartanMatrix.A (n - 10)` on `Fin (n - 8)`. -/
def uPlusAMat (n : ℕ) : Matrix (Fin (n - 8)) (Fin (n - 8)) ℤ :=
  Matrix.of fun i j =>
    if i.val < 2 ∧ j.val < 2 then
      if i = j then 0 else -1
    else if 2 ≤ i.val ∧ 2 ≤ j.val then
      if i = j then 2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
      else 0
    else 0

/-- Orthogonalizing integer congruence matrix for `uPlusAMat n`. -/
def diagCong (n : ℕ) : Matrix (Fin (n - 8)) (Fin (n - 8)) ℤ :=
  Matrix.of fun i j =>
    if i.val < 2 ∧ j.val < 2 then
      if i.val = 1 ∧ j.val = 1 then -1 else 1
    else if 2 ≤ i.val ∧ i ≤ j then (i.val - 1 : ℤ)
    else 0

/-- Diagonal entries of `(diagCong n)ᵀ * uPlusAMat n * diagCong n`. -/
def diagVals (n : ℕ) (j : Fin (n - 8)) : ℤ :=
  if j.val = 0 then -2
  else if j.val = 1 then 2
  else ((j.val - 1 : ℕ) : ℤ) * (j.val : ℤ)

private def splitEquiv (n : ℕ) (hn : 10 ≤ n) : Fin 2 ⊕ Fin (n - 10) ≃ Fin (n - 8) where
  toFun := Sum.elim (fun k => ⟨k.val, by omega⟩) (fun k => ⟨2 + k.val, by omega⟩)
  invFun i := if h : i.val < 2 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 2, by omega⟩
  left_inv x := by
    rcases x with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · simp [k.isLt]
    · have : ¬ (2 + k.val < 2) := by omega
      simp [this]
  right_inv i := by
    by_cases h : i.val < 2 <;> simp [h] <;> exact Fin.ext (by dsimp; omega)

private def diagTop : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i.val = 1 ∧ j.val = 1 then -1 else 1

private def diagBot (n : ℕ) : Matrix (Fin (n - 10)) (Fin (n - 10)) ℤ :=
  Matrix.of fun i j => if i ≤ j then (i.val + 1 : ℤ) else 0

private lemma diagCong_det_ne_zero {n : ℕ} (hn : 10 ≤ n) : (diagCong n).det ≠ 0 := by
  have hsub : (diagCong n).submatrix (splitEquiv n hn) (splitEquiv n hn) =
      Matrix.fromBlocks diagTop (0 : Matrix (Fin 2) (Fin (n - 10)) ℤ) 0 (diagBot n) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change diagCong n ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = diagTop i j
      dsimp only [diagCong, diagTop, Matrix.of_apply]
      rw [if_pos ⟨i.isLt, j.isLt⟩]
    · change diagCong n ⟨i.val, by omega⟩ ⟨2 + j.val, by omega⟩ = 0
      dsimp only [diagCong, Matrix.of_apply]
      rw [if_neg (by omega), if_neg (by omega)]
    · change diagCong n ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0
      dsimp only [diagCong, Matrix.of_apply]
      have h1 : ¬ ((⟨2 + i.val, by omega⟩ : Fin (n - 8)).val < 2 ∧
          (⟨j.val, by omega⟩ : Fin (n - 8)).val < 2) := by dsimp; omega
      have h2 : ¬ (2 ≤ (⟨2 + i.val, by omega⟩ : Fin (n - 8)).val ∧
          (⟨2 + i.val, by omega⟩ : Fin (n - 8)) ≤ ⟨j.val, by omega⟩) := by
        rw [Fin.le_def]; dsimp; omega
      rw [if_neg h1, if_neg h2]
    · change diagCong n ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ = diagBot n i j
      dsimp only [diagCong, diagBot, Matrix.of_apply]
      have h1 : ¬ (2 + i.val < 2 ∧ 2 + j.val < 2) := by omega
      have h2 : 2 ≤ 2 + i.val := by omega
      rw [if_neg h1]
      by_cases hij : i ≤ j
      · have hij' : (⟨2 + i.val, by omega⟩ : Fin (n - 8)) ≤ ⟨2 + j.val, by omega⟩ :=
          Fin.le_def.mpr (by dsimp; have : i.val ≤ j.val := hij; omega)
        rw [if_pos ⟨h2, hij'⟩, if_pos hij]
        omega
      · have hij' : ¬ ((⟨2 + i.val, by omega⟩ : Fin (n - 8)) ≤ ⟨2 + j.val, by omega⟩) := by
          rw [Fin.le_def]; dsimp; exact fun h => hij (Fin.le_def.mpr (by omega))
        rw [if_neg (fun h => hij' h.2), if_neg hij]
  have hdet_eq : (diagCong n).det = diagTop.det * (diagBot n).det := by
    rw [← Matrix.det_submatrix_equiv_self (splitEquiv n hn) (diagCong n), hsub,
      Matrix.det_fromBlocks_zero₂₁]
  have htop : diagTop.det = -2 := by decide
  have htri : (diagBot n).IsUpperTriangular := by
    intro i j hij
    change diagBot n i j = 0
    have hij' : ¬ (i ≤ j) := not_le.mpr hij
    simp [diagBot, hij']
  have hbot : (diagBot n).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff]
    intro i _
    simp only [diagBot, Matrix.of_apply, le_refl, ↓reduceIte]
    omega
  rw [hdet_eq, htop]
  exact mul_ne_zero (by decide) hbot

private lemma check_n10 :
    (∀ a : Fin 2, ∀ k : Fin 8, pairE 10 (compBasis 10 a) (eVec 10 ⟨k.val, by omega⟩) = 0) ∧
    (nrmE 10 (deltaN 10) = 0 ∧ nrmE 10 (deltaPrimeN 10 (by omega)) = 0 ∧
      pairE 10 (deltaN 10) (deltaPrimeN 10 (by omega)) = -1) ∧
    (changeUA 10 * gramComp 10 * (changeUA 10)ᵀ = gramUA 10 ∧ gramUA 10 = uPlusAMat 10) ∧
    ((diagCong 10)ᵀ * uPlusAMat 10 * diagCong 10 = Matrix.diagonal (diagVals 10) ∧
      (Finset.univ.filter fun j : Fin 2 => 0 < diagVals 10 j).card = 1 ∧
      (Finset.univ.filter fun j : Fin 2 => diagVals 10 j < 0).card = 1) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private lemma check_n11 :
    (∀ a : Fin 3, ∀ k : Fin 8, pairE 11 (compBasis 11 a) (eVec 11 ⟨k.val, by omega⟩) = 0) ∧
    (nrmE 11 (deltaN 11) = 0 ∧ nrmE 11 (deltaPrimeN 11 (by omega)) = 0 ∧
      pairE 11 (deltaN 11) (deltaPrimeN 11 (by omega)) = -1) ∧
    (changeUA 11 * gramComp 11 * (changeUA 11)ᵀ = gramUA 11 ∧ gramUA 11 = uPlusAMat 11) ∧
    ((diagCong 11)ᵀ * uPlusAMat 11 * diagCong 11 = Matrix.diagonal (diagVals 11) ∧
      (Finset.univ.filter fun j : Fin 3 => 0 < diagVals 11 j).card = 2 ∧
      (Finset.univ.filter fun j : Fin 3 => diagVals 11 j < 0).card = 1) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private lemma check_n12 :
    (∀ a : Fin 4, ∀ k : Fin 8, pairE 12 (compBasis 12 a) (eVec 12 ⟨k.val, by omega⟩) = 0) ∧
    (nrmE 12 (deltaN 12) = 0 ∧ nrmE 12 (deltaPrimeN 12 (by omega)) = 0 ∧
      pairE 12 (deltaN 12) (deltaPrimeN 12 (by omega)) = -1) ∧
    (changeUA 12 * gramComp 12 * (changeUA 12)ᵀ = gramUA 12 ∧ gramUA 12 = uPlusAMat 12) ∧
    ((diagCong 12)ᵀ * uPlusAMat 12 * diagCong 12 = Matrix.diagonal (diagVals 12) ∧
      (Finset.univ.filter fun j : Fin 4 => 0 < diagVals 12 j).card = 3 ∧
      (Finset.univ.filter fun j : Fin 4 => diagVals 12 j < 0).card = 1) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private lemma check_n13 :
    (∀ a : Fin 5, ∀ k : Fin 8, pairE 13 (compBasis 13 a) (eVec 13 ⟨k.val, by omega⟩) = 0) ∧
    (nrmE 13 (deltaN 13) = 0 ∧ nrmE 13 (deltaPrimeN 13 (by omega)) = 0 ∧
      pairE 13 (deltaN 13) (deltaPrimeN 13 (by omega)) = -1) ∧
    (changeUA 13 * gramComp 13 * (changeUA 13)ᵀ = gramUA 13 ∧ gramUA 13 = uPlusAMat 13) ∧
    ((diagCong 13)ᵀ * uPlusAMat 13 * diagCong 13 = Matrix.diagonal (diagVals 13) ∧
      (Finset.univ.filter fun j : Fin 5 => 0 < diagVals 13 j).card = 4 ∧
      (Finset.univ.filter fun j : Fin 5 => diagVals 13 j < 0).card = 1) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private lemma check_n14 :
    (∀ a : Fin 6, ∀ k : Fin 8, pairE 14 (compBasis 14 a) (eVec 14 ⟨k.val, by omega⟩) = 0) ∧
    (nrmE 14 (deltaN 14) = 0 ∧ nrmE 14 (deltaPrimeN 14 (by omega)) = 0 ∧
      pairE 14 (deltaN 14) (deltaPrimeN 14 (by omega)) = -1) ∧
    (changeUA 14 * gramComp 14 * (changeUA 14)ᵀ = gramUA 14 ∧ gramUA 14 = uPlusAMat 14) ∧
    ((diagCong 14)ᵀ * uPlusAMat 14 * diagCong 14 = Matrix.diagonal (diagVals 14) ∧
      (Finset.univ.filter fun j : Fin 6 => 0 < diagVals 14 j).card = 5 ∧
      (Finset.univ.filter fun j : Fin 6 => diagVals 14 j < 0).card = 1) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private lemma check_n15 :
    (∀ a : Fin 7, ∀ k : Fin 8, pairE 15 (compBasis 15 a) (eVec 15 ⟨k.val, by omega⟩) = 0) ∧
    (nrmE 15 (deltaN 15) = 0 ∧ nrmE 15 (deltaPrimeN 15 (by omega)) = 0 ∧
      pairE 15 (deltaN 15) (deltaPrimeN 15 (by omega)) = -1) ∧
    (changeUA 15 * gramComp 15 * (changeUA 15)ᵀ = gramUA 15 ∧ gramUA 15 = uPlusAMat 15) ∧
    ((diagCong 15)ᵀ * uPlusAMat 15 * diagCong 15 = Matrix.diagonal (diagVals 15) ∧
      (Finset.univ.filter fun j : Fin 7 => 0 < diagVals 15 j).card = 6 ∧
      (Finset.univ.filter fun j : Fin 7 => diagVals 15 j < 0).card = 1) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private lemma check_n16 :
    (∀ a : Fin 8, ∀ k : Fin 8, pairE 16 (compBasis 16 a) (eVec 16 ⟨k.val, by omega⟩) = 0) ∧
    (nrmE 16 (deltaN 16) = 0 ∧ nrmE 16 (deltaPrimeN 16 (by omega)) = 0 ∧
      pairE 16 (deltaN 16) (deltaPrimeN 16 (by omega)) = -1) ∧
    (changeUA 16 * gramComp 16 * (changeUA 16)ᵀ = gramUA 16 ∧ gramUA 16 = uPlusAMat 16) ∧
    ((diagCong 16)ᵀ * uPlusAMat 16 * diagCong 16 = Matrix.diagonal (diagVals 16) ∧
      (Finset.univ.filter fun j : Fin 8 => 0 < diagVals 16 j).card = 7 ∧
      (Finset.univ.filter fun j : Fin 8 => diagVals 16 j < 0).card = 1) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- **Complement of `E_8` in `E_n` for all `n = 10..16` (`CRY-1511`)**:
    `compBasis n` is orthogonal to `E_8`, `(δ, δ')` are null with `⟨δ, δ'⟩ = -1`, the
    determinant-`1` change of basis `changeUA n` yields `U ⊕ A_{n-10}`, and `gramUA n` has
    signature `(n - 9, 1)`. -/
theorem complement_U_plus_A_all :
    ∀ n ∈ ([10, 11, 12, 13, 14, 15, 16] : List ℕ),
      (hn : 10 ≤ n) →
      (∀ a : Fin (n - 8), ∀ k : Fin 8,
        pairE n (compBasis n a) (eVec n ⟨k.val, by omega⟩) = 0) ∧
      (nrmE n (deltaN n) = 0 ∧ nrmE n (deltaPrimeN n hn) = 0 ∧
        pairE n (deltaN n) (deltaPrimeN n hn) = -1) ∧
      ((changeUA n).det = 1 ∧
        changeUA n * gramComp n * (changeUA n)ᵀ = gramUA n ∧
        gramUA n = uPlusAMat n) ∧
      ((diagCong n)ᵀ * gramUA n * diagCong n = Matrix.diagonal (diagVals n) ∧
        (diagCong n).det ≠ 0 ∧
        (Finset.univ.filter fun j : Fin (n - 8) => 0 < diagVals n j).card = n - 9 ∧
        (Finset.univ.filter fun j : Fin (n - 8) => diagVals n j < 0).card = 1) := by
  intro n hn hn10
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h0, h1, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c⟩⟩ := check_n10
    exact ⟨h0, h1, ⟨changeUA_det 10, h2a, h2b⟩,
      ⟨by rw [h2b]; exact h3a, diagCong_det_ne_zero hn10, h3b, h3c⟩⟩
  · obtain ⟨h0, h1, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c⟩⟩ := check_n11
    exact ⟨h0, h1, ⟨changeUA_det 11, h2a, h2b⟩,
      ⟨by rw [h2b]; exact h3a, diagCong_det_ne_zero hn10, h3b, h3c⟩⟩
  · obtain ⟨h0, h1, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c⟩⟩ := check_n12
    exact ⟨h0, h1, ⟨changeUA_det 12, h2a, h2b⟩,
      ⟨by rw [h2b]; exact h3a, diagCong_det_ne_zero hn10, h3b, h3c⟩⟩
  · obtain ⟨h0, h1, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c⟩⟩ := check_n13
    exact ⟨h0, h1, ⟨changeUA_det 13, h2a, h2b⟩,
      ⟨by rw [h2b]; exact h3a, diagCong_det_ne_zero hn10, h3b, h3c⟩⟩
  · obtain ⟨h0, h1, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c⟩⟩ := check_n14
    exact ⟨h0, h1, ⟨changeUA_det 14, h2a, h2b⟩,
      ⟨by rw [h2b]; exact h3a, diagCong_det_ne_zero hn10, h3b, h3c⟩⟩
  · obtain ⟨h0, h1, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c⟩⟩ := check_n15
    exact ⟨h0, h1, ⟨changeUA_det 15, h2a, h2b⟩,
      ⟨by rw [h2b]; exact h3a, diagCong_det_ne_zero hn10, h3b, h3c⟩⟩
  · obtain ⟨h0, h1, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c⟩⟩ := check_n16
    exact ⟨h0, h1, ⟨changeUA_det 16, h2a, h2b⟩,
      ⟨by rw [h2b]; exact h3a, diagCong_det_ne_zero hn10, h3b, h3c⟩⟩

/-- **Join to existing `E_{12}` (`E10126AndE11E12GravityLine` & `ComplementSpannedByLinks`)**:
    `compBasis 12 = e8PerpBasis`, `gramComp 12 = G_E8perp`, `finrank ℤ E8Perp = 4`, and
    `linkGram.det = -3`. -/
theorem e12_complement_join :
    compBasis 12 = e8PerpBasis ∧
    gramComp 12 = G_E8perp ∧
    Module.finrank ℤ E8Perp = 4 ∧
    (Physics.SpaceTime.FourNullLinks.linkGram).det = -3 :=
  ⟨by decide +kernel, by decide +kernel, complement_finrank, complement_det⟩

end Physics.SpaceTime.ComplementOfE8
