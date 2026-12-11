import Mathlib
import Physics.Particles.E10126AndE11E12GravityLine

/-!
# Section 6 Algebraic Core II: `E_n` Coxeter Polynomials and the Plastic Constant `λ_∞`

**Records:** CRY-1789
**Shows:**
- Proves the main results (L_E_add_transpose, L_E_isLowerTriangular, det_L_E, mul_sMatE_row_ne, mul_sMatE_row_eq, partialCox_invariant, L_E_mul_coxMatE, coxMatE_charpoly_eq_detB) on the module's objects.
**Does not show:**
- Conjugacy of other `255` Coxeter reflection orderings to `coxMatE n` (established for tree graphs by standard Coxeter theory and checked numerically in `run2109`);
- Any dynamical derivation of the exponents `M_2 = B^{λ_∞}` or `c_{25} = λ_∞^6 / B`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.EnCoxeterPlastic

open Matrix BigOperators Polynomial
open Physics.Billiard.Ten (E8lit)
open Physics.Particles.E10126AndE11E12GravityLine (cartanE cartanE_symm cartanE_diag)

/-! ## §1 Lower-triangular splitting and `L * M = -Lᵀ` for all `n` -/

/-- Unit lower-triangular half `L_E n` of `cartanE n`: `1` on diagonal, `cartanE n i j` for `j < i`. -/
def L_E (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if j < i then cartanE n i j else 0

theorem L_E_add_transpose (n : ℕ) : L_E n + (L_E n)ᵀ = cartanE n := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, L_E, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hne : i ≠ j := hij.ne
    have hne' : j ≠ i := hij.ne'
    have hnot : ¬ j < i := not_lt.mpr hij.le
    simp [hne, hne', hij, hnot]
    have hs := congr_fun (congr_fun (cartanE_symm n) i) j
    simpa [Matrix.transpose_apply] using hs
  · simp [cartanE_diag n i]
  · have hne : i ≠ j := hij.ne'
    have hne' : j ≠ i := hij.ne
    have hnot : ¬ i < j := not_lt.mpr hij.le
    simp [hne, hne', hij, hnot]

theorem L_E_isLowerTriangular (n : ℕ) :
    (L_E n).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  have hne : i ≠ j := hij.ne
  have hnot : ¬ j < i := not_lt.mpr hij.le
  simp [L_E, hne, hnot]

theorem det_L_E (n : ℕ) : (L_E n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (L_E n) (L_E_isLowerTriangular n)]
  simp [L_E]

/-- Matrix of the simple reflection `sE n k` on `Fin n → ℤ`. -/
def sMatE (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then cartanE n k j else 0)

/-- Partial Coxeter product `s_{k-1} * ... * s_0` on `Fin n`. -/
def partialCox (n : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0 => 1
  | k + 1 =>
    if hk : k < n then sMatE n ⟨k, hk⟩ * partialCox n k else partialCox n k

/-- Standard Coxeter matrix `s_{n-1} * ... * s_0` of `E_n`. -/
def coxMatE (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := partialCox n n

private lemma mul_sMatE_row_ne {n : ℕ} (k i j : Fin n) (hik : i ≠ k)
    (W : Matrix (Fin n) (Fin n) ℤ) :
    (sMatE n k * W) i j = W i j := by
  simp only [Matrix.mul_apply, sMatE, Matrix.of_apply, hik, ↓reduceIte, sub_zero]
  simp [Matrix.one_apply]

private lemma mul_sMatE_row_eq {n : ℕ} (k j : Fin n) (W : Matrix (Fin n) (Fin n) ℤ) :
    (sMatE n k * W) k j = W k j - ∑ b : Fin n, cartanE n k b * W b j := by
  simp only [Matrix.mul_apply, sMatE, Matrix.of_apply, ↓reduceIte, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp [Matrix.one_apply]

private lemma partialCox_invariant (n k : ℕ) (hk : k ≤ n) :
    (∀ i j : Fin n, i.val < k → (L_E n * partialCox n k) i j = -(L_E n)ᵀ i j) ∧
    (∀ i j : Fin n, k ≤ i.val → partialCox n k i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j) := by
  induction k with
  | zero =>
    refine ⟨fun i _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | succ k ih =>
    have hk_lt : k < n := hk
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_lt hk_lt)
    set W := partialCox n k
    set kFin : Fin n := ⟨k, hk_lt⟩
    have hstep : partialCox n (k + 1) = sMatE n kFin * W := by
      simp [partialCox, hk_lt, W, kFin]
    rw [hstep]
    constructor
    · intro i j hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
      · have hrow : ∀ r : Fin n, r.val ≤ i.val → (sMatE n kFin * W) r j = W r j := by
          intro r hr
          apply mul_sMatE_row_ne
          intro hreq
          have hrv : r.val = k := congrArg Fin.val hreq
          omega
        have hLHS : (L_E n * (sMatE n kFin * W)) i j = (L_E n * W) i j := by
          simp only [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hri : r.val ≤ i.val
          · exact congrArg (L_E n i r * ·) (hrow r hri)
          · have hgt : i < r := Nat.lt_of_not_ge hri
            have hne : i ≠ r := hgt.ne
            have hnot : ¬ r < i := not_lt.mpr hgt.le
            simp [L_E, hne, hnot]
        rw [hLHS]
        exact ih1 i j hi_lt
      · have hik : i = kFin := Fin.ext hi_eq
        subst hik
        have h_below : ∀ b : Fin n, b < kFin → (sMatE n kFin * W) b j = W b j := by
          intro b hb
          apply mul_sMatE_row_ne
          exact hb.ne
        have h_eq : (L_E n * (sMatE n kFin * W)) kFin j =
            (sMatE n kFin * W) kFin j +
              ∑ b : Fin n, (if b < kFin then L_E n kFin b * W b j else 0) := by
          rw [Matrix.mul_apply]
          have hsplit : ∀ b : Fin n, L_E n kFin b * (sMatE n kFin * W) b j =
              (if b = kFin then (sMatE n kFin * W) kFin j else 0) +
              (if b < kFin then L_E n kFin b * W b j else 0) := by
            intro b
            rcases lt_trichotomy b kFin with hlt | rfl | hgt
            · have hne : b ≠ kFin := hlt.ne
              simp [hlt, hne, h_below b hlt]
            · simp [L_E]
            · have hne : kFin ≠ b := hgt.ne
              have hne' : b ≠ kFin := hgt.ne'
              have hnot : ¬ b < kFin := not_lt.mpr hgt.le
              simp [L_E, hne, hne', hnot]
          simp_rw [hsplit, Finset.sum_add_distrib]
          simp
        rw [h_eq, mul_sMatE_row_eq]
        have hC : ∀ b : Fin n, cartanE n kFin b = L_E n kFin b + (L_E n)ᵀ kFin b := by
          intro b
          rw [← L_E_add_transpose n]
          rfl
        simp_rw [hC, add_mul, Finset.sum_add_distrib]
        have hL_sum : ∑ b : Fin n, L_E n kFin b * W b j =
            W kFin j + ∑ b : Fin n, (if b < kFin then L_E n kFin b * W b j else 0) := by
          have hterm : ∀ b : Fin n, L_E n kFin b * W b j =
              (if b = kFin then W kFin j else 0) +
              (if b < kFin then L_E n kFin b * W b j else 0) := by
            intro b
            rcases lt_trichotomy b kFin with hlt | rfl | hgt
            · simp [hlt, hlt.ne]
            · simp [L_E]
            · have hne : kFin ≠ b := hgt.ne
              have hnot : ¬ b < kFin := not_lt.mpr hgt.le
              simp [L_E, hne, hgt.ne', hnot]
          rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq']
        have hT_sum : ∑ b : Fin n, (L_E n)ᵀ kFin b * W b j = (L_E n)ᵀ kFin j := by
          have hterm : ∀ b : Fin n, (L_E n)ᵀ kFin b * W b j =
              (L_E n)ᵀ kFin b * (1 : Matrix (Fin n) (Fin n) ℤ) b j := by
            intro b
            by_cases hb : k ≤ b.val
            · rw [ih2 b j hb]
            · have hblt : b < kFin := Nat.lt_of_not_ge hb
              have hne : b ≠ kFin := hblt.ne
              have hnot : ¬ kFin < b := not_lt.mpr hblt.le
              simp [L_E, hne, hnot]
          simp_rw [hterm]
          change ((L_E n)ᵀ * (1 : Matrix (Fin n) (Fin n) ℤ)) kFin j = (L_E n)ᵀ kFin j
          rw [Matrix.mul_one]
        rw [hL_sum, hT_sum]
        ring
    · intro i j hi
      have hik : i ≠ kFin := fun h => by
        have : i.val = k := congrArg Fin.val h
        omega
      rw [mul_sMatE_row_ne kFin i j hik W]
      exact ih2 i j (Nat.le_of_succ_le hi)

theorem L_E_mul_coxMatE (n : ℕ) : L_E n * coxMatE n = -(L_E n)ᵀ := by
  ext i j
  exact (partialCox_invariant n n le_rfl).1 i j i.isLt

/-! ## §2 Determinant identity `(coxMatE n).charpoly = detB n` and Laplace recurrence -/

/-- Characteristic matrix `X • L_E n + (L_E n)ᵀ` over `Polynomial ℤ`. -/
noncomputable def matB (n : ℕ) : Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
  (X : Polynomial ℤ) • (L_E n).map Polynomial.C + ((L_E n)ᵀ).map Polynomial.C

/-- `detB n = det (X • L_E n + (L_E n)ᵀ)`. -/
noncomputable def detB (n : ℕ) : Polynomial ℤ := (matB n).det

theorem coxMatE_charpoly_eq_detB (n : ℕ) : (coxMatE n).charpoly = detB n := by
  have hdetL : ((L_E n).map (Polynomial.C : ℤ →+* Polynomial ℤ)).det = 1 := by
    change ((Polynomial.C : ℤ →+* Polynomial ℤ).mapMatrix (L_E n)).det = 1
    rw [← RingHom.map_det, det_L_E n, map_one]
  have hmul : ((L_E n).map Polynomial.C) *
      (Matrix.scalar (Fin n) X - (coxMatE n).map Polynomial.C) = matB n := by
    have hL : (L_E n).map Polynomial.C * Matrix.scalar (Fin n) X =
        (X : Polynomial ℤ) • (L_E n).map Polynomial.C := by
      apply Matrix.ext
      intro i j
      simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
    have hR : (L_E n).map Polynomial.C * (coxMatE n).map Polynomial.C =
        -((L_E n)ᵀ).map Polynomial.C := by
      rw [← Matrix.map_mul, L_E_mul_coxMatE n]
      ext i j : 2
      simp
    rw [Matrix.mul_sub, hL, hR, sub_neg_eq_add, matB]
  let A : Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
    Matrix.scalar (Fin n) X - (coxMatE n).map Polynomial.C
  let L : Matrix (Fin n) (Fin n) (Polynomial ℤ) := (L_E n).map Polynomial.C
  have hcm : Matrix.charmatrix (coxMatE n) = A := rfl
  have hchar : (coxMatE n).charpoly = A.det := by
    rw [Matrix.charpoly, hcm]
  have hdetL' : L.det = 1 := hdetL
  have hmul' : L * A = matB n := hmul
  have h1 : A.det = (L * A).det := by
    calc A.det = 1 * A.det := (one_mul A.det).symm
      _ = L.det * A.det := by rw [hdetL']
      _ = (L * A).det := (Matrix.det_mul L A).symm
  rw [hchar, h1, hmul', detB]

private lemma E8lit_last_row (m : Fin 8) (hm : 4 ≤ m.val) (j : Fin 8) (hjm : j.val ≤ m.val) :
    E8lit m j = if j = m then 2 else if j.val + 1 = m.val then -1 else 0 := by
  fin_cases m <;> first | exact absurd hm (by decide) |
    (fin_cases j <;> first | exact absurd hjm (by decide) | decide)

private lemma cartanE_last_row {m : ℕ} (hm : 4 ≤ m) (j : Fin (m + 1)) :
    cartanE (m + 1) (Fin.last m) j =
      if j = Fin.last m then 2
      else if j.val + 1 = m then -1
      else 0 := by
  simp only [cartanE, Matrix.of_apply, Fin.val_last]
  by_cases h8 : m < 8 ∧ j.val < 8
  · rw [dif_pos h8]
    obtain ⟨hm8, hj8⟩ := h8
    have hle : (⟨j.val, hj8⟩ : Fin 8).val ≤ (⟨m, hm8⟩ : Fin 8).val := Nat.le_of_lt_succ j.isLt
    rw [E8lit_last_row ⟨m, hm8⟩ hm ⟨j.val, hj8⟩ hle]
    simp [Fin.ext_iff]
  · rw [dif_neg h8]
    have h7m : 7 ≤ m := by omega
    by_cases hj : Fin.last m = j
    · subst hj; simp
    · have hj' : j ≠ Fin.last m := fun h => hj h.symm
      simp only [hj, hj', ↓reduceIte]
      by_cases hjm : j.val + 1 = m
      · have hc : (7 ≤ m ∧ m + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = m) := by
          right; exact ⟨by omega, hjm⟩
        rw [if_pos hc, if_pos hjm]
      · have hc : ¬ ((7 ≤ m ∧ m + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = m)) := by omega
        rw [if_neg hc, if_neg hjm]

private lemma cartanE_castSucc {n : ℕ} (i j : Fin n) :
    cartanE (n + 1) i.castSucc j.castSucc = cartanE n i j := by
  dsimp [cartanE]
  by_cases h8 : i.val < 8 ∧ j.val < 8
  · simp [h8]
  · simp [h8, Fin.ext_iff]

private lemma L_E_castSucc {n : ℕ} (i j : Fin n) :
    L_E (n + 1) i.castSucc j.castSucc = L_E n i j := by
  simp only [L_E, Matrix.of_apply, Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hlt : j < i
    · simp [hij, hlt, cartanE_castSucc]
    · simp [hij, hlt]

private lemma matB_castSucc {n : ℕ} (i j : Fin n) :
    matB (n + 1) i.castSucc j.castSucc = matB n i j := by
  simp only [matB, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.transpose_apply, smul_eq_mul]
  rw [L_E_castSucc, L_E_castSucc]

private lemma matB_apply (n : ℕ) (i j : Fin n) :
    matB n i j =
      if i = j then X + 1
      else if j < i then X * Polynomial.C (cartanE n i j)
      else Polynomial.C (cartanE n i j) := by
  simp only [matB, L_E, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hs : cartanE n j i = cartanE n i j :=
      congr_fun (congr_fun (cartanE_symm n) i) j
    simp [hij.ne, hij.ne', hij, not_lt.mpr hij.le, hs]
  · simp
  · simp [hij.ne', hij.ne, hij, not_lt.mpr hij.le]

private lemma matB_last_row {m : ℕ} (hm : 4 ≤ m) (j : Fin (m + 1)) :
    matB (m + 1) (Fin.last m) j =
      if j = Fin.last m then X + 1
      else if j.val + 1 = m then -X
      else 0 := by
  rw [matB_apply]
  have hc := cartanE_last_row hm j
  by_cases hj : j = Fin.last m
  · subst hj; simp
  · have hj' : Fin.last m ≠ j := fun h => hj h.symm
    have hlt : j < Fin.last m := Fin.lt_last_iff_ne_last.mpr hj
    simp only [hj', hlt, hj, ↓reduceIte, hc]
    by_cases hjm : j.val + 1 = m
    · simp [hjm]
    · simp [hjm]

private lemma matB_last_col {m : ℕ} (hm : 4 ≤ m) (i : Fin (m + 1)) :
    matB (m + 1) i (Fin.last m) =
      if i = Fin.last m then X + 1
      else if i.val + 1 = m then -1
      else 0 := by
  rw [matB_apply]
  have hsym : cartanE (m + 1) i (Fin.last m) = cartanE (m + 1) (Fin.last m) i := by
    have := congr_fun (congr_fun (cartanE_symm (m + 1)) i) (Fin.last m)
    simpa [Matrix.transpose_apply] using this.symm
  rw [hsym, cartanE_last_row hm i]
  by_cases hi : i = Fin.last m
  · subst hi; simp
  · have hlt : i < Fin.last m := Fin.lt_last_iff_ne_last.mpr hi
    have hnot : ¬ Fin.last m < i := not_lt.mpr hlt.le
    simp only [hi, hnot, ↓reduceIte]
    by_cases him : i.val + 1 = m
    · simp [him]
    · simp [him]

/-- Exact determinant recurrence `detB (n + 2) = (X + 1) * detB (n + 1) - X * detB n` for `n ≥ 3`. -/
theorem detB_recurrence (n : ℕ) (hn : 3 ≤ n) :
    detB (n + 2) = (X + 1) * detB (n + 1) - X * detB n := by
  dsimp [detB]
  rw [Matrix.det_succ_row (matB (n + 2)) (Fin.last (n + 1))]
  let pen : Fin (n + 2) := (Fin.last n).castSucc
  have hpen_ne : pen ≠ Fin.last (n + 1) := by simp [pen, Fin.ext_iff]
  have hsum : ∀ j : Fin (n + 2),
      (-1 : Polynomial ℤ) ^ ((Fin.last (n + 1) : ℕ) + (j : ℕ)) *
        matB (n + 2) (Fin.last (n + 1)) j *
        ((matB (n + 2)).submatrix (Fin.last (n + 1)).succAbove j.succAbove).det =
      if j = Fin.last (n + 1) then (X + 1) * (matB (n + 1)).det
      else if j = pen then -X * (matB n).det
      else 0 := by
    intro j
    rw [matB_last_row (by omega) j]
    by_cases hjL : j = Fin.last (n + 1)
    · subst hjL
      have hsgn : (-1 : Polynomial ℤ) ^ ((Fin.last (n + 1) : ℕ) + (Fin.last (n + 1) : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]; simp
      have hsub : (matB (n + 2)).submatrix (Fin.last (n + 1)).succAbove
          (Fin.last (n + 1)).succAbove = matB (n + 1) := by
        ext a b
        simp [Matrix.submatrix_apply, Fin.succAbove_last, matB_castSucc]
      rw [if_pos rfl, if_pos rfl, hsgn, hsub, one_mul]
    · by_cases hjm : j.val + 1 = n + 1
      · have hjpen : j = pen := by ext; simpa [pen] using hjm
        subst hjpen
        have hodd : (Fin.last (n + 1) : ℕ) + (pen : ℕ) = 2 * n + 1 := by
          simp [pen]; omega
        have hsgn : (-1 : Polynomial ℤ) ^ ((Fin.last (n + 1) : ℕ) + (pen : ℕ)) = -1 := by
          rw [hodd, pow_add, pow_mul]; simp
        set M1 := (matB (n + 2)).submatrix (Fin.last (n + 1)).succAbove pen.succAbove
        have hcol_last : ∀ a : Fin (n + 1), M1 a (Fin.last n) =
            if a = Fin.last n then -1 else 0 := by
          intro a
          have hpen_last : pen.succAbove (Fin.last n) = Fin.last (n + 1) := by
            ext
            simp [Fin.succAbove, pen]
          have hrow_a : (Fin.last (n + 1)).succAbove a = a.castSucc := by
            rw [Fin.succAbove_last]
          simp only [M1, Matrix.submatrix_apply, hpen_last, hrow_a]
          rw [matB_last_col (by omega)]
          by_cases ha : a = Fin.last n
          · subst ha
            have hne : (Fin.last n).castSucc ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
            have h1 : ((Fin.last n).castSucc : ℕ) + 1 = n + 1 := by simp
            rw [if_neg hne, if_pos h1, if_pos rfl]
          · have hne : a.castSucc ≠ Fin.last (n + 1) := by
              simp [Fin.ext_iff]; omega
            have hne2 : (a.castSucc : ℕ) + 1 ≠ n + 1 := by
              intro h; apply ha; ext; simpa using h
            rw [if_neg hne, if_neg hne2, if_neg ha]
        have hdet_M1 : M1.det = -(matB n).det := by
          rw [Matrix.det_succ_column M1 (Fin.last n)]
          have hterm : ∀ a : Fin (n + 1),
              (-1 : Polynomial ℤ) ^ ((a : ℕ) + (Fin.last n : ℕ)) * M1 a (Fin.last n) *
                (M1.submatrix a.succAbove (Fin.last n).succAbove).det =
              if a = Fin.last n then -(matB n).det else 0 := by
            intro a
            rw [hcol_last a]
            by_cases ha : a = Fin.last n
            · subst ha
              have hsgn2 : (-1 : Polynomial ℤ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
                rw [← two_mul, pow_mul]; simp
              have hsub2 : M1.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = matB n := by
                ext r c
                simp only [M1, Matrix.submatrix_apply, Fin.succAbove_last]
                have hlt : c.castSucc.castSucc < pen := by
                  simp only [pen, Fin.lt_def, Fin.val_castSucc, Fin.val_last]; exact c.isLt
                have hc1 : pen.succAbove c.castSucc = c.castSucc.castSucc :=
                  Fin.succAbove_of_castSucc_lt pen c.castSucc hlt
                rw [hc1, matB_castSucc, matB_castSucc]
              rw [if_pos rfl, if_pos rfl, hsgn2, hsub2]; ring
            · simp [ha]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq']
          simp
        rw [if_neg hpen_ne, if_pos hjm, if_neg hpen_ne, if_pos rfl, hsgn]
        change (-1 : Polynomial ℤ) * (-X) * M1.det = -X * (matB n).det
        rw [hdet_M1]; ring
      · have hjpen : j ≠ pen := fun h => by
          apply hjm; simp [h, pen]
        rw [if_neg hjL, if_neg hjm, mul_zero, zero_mul, if_neg hjL, if_neg hjpen]
  have hsplit : ∀ j : Fin (n + 2),
      (if j = Fin.last (n + 1) then (X + 1) * (matB (n + 1)).det
       else if j = pen then -X * (matB n).det else 0) =
      (if j = Fin.last (n + 1) then (X + 1) * (matB (n + 1)).det else 0) +
      (if j = pen then -X * (matB n).det else 0) := by
    intro j
    by_cases h1 : j = Fin.last (n + 1)
    · subst h1; simp [hpen_ne.symm]
    · by_cases h2 : j = pen
      · subst h2; simp [hpen_ne]
      · simp [h1, h2]
  simp_rw [hsum, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
  ring

private lemma detB_three : detB 3 = X ^ 3 + 2 * X ^ 2 + 2 * X + 1 := by
  have hC : cartanE 3 = !![2, 0, -1; 0, 2, 0; -1, 0, 2] := by decide +kernel
  dsimp [detB]
  rw [Matrix.det_fin_three]
  simp only [matB_apply, hC]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma detB_four : detB 4 = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have hC : cartanE 4 = !![2, 0, -1, 0; 0, 2, 0, -1; -1, 0, 2, -1; 0, -1, -1, 2] := by
    decide +kernel
  dsimp [detB]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Matrix.det_fin_three,
    Fin.succAbove, matB_apply, hC]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ## §3 Closed-form Coxeter polynomial `Q_E n` for all `n ≥ 5` -/

/-- Closed-form Coxeter polynomial `X^n + X^(n-1) - ∑_{k=3}^{n-3} X^k + X + 1`. -/
noncomputable def Q_E (n : ℕ) : Polynomial ℤ :=
  X ^ n + X ^ (n - 1) - (∑ k ∈ Finset.Ico 3 (n - 2), X ^ k) + X + 1

theorem mul_sub_one_Q_E (n : ℕ) (hn : 5 ≤ n) :
    (X - 1) * Q_E n = X ^ (n - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1) := by
  have hsum : ((X : Polynomial ℤ) - 1) * (∑ k ∈ Finset.Ico 3 (n - 2), X ^ k) =
      X ^ (n - 2) - X ^ 3 := by
    have hIco : Finset.Ico 3 (n - 2) = Finset.image (· + 3) (Finset.range (n - 5)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - 3, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hIco, Finset.sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
    have hpow : ∀ m : ℕ, (X : Polynomial ℤ) ^ (m + 3) = X ^ 3 * X ^ m := fun m => by
      rw [pow_add, mul_comm]
    rw [Finset.sum_congr rfl fun m _ => hpow m, ← Finset.mul_sum]
    have hg : ((X : Polynomial ℤ) - 1) * (∑ m ∈ Finset.range (n - 5), (X : Polynomial ℤ) ^ m) =
        X ^ (n - 5) - 1 := by
      simpa [mul_comm] using (geom_sum_mul (X : Polynomial ℤ) (n - 5))
    calc ((X : Polynomial ℤ) - 1) * (X ^ 3 * ∑ m ∈ Finset.range (n - 5), X ^ m)
        = X ^ 3 * ((X - 1) * ∑ m ∈ Finset.range (n - 5), X ^ m) := by ring
      _ = X ^ 3 * (X ^ (n - 5) - 1) := by rw [hg]
      _ = X ^ 3 * X ^ (n - 5) - X ^ 3 := by ring
      _ = X ^ (n - 2) - X ^ 3 := by rw [← pow_add, show 3 + (n - 5) = n - 2 by omega]
  have hn1 : (X : Polynomial ℤ) ^ n = X ^ (n - 2) * X ^ 2 := by
    rw [← pow_add, show n - 2 + 2 = n by omega]
  have hn2 : (X : Polynomial ℤ) ^ (n - 1) = X ^ (n - 2) * X := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  dsimp [Q_E]
  calc ((X : Polynomial ℤ) - 1) * (X ^ n + X ^ (n - 1) - (∑ k ∈ Finset.Ico 3 (n - 2), X ^ k) + X + 1)
      = ((X : Polynomial ℤ) - 1) * (X ^ n + X ^ (n - 1) + X + 1) -
          ((X : Polynomial ℤ) - 1) * (∑ k ∈ Finset.Ico 3 (n - 2), X ^ k) := by ring
    _ = ((X : Polynomial ℤ) - 1) * (X ^ (n - 2) * X ^ 2 + X ^ (n - 2) * X + X + 1) -
          (X ^ (n - 2) - X ^ 3) := by rw [hsum, hn1, hn2]
    _ = X ^ (n - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1) := by ring

theorem Q_E_recurrence (n : ℕ) (hn : 5 ≤ n) :
    Q_E (n + 2) = (X + 1) * Q_E (n + 1) - X * Q_E n := by
  have hreg : IsRegular ((X : Polynomial ℤ) - 1) := by
    simpa [Polynomial.C_1] using (Polynomial.monic_X_sub_C (1 : ℤ)).isRegular
  apply hreg.left
  have h0 := mul_sub_one_Q_E n (by omega)
  have h1 := mul_sub_one_Q_E (n + 1) (by omega)
  have h2 := mul_sub_one_Q_E (n + 2) (by omega)
  have hp1 : (X : Polynomial ℤ) ^ (n + 1 - 2) = X * X ^ (n - 2) := by
    rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ']
  have hp2 : (X : Polynomial ℤ) ^ (n + 2 - 2) = X ^ 2 * X ^ (n - 2) := by
    rw [← pow_add, show 2 + (n - 2) = n + 2 - 2 by omega]
  calc (X - 1) * Q_E (n + 2)
      = X ^ (n + 2 - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1) := h2
    _ = (X + 1) * (X ^ (n + 1 - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1)) -
          X * (X ^ (n - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1)) := by
          rw [hp1, hp2]; ring
    _ = (X + 1) * ((X - 1) * Q_E (n + 1)) - X * ((X - 1) * Q_E n) := by rw [h1, h0]
    _ = (X - 1) * ((X + 1) * Q_E (n + 1) - X * Q_E n) := by ring

/-- `(Q_E n).eval 1 = 9 - n` for all `n ≥ 5`, matching `det(E_n) = 9 - n`. -/
theorem Q_E_eval_one (n : ℕ) (hn : 5 ≤ n) : (Q_E n).eval 1 = 9 - (n : ℤ) := by
  dsimp [Q_E]
  simp [Polynomial.eval_finsetSum]
  omega

private lemma detB_five : detB 5 = Q_E 5 := by
  rw [detB_recurrence 3 (by omega), detB_four, detB_three]
  dsimp [Q_E]
  simp
  ring

private lemma detB_six : detB 6 = Q_E 6 := by
  rw [detB_recurrence 4 (by omega), detB_five, detB_four]
  dsimp [Q_E]
  have hIco5 : Finset.Ico 3 (5 - 2) = ∅ := by decide
  have hIco6 : Finset.Ico 3 (6 - 2) = {3} := by decide
  rw [hIco5, hIco6]
  simp
  ring

theorem detB_eq_Q_E (n : ℕ) (hn : 5 ≤ n) : detB n = Q_E n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.lt_trichotomy n 6 with hn5 | rfl | hn6
    · have : n = 5 := by omega
      subst this; exact detB_five
    · exact detB_six
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm5 : 5 ≤ m := by omega
      rw [detB_recurrence m (by omega), Q_E_recurrence m hm5,
        ih (m + 1) (by omega) (by omega), ih m (by omega) hm5]

/-- Main Coxeter polynomial theorem: `(coxMatE n).charpoly = Q_E n` for all `n ≥ 5` (hence `n ≥ 8`). -/
theorem coxMatE_charpoly_eq_Q_E (n : ℕ) (hn : 5 ≤ n) : (coxMatE n).charpoly = Q_E n := by
  rw [coxMatE_charpoly_eq_detB n, detB_eq_Q_E n hn]

/-! ## §4 Plastic constant `λ_∞` and convergence `λ_n → λ_∞` -/

/-- Plastic cubic polynomial `x^3 - x - 1`. -/
def plasticFun (x : ℝ) : ℝ := x ^ 3 - x - 1

theorem plasticFun_strictMonoOn : StrictMonoOn plasticFun (Set.Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  dsimp [plasticFun]
  have hsub : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + x * y + x ^ 2) := by ring
  have h1 : (1 : ℝ) ≤ x := hx
  have h2 : (1 : ℝ) ≤ y := hy
  have hquad : 3 ≤ y ^ 2 + x * y + x ^ 2 := by nlinarith
  have hpos : 0 < y - x := sub_pos.mpr hxy
  nlinarith

theorem plastic_exists_unique :
    ∃! L : ℝ, 1 ≤ L ∧ L ^ 3 = L + 1 := by
  have hcont : ContinuousOn plasticFun (Set.Icc (13247 / 10000 : ℝ) (13248 / 10000 : ℝ)) := by
    unfold plasticFun; fun_prop
  have hlo : plasticFun (13247 / 10000) ≤ 0 := by norm_num [plasticFun]
  have hhi : 0 ≤ plasticFun (13248 / 10000) := by norm_num [plasticFun]
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hlo, hhi⟩
  refine ⟨r, ⟨by linarith [hr_mem.1], ?_⟩, ?_⟩
  · dsimp [plasticFun] at hr_eq; linarith
  · intro y ⟨hy1, hy3⟩
    have hy0 : plasticFun y = 0 := by dsimp [plasticFun]; linarith
    have hr1 : (1 : ℝ) ≤ r := by linarith [hr_mem.1]
    rcases lt_trichotomy y r with hlt | rfl | hgt
    · exact absurd (hy0.trans hr_eq.symm) (ne_of_lt (plasticFun_strictMonoOn hy1 hr1 hlt))
    · rfl
    · exact absurd (hr_eq.trans hy0.symm) (ne_of_lt (plasticFun_strictMonoOn hr1 hy1 hgt))

/-- The plastic constant `λ_∞ ≈ 1.324718` (`λ_∞ > 1`, `λ_∞^3 = λ_∞ + 1`). -/
noncomputable def plasticConst : ℝ := Classical.choose plastic_exists_unique

theorem plasticConst_spec :
    13247 / 10000 < plasticConst ∧ plasticConst < 13248 / 10000 ∧
    1 < plasticConst ∧ plasticConst ^ 3 = plasticConst + 1 := by
  have hspec := (Classical.choose_spec plastic_exists_unique).1
  have h1 : (1 : ℝ) ≤ plasticConst := hspec.1
  have h3 : plasticConst ^ 3 = plasticConst + 1 := hspec.2
  have hpf : plasticFun plasticConst = 0 := by dsimp [plasticFun]; linarith
  have hlo : plasticFun (13247 / 10000) < plasticFun plasticConst := by
    rw [hpf]; norm_num [plasticFun]
  have hhi : plasticFun plasticConst < plasticFun (13248 / 10000) := by
    rw [hpf]; norm_num [plasticFun]
  have hlt1 : 13247 / 10000 < plasticConst := by
    by_contra hle
    have := plasticFun_strictMonoOn.monotoneOn h1 (by norm_num) (le_of_not_gt hle)
    linarith
  have hlt2 : plasticConst < 13248 / 10000 := by
    by_contra hle
    have := plasticFun_strictMonoOn.monotoneOn (by norm_num) h1 (le_of_not_gt hle)
    linarith
  exact ⟨hlt1, hlt2, by linarith, h3⟩

lemma aeval_Q_E_mul_sub_one (n : ℕ) (hn : 5 ≤ n) (x : ℝ) :
    (x - 1) * Polynomial.aeval x (Q_E n) =
      x ^ (n - 2) * (x ^ 3 - x - 1) + (x ^ 3 + x ^ 2 - 1) := by
  have h := congrArg (Polynomial.aeval x) (mul_sub_one_Q_E n hn)
  simpa [map_mul, map_sub, map_add, map_pow, map_one, Polynomial.aeval_X] using h

/-- For every `n ≥ 10`, `Q_E n` has a real root in `(1, λ_∞)`. -/
theorem salem_root_exists (n : ℕ) (hn : 10 ≤ n) :
    ∃ r : ℝ, 1 < r ∧ r < plasticConst ∧ Polynomial.aeval r (Q_E n) = 0 := by
  have hP := plasticConst_spec
  have hcont : ContinuousOn (fun x : ℝ => Polynomial.aeval x (Q_E n))
      (Set.Icc 1 plasticConst) := by
    have heq : (fun x : ℝ => Polynomial.aeval x (Q_E n)) =
        fun x : ℝ => ((Q_E n).map (algebraMap ℤ ℝ)).eval x := by
      ext x; simp [Polynomial.aeval_def, Polynomial.eval_map]
    rw [heq]
    exact ((Q_E n).map (algebraMap ℤ ℝ)).continuous.continuousOn
  have hv1 : Polynomial.aeval (1 : ℝ) (Q_E n) < 0 := by
    have hev : Polynomial.aeval (1 : ℝ) (Q_E n) = (((Q_E n).eval 1 : ℤ) : ℝ) := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    rw [hev, Q_E_eval_one n (by omega)]
    push_cast
    have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hv2 : 0 < Polynomial.aeval plasticConst (Q_E n) := by
    have hmul := aeval_Q_E_mul_sub_one n (by omega) plasticConst
    have h3 : plasticConst ^ 3 - plasticConst - 1 = 0 := by linarith [hP.2.2.2]
    rw [h3, mul_zero, zero_add] at hmul
    have hpos_rhs : 0 < plasticConst ^ 3 + plasticConst ^ 2 - 1 := by nlinarith [hP.2.2.1]
    have hpos_sub : 0 < plasticConst - 1 := sub_pos.mpr hP.2.2.1
    nlinarith
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hP.2.2.1.le hcont ⟨hv1.le, hv2.le⟩
  have hr1 : 1 < r := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hr2 : r < plasticConst := by
    rcases eq_or_lt_of_le hr_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  exact ⟨r, hr1, hr2, hr_eq⟩

private lemma aeval_Q_E_neg_near_one (n : ℕ) (hn : 12 ≤ n) (x : ℝ)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 11 / 10) :
    Polynomial.aeval x (Q_E n) < 0 := by
  have hQ : Polynomial.aeval x (Q_E n) =
      x ^ n + x ^ (n - 1) - (∑ k ∈ Finset.Ico 3 (n - 2), x ^ k) + x + 1 := by
    dsimp [Q_E]
    simp [map_sum, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X]
  rw [hQ]
  have hIco_split : Finset.Ico 3 (n - 2) =
      Finset.Ico 3 (n - 5) ∪ ({n - 5, n - 4, n - 3} : Finset ℕ) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Ico 3 (n - 5)) ({n - 5, n - 4, n - 3} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ico] at hk1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk2
    omega
  have hpair : Disjoint ({n - 5} : Finset ℕ) {n - 4, n - 3} := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_singleton] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega
  have hpair2 : n - 4 ≠ n - 3 := by omega
  have hsum_top : (∑ k ∈ ({n - 5, n - 4, n - 3} : Finset ℕ), x ^ k) =
      x ^ (n - 5) * (1 + x + x ^ 2) := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    have h1 : x ^ (n - 4) = x ^ (n - 5) * x := by
      rw [show n - 4 = (n - 5) + 1 by omega, pow_succ]
    have h2 : x ^ (n - 3) = x ^ (n - 5) * x ^ 2 := by
      rw [← pow_add, show n - 5 + 2 = n - 3 by omega]
    rw [h1, h2]; ring
  have hpow_hi : x ^ n + x ^ (n - 1) = x ^ (n - 5) * (x ^ 5 + x ^ 4) := by
    have h1 : x ^ n = x ^ (n - 5) * x ^ 5 := by
      rw [← pow_add, show n - 5 + 5 = n by omega]
    have h2 : x ^ (n - 1) = x ^ (n - 5) * x ^ 4 := by
      rw [← pow_add, show n - 5 + 4 = n - 1 by omega]
    rw [h1, h2]; ring
  have hpoly_le : x ^ 5 + x ^ 4 < 1 + x + x ^ 2 := by
    have hx0 : 0 ≤ x := by linarith
    have hx3 : x ^ 3 ≤ (11 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx2 3
    have hx5 : x ^ 5 ≤ (11 / 10 : ℝ) ^ 5 := pow_le_pow_left₀ hx0 hx2 5
    have h1 : 1 ≤ x ^ 2 := by nlinarith
    have h2 : x * (x ^ 3 - 1) ≤ (11 / 10 : ℝ) * ((11 / 10 : ℝ) ^ 3 - 1) := by
      have : 0 ≤ x ^ 3 - 1 := by nlinarith
      nlinarith
    have hnum : (11 / 10 : ℝ) ^ 5 + (11 / 10 : ℝ) * ((11 / 10 : ℝ) ^ 3 - 1) < 2 := by norm_num
    nlinarith
  have hxpow_pos : 0 < x ^ (n - 5) := pow_pos (by linarith) _
  have h1_lt : x ^ n + x ^ (n - 1) - ∑ k ∈ ({n - 5, n - 4, n - 3} : Finset ℕ), x ^ k < 0 := by
    rw [hpow_hi, hsum_top]
    nlinarith
  have hlow_ge : (4 : ℝ) ≤ ∑ k ∈ Finset.Ico 3 (n - 5), x ^ k := by
    have hterm : ∀ k ∈ Finset.Ico 3 (n - 5), (1 : ℝ) ≤ x ^ k := fun k _ => one_le_pow₀ hx1
    have hle := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hle
    have hcard : (4 : ℝ) ≤ ((n - 5 - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n - 5 - 3)
    linarith
  rw [hIco_split, Finset.sum_union hdisj]
  linarith

/-- Convergence of the Salem/Coxeter dominant root: `λ_n → λ_∞` as `n → ∞`. -/
theorem tendsto_salem_root_plastic (r : ℕ → ℝ)
    (hr : ∀ n, 10 ≤ n → 1 < r n ∧ r n < plasticConst ∧ Polynomial.aeval (r n) (Q_E n) = 0) :
    Filter.Tendsto r Filter.atTop (nhds plasticConst) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set a : ℝ := max (11 / 10) (plasticConst - ε / 2)
  have hP := plasticConst_spec
  have ha_lt : a < plasticConst := by
    dsimp [a]
    apply max_lt
    · linarith [hP.1]
    · linarith
  have ha_ge : (11 / 10 : ℝ) ≤ a := le_max_left _ _
  have ha_ge1 : (1 : ℝ) ≤ a := by linarith
  have hfa_neg : plasticFun a < 0 := by
    have hpf : plasticFun plasticConst = 0 := by dsimp [plasticFun]; linarith [hP.2.2.2]
    rw [← hpf]
    exact plasticFun_strictMonoOn ha_ge1 hP.2.2.1.le ha_lt
  set δ : ℝ := -plasticFun a
  have hδ : 0 < δ := neg_pos.mpr hfa_neg
  set C : ℝ := a ^ 3 + a ^ 2 - 1
  have hC : 0 < C := by dsimp [C]; nlinarith
  -- Choose N large enough that (11/10)^(N-2) * δ > C and N ≥ 12
  have h_tend : Filter.Tendsto (fun n : ℕ => (11 / 10 : ℝ) ^ (n - 2)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun m : ℕ => (11 / 10 : ℝ) ^ m) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact h1.comp (Filter.tendsto_sub_atTop_nat 2)
  rw [Filter.tendsto_atTop_atTop] at h_tend
  obtain ⟨N₀, hN₀⟩ := h_tend (C / δ + 1)
  refine ⟨max N₀ 12, fun n hn => ?_⟩
  have hn12 : 12 ≤ n := le_of_max_le_right hn
  have hnN0 : N₀ ≤ n := le_of_max_le_left hn
  obtain ⟨hr1, hr2, hr_root⟩ := hr n (by omega)
  have h_gt_a : a < r n := by
    by_contra hle
    have hr_le_a : r n ≤ a := le_of_not_gt hle
    by_cases h11 : r n ≤ 11 / 10
    · exact absurd hr_root (ne_of_lt (aeval_Q_E_neg_near_one n hn12 (r n) hr1.le h11))
    · have hr_ge11 : (11 / 10 : ℝ) ≤ r n := le_of_lt (not_le.mp h11)
      have hfr_le : plasticFun (r n) ≤ -δ := by
        dsimp [δ]
        have := plasticFun_strictMonoOn.monotoneOn (by linarith : (1 : ℝ) ≤ r n) ha_ge1 hr_le_a
        linarith
      have hpow_ge : (11 / 10 : ℝ) ^ (n - 2) ≤ (r n) ^ (n - 2) :=
        pow_le_pow_left₀ (by norm_num) hr_ge11 (n - 2)
      have hN_gt : C / δ + 1 ≤ (11 / 10 : ℝ) ^ (n - 2) := hN₀ n hnN0
      have hpow_big : C < (r n) ^ (n - 2) * δ := by
        have h1 : C / δ < (11 / 10 : ℝ) ^ (n - 2) := by linarith
        have h2 : C < (11 / 10 : ℝ) ^ (n - 2) * δ := (div_lt_iff₀ hδ).mp h1
        have h3 : (11 / 10 : ℝ) ^ (n - 2) * δ ≤ (r n) ^ (n - 2) * δ :=
          mul_le_mul_of_nonneg_right hpow_ge hδ.le
        linarith
      have hC_ge : (r n) ^ 3 + (r n) ^ 2 - 1 ≤ C := by
        have hr2_le : (r n) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) hr_le_a 2
        have hr3_le : (r n) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by linarith) hr_le_a 3
        dsimp [C]; linarith
      have hmul := aeval_Q_E_mul_sub_one n (by omega) (r n)
      rw [hr_root, mul_zero] at hmul
      have hneg_rhs : (r n) ^ (n - 2) * plasticFun (r n) + ((r n) ^ 3 + (r n) ^ 2 - 1) < 0 := by
        have h1 : (r n) ^ (n - 2) * plasticFun (r n) ≤ (r n) ^ (n - 2) * (-δ) :=
          mul_le_mul_of_nonneg_left hfr_le (pow_nonneg (by linarith) _)
        linarith
      dsimp [plasticFun] at hneg_rhs
      linarith
  have h_sub_lt : plasticConst - ε < r n := by
    have : plasticConst - ε / 2 ≤ a := le_max_right _ _
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

#print axioms L_E_mul_coxMatE
#print axioms coxMatE_charpoly_eq_Q_E
#print axioms Q_E_eval_one
#print axioms plasticConst_spec
#print axioms salem_root_exists
#print axioms tendsto_salem_root_plastic

end Physics.SpaceTime.EnCoxeterPlastic

