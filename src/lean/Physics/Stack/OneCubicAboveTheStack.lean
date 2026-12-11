import Mathlib
import Physics.E8.Basic

/-!
# One cubic above the stack

**Records:** CRY-1211
**Shows:**
- `charpoly_compMat`: general theorem over `ℤ[X]` that the companion matrix of any monic polynomial `X^(m+1) + ∑ c_k X^k` has characteristic polynomial equal to that polynomial.
- `T9_eq_word` .. `T16_eq_word`: `T_n` equals the product `s_n * ... * s_1` for `n = 9..16`.
- `T9_charpoly` .. `T16_charpoly`: `T_n.charpoly = P n` for `n = 9..16`.
- `Pn_cubic_identity`: `(X - 1) * P n = X ^ (n - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1)` in `ℤ[X]` for `n = 9..16`.
- `Pn_recurrence`, `cubic_formula_implies_recurrence`: `P (n + 1) = (X + 1) * P n - X * P (n - 1)` for `n = 10..15`, and general deduction from the cubic formula for all `n ≥ 3`.
**Does not show:**
- Explicit Cartan matrices `cartanMat n`, full turns `T9..T16` (verified equal to `wordMat (cartanMat n) [0..n-1]`), and unimodular Krylov bases `B9..B16` and inverses `B9inv..B16inv` (`det = ±1`, `T_n * B_n = B_n * compMat n (coeffP n)`) for `n = 9..16`.
- General proof of `T_n.charpoly = P n` for arbitrary `n` beyond `n = 16`.
- That `ρ_10` is unique in `(1.17, 1.18)` or is the largest-modulus root (growth factor) of `T_10`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.OneCubicAboveTheStack

open Matrix Polynomial

set_option maxHeartbeats 8000000

def cartanMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  CartanMatrix.E n

theorem cartanMat_eight : cartanMat 8 = Physics.E8.Basic.E8 := rfl

theorem cartanMat_storey (n : ℕ) (h : n ≤ 8) :
    cartanMat n = Physics.E8.Basic.storey n h :=
  (Physics.E8.Basic.storey_eq_E n h).symm

theorem cartanMat_submatrix_E8 {n : ℕ} (hn : 8 ≤ n) :
    (cartanMat n).submatrix (Fin.castLE hn) (Fin.castLE hn) = Physics.E8.Basic.E8 := by
  ext i j
  simp only [cartanMat, Physics.E8.Basic.E8, CartanMatrix.E, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.ext_iff, Fin.val_castLE]

def reflSimpleN {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Physics.E8.Basic.reflMat C k

def wordMat {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : List (Fin n) → Matrix (Fin n) (Fin n) ℤ
  | [] => 1
  | k :: rest => wordMat C rest * reflSimpleN C k

private lemma wordMat_append {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (xs ys : List (Fin n)) :
    wordMat C (xs ++ ys) = wordMat C ys * wordMat C xs := by
  induction xs generalizing ys with
  | nil => simp [wordMat]
  | cons x xs ih => simp only [List.cons_append, wordMat, ih, mul_assoc]

def applyReflMat {n : ℕ} (C M : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = k then M i j - ∑ t : Fin n, C k t * M t j else M i j

private lemma reflSimpleN_mul_eq {n : ℕ} (C M : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    reflSimpleN C k * M = applyReflMat C M k := by
  ext i j
  simp only [reflSimpleN, Physics.E8.Basic.reflMat, applyReflMat, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, sub_mul]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ x : Fin n, (if i = x then (1 : ℤ) else 0) * M x j = M i j := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi; simp [Ne.symm hxi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- Coefficients `c_k` of `P_n(X) = X^n + X^(n-1) - ∑_{k=3}^{n-3} X^k + X + 1` (`k < n`). -/
def coeffP (n k : ℕ) : ℤ :=
  if k = n ∨ k = n - 1 ∨ k = 1 ∨ k = 0 then 1
  else if 3 ≤ k ∧ k ≤ n - 3 then -1
  else 0

noncomputable def P (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C (coeffP n k) * X ^ k

private lemma P_eq_add_sum (n : ℕ) (_hn : 1 ≤ n) :
    P n = X ^ n + ∑ k : Fin n, C (coeffP n k.1) * X ^ k.1 := by
  unfold P
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  have htop : coeffP n n = 1 := by simp [coeffP]
  rw [htop, map_one, one_mul, add_comm]

def compMat (n : ℕ) (c : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j.1 + 1 = n then -(c i.1)
    else if i.1 = j.1 + 1 then 1
    else 0

/-! ## §1 General companion matrix charpoly over ℤ[X] -/

private noncomputable def compL (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℤ) :=
  Matrix.of fun i k =>
    if i.1 = 0 then X ^ k.1
    else if i = k then 1 else 0

private lemma compL_upper (m : ℕ) : (compL m).BlockTriangular id := by
  intro i j hij
  simp only [id] at hij
  simp only [compL, Matrix.of_apply]
  have hi0 : i.1 ≠ 0 := by omega
  have hij2 : i ≠ j := fun h => by subst h; omega
  simp [hi0, hij2]

private lemma compL_det (m : ℕ) : (compL m).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (compL_upper m)]
  apply Finset.prod_eq_one
  intro i _
  simp only [compL, Matrix.of_apply]
  split_ifs with h
  · rw [h, pow_zero]
  · rfl

private lemma comp_mul_charmatrix (m : ℕ) (c : ℕ → ℤ) :
    ∀ i j : Fin (m + 1),
      (compL m * charmatrix (compMat (m + 1) c)) i j =
        if i.1 = 0 then
          if j.1 = m then X ^ (m + 1) + ∑ k : Fin (m + 1), C (c k.1) * X ^ k.1
          else 0
        else charmatrix (compMat (m + 1) c) i j := by
  intro i j
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte, Matrix.mul_apply, compL, Matrix.of_apply]
    by_cases hj : j.1 = m
    · simp only [hj, ↓reduceIte]
      have hterm : ∀ k : Fin (m + 1),
          X ^ k.1 * charmatrix (compMat (m + 1) c) k j =
            (if k.1 = m then X ^ (m + 1) else 0) + C (c k.1) * X ^ k.1 := by
        intro k
        simp only [charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          RingHom.mapMatrix_apply, Matrix.map_apply, compMat, Matrix.of_apply]
        by_cases hk : k.1 = m
        · have hkj : k = j := Fin.ext (by omega)
          subst hkj
          simp [hk]; ring
        · have hkj : k ≠ j := fun h => hk (by subst h; exact hj)
          simp [hk, hkj, hj]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsum : ∑ k : Fin (m + 1), (if k.1 = m then X ^ (m + 1) else (0 : Polynomial ℤ)) =
          X ^ (m + 1) := by
        rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
        · simp
        · intro k _ hk; have : k.1 ≠ m := fun h => hk (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
    · simp only [hj, ↓reduceIte]
      have hcol : ∀ k : Fin (m + 1),
          X ^ k.1 * charmatrix (compMat (m + 1) c) k j =
            if k = j then X ^ (j.1 + 1)
            else if k.1 = j.1 + 1 then -(X ^ (j.1 + 1))
            else 0 := by
        intro k
        simp only [charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          RingHom.mapMatrix_apply, Matrix.map_apply, compMat, Matrix.of_apply]
        have hj1 : j.1 + 1 ≠ m + 1 := by omega
        simp only [hj1, ↓reduceIte]
        by_cases hkj : k = j
        · subst hkj
          simp [pow_succ]
        · by_cases hsucc : k.1 = j.1 + 1
          · simp [hkj, hsucc]
          · simp [hkj, hsucc]
      simp_rw [hcol]
      have hj1_lt : j.1 + 1 < m + 1 := by omega
      let js : Fin (m + 1) := ⟨j.1 + 1, hj1_lt⟩
      have hne_j : j ≠ js := fun h => by have := congrArg Fin.val h; dsimp [js] at this; omega
      have hne_js : js ≠ j := Ne.symm hne_j
      rw [Finset.sum_eq_add j js hne_j]
      · simp [js, hne_js]
      · intro k _ ⟨hkj, hkjs⟩
        have hk2 : k.1 ≠ j.1 + 1 := fun h => hkjs (Fin.ext h)
        simp [hkj, hk2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hi, ↓reduceIte, Matrix.mul_apply, compL, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem charpoly_compMat (m : ℕ) (c : ℕ → ℤ) :
    (compMat (m + 1) c).charpoly =
      X ^ (m + 1) + ∑ k : Fin (m + 1), C (c k.1) * X ^ k.1 := by
  unfold Matrix.charpoly
  have hmul : (compL m * charmatrix (compMat (m + 1) c)).det =
      (charmatrix (compMat (m + 1) c)).det := by
    rw [Matrix.det_mul, compL_det, one_mul]
  rw [← hmul]
  let M := compL m * charmatrix (compMat (m + 1) c)
  rw [Matrix.det_succ_row_zero M]
  have h0 : ∀ j : Fin (m + 1), j ≠ Fin.last m → M 0 j = 0 := by
    intro j hj
    have hjv : j.1 ≠ m := fun h => hj (Fin.ext h)
    simpa [M] using (comp_mul_charmatrix m c 0 j).trans (by simp [hjv])
  rw [Finset.sum_eq_single (Fin.last m)]
  · have hm : M 0 (Fin.last m) = X ^ (m + 1) + ∑ k : Fin (m + 1), C (c k.1) * X ^ k.1 := by
      simpa [M] using comp_mul_charmatrix m c 0 (Fin.last m)
    have hlast_eq : ∀ k : Fin m, (Fin.last m).succAbove k = k.castSucc := fun k => by
      simp [Fin.succAbove, Fin.castSucc_lt_last]
    have hsub_upper : (M.submatrix Fin.succ (Fin.last m).succAbove).BlockTriangular id := by
      intro i j hij
      simp only [id] at hij
      simp only [Matrix.submatrix_apply, hlast_eq]
      have hsucc : M i.succ j.castSucc =
          charmatrix (compMat (m + 1) c) i.succ j.castSucc := by
        dsimp only [M]
        rw [comp_mul_charmatrix m c i.succ j.castSucc]
        simp
      rw [hsucc]
      simp only [charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, compMat, Matrix.of_apply]
      have hne1 : i.succ ≠ j.castSucc := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hij_ne : i.1 ≠ j.1 := by omega
      have hjne : j.1 ≠ m := Nat.ne_of_lt j.isLt
      simp [hne1, hij_ne, hjne]
    have hsub_det : (M.submatrix Fin.succ (Fin.last m).succAbove).det = (-1 : Polynomial ℤ) ^ m := by
      rw [Matrix.det_of_isUpperTriangular hsub_upper]
      have hdiag : ∀ i : Fin m,
          (M.submatrix Fin.succ (Fin.last m).succAbove) i i = (-1 : Polynomial ℤ) := by
        intro i
        simp only [Matrix.submatrix_apply, hlast_eq]
        have hsucc : M i.succ i.castSucc =
            charmatrix (compMat (m + 1) c) i.succ i.castSucc := by
          dsimp only [M]
          rw [comp_mul_charmatrix m c i.succ i.castSucc]
          simp
        rw [hsucc]
        simp only [charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          RingHom.mapMatrix_apply, Matrix.map_apply, compMat, Matrix.of_apply]
        have hne1 : i.succ ≠ i.castSucc := fun h => by
          have := congrArg Fin.val h; simp at this
        have hine : i.1 ≠ m := Nat.ne_of_lt i.isLt
        simp [hne1, hine]
      simp_rw [hdiag, Finset.prod_const, Finset.card_fin]
    rw [hm, hsub_det]
    simp only [Fin.val_last]
    have hpow : (-1 : Polynomial ℤ) ^ m * (-1 : Polynomial ℤ) ^ m = 1 := by
      rw [← mul_pow, show (-1 : Polynomial ℤ) * (-1) = 1 from by ring, one_pow]
    calc (-1 : Polynomial ℤ) ^ m * (X ^ (m + 1) + ∑ k : Fin (m + 1), C (c k.1) * X ^ k.1) *
          (-1 : Polynomial ℤ) ^ m
        = ((-1 : Polynomial ℤ) ^ m * (-1 : Polynomial ℤ) ^ m) *
            (X ^ (m + 1) + ∑ k : Fin (m + 1), C (c k.1) * X ^ k.1) := by ring
      _ = X ^ (m + 1) + ∑ k : Fin (m + 1), C (c k.1) * X ^ k.1 := by rw [hpow, one_mul]
  · intro j _ hj; rw [h0 j hj]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma charpoly_conj {n : ℕ} (T B Binv : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (c : ℕ → ℤ)
    (hn : n = m + 1)
    (h2 : Binv * B = 1) (h3 : T * B = B * compMat n c) :
    T.charpoly = X ^ n + ∑ k : Fin n, C (c k.1) * X ^ k.1 := by
  subst hn
  have hc : (compMat (m + 1) c).charpoly =
      X ^ (m + 1) + ∑ k : Fin (m + 1), C (c k.1) * X ^ k.1 := charpoly_compMat m c
  rw [← hc]
  let f : ℤ →+* Polynomial ℤ := C
  let PB := B.map f
  let PBinv := Binv.map f
  have hPB1 : PBinv * PB = 1 := by
    dsimp only [PBinv, PB]
    rw [← Matrix.map_mul, h2, Matrix.map_one] <;> simp [f]
  have hdet : PBinv.det * PB.det = 1 := by rw [← Matrix.det_mul, hPB1, Matrix.det_one]
  have hT : Binv * T * B = compMat (m + 1) c := by
    calc Binv * T * B = Binv * (T * B) := mul_assoc _ _ _
      _ = Binv * (B * compMat (m + 1) c) := by rw [h3]
      _ = (Binv * B) * compMat (m + 1) c := (mul_assoc _ _ _).symm
      _ = compMat (m + 1) c := by rw [h2, one_mul]
  have hPT : PBinv * T.map f * PB = (compMat (m + 1) c).map f := by
    dsimp only [PBinv, PB]
    rw [← Matrix.map_mul, ← Matrix.map_mul, hT]
  have hconj : PBinv * charmatrix T * PB = charmatrix (compMat (m + 1) c) := by
    simp only [charmatrix, RingHom.mapMatrix_apply, Matrix.mul_sub, Matrix.sub_mul]
    have hcomm : PBinv * scalar (Fin (m + 1)) X = scalar (Fin (m + 1)) X * PBinv := by
      apply Matrix.ext
      intro i j
      simp [scalar_apply, Matrix.diagonal_apply, Matrix.mul_apply, mul_comm]
    have hs : PBinv * scalar (Fin (m + 1)) X * PB = scalar (Fin (m + 1)) X := by
      rw [hcomm, Matrix.mul_assoc, hPB1, Matrix.mul_one]
    rw [hs]
    congr 1
  have hdet_eq : (charmatrix (compMat (m + 1) c)).det = (charmatrix T).det := by
    rw [← hconj, Matrix.det_mul, Matrix.det_mul]
    calc PBinv.det * (charmatrix T).det * PB.det
        = (PBinv.det * PB.det) * (charmatrix T).det := by ring
      _ = (charmatrix T).det := by rw [hdet, one_mul]
  exact hdet_eq.symm

/-! ## §2 Explicit turns and charpolys for n = 9..16 -/

-- n = 9, cyclic e_4
def T9 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1;
     -1, -1, 0, 1, 0, 0, 0, 0, 0]
def B9 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 1, 0, 0, 1, 0, 1, 1;
     0, 1, 0, 1, 0, 1, 1, 1, 1;
     0, 1, 1, 0, 1, 1, 1, 2, 1;
     1, 1, 1, 1, 1, 2, 2, 2, 2;
     0, 1, 1, 1, 1, 2, 1, 2, 2;
     0, 1, 1, 1, 1, 1, 1, 2, 2;
     0, 1, 1, 1, 0, 1, 1, 2, 1;
     0, 1, 1, 0, 0, 1, 1, 1, 1;
     0, 1, 0, 0, 0, 1, 0, 1, 0]
def B9inv : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, -1, -1, 1, -1, 1, 0, 0, 1;
     -1, -1, -1, 0, 0, 1, 0, 1, 1;
     -1, -2, -1, 0, 1, 0, 1, 1, 0;
     -1, -1, -1, 0, 1, 0, 1, 0, 0;
     -1, -1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 0, 0, 0;
     0, 1, 1, 0, 0, -1, 0, 0, -1;
     1, 1, 1, 0, -1, 0, 0, -1, 0;
     1, 1, 0, 0, -1, 1, -1, 0, 0]
-- n = 10, cyclic e_1
def T10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0]
def B10 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, -1, 0, 0, -1, 0, -1, -1, -1, -2;
     0, 0, -1, 0, -1, -1, -1, -2, -2, -2;
     0, -1, 0, -1, -1, -1, -2, -2, -3, -3;
     0, -1, -1, -1, -2, -2, -3, -4, -4, -5;
     0, -1, -1, -1, -2, -2, -3, -3, -4, -5;
     0, -1, -1, -1, -2, -2, -2, -3, -4, -4;
     0, -1, -1, -1, -2, -1, -2, -3, -3, -4;
     0, -1, -1, -1, -1, -1, -2, -2, -3, -3;
     0, -1, -1, 0, -1, -1, -1, -2, -2, -2;
     0, -1, 0, 0, -1, 0, -1, -1, -1, -1]
def B10inv : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 0, -1, 1, -1, 1, -1, 1, -1, 0;
     0, 1, 0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 1, 0, 0, 0, 0, -1, 0, 0;
     0, 1, 1, -1, 1, -1, 0, -1, 1, 0;
     0, 0, 1, 0, 0, -1, 0, 0, 1, -1;
     0, 1, 1, -1, 0, -1, 1, 0, 0, 0;
     0, 0, 1, -1, 0, 0, 1, -1, 1, -1;
     0, 0, 0, -1, 1, 0, 0, 0, 0, 0;
     0, -1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 1, -1, 1, -1, 1, -1, 1]
-- n = 11, cyclic e_2
def T11 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0]
def B11 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![0, 0, 0, -1, 0, -1, -1, -1, -2, -2, -3;
     1, -1, 0, -1, -1, -1, -2, -2, -3, -4, -4;
     0, 0, -1, -1, -1, -2, -2, -3, -4, -5, -6;
     0, -1, -1, -2, -2, -3, -4, -5, -7, -8, -10;
     0, -1, -1, -2, -2, -3, -4, -5, -6, -8, -9;
     0, -1, -1, -2, -2, -3, -4, -4, -6, -7, -9;
     0, -1, -1, -2, -2, -3, -3, -4, -5, -7, -8;
     0, -1, -1, -2, -2, -2, -3, -3, -5, -6, -7;
     0, -1, -1, -2, -1, -2, -2, -3, -4, -5, -6;
     0, -1, -1, -1, -1, -1, -2, -2, -3, -4, -4;
     0, -1, 0, -1, 0, -1, -1, -1, -2, -2, -2]
def B11inv : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 1, 1, -1, 0, 1, -1, 0, 1, -1, 0;
     0, 0, 1, -1, 1, 0, -1, 1, 0, -1, 0;
     1, 0, -1, 1, 0, -1, 1, 0, -1, 0, 0;
     0, 0, 0, 1, -1, 0, 1, -1, -1, 1, 0;
     1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0;
     1, 0, -1, 1, 0, -1, 0, 0, 0, 1, -1;
     0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0;
     1, 0, 0, 0, -1, 0, 1, 0, -1, 1, 0;
     1, 0, -1, 0, 0, 0, 1, -1, 0, 1, -1;
     -1, 0, 0, 0, 0, 1, -1, 0, 1, -1, 0;
     -1, 0, 1, -1, 1, 0, -1, 1, 0, -1, 1]
-- n = 12, cyclic e_1
def T12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
def B12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, -1, 0, 0, -1, 0, -1, -1, -1, -2, -2, -3;
     0, 0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -4;
     0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5, -6;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -8, -10;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -6, -8, -10;
     0, -1, -1, -1, -2, -2, -3, -4, -4, -6, -8, -9;
     0, -1, -1, -1, -2, -2, -3, -3, -4, -6, -7, -9;
     0, -1, -1, -1, -2, -2, -2, -3, -4, -5, -7, -8;
     0, -1, -1, -1, -2, -1, -2, -3, -3, -5, -6, -7;
     0, -1, -1, -1, -1, -1, -2, -2, -3, -4, -5, -6;
     0, -1, -1, 0, -1, -1, -1, -2, -2, -3, -4, -4;
     0, -1, 0, 0, -1, 0, -1, -1, -1, -2, -2, -2]
def B12inv : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0;
     0, 1, 1, -1, 1, -1, 1, -1, 0, -1, 1, 0;
     0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, -1;
     0, 1, 1, -1, 1, -1, 0, -1, 1, 0, 0, 0;
     0, 0, 1, 0, 0, -1, 0, 0, 1, -1, 1, -1;
     0, 1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 1, -1, 0, 0, 1, -1, 1, -1, 1, -1;
     0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
-- n = 13, cyclic e_2
def T13 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def B13 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![0, 0, 0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5;
     1, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -8;
     0, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -11;
     0, -1, -1, -2, -2, -3, -4, -5, -7, -9, -12, -15, -19;
     0, -1, -1, -2, -2, -3, -4, -5, -7, -9, -11, -15, -18;
     0, -1, -1, -2, -2, -3, -4, -5, -7, -8, -11, -14, -18;
     0, -1, -1, -2, -2, -3, -4, -5, -6, -8, -10, -14, -17;
     0, -1, -1, -2, -2, -3, -4, -4, -6, -7, -10, -13, -16;
     0, -1, -1, -2, -2, -3, -3, -4, -5, -7, -9, -12, -15;
     0, -1, -1, -2, -2, -2, -3, -3, -5, -6, -8, -11, -13;
     0, -1, -1, -2, -1, -2, -2, -3, -4, -5, -7, -9, -11;
     0, -1, -1, -1, -1, -1, -2, -2, -3, -4, -5, -7, -8;
     0, -1, 0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -4]
def B13inv : Matrix (Fin 13) (Fin 13) ℤ :=
  !![0, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1;
     0, 0, 0, 0, 1, -1, 0, 1, -1, 0, 1, -1, -1;
     0, 0, 0, 1, -1, 0, 1, -1, 0, 1, -1, -1, 1;
     0, 0, 1, 0, -1, 1, 0, -1, 1, 0, -2, 1, 1;
     1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0;
     0, 0, 0, 1, -1, 0, 1, -1, -1, 1, 0, 0, 0;
     0, 0, 1, 0, -1, 1, 0, -2, 1, 1, -1, 0, 1;
     1, 0, 0, 0, 0, 0, -1, 0, 1, 0, -1, 1, 0;
     0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, -2, 1, 1, -1, 0, 1, -1, 0, 1;
     1, 0, 0, -1, 0, 1, 0, -1, 1, 0, -1, 1, 0;
     0, 0, -1, 0, 1, 0, -1, 1, 0, -1, 1, 0, -1;
     -1, 0, 0, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0]
-- n = 14, cyclic e_1
def T14 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def B14 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![1, -1, 0, 0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5;
     0, 0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -8;
     0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -11;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -12, -15, -19;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -11, -15, -19;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -8, -11, -15, -18;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -6, -8, -11, -14, -18;
     0, -1, -1, -1, -2, -2, -3, -4, -4, -6, -8, -10, -14, -17;
     0, -1, -1, -1, -2, -2, -3, -3, -4, -6, -7, -10, -13, -16;
     0, -1, -1, -1, -2, -2, -2, -3, -4, -5, -7, -9, -12, -15;
     0, -1, -1, -1, -2, -1, -2, -3, -3, -5, -6, -8, -11, -13;
     0, -1, -1, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -11;
     0, -1, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -8;
     0, -1, 0, 0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -4]
def B14inv : Matrix (Fin 14) (Fin 14) ℤ :=
  !![1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
     0, 1, 1, -1, 1, -1, 1, -1, 1, -1, 0, -1, 1, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, -1;
     0, 1, 1, -1, 1, -1, 1, -1, 0, -1, 1, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 1, -1;
     0, 1, 1, -1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, -1, 0, 0, 1, -1, 1, -1, 1, -1;
     0, 1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, -1, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1;
     0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
-- n = 15, cyclic e_4
def T15 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def B15 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 5;
     0, 1, 0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 8;
     0, 1, 1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 11;
     1, 1, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 15, 19;
     0, 1, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 11, 15, 19;
     0, 1, 1, 1, 1, 2, 2, 3, 4, 5, 7, 8, 11, 15, 19;
     0, 1, 1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 11, 15, 18;
     0, 1, 1, 1, 1, 2, 2, 3, 4, 4, 6, 8, 11, 14, 18;
     0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 6, 8, 10, 14, 17;
     0, 1, 1, 1, 1, 2, 2, 2, 3, 4, 6, 7, 10, 13, 16;
     0, 1, 1, 1, 1, 2, 1, 2, 3, 4, 5, 7, 9, 12, 15;
     0, 1, 1, 1, 1, 1, 1, 2, 3, 3, 5, 6, 8, 11, 13;
     0, 1, 1, 1, 0, 1, 1, 2, 2, 3, 4, 5, 7, 9, 11;
     0, 1, 1, 0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 8;
     0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 4]
def B15inv : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-3, -5, -4, 1, -1, 1, 0, 0, 1, 0, 1, 1, 1, 2, 2;
     -7, -11, -8, 0, 0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 5;
     -8, -15, -11, 0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 6;
     -8, -14, -11, 0, 1, 0, 1, 1, 1, 2, 2, 3, 4, 4, 6;
     -8, -14, -10, 0, 1, 0, 1, 1, 1, 2, 2, 3, 3, 4, 6;
     -7, -13, -10, 0, 1, 0, 1, 1, 1, 2, 2, 2, 3, 4, 6;
     -7, -12, -9, 0, 1, 0, 1, 1, 1, 2, 1, 2, 3, 4, 5;
     -6, -11, -8, 0, 1, 0, 1, 1, 1, 1, 1, 2, 3, 3, 5;
     -5, -9, -7, 0, 1, 0, 1, 1, 0, 1, 1, 2, 2, 3, 4;
     -4, -7, -5, 0, 1, 0, 1, 0, 0, 1, 1, 1, 2, 2, 3;
     -2, -4, -3, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 2;
     0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     3, 5, 4, 0, 0, -1, 0, 0, -1, 0, -1, -1, -1, -2, -2;
     4, 7, 5, 0, -1, 0, 0, -1, 0, -1, -1, -1, -2, -2, -3;
     2, 4, 3, 0, -1, 1, -1, 0, 0, -1, 0, -1, -1, -1, -2]
-- n = 16, cyclic e_1
def T16 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def B16 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![1, -1, 0, 0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9;
     0, 0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -12, -15;
     0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -12, -16, -20;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -12, -16, -21, -27, -35;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -12, -16, -20, -27, -35;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -12, -15, -20, -27, -34;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -11, -15, -20, -26, -34;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -8, -11, -15, -19, -26, -33;
     0, -1, -1, -1, -2, -2, -3, -4, -5, -6, -8, -11, -14, -19, -25, -32;
     0, -1, -1, -1, -2, -2, -3, -4, -4, -6, -8, -10, -14, -18, -24, -31;
     0, -1, -1, -1, -2, -2, -3, -3, -4, -6, -7, -10, -13, -17, -23, -29;
     0, -1, -1, -1, -2, -2, -2, -3, -4, -5, -7, -9, -12, -16, -21, -27;
     0, -1, -1, -1, -2, -1, -2, -3, -3, -5, -6, -8, -11, -14, -19, -24;
     0, -1, -1, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -12, -16, -20;
     0, -1, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -9, -12, -15;
     0, -1, 0, 0, -1, 0, -1, -1, -1, -2, -2, -3, -4, -5, -7, -8]
def B16inv : Matrix (Fin 16) (Fin 16) ℤ :=
  !![1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
     0, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, -1, 1, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, -1;
     0, 1, 1, -1, 1, -1, 1, -1, 1, -1, 0, -1, 1, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, -1, 1, -1;
     0, 1, 1, -1, 1, -1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 1, -1, 1, -1;
     0, 1, 1, -1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, -1, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1;
     0, 1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, -1, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1;
     0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]


theorem T9_charpoly : T9.charpoly = P 9 := by
  rw [P_eq_add_sum 9 (by decide)]
  exact charpoly_conj T9 B9 B9inv 8 (coeffP 9) rfl (by decide +kernel) (by decide +kernel)

theorem T10_charpoly : T10.charpoly = P 10 := by
  rw [P_eq_add_sum 10 (by decide)]
  exact charpoly_conj T10 B10 B10inv 9 (coeffP 10) rfl (by decide +kernel) (by decide +kernel)

theorem T11_charpoly : T11.charpoly = P 11 := by
  rw [P_eq_add_sum 11 (by decide)]
  exact charpoly_conj T11 B11 B11inv 10 (coeffP 11) rfl (by decide +kernel) (by decide +kernel)

theorem T12_charpoly : T12.charpoly = P 12 := by
  rw [P_eq_add_sum 12 (by decide)]
  exact charpoly_conj T12 B12 B12inv 11 (coeffP 12) rfl (by decide +kernel) (by decide +kernel)

theorem T13_charpoly : T13.charpoly = P 13 := by
  rw [P_eq_add_sum 13 (by decide)]
  exact charpoly_conj T13 B13 B13inv 12 (coeffP 13) rfl (by decide +kernel) (by decide +kernel)

theorem T14_charpoly : T14.charpoly = P 14 := by
  rw [P_eq_add_sum 14 (by decide)]
  exact charpoly_conj T14 B14 B14inv 13 (coeffP 14) rfl (by decide +kernel) (by decide +kernel)

theorem T15_charpoly : T15.charpoly = P 15 := by
  rw [P_eq_add_sum 15 (by decide)]
  exact charpoly_conj T15 B15 B15inv 14 (coeffP 15) rfl (by decide +kernel) (by decide +kernel)

theorem T16_charpoly : T16.charpoly = P 16 := by
  rw [P_eq_add_sum 16 (by decide)]
  exact charpoly_conj T16 B16 B16inv 15 (coeffP 16) rfl (by decide +kernel) (by decide +kernel)

private def w9_1 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w9_1_eq : wordMat (cartanMat 9) [0] = w9_1 := by
  simp only [wordMat]; rw [one_mul]; decide +kernel
private def w9_2 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w9_2_eq : wordMat (cartanMat 9) [0, 1] = w9_2 := by
  rw [show ([0, 1] : List (Fin 9)) = [0] ++ [1] from rfl,
      wordMat_append, w9_1_eq, show wordMat (cartanMat 9) [1] = reflSimpleN (cartanMat 9) 1 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w9_3 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w9_3_eq : wordMat (cartanMat 9) [0, 1, 2] = w9_3 := by
  rw [show ([0, 1, 2] : List (Fin 9)) = [0, 1] ++ [2] from rfl,
      wordMat_append, w9_2_eq, show wordMat (cartanMat 9) [2] = reflSimpleN (cartanMat 9) 2 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w9_4 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w9_4_eq : wordMat (cartanMat 9) [0, 1, 2, 3] = w9_4 := by
  rw [show ([0, 1, 2, 3] : List (Fin 9)) = [0, 1, 2] ++ [3] from rfl,
      wordMat_append, w9_3_eq, show wordMat (cartanMat 9) [3] = reflSimpleN (cartanMat 9) 3 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w9_5 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w9_5_eq : wordMat (cartanMat 9) [0, 1, 2, 3, 4] = w9_5 := by
  rw [show ([0, 1, 2, 3, 4] : List (Fin 9)) = [0, 1, 2, 3] ++ [4] from rfl,
      wordMat_append, w9_4_eq, show wordMat (cartanMat 9) [4] = reflSimpleN (cartanMat 9) 4 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w9_6 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w9_6_eq : wordMat (cartanMat 9) [0, 1, 2, 3, 4, 5] = w9_6 := by
  rw [show ([0, 1, 2, 3, 4, 5] : List (Fin 9)) = [0, 1, 2, 3, 4] ++ [5] from rfl,
      wordMat_append, w9_5_eq, show wordMat (cartanMat 9) [5] = reflSimpleN (cartanMat 9) 5 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w9_7 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w9_7_eq : wordMat (cartanMat 9) [0, 1, 2, 3, 4, 5, 6] = w9_7 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)) = [0, 1, 2, 3, 4, 5] ++ [6] from rfl,
      wordMat_append, w9_6_eq, show wordMat (cartanMat 9) [6] = reflSimpleN (cartanMat 9) 6 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w9_8 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w9_8_eq : wordMat (cartanMat 9) [0, 1, 2, 3, 4, 5, 6, 7] = w9_8 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 9)) = [0, 1, 2, 3, 4, 5, 6] ++ [7] from rfl,
      wordMat_append, w9_7_eq, show wordMat (cartanMat 9) [7] = reflSimpleN (cartanMat 9) 7 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
theorem T9_eq_word : wordMat (cartanMat 9) [0, 1, 2, 3, 4, 5, 6, 7, 8] = T9 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)) = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8] from rfl,
      wordMat_append, w9_8_eq, show wordMat (cartanMat 9) [8] = reflSimpleN (cartanMat 9) 8 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w10_1 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w10_1_eq : wordMat (cartanMat 10) [0] = w10_1 := by
  simp only [wordMat]; rw [one_mul]; decide +kernel
private def w10_2 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w10_2_eq : wordMat (cartanMat 10) [0, 1] = w10_2 := by
  rw [show ([0, 1] : List (Fin 10)) = [0] ++ [1] from rfl,
      wordMat_append, w10_1_eq, show wordMat (cartanMat 10) [1] = reflSimpleN (cartanMat 10) 1 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w10_3 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w10_3_eq : wordMat (cartanMat 10) [0, 1, 2] = w10_3 := by
  rw [show ([0, 1, 2] : List (Fin 10)) = [0, 1] ++ [2] from rfl,
      wordMat_append, w10_2_eq, show wordMat (cartanMat 10) [2] = reflSimpleN (cartanMat 10) 2 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w10_4 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w10_4_eq : wordMat (cartanMat 10) [0, 1, 2, 3] = w10_4 := by
  rw [show ([0, 1, 2, 3] : List (Fin 10)) = [0, 1, 2] ++ [3] from rfl,
      wordMat_append, w10_3_eq, show wordMat (cartanMat 10) [3] = reflSimpleN (cartanMat 10) 3 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w10_5 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w10_5_eq : wordMat (cartanMat 10) [0, 1, 2, 3, 4] = w10_5 := by
  rw [show ([0, 1, 2, 3, 4] : List (Fin 10)) = [0, 1, 2, 3] ++ [4] from rfl,
      wordMat_append, w10_4_eq, show wordMat (cartanMat 10) [4] = reflSimpleN (cartanMat 10) 4 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w10_6 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w10_6_eq : wordMat (cartanMat 10) [0, 1, 2, 3, 4, 5] = w10_6 := by
  rw [show ([0, 1, 2, 3, 4, 5] : List (Fin 10)) = [0, 1, 2, 3, 4] ++ [5] from rfl,
      wordMat_append, w10_5_eq, show wordMat (cartanMat 10) [5] = reflSimpleN (cartanMat 10) 5 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w10_7 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w10_7_eq : wordMat (cartanMat 10) [0, 1, 2, 3, 4, 5, 6] = w10_7 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6] : List (Fin 10)) = [0, 1, 2, 3, 4, 5] ++ [6] from rfl,
      wordMat_append, w10_6_eq, show wordMat (cartanMat 10) [6] = reflSimpleN (cartanMat 10) 6 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w10_8 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w10_8_eq : wordMat (cartanMat 10) [0, 1, 2, 3, 4, 5, 6, 7] = w10_8 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6] ++ [7] from rfl,
      wordMat_append, w10_7_eq, show wordMat (cartanMat 10) [7] = reflSimpleN (cartanMat 10) 7 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w10_9 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w10_9_eq : wordMat (cartanMat 10) [0, 1, 2, 3, 4, 5, 6, 7, 8] = w10_9 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8] from rfl,
      wordMat_append, w10_8_eq, show wordMat (cartanMat 10) [8] = reflSimpleN (cartanMat 10) 8 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
theorem T10_eq_word : wordMat (cartanMat 10) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = T10 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ [9] from rfl,
      wordMat_append, w10_9_eq, show wordMat (cartanMat 10) [9] = reflSimpleN (cartanMat 10) 9 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w11_1 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w11_1_eq : wordMat (cartanMat 11) [0] = w11_1 := by
  simp only [wordMat]; rw [one_mul]; decide +kernel
private def w11_2 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w11_2_eq : wordMat (cartanMat 11) [0, 1] = w11_2 := by
  rw [show ([0, 1] : List (Fin 11)) = [0] ++ [1] from rfl,
      wordMat_append, w11_1_eq, show wordMat (cartanMat 11) [1] = reflSimpleN (cartanMat 11) 1 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w11_3 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w11_3_eq : wordMat (cartanMat 11) [0, 1, 2] = w11_3 := by
  rw [show ([0, 1, 2] : List (Fin 11)) = [0, 1] ++ [2] from rfl,
      wordMat_append, w11_2_eq, show wordMat (cartanMat 11) [2] = reflSimpleN (cartanMat 11) 2 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w11_4 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w11_4_eq : wordMat (cartanMat 11) [0, 1, 2, 3] = w11_4 := by
  rw [show ([0, 1, 2, 3] : List (Fin 11)) = [0, 1, 2] ++ [3] from rfl,
      wordMat_append, w11_3_eq, show wordMat (cartanMat 11) [3] = reflSimpleN (cartanMat 11) 3 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w11_5 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w11_5_eq : wordMat (cartanMat 11) [0, 1, 2, 3, 4] = w11_5 := by
  rw [show ([0, 1, 2, 3, 4] : List (Fin 11)) = [0, 1, 2, 3] ++ [4] from rfl,
      wordMat_append, w11_4_eq, show wordMat (cartanMat 11) [4] = reflSimpleN (cartanMat 11) 4 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w11_6 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w11_6_eq : wordMat (cartanMat 11) [0, 1, 2, 3, 4, 5] = w11_6 := by
  rw [show ([0, 1, 2, 3, 4, 5] : List (Fin 11)) = [0, 1, 2, 3, 4] ++ [5] from rfl,
      wordMat_append, w11_5_eq, show wordMat (cartanMat 11) [5] = reflSimpleN (cartanMat 11) 5 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w11_7 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w11_7_eq : wordMat (cartanMat 11) [0, 1, 2, 3, 4, 5, 6] = w11_7 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6] : List (Fin 11)) = [0, 1, 2, 3, 4, 5] ++ [6] from rfl,
      wordMat_append, w11_6_eq, show wordMat (cartanMat 11) [6] = reflSimpleN (cartanMat 11) 6 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w11_8 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w11_8_eq : wordMat (cartanMat 11) [0, 1, 2, 3, 4, 5, 6, 7] = w11_8 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 11)) = [0, 1, 2, 3, 4, 5, 6] ++ [7] from rfl,
      wordMat_append, w11_7_eq, show wordMat (cartanMat 11) [7] = reflSimpleN (cartanMat 11) 7 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w11_9 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w11_9_eq : wordMat (cartanMat 11) [0, 1, 2, 3, 4, 5, 6, 7, 8] = w11_9 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 11)) = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8] from rfl,
      wordMat_append, w11_8_eq, show wordMat (cartanMat 11) [8] = reflSimpleN (cartanMat 11) 8 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w11_10 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w11_10_eq : wordMat (cartanMat 11) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = w11_10 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 11)) = [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ [9] from rfl,
      wordMat_append, w11_9_eq, show wordMat (cartanMat 11) [9] = reflSimpleN (cartanMat 11) 9 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
theorem T11_eq_word : wordMat (cartanMat 11) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] = T11 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ [10] from rfl,
      wordMat_append, w11_10_eq, show wordMat (cartanMat 11) [10] = reflSimpleN (cartanMat 11) 10 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w12_1 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w12_1_eq : wordMat (cartanMat 12) [0] = w12_1 := by
  simp only [wordMat]; rw [one_mul]; decide +kernel
private def w12_2 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w12_2_eq : wordMat (cartanMat 12) [0, 1] = w12_2 := by
  rw [show ([0, 1] : List (Fin 12)) = [0] ++ [1] from rfl,
      wordMat_append, w12_1_eq, show wordMat (cartanMat 12) [1] = reflSimpleN (cartanMat 12) 1 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w12_3 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w12_3_eq : wordMat (cartanMat 12) [0, 1, 2] = w12_3 := by
  rw [show ([0, 1, 2] : List (Fin 12)) = [0, 1] ++ [2] from rfl,
      wordMat_append, w12_2_eq, show wordMat (cartanMat 12) [2] = reflSimpleN (cartanMat 12) 2 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w12_4 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w12_4_eq : wordMat (cartanMat 12) [0, 1, 2, 3] = w12_4 := by
  rw [show ([0, 1, 2, 3] : List (Fin 12)) = [0, 1, 2] ++ [3] from rfl,
      wordMat_append, w12_3_eq, show wordMat (cartanMat 12) [3] = reflSimpleN (cartanMat 12) 3 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w12_5 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w12_5_eq : wordMat (cartanMat 12) [0, 1, 2, 3, 4] = w12_5 := by
  rw [show ([0, 1, 2, 3, 4] : List (Fin 12)) = [0, 1, 2, 3] ++ [4] from rfl,
      wordMat_append, w12_4_eq, show wordMat (cartanMat 12) [4] = reflSimpleN (cartanMat 12) 4 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w12_6 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w12_6_eq : wordMat (cartanMat 12) [0, 1, 2, 3, 4, 5] = w12_6 := by
  rw [show ([0, 1, 2, 3, 4, 5] : List (Fin 12)) = [0, 1, 2, 3, 4] ++ [5] from rfl,
      wordMat_append, w12_5_eq, show wordMat (cartanMat 12) [5] = reflSimpleN (cartanMat 12) 5 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w12_7 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w12_7_eq : wordMat (cartanMat 12) [0, 1, 2, 3, 4, 5, 6] = w12_7 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6] : List (Fin 12)) = [0, 1, 2, 3, 4, 5] ++ [6] from rfl,
      wordMat_append, w12_6_eq, show wordMat (cartanMat 12) [6] = reflSimpleN (cartanMat 12) 6 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w12_8 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w12_8_eq : wordMat (cartanMat 12) [0, 1, 2, 3, 4, 5, 6, 7] = w12_8 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 12)) = [0, 1, 2, 3, 4, 5, 6] ++ [7] from rfl,
      wordMat_append, w12_7_eq, show wordMat (cartanMat 12) [7] = reflSimpleN (cartanMat 12) 7 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w12_9 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w12_9_eq : wordMat (cartanMat 12) [0, 1, 2, 3, 4, 5, 6, 7, 8] = w12_9 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 12)) = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8] from rfl,
      wordMat_append, w12_8_eq, show wordMat (cartanMat 12) [8] = reflSimpleN (cartanMat 12) 8 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w12_10 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w12_10_eq : wordMat (cartanMat 12) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = w12_10 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 12)) = [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ [9] from rfl,
      wordMat_append, w12_9_eq, show wordMat (cartanMat 12) [9] = reflSimpleN (cartanMat 12) 9 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w12_11 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w12_11_eq : wordMat (cartanMat 12) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] = w12_11 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 12)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ [10] from rfl,
      wordMat_append, w12_10_eq, show wordMat (cartanMat 12) [10] = reflSimpleN (cartanMat 12) 10 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
theorem T12_eq_word : wordMat (cartanMat 12) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] = T12 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ++ [11] from rfl,
      wordMat_append, w12_11_eq, show wordMat (cartanMat 12) [11] = reflSimpleN (cartanMat 12) 11 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w13_1 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_1_eq : wordMat (cartanMat 13) [0] = w13_1 := by
  simp only [wordMat]; rw [one_mul]; decide +kernel
private def w13_2 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_2_eq : wordMat (cartanMat 13) [0, 1] = w13_2 := by
  rw [show ([0, 1] : List (Fin 13)) = [0] ++ [1] from rfl,
      wordMat_append, w13_1_eq, show wordMat (cartanMat 13) [1] = reflSimpleN (cartanMat 13) 1 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w13_3 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_3_eq : wordMat (cartanMat 13) [0, 1, 2] = w13_3 := by
  rw [show ([0, 1, 2] : List (Fin 13)) = [0, 1] ++ [2] from rfl,
      wordMat_append, w13_2_eq, show wordMat (cartanMat 13) [2] = reflSimpleN (cartanMat 13) 2 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w13_4 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_4_eq : wordMat (cartanMat 13) [0, 1, 2, 3] = w13_4 := by
  rw [show ([0, 1, 2, 3] : List (Fin 13)) = [0, 1, 2] ++ [3] from rfl,
      wordMat_append, w13_3_eq, show wordMat (cartanMat 13) [3] = reflSimpleN (cartanMat 13) 3 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w13_5 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_5_eq : wordMat (cartanMat 13) [0, 1, 2, 3, 4] = w13_5 := by
  rw [show ([0, 1, 2, 3, 4] : List (Fin 13)) = [0, 1, 2, 3] ++ [4] from rfl,
      wordMat_append, w13_4_eq, show wordMat (cartanMat 13) [4] = reflSimpleN (cartanMat 13) 4 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w13_6 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_6_eq : wordMat (cartanMat 13) [0, 1, 2, 3, 4, 5] = w13_6 := by
  rw [show ([0, 1, 2, 3, 4, 5] : List (Fin 13)) = [0, 1, 2, 3, 4] ++ [5] from rfl,
      wordMat_append, w13_5_eq, show wordMat (cartanMat 13) [5] = reflSimpleN (cartanMat 13) 5 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w13_7 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_7_eq : wordMat (cartanMat 13) [0, 1, 2, 3, 4, 5, 6] = w13_7 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6] : List (Fin 13)) = [0, 1, 2, 3, 4, 5] ++ [6] from rfl,
      wordMat_append, w13_6_eq, show wordMat (cartanMat 13) [6] = reflSimpleN (cartanMat 13) 6 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w13_8 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_8_eq : wordMat (cartanMat 13) [0, 1, 2, 3, 4, 5, 6, 7] = w13_8 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 13)) = [0, 1, 2, 3, 4, 5, 6] ++ [7] from rfl,
      wordMat_append, w13_7_eq, show wordMat (cartanMat 13) [7] = reflSimpleN (cartanMat 13) 7 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w13_9 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_9_eq : wordMat (cartanMat 13) [0, 1, 2, 3, 4, 5, 6, 7, 8] = w13_9 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 13)) = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8] from rfl,
      wordMat_append, w13_8_eq, show wordMat (cartanMat 13) [8] = reflSimpleN (cartanMat 13) 8 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w13_10 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_10_eq : wordMat (cartanMat 13) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = w13_10 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 13)) = [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ [9] from rfl,
      wordMat_append, w13_9_eq, show wordMat (cartanMat 13) [9] = reflSimpleN (cartanMat 13) 9 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w13_11 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_11_eq : wordMat (cartanMat 13) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] = w13_11 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 13)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ [10] from rfl,
      wordMat_append, w13_10_eq, show wordMat (cartanMat 13) [10] = reflSimpleN (cartanMat 13) 10 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w13_12 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w13_12_eq : wordMat (cartanMat 13) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] = w13_12 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 13)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ++ [11] from rfl,
      wordMat_append, w13_11_eq, show wordMat (cartanMat 13) [11] = reflSimpleN (cartanMat 13) 11 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
theorem T13_eq_word : wordMat (cartanMat 13) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] = T13 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List (Fin 13)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] ++ [12] from rfl,
      wordMat_append, w13_12_eq, show wordMat (cartanMat 13) [12] = reflSimpleN (cartanMat 13) 12 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_1 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_1_eq : wordMat (cartanMat 14) [0] = w14_1 := by
  simp only [wordMat]; rw [one_mul]; decide +kernel
private def w14_2 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_2_eq : wordMat (cartanMat 14) [0, 1] = w14_2 := by
  rw [show ([0, 1] : List (Fin 14)) = [0] ++ [1] from rfl,
      wordMat_append, w14_1_eq, show wordMat (cartanMat 14) [1] = reflSimpleN (cartanMat 14) 1 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_3 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_3_eq : wordMat (cartanMat 14) [0, 1, 2] = w14_3 := by
  rw [show ([0, 1, 2] : List (Fin 14)) = [0, 1] ++ [2] from rfl,
      wordMat_append, w14_2_eq, show wordMat (cartanMat 14) [2] = reflSimpleN (cartanMat 14) 2 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_4 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_4_eq : wordMat (cartanMat 14) [0, 1, 2, 3] = w14_4 := by
  rw [show ([0, 1, 2, 3] : List (Fin 14)) = [0, 1, 2] ++ [3] from rfl,
      wordMat_append, w14_3_eq, show wordMat (cartanMat 14) [3] = reflSimpleN (cartanMat 14) 3 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_5 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_5_eq : wordMat (cartanMat 14) [0, 1, 2, 3, 4] = w14_5 := by
  rw [show ([0, 1, 2, 3, 4] : List (Fin 14)) = [0, 1, 2, 3] ++ [4] from rfl,
      wordMat_append, w14_4_eq, show wordMat (cartanMat 14) [4] = reflSimpleN (cartanMat 14) 4 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_6 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_6_eq : wordMat (cartanMat 14) [0, 1, 2, 3, 4, 5] = w14_6 := by
  rw [show ([0, 1, 2, 3, 4, 5] : List (Fin 14)) = [0, 1, 2, 3, 4] ++ [5] from rfl,
      wordMat_append, w14_5_eq, show wordMat (cartanMat 14) [5] = reflSimpleN (cartanMat 14) 5 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_7 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_7_eq : wordMat (cartanMat 14) [0, 1, 2, 3, 4, 5, 6] = w14_7 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6] : List (Fin 14)) = [0, 1, 2, 3, 4, 5] ++ [6] from rfl,
      wordMat_append, w14_6_eq, show wordMat (cartanMat 14) [6] = reflSimpleN (cartanMat 14) 6 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_8 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_8_eq : wordMat (cartanMat 14) [0, 1, 2, 3, 4, 5, 6, 7] = w14_8 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 14)) = [0, 1, 2, 3, 4, 5, 6] ++ [7] from rfl,
      wordMat_append, w14_7_eq, show wordMat (cartanMat 14) [7] = reflSimpleN (cartanMat 14) 7 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_9 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_9_eq : wordMat (cartanMat 14) [0, 1, 2, 3, 4, 5, 6, 7, 8] = w14_9 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 14)) = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8] from rfl,
      wordMat_append, w14_8_eq, show wordMat (cartanMat 14) [8] = reflSimpleN (cartanMat 14) 8 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_10 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_10_eq : wordMat (cartanMat 14) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = w14_10 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 14)) = [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ [9] from rfl,
      wordMat_append, w14_9_eq, show wordMat (cartanMat 14) [9] = reflSimpleN (cartanMat 14) 9 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_11 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_11_eq : wordMat (cartanMat 14) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] = w14_11 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 14)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ [10] from rfl,
      wordMat_append, w14_10_eq, show wordMat (cartanMat 14) [10] = reflSimpleN (cartanMat 14) 10 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_12 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_12_eq : wordMat (cartanMat 14) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] = w14_12 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 14)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ++ [11] from rfl,
      wordMat_append, w14_11_eq, show wordMat (cartanMat 14) [11] = reflSimpleN (cartanMat 14) 11 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w14_13 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w14_13_eq : wordMat (cartanMat 14) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] = w14_13 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List (Fin 14)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] ++ [12] from rfl,
      wordMat_append, w14_12_eq, show wordMat (cartanMat 14) [12] = reflSimpleN (cartanMat 14) 12 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
theorem T14_eq_word : wordMat (cartanMat 14) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] = T14 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List (Fin 14)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] ++ [13] from rfl,
      wordMat_append, w14_13_eq, show wordMat (cartanMat 14) [13] = reflSimpleN (cartanMat 14) 13 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_1 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_1_eq : wordMat (cartanMat 15) [0] = w15_1 := by
  simp only [wordMat]; rw [one_mul]; decide +kernel
private def w15_2 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_2_eq : wordMat (cartanMat 15) [0, 1] = w15_2 := by
  rw [show ([0, 1] : List (Fin 15)) = [0] ++ [1] from rfl,
      wordMat_append, w15_1_eq, show wordMat (cartanMat 15) [1] = reflSimpleN (cartanMat 15) 1 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_3 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_3_eq : wordMat (cartanMat 15) [0, 1, 2] = w15_3 := by
  rw [show ([0, 1, 2] : List (Fin 15)) = [0, 1] ++ [2] from rfl,
      wordMat_append, w15_2_eq, show wordMat (cartanMat 15) [2] = reflSimpleN (cartanMat 15) 2 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_4 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_4_eq : wordMat (cartanMat 15) [0, 1, 2, 3] = w15_4 := by
  rw [show ([0, 1, 2, 3] : List (Fin 15)) = [0, 1, 2] ++ [3] from rfl,
      wordMat_append, w15_3_eq, show wordMat (cartanMat 15) [3] = reflSimpleN (cartanMat 15) 3 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_5 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_5_eq : wordMat (cartanMat 15) [0, 1, 2, 3, 4] = w15_5 := by
  rw [show ([0, 1, 2, 3, 4] : List (Fin 15)) = [0, 1, 2, 3] ++ [4] from rfl,
      wordMat_append, w15_4_eq, show wordMat (cartanMat 15) [4] = reflSimpleN (cartanMat 15) 4 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_6 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_6_eq : wordMat (cartanMat 15) [0, 1, 2, 3, 4, 5] = w15_6 := by
  rw [show ([0, 1, 2, 3, 4, 5] : List (Fin 15)) = [0, 1, 2, 3, 4] ++ [5] from rfl,
      wordMat_append, w15_5_eq, show wordMat (cartanMat 15) [5] = reflSimpleN (cartanMat 15) 5 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_7 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_7_eq : wordMat (cartanMat 15) [0, 1, 2, 3, 4, 5, 6] = w15_7 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6] : List (Fin 15)) = [0, 1, 2, 3, 4, 5] ++ [6] from rfl,
      wordMat_append, w15_6_eq, show wordMat (cartanMat 15) [6] = reflSimpleN (cartanMat 15) 6 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_8 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_8_eq : wordMat (cartanMat 15) [0, 1, 2, 3, 4, 5, 6, 7] = w15_8 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 15)) = [0, 1, 2, 3, 4, 5, 6] ++ [7] from rfl,
      wordMat_append, w15_7_eq, show wordMat (cartanMat 15) [7] = reflSimpleN (cartanMat 15) 7 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_9 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_9_eq : wordMat (cartanMat 15) [0, 1, 2, 3, 4, 5, 6, 7, 8] = w15_9 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 15)) = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8] from rfl,
      wordMat_append, w15_8_eq, show wordMat (cartanMat 15) [8] = reflSimpleN (cartanMat 15) 8 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_10 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_10_eq : wordMat (cartanMat 15) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = w15_10 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 15)) = [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ [9] from rfl,
      wordMat_append, w15_9_eq, show wordMat (cartanMat 15) [9] = reflSimpleN (cartanMat 15) 9 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_11 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_11_eq : wordMat (cartanMat 15) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] = w15_11 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 15)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ [10] from rfl,
      wordMat_append, w15_10_eq, show wordMat (cartanMat 15) [10] = reflSimpleN (cartanMat 15) 10 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_12 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_12_eq : wordMat (cartanMat 15) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] = w15_12 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 15)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ++ [11] from rfl,
      wordMat_append, w15_11_eq, show wordMat (cartanMat 15) [11] = reflSimpleN (cartanMat 15) 11 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_13 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_13_eq : wordMat (cartanMat 15) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] = w15_13 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List (Fin 15)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] ++ [12] from rfl,
      wordMat_append, w15_12_eq, show wordMat (cartanMat 15) [12] = reflSimpleN (cartanMat 15) 12 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w15_14 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w15_14_eq : wordMat (cartanMat 15) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] = w15_14 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List (Fin 15)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] ++ [13] from rfl,
      wordMat_append, w15_13_eq, show wordMat (cartanMat 15) [13] = reflSimpleN (cartanMat 15) 13 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
theorem T15_eq_word : wordMat (cartanMat 15) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] = T15 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List (Fin 15)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] ++ [14] from rfl,
      wordMat_append, w15_14_eq, show wordMat (cartanMat 15) [14] = reflSimpleN (cartanMat 15) 14 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_1 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_1_eq : wordMat (cartanMat 16) [0] = w16_1 := by
  simp only [wordMat]; rw [one_mul]; decide +kernel
private def w16_2 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_2_eq : wordMat (cartanMat 16) [0, 1] = w16_2 := by
  rw [show ([0, 1] : List (Fin 16)) = [0] ++ [1] from rfl,
      wordMat_append, w16_1_eq, show wordMat (cartanMat 16) [1] = reflSimpleN (cartanMat 16) 1 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_3 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_3_eq : wordMat (cartanMat 16) [0, 1, 2] = w16_3 := by
  rw [show ([0, 1, 2] : List (Fin 16)) = [0, 1] ++ [2] from rfl,
      wordMat_append, w16_2_eq, show wordMat (cartanMat 16) [2] = reflSimpleN (cartanMat 16) 2 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_4 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_4_eq : wordMat (cartanMat 16) [0, 1, 2, 3] = w16_4 := by
  rw [show ([0, 1, 2, 3] : List (Fin 16)) = [0, 1, 2] ++ [3] from rfl,
      wordMat_append, w16_3_eq, show wordMat (cartanMat 16) [3] = reflSimpleN (cartanMat 16) 3 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_5 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_5_eq : wordMat (cartanMat 16) [0, 1, 2, 3, 4] = w16_5 := by
  rw [show ([0, 1, 2, 3, 4] : List (Fin 16)) = [0, 1, 2, 3] ++ [4] from rfl,
      wordMat_append, w16_4_eq, show wordMat (cartanMat 16) [4] = reflSimpleN (cartanMat 16) 4 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_6 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_6_eq : wordMat (cartanMat 16) [0, 1, 2, 3, 4, 5] = w16_6 := by
  rw [show ([0, 1, 2, 3, 4, 5] : List (Fin 16)) = [0, 1, 2, 3, 4] ++ [5] from rfl,
      wordMat_append, w16_5_eq, show wordMat (cartanMat 16) [5] = reflSimpleN (cartanMat 16) 5 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_7 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_7_eq : wordMat (cartanMat 16) [0, 1, 2, 3, 4, 5, 6] = w16_7 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6] : List (Fin 16)) = [0, 1, 2, 3, 4, 5] ++ [6] from rfl,
      wordMat_append, w16_6_eq, show wordMat (cartanMat 16) [6] = reflSimpleN (cartanMat 16) 6 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_8 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_8_eq : wordMat (cartanMat 16) [0, 1, 2, 3, 4, 5, 6, 7] = w16_8 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 16)) = [0, 1, 2, 3, 4, 5, 6] ++ [7] from rfl,
      wordMat_append, w16_7_eq, show wordMat (cartanMat 16) [7] = reflSimpleN (cartanMat 16) 7 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_9 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_9_eq : wordMat (cartanMat 16) [0, 1, 2, 3, 4, 5, 6, 7, 8] = w16_9 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 16)) = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8] from rfl,
      wordMat_append, w16_8_eq, show wordMat (cartanMat 16) [8] = reflSimpleN (cartanMat 16) 8 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_10 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_10_eq : wordMat (cartanMat 16) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = w16_10 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 16)) = [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ [9] from rfl,
      wordMat_append, w16_9_eq, show wordMat (cartanMat 16) [9] = reflSimpleN (cartanMat 16) 9 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_11 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_11_eq : wordMat (cartanMat 16) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] = w16_11 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 16)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ [10] from rfl,
      wordMat_append, w16_10_eq, show wordMat (cartanMat 16) [10] = reflSimpleN (cartanMat 16) 10 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_12 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_12_eq : wordMat (cartanMat 16) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] = w16_12 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 16)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ++ [11] from rfl,
      wordMat_append, w16_11_eq, show wordMat (cartanMat 16) [11] = reflSimpleN (cartanMat 16) 11 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_13 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_13_eq : wordMat (cartanMat 16) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] = w16_13 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List (Fin 16)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] ++ [12] from rfl,
      wordMat_append, w16_12_eq, show wordMat (cartanMat 16) [12] = reflSimpleN (cartanMat 16) 12 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_14 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_14_eq : wordMat (cartanMat 16) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] = w16_14 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List (Fin 16)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] ++ [13] from rfl,
      wordMat_append, w16_13_eq, show wordMat (cartanMat 16) [13] = reflSimpleN (cartanMat 16) 13 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
private def w16_15 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
     -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private lemma w16_15_eq : wordMat (cartanMat 16) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] = w16_15 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List (Fin 16)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] ++ [14] from rfl,
      wordMat_append, w16_14_eq, show wordMat (cartanMat 16) [14] = reflSimpleN (cartanMat 16) 14 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel
theorem T16_eq_word : wordMat (cartanMat 16) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = T16 := by
  rw [show ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 16)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] ++ [15] from rfl,
      wordMat_append, w16_15_eq, show wordMat (cartanMat 16) [15] = reflSimpleN (cartanMat 16) 15 from by simp [wordMat],
      reflSimpleN_mul_eq]
  decide +kernel

/-! ## §3 Cubic identity, recurrence, and Lehmer root -/

theorem Pn_cubic_identity :
    ∀ n ∈ [9, 10, 11, 12, 13, 14, 15, 16],
      (X - 1) * P n = X ^ (n - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1) := by
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hn
  · simp [P, Finset.sum_range_succ, coeffP]; ring
  rcases List.mem_cons.mp hn with rfl | hn
  · simp [P, Finset.sum_range_succ, coeffP]; ring
  rcases List.mem_cons.mp hn with rfl | hn
  · simp [P, Finset.sum_range_succ, coeffP]; ring
  rcases List.mem_cons.mp hn with rfl | hn
  · simp [P, Finset.sum_range_succ, coeffP]; ring
  rcases List.mem_cons.mp hn with rfl | hn
  · simp [P, Finset.sum_range_succ, coeffP]; ring
  rcases List.mem_cons.mp hn with rfl | hn
  · simp [P, Finset.sum_range_succ, coeffP]; ring
  rcases List.mem_cons.mp hn with rfl | hn
  · simp [P, Finset.sum_range_succ, coeffP]; ring
  rcases List.mem_cons.mp hn with rfl | hn
  · simp [P, Finset.sum_range_succ, coeffP]; ring
  exact absurd hn List.not_mem_nil

theorem cubic_formula_implies_recurrence {n : ℕ} (hn : 3 ≤ n)
    (pm1 p0 pp1 : Polynomial ℤ)
    (hm1 : (X - 1) * pm1 = X ^ (n - 3) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1))
    (h0  : (X - 1) * p0  = X ^ (n - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1))
    (hp1 : (X - 1) * pp1 = X ^ (n - 1) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1)) :
    pp1 = (X + 1) * p0 - X * pm1 := by
  have hx1 : (X - 1 : Polynomial ℤ) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  apply mul_left_cancel₀ hx1
  have hn1 : n - 1 = (n - 3) + 2 := by omega
  have hn0 : n - 2 = (n - 3) + 1 := by omega
  calc (X - 1) * pp1
      = X ^ (n - 1) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1) := hp1
    _ = (X + 1) * (X ^ (n - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1)) -
          X * (X ^ (n - 3) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1)) := by
        rw [hn1, hn0, pow_add, pow_add]; ring
    _ = (X + 1) * ((X - 1) * p0) - X * ((X - 1) * pm1) := by rw [h0, hm1]
    _ = (X - 1) * ((X + 1) * p0 - X * pm1) := by ring

theorem Pn_recurrence :
    ∀ n ∈ [10, 11, 12, 13, 14, 15],
      P (n + 1) = (X + 1) * P n - X * P (n - 1) := by
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hn
  · exact cubic_formula_implies_recurrence (n := 10) (by omega) (P 9) (P 10) (P 11)
      (Pn_cubic_identity 9 (by simp)) (Pn_cubic_identity 10 (by simp)) (Pn_cubic_identity 11 (by simp))
  rcases List.mem_cons.mp hn with rfl | hn
  · exact cubic_formula_implies_recurrence (n := 11) (by omega) (P 10) (P 11) (P 12)
      (Pn_cubic_identity 10 (by simp)) (Pn_cubic_identity 11 (by simp)) (Pn_cubic_identity 12 (by simp))
  rcases List.mem_cons.mp hn with rfl | hn
  · exact cubic_formula_implies_recurrence (n := 12) (by omega) (P 11) (P 12) (P 13)
      (Pn_cubic_identity 11 (by simp)) (Pn_cubic_identity 12 (by simp)) (Pn_cubic_identity 13 (by simp))
  rcases List.mem_cons.mp hn with rfl | hn
  · exact cubic_formula_implies_recurrence (n := 13) (by omega) (P 12) (P 13) (P 14)
      (Pn_cubic_identity 12 (by simp)) (Pn_cubic_identity 13 (by simp)) (Pn_cubic_identity 14 (by simp))
  rcases List.mem_cons.mp hn with rfl | hn
  · exact cubic_formula_implies_recurrence (n := 14) (by omega) (P 13) (P 14) (P 15)
      (Pn_cubic_identity 13 (by simp)) (Pn_cubic_identity 14 (by simp)) (Pn_cubic_identity 15 (by simp))
  rcases List.mem_cons.mp hn with rfl | hn
  · exact cubic_formula_implies_recurrence (n := 15) (by omega) (P 14) (P 15) (P 16)
      (Pn_cubic_identity 14 (by simp)) (Pn_cubic_identity 15 (by simp)) (Pn_cubic_identity 16 (by simp))
  exact absurd hn List.not_mem_nil

private lemma P10_real_eval (x : ℝ) :
    ((P 10).map (Int.castRingHom ℝ)).eval x =
      x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 := by
  simp only [P, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, coeffP]
  simp only [eval_map]
  norm_num; ring

theorem lehmer_root_exists :
    ∃ ρ ∈ Set.Icc (117 / 100 : ℝ) (118 / 100),
      ((P 10).map (Int.castRingHom ℝ)).eval ρ = 0 := by
  let f : ℝ → ℝ := fun x => ((P 10).map (Int.castRingHom ℝ)).eval x
  have hcont : ContinuousOn f (Set.Icc (117 / 100) (118 / 100)) :=
    ((P 10).map (Int.castRingHom ℝ)).continuous.continuousOn
  have hab : (117 / 100 : ℝ) ≤ 118 / 100 := by norm_num
  have hlo : f (117 / 100) ≤ 0 := by
    dsimp [f]; rw [P10_real_eval]; norm_num
  have hhi : 0 ≤ f (118 / 100) := by
    dsimp [f]; rw [P10_real_eval]; norm_num
  exact intermediate_value_Icc hab hcont ⟨hlo, hhi⟩

#print axioms charpoly_compMat
#print axioms T9_eq_word
#print axioms T10_eq_word
#print axioms T11_eq_word
#print axioms T12_eq_word
#print axioms T13_eq_word
#print axioms T14_eq_word
#print axioms T15_eq_word
#print axioms T16_eq_word
#print axioms T9_charpoly
#print axioms T10_charpoly
#print axioms T11_charpoly
#print axioms T12_charpoly
#print axioms T13_charpoly
#print axioms T14_charpoly
#print axioms T15_charpoly
#print axioms T16_charpoly
#print axioms Pn_cubic_identity
#print axioms cubic_formula_implies_recurrence
#print axioms Pn_recurrence
#print axioms lehmer_root_exists

end Physics.Stack.OneCubicAboveTheStack
