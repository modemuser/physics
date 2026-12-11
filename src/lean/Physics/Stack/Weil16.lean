import Physics.SpaceTime.TitsShift
import Mathlib

/-!
# Explicit 16x16 SO(16) Weil representation of E8 and E9, U_9 in G_E8, and TitsShift mask bridges

**Records:** CRY-319
**Shows:**
- §0 Universal `TitsShift` mask bridges (`CRY-303`, Hostile Read F): `sqBasisMask_eq_B8`, `quadQMask_eq_q8`.
- §1 Basis B `16x16` extraspecial `2^(1+8)_+` generators `hatT 0..8` and `PF16` (`CRY-290`, `CRY-294`): `hatT_skew_and_sq`, `hatT_comm_anticomm`, `PF16_comm_and_sole_mixer`.
- §2 Exact `O(16)` Weil mirrors `U_0..U_8` over `ℝ` (`CRY-290`, `CRY-294`, `CRY-301`, `CRY-305`, `CRY-311`): `weilU_orthog_and_order`, `weilU_comm_and_braid`, `weilU_PF_and_U9_U7`, `weilU_symm_sums`, `U9_in_GE8_exact`, `UW8_exact_order_15`, `UW9_exact_order_30_and_halfday`, `UF9_order_8_and_UG9_order_4`.
**Does not show:**
- Bourbaki `E8` and `E9` node order, matter parity `P_F = n_2^2 * n_5^2`, and Basis B of the 16-dimensional faithful real representation of `2^(1+8)_+`. **Textbook vs model's own.**
- Textbook: faithful 16D real representation of extraspecial `2^(1+8)_+`, Weil metaplectic mirrors `U_j = (+-I + hat_T_j) / sqrt(2)` in `O(16)`, Steinberg braid and commutation relations.
- model's own: exact bitwise signed-permutation realization of `hat_T_1..hat_T_9` and `PF16` in Basis B; `U_6` as the sole `P_F` chirality mixer among all 9 mirrors; `U_9 = -U_7` on `V_+` and `-U_7^{-1}` on `V_-`; `H_8 = sum_{k=1}^8 (U_k + U_k^T) = 0` and `H_9 = +sqrt(2) * I`; exact membership `U_9 = U_w * U_1 * U_w^T.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.Weil16

open Physics.E8.Storeys Matrix Physics.Billiard.Ten Physics.Billiard.WebMotion Physics.SpaceTime.TitsShift

/-! ## §0 Universal `TitsShift` mask bridges (`CRY-303`, Hostile Read F) -/

/-- Reduce every coordinate of `x : Fin 8 → ℤ` to `{0, 1}` via `x i % 2`. -/
def vecMod2 (x : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => x i % 2

theorem vecMod2_eq_sub (x : Fin 8 → ℤ) :
    x = vecMod2 x + (2 : ℤ) • (fun i => x i / 2) := by
  ext i
  simp only [vecMod2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  omega

theorem maskOfVec_mod2 (x : Fin 8 → ℤ) : maskOfVec x = maskOfVec (vecMod2 x) := by
  unfold maskOfVec vecMod2
  have hm : ∀ z : ℤ, (z % 2) % 2 = z % 2 := fun z => Int.emod_emod z 2
  simp only [hm]

theorem B8_mod2_eq (x : Fin 8 → ℤ) :
    ((B8 x x : ℤ) : ZMod 2) = ((B8 (vecMod2 x) (vecMod2 x) : ℤ) : ZMod 2) := by
  apply zmod2_eq_of_dvd_sub
  set y := vecMod2 x
  set q : Fin 8 → ℤ := fun i => x i / 2
  have hx : x = y + (2 : ℤ) • q := vecMod2_eq_sub x
  rw [hx]
  have h : B8 (y + (2 : ℤ) • q) (y + (2 : ℤ) • q) - B8 y y =
      2 * (-(y 0 * q 2 + q 0 * y 2 + 2 * q 0 * q 2)
        - (y 1 * q 3 + q 1 * y 3 + 2 * q 1 * q 3)
        - (y 2 * q 3 + q 2 * y 3 + 2 * q 2 * q 3)
        - (y 3 * q 4 + q 3 * y 4 + 2 * q 3 * q 4)
        - (y 4 * q 5 + q 4 * y 5 + 2 * q 4 * q 5)
        - (y 5 * q 6 + q 5 * y 6 + 2 * q 5 * q 6)
        - (y 6 * q 7 + q 6 * y 7 + 2 * q 6 * q 7)) := by
    simp only [B8, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact dvd_mul_right 2 _

theorem q8_half_mod2_eq (x : Fin 8 → ℤ) :
    ((q8 x / 2 : ℤ) : ZMod 2) = ((q8 (vecMod2 x) / 2 : ℤ) : ZMod 2) := by
  set y := vecMod2 x
  set q : Fin 8 → ℤ := fun i => x i / 2
  have hx : x = y + (2 : ℤ) • q := vecMod2_eq_sub x
  rw [hx]
  exact Kq_Weyl_invariant.2 y q

/-- Bit-vector decoding `(Fin 8 → Bool) → (Fin 8 → ℤ)` with entries in `{0, 1}`. -/
def bitsVec (b : Fin 8 → Bool) : Fin 8 → ℤ := fun i => if b i then 1 else 0

theorem vecMod2_eq_bitsVec (x : Fin 8 → ℤ) :
    vecMod2 x = bitsVec (fun i => decide (x i % 2 ≠ 0)) := by
  ext i
  simp only [vecMod2, bitsVec]
  have h : x i % 2 = 0 ∨ x i % 2 = 1 := by omega
  rcases h with h0 | h1
  · simp [h0]
  · simp [h1]

def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

theorem boolToZ2_and (a b : Bool) : boolToZ2 a * boolToZ2 b = boolToZ2 (a && b) := by
  cases a <;> cases b <;> decide

theorem boolToZ2_xor (a b : Bool) : boolToZ2 a + boolToZ2 b = boolToZ2 (xor a b) := by
  cases a <;> cases b <;> decide

theorem boolToZ2_sq (a : Bool) : boolToZ2 a ^ 2 = boolToZ2 a := by
  cases a <;> decide

theorem decide_boolToZ2 (a : Bool) : decide (boolToZ2 a = 1) = a := by
  cases a <;> decide

theorem bitsVec_zmod2 (b : Fin 8 → Bool) (i : Fin 8) :
    ((bitsVec b i : ℤ) : ZMod 2) = boolToZ2 (b i) := by
  simp only [bitsVec, boolToZ2]
  cases b i <;> simp

theorem testBit_maskOfVec_bitsVec (b : Fin 8 → Bool) (k : Fin 8) :
    (maskOfVec (bitsVec b)).testBit k.val = b k := by
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (k : Fin 8),
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
        (if b6 then 64 else 0) + (if b7 then 128 else 0)).testBit k.val =
      (![b0, b1, b2, b3, b4, b5, b6, b7] : Fin 8 → Bool) k := by
    decide +kernel
  have hi : ∀ (i : Fin 8) (c : ℕ),
      (if bitsVec b i % 2 ≠ 0 then c else 0) = if b i then c else 0 := fun i c => by
    by_cases hbi : b i = true <;> simp [bitsVec, hbi]
  have hm : maskOfVec (bitsVec b) =
      (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
      (if b 3 then 8 else 0) + (if b 4 then 16 else 0) + (if b 5 then 32 else 0) +
      (if b 6 then 64 else 0) + (if b 7 then 128 else 0) := by
    unfold maskOfVec
    rw [hi 0 1, hi 1 2, hi 2 4, hi 3 8, hi 4 16, hi 5 32, hi 6 64, hi 7 128]
  rw [hm]
  have hk := hbit (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) k
  have hfeq : (![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] : Fin 8 → Bool) k = b k := by
    fin_cases k <;> rfl
  rw [hk, hfeq]

theorem B8_bitsVec_zmod2 (b : Fin 8 → Bool) :
    ((B8 (bitsVec b) (bitsVec b) : ℤ) : ZMod 2) =
      boolToZ2 (sqBasisMask (maskOfVec (bitsVec b))) := by
  unfold B8 sqBasisMask
  have t0 := testBit_maskOfVec_bitsVec b 0
  have t1 := testBit_maskOfVec_bitsVec b 1
  have t2 := testBit_maskOfVec_bitsVec b 2
  have t3 := testBit_maskOfVec_bitsVec b 3
  have t4 := testBit_maskOfVec_bitsVec b 4
  have t5 := testBit_maskOfVec_bitsVec b 5
  have t6 := testBit_maskOfVec_bitsVec b 6
  have t7 := testBit_maskOfVec_bitsVec b 7
  rw [show (maskOfVec (bitsVec b)).testBit 0 = b 0 from t0,
      show (maskOfVec (bitsVec b)).testBit 1 = b 1 from t1,
      show (maskOfVec (bitsVec b)).testBit 2 = b 2 from t2,
      show (maskOfVec (bitsVec b)).testBit 3 = b 3 from t3,
      show (maskOfVec (bitsVec b)).testBit 4 = b 4 from t4,
      show (maskOfVec (bitsVec b)).testBit 5 = b 5 from t5,
      show (maskOfVec (bitsVec b)).testBit 6 = b 6 from t6,
      show (maskOfVec (bitsVec b)).testBit 7 = b 7 from t7]
  push_cast
  simp only [bitsVec_zmod2, zmod2_neg_eq, boolToZ2_and, boolToZ2_xor]

theorem sqBasisMask_bitsVec (b : Fin 8 → Bool) :
    sqBasisMask (maskOfVec (bitsVec b)) =
      decide (((B8 (bitsVec b) (bitsVec b) : ℤ) : ZMod 2) = 1) := by
  rw [B8_bitsVec_zmod2, decide_boolToZ2]

theorem quadQMask_bitsVec (b : Fin 8 → Bool) :
    quadQMask (maskOfVec (bitsVec b)) =
      decide (((q8 (bitsVec b) / 2 : ℤ) : ZMod 2) = 1) := by
  rw [q8_half_eq]
  push_cast
  rw [B8_bitsVec_zmod2]
  have hsum : (∑ i : Fin 8, ((bitsVec b i : ℤ) : ZMod 2) ^ 2) =
      boolToZ2 (xor (xor (xor (xor (xor (xor (xor (b 0) (b 1)) (b 2)) (b 3)) (b 4)) (b 5)) (b 6)) (b 7)) := by
    simp only [Fin.sum_univ_eight, bitsVec_zmod2, boolToZ2_sq, boolToZ2_xor]
  rw [hsum, boolToZ2_xor, decide_boolToZ2]
  unfold quadQMask
  have t0 := testBit_maskOfVec_bitsVec b 0
  have t1 := testBit_maskOfVec_bitsVec b 1
  have t2 := testBit_maskOfVec_bitsVec b 2
  have t3 := testBit_maskOfVec_bitsVec b 3
  have t4 := testBit_maskOfVec_bitsVec b 4
  have t5 := testBit_maskOfVec_bitsVec b 5
  have t6 := testBit_maskOfVec_bitsVec b 6
  have t7 := testBit_maskOfVec_bitsVec b 7
  rw [show (maskOfVec (bitsVec b)).testBit 0 = b 0 from t0,
      show (maskOfVec (bitsVec b)).testBit 1 = b 1 from t1,
      show (maskOfVec (bitsVec b)).testBit 2 = b 2 from t2,
      show (maskOfVec (bitsVec b)).testBit 3 = b 3 from t3,
      show (maskOfVec (bitsVec b)).testBit 4 = b 4 from t4,
      show (maskOfVec (bitsVec b)).testBit 5 = b 5 from t5,
      show (maskOfVec (bitsVec b)).testBit 6 = b 6 from t6,
      show (maskOfVec (bitsVec b)).testBit 7 = b 7 from t7]

/-- **Universal `TitsShift` bridge lemma 1 (`CRY-303`, closing Hostile Read F):**
for EVERY `x : Fin 8 → ℤ`, `sqBasisMask (maskOfVec x)` equals `B8 x x mod 2`. -/
theorem sqBasisMask_eq_B8 (x : Fin 8 → ℤ) :
    sqBasisMask (maskOfVec x) = decide (((B8 x x : ℤ) : ZMod 2) = 1) := by
  rw [maskOfVec_mod2 x, B8_mod2_eq x, vecMod2_eq_bitsVec x]
  exact sqBasisMask_bitsVec _

/-- **Universal `TitsShift` bridge lemma 2 (`CRY-303`, closing Hostile Read F):**
for EVERY `x : Fin 8 → ℤ`, `quadQMask (maskOfVec x)` equals `q8 x / 2 mod 2`. -/
theorem quadQMask_eq_q8 (x : Fin 8 → ℤ) :
    quadQMask (maskOfVec x) = decide (((q8 x / 2 : ℤ) : ZMod 2) = 1) := by
  rw [maskOfVec_mod2 x, q8_half_mod2_eq x, vecMod2_eq_bitsVec x]
  exact quadQMask_bitsVec _

/-! ## §1 Basis B `16x16` extraspecial `2^(1+8)_+` generators `hatT 0..8` and `PF16` -/

/-- Bit test helper on `Fin 16`. -/
def bitAt (i : Fin 16) (k : ℕ) : Bool := i.val.testBit k

/-- Signed-permutation `16 x 16` matrix `(i, j) ↦ (-1)^(sgn i)` when `j = i xor mask`, else `0`. -/
def signedPerm16 (mask : ℕ) (sgn : Fin 16 → Bool) : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j => if j.val = Nat.xor i.val mask then (if sgn i then -1 else 1) else 0

/-- The 9 exact Basis B generators `hat_T_1..hat_T_9` of `2^(1+8)_+` (`hatT 0..7` for `alpha_1..alpha_8`,
`hatT 8` for `theta`). -/
def hatT (k : Fin 9) : Matrix (Fin 16) (Fin 16) ℤ :=
  match k with
  | 0 => signedPerm16 4 (fun i => bitAt i 2)
  | 1 => signedPerm16 1 (fun i => xor (xor (bitAt i 0) (bitAt i 1)) (bitAt i 3))
  | 2 => signedPerm16 1 (fun i => !(xor (xor (xor (bitAt i 0) (bitAt i 1)) (bitAt i 2)) (bitAt i 3)))
  | 3 => signedPerm16 2 (fun i => !(bitAt i 1))
  | 4 => signedPerm16 1 (fun i => !(xor (bitAt i 0) (bitAt i 1)))
  | 5 => signedPerm16 10 (fun i => bitAt i 1)
  | 6 => signedPerm16 1 (fun i => !(xor (bitAt i 0) (bitAt i 3)))
  | 7 => signedPerm16 2 (fun i => xor (bitAt i 0) (bitAt i 1))
  | 8 => signedPerm16 1 (fun i => bitAt i 0)

/-- Matter parity `P_F` in Basis B: diagonal `+1` on `0..7` (`V_+`) and `-1` on `8..15` (`V_-`). -/
def PF16 : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j => if i = j then (if i.val < 8 then 1 else -1) else 0

/-- Bourbaki `E9` adjacency on `Fin 9` (`0..7` = `E8`, `8` = closing node attached to `7`). -/
def adj9 (i j : Fin 9) : Bool :=
  (i = 0 && j = 2) || (i = 2 && j = 0) ||
  (i = 2 && j = 3) || (i = 3 && j = 2) ||
  (i = 3 && j = 1) || (i = 1 && j = 3) ||
  (i = 3 && j = 4) || (i = 4 && j = 3) ||
  (i = 4 && j = 5) || (i = 5 && j = 4) ||
  (i = 5 && j = 6) || (i = 6 && j = 5) ||
  (i = 6 && j = 7) || (i = 7 && j = 6) ||
  (i = 7 && j = 8) || (i = 8 && j = 7)

/-- Exact integer matrices `A_k = sqrt(2) * U_k = s_k * I + hatT k`, with `s = [+1,-1,-1,+1,-1,+1,-1,+1,+1]`. -/
def weilSign : Fin 9 → ℤ := ![1, -1, -1, 1, -1, 1, -1, 1, 1]

def weilA (k : Fin 9) : Matrix (Fin 16) (Fin 16) ℤ :=
  weilSign k • (1 : Matrix (Fin 16) (Fin 16) ℤ) + hatT k

/-! ## §1b Fast linear-list `16x16` matrix engine (unconditionally sound, zero `getD` in inner loop) -/

abbrev Mat16L := List (List ℤ)

def toMat16 (M : Mat16L) : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j => (M.getD i.val []).getD j.val 0

/-- Sparse-skipping row accumulation `c * brow + acc`. -/
def scaleAddRow (c : ℤ) : List ℤ → List ℤ → List ℤ
  | b :: bs, a :: as => (c * b + a) :: scaleAddRow c bs as
  | [], as => as
  | b :: bs, [] => (c * b) :: scaleAddRow c bs []

def rowMulGo : List ℤ → Mat16L → List ℤ → List ℤ
  | c :: cs, brow :: brows, acc =>
      rowMulGo cs brows (if c == 0 then acc else scaleAddRow c brow acc)
  | _, _, acc => acc

def rowMul (row : List ℤ) (B : Mat16L) : List ℤ :=
  rowMulGo (row.take 16) B []

/-- Fast sparse-aware `16 x 16` integer matrix multiplication with zero `getD` traversal. -/
def matMulL (A B : Mat16L) : Mat16L :=
  (A.take 16).map fun row => rowMul row B

def matTransL (A : Mat16L) : Mat16L :=
  (List.finRange 16).map fun i =>
    (List.finRange 16).map fun j => (A.getD j.val []).getD i.val 0

def matNegL (A : Mat16L) : Mat16L :=
  A.map fun row => row.map fun v => -v

def halfMatL (A : Mat16L) : Mat16L :=
  A.map fun row => row.map fun v => v / 2

def isAllEvenL (A : Mat16L) : Bool :=
  A.all fun row => row.all fun v => v % 2 == 0

theorem getD_scaleAddRow (c : ℤ) : ∀ (bs as : List ℤ) (j : ℕ),
    (scaleAddRow c bs as).getD j 0 = c * bs.getD j 0 + as.getD j 0
  | [], as, j => by simp [scaleAddRow]
  | b :: bs, [], 0 => by simp [scaleAddRow]
  | b :: bs, [], j + 1 => by
    simp only [scaleAddRow, List.getD_cons_succ, List.getD_nil, add_zero]
    simpa only [List.getD_nil, add_zero] using getD_scaleAddRow c bs [] j
  | b :: bs, a :: as, 0 => by simp [scaleAddRow]
  | b :: bs, a :: as, j + 1 => by
    simp only [scaleAddRow, List.getD_cons_succ]
    exact getD_scaleAddRow c bs as j

theorem getD_rowMulGo (j : ℕ) : ∀ (cs : List ℤ) (B : Mat16L) (acc : List ℤ),
    (rowMulGo cs B acc).getD j 0 =
      acc.getD j 0 + ((List.zip cs B).map fun p => p.1 * p.2.getD j 0).sum
  | [], _, acc => by simp [rowMulGo]
  | _ :: _, [], acc => by simp [rowMulGo]
  | c :: cs, brow :: brows, acc => by
    simp only [rowMulGo, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [getD_rowMulGo j cs brows]
    by_cases hc : c == 0
    · have hc0 : c = 0 := beq_iff_eq.mp hc
      simp [hc0]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, getD_scaleAddRow]
      ring

theorem zipSum_eq_sum_range (j : ℕ) : ∀ (n : ℕ) (cs : List ℤ) (B : Mat16L),
    cs.length ≤ n →
    ((List.zip cs B).map fun p => p.1 * p.2.getD j 0).sum =
      ∑ k ∈ Finset.range n, cs.getD k 0 * (B.getD k []).getD j 0
  | 0, [], _, _ => by simp
  | 0, _ :: _, _, h => by simp at h
  | n + 1, [], B, _ => by
    simp only [List.zip_nil_left, List.map_nil, List.sum_nil]
    symm
    apply Finset.sum_eq_zero
    intro k _
    simp
  | n + 1, c :: cs, [], h => by
    simp only [List.zip_nil_right, List.map_nil, List.sum_nil]
    symm
    apply Finset.sum_eq_zero
    intro k _
    simp
  | n + 1, c :: cs, brow :: brows, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, Finset.sum_range_succ']
    have hcs : cs.length ≤ n := by simpa using h
    rw [zipSum_eq_sum_range j n cs brows hcs]
    simp [add_comm]

theorem getD_rowMul (row : List ℤ) (B : Mat16L) (j : ℕ) :
    (rowMul row B).getD j 0 =
      ∑ k : Fin 16, row.getD k.val 0 * (B.getD k.val []).getD j 0 := by
  unfold rowMul
  rw [getD_rowMulGo, List.getD_nil, zero_add]
  have hlen : (row.take 16).length ≤ 16 := List.length_take_le 16 row
  rw [zipSum_eq_sum_range j 16 (row.take 16) B hlen]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htake : (row.take 16).getD k.val 0 = row.getD k.val 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, k.isLt, ↓reduceIte]
  rw [htake]

theorem toMat16_mul (A B : Mat16L) : toMat16 (matMulL A B) = toMat16 A * toMat16 B := by
  ext i j
  simp only [toMat16, matMulL, Matrix.of_apply, Matrix.mul_apply]
  by_cases hi : i.val < A.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, i.isLt, ↓reduceIte]
    rw [List.getElem?_eq_getElem hi]
    simp only [Option.map_some, Option.getD_some]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
      getD_rowMul A[i.val] B j.val
  · have hnoneA : A[i.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, i.isLt,
      ↓reduceIte, hnoneA, Option.map_none, Option.getD_none, List.getElem?_nil]
    symm
    apply Finset.sum_eq_zero
    intro k _
    simp

theorem getD_map_finRange16 {α : Type*} (f : Fin 16 → α) (d : α) (i : Fin 16) :
    ((List.finRange 16).map f).getD i.val d = f i := by
  fin_cases i <;> rfl

theorem toMat16_trans (A : Mat16L) : toMat16 (matTransL A) = (toMat16 A)ᵀ := by
  ext i j
  simp only [toMat16, matTransL, Matrix.of_apply, Matrix.transpose_apply, getD_map_finRange16]

theorem toMat16_neg (A : Mat16L) : toMat16 (matNegL A) = -(toMat16 A) := by
  ext i j
  simp only [toMat16, matNegL, Matrix.of_apply, Matrix.neg_apply, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases hA : A[i.val]? with
  | none => simp
  | some row =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases hR : row[j.val]? with
    | none => simp
    | some v => simp

/-! ## Literal `16 x 16` tables for `one`, `-one`, `PF16`, `hatT 0..8`, and `weilA 0..8` -/

def oneL : Mat16L :=
  [
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
  ]

def negOneL : Mat16L :=
  [
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1]
  ]

def pf16L : Mat16L :=
  [
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1]
  ]

def hatTL0 : Mat16L :=
  [
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0]
  ]

def hatTL1 : Mat16L :=
  [
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0]
  ]

def hatTL2 : Mat16L :=
  [
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0]
  ]

def hatTL3 : Mat16L :=
  [
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
  ]

def hatTL4 : Mat16L :=
  [
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0]
  ]

def hatTL5 : Mat16L :=
  [
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0]
  ]

def hatTL6 : Mat16L :=
  [
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0]
  ]

def hatTL7 : Mat16L :=
  [
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]
  ]

def hatTL8 : Mat16L :=
  [
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0]
  ]

def hatTL : Fin 9 → Mat16L
  | 0 => hatTL0 | 1 => hatTL1 | 2 => hatTL2 | 3 => hatTL3 | 4 => hatTL4
  | 5 => hatTL5 | 6 => hatTL6 | 7 => hatTL7 | 8 => hatTL8

def weilAL0 : Mat16L :=
  [
    [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0],
    [-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1],
    [0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1]
  ]

def weilAL1 : Mat16L :=
  [
    [-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1]
  ]

def weilAL2 : Mat16L :=
  [
    [-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1]
  ]

def weilAL3 : Mat16L :=
  [
    [1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1]
  ]

def weilAL4 : Mat16L :=
  [
    [-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1]
  ]

def weilAL5 : Mat16L :=
  [
    [1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,1,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0,0],
    [0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,1]
  ]

def weilAL6 : Mat16L :=
  [
    [-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1]
  ]

def weilAL7 : Mat16L :=
  [
    [1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1]
  ]

def weilAL8 : Mat16L :=
  [
    [1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1]
  ]

def weilAL : Fin 9 → Mat16L
  | 0 => weilAL0 | 1 => weilAL1 | 2 => weilAL2 | 3 => weilAL3 | 4 => weilAL4
  | 5 => weilAL5 | 6 => weilAL6 | 7 => weilAL7 | 8 => weilAL8

theorem toMat16_oneL : toMat16 oneL = 1 := by decide +kernel
theorem toMat16_negOneL : toMat16 negOneL = -1 := by decide +kernel
theorem toMat16_pf16L : toMat16 pf16L = PF16 := by decide +kernel
theorem toMat16_hatTL (k : Fin 9) : toMat16 (hatTL k) = hatT k := by fin_cases k <;> decide +kernel
theorem toMat16_weilAL (k : Fin 9) : toMat16 (weilAL k) = weilA k := by fin_cases k <;> decide +kernel

/-- All 9 generators `hatT 0..8` are skew-symmetric with square `-I_16`. -/
theorem hatT_skew_and_sq (k : Fin 9) :
    (hatT k)ᵀ = -hatT k ∧ hatT k * hatT k = -1 := by
  rw [← toMat16_hatTL k]
  have ht : matTransL (hatTL k) = matNegL (hatTL k) := by fin_cases k <;> decide +kernel
  have hsq : matMulL (hatTL k) (hatTL k) = negOneL := by fin_cases k <;> decide +kernel
  exact ⟨by rw [← toMat16_trans, ht, toMat16_neg],
         by rw [← toMat16_mul, hsq, toMat16_negOneL]⟩

/-- Exact `2^(1+8)_+` commutation/anticommutation relations matching the Bourbaki `E9` tree. -/
theorem hatT_comm_anticomm (i j : Fin 9) :
    hatT i * hatT j = (if adj9 i j then (-1 : ℤ) else 1) • (hatT j * hatT i) := by
  rw [← toMat16_hatTL i, ← toMat16_hatTL j, ← toMat16_mul, ← toMat16_mul]
  by_cases hadj : adj9 i j = true
  · simp only [hadj, ↓reduceIte, neg_smul, one_smul]
    have h : matMulL (hatTL i) (hatTL j) = matNegL (matMulL (hatTL j) (hatTL i)) := by
      revert hadj; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [h, toMat16_neg]
  · have hfalse : adj9 i j = false := Bool.eq_false_iff.mpr hadj
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, one_smul]
    have h : matMulL (hatTL i) (hatTL j) = matMulL (hatTL j) (hatTL i) := by
      revert hadj; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [h]

/-- `PF16` is an involution commuting with 8 of 9 generators (`k ≠ 5`) and anticommuting ONLY with
node 6 (`hatT 5`, the sole matter mixer). -/
theorem PF16_comm_and_sole_mixer :
    PF16 * PF16 = 1 ∧
    (∀ k : Fin 9, k ≠ 5 → PF16 * hatT k = hatT k * PF16) ∧
    PF16 * hatT 5 = -(hatT 5 * PF16) := by
  rw [← toMat16_pf16L]
  have hsq : matMulL pf16L pf16L = oneL := by decide +kernel
  have h5 : matMulL pf16L (hatTL 5) = matNegL (matMulL (hatTL 5) pf16L) := by decide +kernel
  refine ⟨by rw [← toMat16_mul, hsq, toMat16_oneL], ?_,
          by rw [← toMat16_hatTL 5, ← toMat16_mul, ← toMat16_mul, h5, toMat16_neg]⟩
  intro k hk
  rw [← toMat16_hatTL k, ← toMat16_mul, ← toMat16_mul]
  have h : matMulL pf16L (hatTL k) = matMulL (hatTL k) pf16L := by
    fin_cases k
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact absurd rfl hk
    · decide +kernel
    · decide +kernel
    · decide +kernel
  rw [h]

/-! ## §2 Exact `O(16)` Weil mirrors `U_0..U_8` over `ℝ` via verified dyadic `Z[sqrt(2)]` arithmetic -/

/-- Exact dyadic `Z[sqrt(2)]` matrix `(mat, exp)` representing `(sqrt(2))^{-exp} • toMat16 mat` in `Matrix (Fin 16) (Fin 16) ℝ`. -/
structure Dyadic16 where
  mat : Mat16L
  exp : ℕ
deriving DecidableEq

/-- Real interpretation of a `Dyadic16` matrix in `Matrix (Fin 16) (Fin 16) ℝ`. -/
noncomputable def toR (d : Dyadic16) : Matrix (Fin 16) (Fin 16) ℝ :=
  ((Real.sqrt 2)⁻¹ ^ d.exp) • (toMat16 d.mat).map (Int.cast : ℤ → ℝ)

noncomputable def intToR (M : Matrix (Fin 16) (Fin 16) ℤ) : Matrix (Fin 16) (Fin 16) ℝ :=
  M.map (Int.cast : ℤ → ℝ)

/-- The 9 genuine real orthogonal Weil mirrors `U_0..U_8` in `Matrix (Fin 16) (Fin 16) ℝ`. -/
noncomputable def weilU (k : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=
  toR ⟨weilAL k, 1⟩

theorem toR_zero_exp (M : Mat16L) : toR ⟨M, 0⟩ = intToR (toMat16 M) := by
  simp [toR, intToR]

theorem intToR_one : intToR (1 : Matrix (Fin 16) (Fin 16) ℤ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [intToR, Matrix.one_apply, h]

theorem intToR_neg (M : Matrix (Fin 16) (Fin 16) ℤ) : intToR (-M) = -intToR M := by
  ext i j; simp [intToR]

theorem intToR_add (A B : Matrix (Fin 16) (Fin 16) ℤ) :
    intToR (A + B) = intToR A + intToR B := by
  ext i j; simp [intToR]

theorem intToR_smul (c : ℤ) (M : Matrix (Fin 16) (Fin 16) ℤ) :
    intToR (c • M) = (c : ℝ) • intToR M := by
  ext i j
  simp only [intToR, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

theorem intToR_mul (A B : Matrix (Fin 16) (Fin 16) ℤ) :
    intToR (A * B) = intToR A * intToR B := by
  ext i j
  simp [intToR, Matrix.mul_apply]

theorem intToR_transpose (A : Matrix (Fin 16) (Fin 16) ℤ) :
    intToR Aᵀ = (intToR A)ᵀ := by
  ext i j; simp [intToR]

theorem toR_transpose (d : Dyadic16) : toR ⟨matTransL d.mat, d.exp⟩ = (toR d)ᵀ := by
  simp only [toR, Matrix.transpose_smul, toMat16_trans]
  change ((Real.sqrt 2)⁻¹ ^ d.exp) • intToR (toMat16 d.mat)ᵀ =
    ((Real.sqrt 2)⁻¹ ^ d.exp) • (intToR (toMat16 d.mat))ᵀ
  rw [intToR_transpose]

theorem toR_rawMul (a b : Dyadic16) :
    toR ⟨matMulL a.mat b.mat, a.exp + b.exp⟩ = toR a * toR b := by
  simp only [toR, pow_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, toMat16_mul]
  rw [mul_comm ((Real.sqrt 2)⁻¹ ^ b.exp)]
  change ((Real.sqrt 2)⁻¹ ^ a.exp * (Real.sqrt 2)⁻¹ ^ b.exp) • intToR (toMat16 a.mat * toMat16 b.mat) =
    ((Real.sqrt 2)⁻¹ ^ a.exp * (Real.sqrt 2)⁻¹ ^ b.exp) • (intToR (toMat16 a.mat) * intToR (toMat16 b.mat))
  rw [intToR_mul]

/-- Reduce a `Dyadic16` matrix by dividing out `2 = (sqrt 2)^2` up to `fuel` times whenever all entries are even. -/
def dNorm : ℕ → Dyadic16 → Dyadic16
  | 0, d => d
  | f + 1, d =>
    if d.exp ≥ 2 && isAllEvenL d.mat then
      dNorm f ⟨halfMatL d.mat, d.exp - 2⟩
    else d

def dMul (a b : Dyadic16) : Dyadic16 :=
  dNorm 4 ⟨matMulL a.mat b.mat, a.exp + b.exp⟩

theorem toR_half_step (M : Mat16L) (e : ℕ) (he : 2 ≤ e) (heven : isAllEvenL M = true) :
    toR ⟨halfMatL M, e - 2⟩ = toR ⟨M, e⟩ := by
  have hall : ∀ i j : Fin 16, toMat16 M i j % 2 = 0 := by
    intro i j
    simp only [toMat16, Matrix.of_apply, List.getD_eq_getElem?_getD]
    cases hM : M[i.val]? with
    | none => simp
    | some row =>
      simp only [Option.getD_some]
      have hrow_mem : row ∈ M := List.mem_of_getElem? hM
      have hrow_even : row.all (fun v => v % 2 == 0) = true :=
        List.all_eq_true.mp heven row hrow_mem
      cases hR : row[j.val]? with
      | none => simp
      | some v =>
        simp only [Option.getD_some]
        have hv_mem : v ∈ row := List.mem_of_getElem? hR
        exact beq_iff_eq.mp (List.all_eq_true.mp hrow_even v hv_mem)
  have h2M : toMat16 M = (2 : ℤ) • toMat16 (halfMatL M) := by
    ext i j
    have hmod := hall i j
    simp only [toMat16, halfMatL, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      List.getD_eq_getElem?_getD, List.getElem?_map] at hmod ⊢
    cases hM : M[i.val]? with
    | none => simp
    | some row =>
      simp only [hM, Option.map_some, Option.getD_some, List.getElem?_map] at hmod ⊢
      cases hR : row[j.val]? with
      | none => simp
      | some v =>
        simp only [hR, Option.map_some, Option.getD_some] at hmod ⊢
        omega
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : e = (e - 2) + 2 := by omega
  conv_rhs => rw [hexp]
  simp only [toR, pow_add, hsq, h2M]
  change ((Real.sqrt 2)⁻¹ ^ (e - 2)) • intToR (toMat16 (halfMatL M)) =
    (((Real.sqrt 2)⁻¹ ^ (e - 2)) * (2 : ℝ)⁻¹) • intToR ((2 : ℤ) • toMat16 (halfMatL M))
  rw [intToR_smul, smul_smul]
  push_cast
  rw [mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one]

theorem toR_dNorm : ∀ (f : ℕ) (d : Dyadic16), toR (dNorm f d) = toR d
  | 0, _ => rfl
  | f + 1, d => by
    unfold dNorm
    by_cases h : (decide (d.exp ≥ 2) && isAllEvenL d.mat) = true
    · simp only [h, ite_true]
      rw [toR_dNorm f]
      have h1 : 2 ≤ d.exp := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      have h2 : isAllEvenL d.mat = true := (Bool.and_eq_true_iff.mp h).2
      exact toR_half_step d.mat d.exp h1 h2
    · simp [h]

theorem toR_dMul (a b : Dyadic16) : toR (dMul a b) = toR a * toR b := by
  unfold dMul
  rw [toR_dNorm, toR_rawMul]

theorem toR_inj_same_exp {M N : Mat16L} {e : ℕ}
    (h : toR ⟨M, e⟩ = toR ⟨N, e⟩) : toMat16 M = toMat16 N := by
  have hne : ((Real.sqrt 2)⁻¹ : ℝ) ^ e ≠ 0 := by positivity
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [toR, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij
  have hcast : (toMat16 M i j : ℝ) = (toMat16 N i j : ℝ) := mul_left_cancel₀ hne hij
  exact Int.cast_injective hcast

theorem weilU_eq_smul (k : Fin 9) :
    weilU k = ((Real.sqrt 2)⁻¹ : ℝ) • intToR (weilA k) := by
  simp [weilU, toR, toMat16_weilAL, intToR]

/-- **Theorem 1 (`O(16)` orthogonality and exact order 8 of `U_0..U_8` over `ℝ`, `CRY-290`, `CRY-294`):**
for all `k : Fin 9`, `U_k * U_kᵀ = 1`, `U_k^2 = s_k * hatT k`, `U_k^4 = -1`, and `U_k^8 = 1`. -/
theorem weilU_orthog_and_order (k : Fin 9) :
    weilU k * (weilU k)ᵀ = 1 ∧
    (weilU k) ^ 2 = (weilSign k : ℝ) • intToR (hatT k) ∧
    (weilU k) ^ 4 = -1 ∧
    (weilU k) ^ 8 = 1 := by
  have h1 : dMul ⟨weilAL k, 1⟩ ⟨matTransL (weilAL k), 1⟩ = ⟨oneL, 0⟩ := by
    fin_cases k <;> decide +kernel
  have h2 : dMul ⟨weilAL k, 1⟩ ⟨weilAL k, 1⟩ =
      ⟨if weilSign k == 1 then hatTL k else matNegL (hatTL k), 0⟩ := by
    fin_cases k <;> decide +kernel
  have hsq : (weilU k) ^ 2 = (weilSign k : ℝ) • intToR (hatT k) := by
    rw [sq]
    unfold weilU
    rw [← toR_dMul, h2, toR_zero_exp]
    fin_cases k <;> simp [weilSign, toMat16_hatTL, toMat16_neg, intToR_neg]
  have h4 : (weilU k) ^ 4 = -1 := by
    have hpow : (weilU k) ^ 4 = (weilU k) ^ 2 * (weilU k) ^ 2 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    rw [hpow, hsq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← intToR_mul,
        (hatT_skew_and_sq k).2, intToR_neg, intToR_one]
    have hs : (weilSign k : ℝ) * (weilSign k : ℝ) = 1 := by fin_cases k <;> norm_num [weilSign]
    rw [hs, one_smul]
  have h8 : (weilU k) ^ 8 = 1 := by
    have hpow : (weilU k) ^ 8 = (weilU k) ^ 4 * (weilU k) ^ 4 := by
      rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]
    rw [hpow, h4]; simp
  refine ⟨?_, hsq, h4, h8⟩
  unfold weilU
  rw [← toR_transpose, ← toR_dMul, h1, toR_zero_exp, toMat16_oneL, intToR_one]

/-- **Theorem 2 (All 28 off-edge commutations, 7 `-1` E8 braids, and `+1` closing braid `(8, 9)` over `ℝ`, `CRY-301`):** -/
theorem weilU_comm_and_braid :
    (∀ i j : Fin 9, adj9 i j = false → weilU i * weilU j = weilU j * weilU i) ∧
    (∀ i j : Fin 9, adj9 i j = true → i ≠ 8 → j ≠ 8 →
      weilU i * weilU j * weilU i = -(weilU j * weilU i * weilU j)) ∧
    weilU 7 * weilU 8 * weilU 7 = weilU 8 * weilU 7 * weilU 8 := by
  have hcomm : ∀ i j : Fin 9, adj9 i j = false →
      matMulL (weilAL i) (weilAL j) = matMulL (weilAL j) (weilAL i) := by
    intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hbraid : ∀ i j : Fin 9, adj9 i j = true → i ≠ 8 → j ≠ 8 →
      matMulL (matMulL (weilAL i) (weilAL j)) (weilAL i) =
        matNegL (matMulL (matMulL (weilAL j) (weilAL i)) (weilAL j)) := by
    intro i j hij hi hj
    revert hij hi hj
    fin_cases i <;> fin_cases j <;> decide +kernel
  have h89 : matMulL (matMulL (weilAL 7) (weilAL 8)) (weilAL 7) =
      matMulL (matMulL (weilAL 8) (weilAL 7)) (weilAL 8) := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    unfold weilU
    rw [← toR_rawMul, ← toR_rawMul, hcomm i j hij]
  · intro i j hij hi hj
    unfold weilU
    rw [← toR_rawMul, ← toR_rawMul, ← toR_rawMul, ← toR_rawMul]
    simp only [toR, hbraid i j hij hi hj, toMat16_neg]
    change ((Real.sqrt 2)⁻¹ ^ (1 + 1 + 1)) • intToR (-toMat16 _) =
      -(((Real.sqrt 2)⁻¹ ^ (1 + 1 + 1)) • intToR (toMat16 _))
    rw [intToR_neg, smul_neg]
  · unfold weilU
    rw [← toR_rawMul, ← toR_rawMul, ← toR_rawMul, ← toR_rawMul, h89]

/-- **Theorem 3 (`P_F` chirality commutation, `U_6` sole mixer, and `U_9 = -U_7` on `V_+` / `-U_7^{-1}` on `V_-` over `ℝ`, `CRY-294` + Hostile Read E1):** -/
theorem weilU_PF_and_U9_U7 :
    (∀ k : Fin 9, k ≠ 5 → intToR PF16 * weilU k = weilU k * intToR PF16) ∧
    intToR PF16 * weilU 5 ≠ weilU 5 * intToR PF16 ∧
    (1 + intToR PF16) * (weilU 8 + weilU 6) = 0 ∧
    (1 - intToR PF16) * (weilU 8 + (weilU 6)ᵀ) = 0 := by
  have hcomm : ∀ k : Fin 9, k ≠ 5 → matMulL pf16L (weilAL k) = matMulL (weilAL k) pf16L := by
    intro k hk
    fin_cases k
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact absurd rfl hk
    · decide +kernel
    · decide +kernel
    · decide +kernel
  have hne5 : toMat16 (matMulL pf16L (weilAL 5)) ≠ toMat16 (matMulL (weilAL 5) pf16L) := by
    decide +kernel
  have hplus : (1 + PF16) * (weilA 8 + weilA 6) = 0 := by
    rw [← toMat16_oneL, ← toMat16_pf16L, ← toMat16_weilAL 8, ← toMat16_weilAL 6]
    decide +kernel
  have hminus : (1 - PF16) * (weilA 8 + (weilA 6)ᵀ) = 0 := by
    rw [← toMat16_oneL, ← toMat16_pf16L, ← toMat16_weilAL 8, ← toMat16_weilAL 6, ← toMat16_trans]
    decide +kernel
  have hPF : intToR PF16 = toR ⟨pf16L, 0⟩ := by rw [toR_zero_exp, toMat16_pf16L]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    unfold weilU
    rw [hPF, ← toR_rawMul, ← toR_rawMul, hcomm k hk]
    simp
  · intro heq
    unfold weilU at heq
    rw [hPF, ← toR_rawMul, ← toR_rawMul] at heq
    simp only [Nat.zero_add, Nat.add_zero] at heq
    exact hne5 (toR_inj_same_exp heq)
  · have : (1 + intToR PF16) * (weilU 8 + weilU 6) =
        ((Real.sqrt 2)⁻¹ : ℝ) • intToR ((1 + PF16) * (weilA 8 + weilA 6)) := by
      rw [weilU_eq_smul, weilU_eq_smul, ← smul_add, Matrix.mul_smul, ← intToR_one, ← intToR_add,
        ← intToR_add, ← intToR_mul]
    rw [this, hplus]
    ext i j; simp [intToR]
  · have : (1 - intToR PF16) * (weilU 8 + (weilU 6)ᵀ) =
        ((Real.sqrt 2)⁻¹ : ℝ) • intToR ((1 - PF16) * (weilA 8 + (weilA 6)ᵀ)) := by
      rw [weilU_eq_smul, weilU_eq_smul, Matrix.transpose_smul, ← intToR_transpose, ← smul_add,
        Matrix.mul_smul, ← intToR_one, sub_eq_add_neg, ← intToR_neg, ← intToR_add, ← intToR_add,
        ← intToR_mul]
      rfl
    rw [this, hminus]
    ext i j; simp [intToR]

/-- **Theorem 4 (Exact symmetric/skew walk sums `H_8 = 0`, `H_9 = sqrt(2)*I`, `sqrt(2)*S_8 = K_8`, `sqrt(2)*S_9 = I + K_9` over `ℝ`, `CRY-305`, Hostile Read G):** -/
theorem weilU_symm_sums :
    (∑ k : Fin 8, (weilU k.castSucc + (weilU k.castSucc)ᵀ)) = 0 ∧
    (∑ k : Fin 9, (weilU k + (weilU k)ᵀ)) = (Real.sqrt 2) • (1 : Matrix (Fin 16) (Fin 16) ℝ) ∧
    (Real.sqrt 2) • (∑ k : Fin 8, weilU k.castSucc) = ∑ k : Fin 8, intToR (hatT k.castSucc) ∧
    (Real.sqrt 2) • (∑ k : Fin 9, weilU k) = 1 + ∑ k : Fin 9, intToR (hatT k) := by
  have h8 : (∑ k : Fin 8, (weilA k.castSucc + (weilA k.castSucc)ᵀ)) = 0 := by
    have hA : ∀ k : Fin 9, weilA k + (weilA k)ᵀ = (2 * weilSign k) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
      intro k
      unfold weilA
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, (hatT_skew_and_sq k).1]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      ring
    simp_rw [hA, ← Finset.sum_smul]
    have hs : (∑ k : Fin 8, 2 * weilSign k.castSucc) = 0 := by decide
    rw [hs, zero_smul]
  have h9 : (∑ k : Fin 9, (weilA k + (weilA k)ᵀ)) = (2 : ℤ) • 1 := by
    have hA : ∀ k : Fin 9, weilA k + (weilA k)ᵀ = (2 * weilSign k) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
      intro k
      unfold weilA
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, (hatT_skew_and_sq k).1]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      ring
    simp_rw [hA, ← Finset.sum_smul]
    have hs : (∑ k : Fin 9, 2 * weilSign k) = 2 := by decide
    rw [hs]
  have hs8 : (∑ k : Fin 8, weilA k.castSucc) = ∑ k : Fin 8, hatT k.castSucc := by
    unfold weilA
    rw [Finset.sum_add_distrib, ← Finset.sum_smul]
    have hs : (∑ k : Fin 8, weilSign k.castSucc) = 0 := by decide
    rw [hs, zero_smul, zero_add]
  have hs9 : (∑ k : Fin 9, weilA k) = 1 + ∑ k : Fin 9, hatT k := by
    unfold weilA
    rw [Finset.sum_add_distrib, ← Finset.sum_smul]
    have hs : (∑ k : Fin 9, weilSign k) = 1 := by decide
    rw [hs, one_smul]
  have hsqrt : (Real.sqrt 2 : ℝ) * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  have h2sqrt : ((Real.sqrt 2)⁻¹ : ℝ) * 2 = Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    calc (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by rw [hsq]
      _ = ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * Real.sqrt 2 := by ring
      _ = Real.sqrt 2 := by rw [inv_mul_cancel₀ hne, one_mul]
  have hsum_cast : ∀ {n : ℕ} (f : Fin n → Matrix (Fin 16) (Fin 16) ℤ),
      (∑ k : Fin n, intToR (f k)) = intToR (∑ k : Fin n, f k) := by
    intro n f; ext i j; simp [intToR, Matrix.sum_apply]
  have hU : ∀ k : Fin 9, weilU k = ((Real.sqrt 2)⁻¹ : ℝ) • intToR (weilA k) := weilU_eq_smul
  have hUT : ∀ k : Fin 9, (weilU k)ᵀ = ((Real.sqrt 2)⁻¹ : ℝ) • intToR (weilA k)ᵀ := fun k => by
    rw [hU, Matrix.transpose_smul, intToR_transpose]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [hUT, hU, ← smul_add, ← intToR_add, ← Finset.smul_sum, hsum_cast, h8]
    ext i j; simp [intToR]
  · simp_rw [hUT, hU, ← smul_add, ← intToR_add, ← Finset.smul_sum, hsum_cast, h9, intToR_smul,
      intToR_one, smul_smul]
    push_cast
    rw [h2sqrt]
  · simp_rw [hU, ← Finset.smul_sum, smul_smul, hsqrt, one_smul, hsum_cast, hs8]
  · simp_rw [hU, ← Finset.smul_sum, smul_smul, hsqrt, one_smul, hsum_cast, hs9, intToR_add, intToR_one]

/-! ## §2b Exact depth-1 checkpoints for `wThetaWord`, `U_W8`, `U_W9`, `U_F9`, and `U_G9` -/

noncomputable def weilWord (l : List (Fin 9)) : Matrix (Fin 16) (Fin 16) ℝ :=
  l.foldl (fun acc k => weilU k * acc) 1

def wThetaWord : List (Fin 9) :=
  [2, 3, 1, 4, 3, 2, 5, 4, 3, 1, 6, 5, 4, 3, 2, 0, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7]

def wordUW8 : List (Fin 9) := [1, 2, 4, 6, 0, 3, 5, 7]
def wordUW9 : List (Fin 9) := [1, 2, 4, 6, 8, 0, 3, 5, 7]
def wordUF9 : List (Fin 9) := [1, 2, 4, 6, 8]
def wordUG9 : List (Fin 9) := [0, 3, 5, 7]

theorem toR_step (k : Fin 9) (a b : Dyadic16) (h : dMul ⟨weilAL k, 1⟩ a = b) :
    weilU k * toR a = toR b := by
  unfold weilU
  rw [← toR_dMul, h]

theorem toR_mul_eq (a b c : Dyadic16) (h : dMul a b = c) :
    toR a * toR b = toR c := by
  rw [← toR_dMul, h]

theorem toR_oneD : toR ⟨oneL, 0⟩ = 1 := by
  rw [toR_zero_exp, toMat16_oneL, intToR_one]

theorem toR_negOneD : toR ⟨negOneL, 0⟩ = -1 := by
  rw [toR_zero_exp, toMat16_negOneL, intToR_neg, intToR_one]

theorem toR_ne_pm_one_of_offdiag (d : Dyadic16) (i j : Fin 16) (hij : i ≠ j)
    (hnz : toMat16 d.mat i j ≠ 0) :
    toR d ≠ 1 ∧ toR d ≠ -1 := by
  have hne_s : ((Real.sqrt 2)⁻¹ : ℝ) ^ d.exp ≠ 0 := by positivity
  have hne_m : (toMat16 d.mat i j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnz
  have hne_prod : toR d i j ≠ 0 := by
    simp only [toR, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact mul_ne_zero hne_s hne_m
  constructor
  · intro heq
    have h0 := congrFun (congrFun heq i) j
    simp [Matrix.one_apply_ne hij] at h0
    exact hne_prod h0
  · intro heq
    have h0 := congrFun (congrFun heq i) j
    simp [Matrix.one_apply_ne hij] at h0
    exact hne_prod h0

private def wt1 : Dyadic16 :=
  ⟨[
    [-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1]
  ], 1⟩

private def wt2 : Dyadic16 :=
  ⟨[
    [-1,-1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,-1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,-1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,-1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,1,1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,-1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,1,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,1,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,-1,-1]
  ], 2⟩

private def wt3 : Dyadic16 :=
  ⟨[
    [1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0]
  ], 1⟩

private def wt4 : Dyadic16 :=
  ⟨[
    [-1,-1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,-1,1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,-1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,-1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,-1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,-1,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,1,-1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,1,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,1,-1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,1,1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1,1]
  ], 2⟩

private def wt5 : Dyadic16 :=
  ⟨[
    [0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1]
  ], 1⟩

private def wt6 : Dyadic16 :=
  ⟨[
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1]
  ], 0⟩

private def wt7 : Dyadic16 :=
  ⟨[
    [0,0,-1,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0,0],
    [1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,-1],
    [0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0],
    [1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1]
  ], 1⟩

private def wt8 : Dyadic16 :=
  ⟨[
    [0,0,1,1,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,-1,1,0,0,0,0,0,0,1,-1,0,0,0,0],
    [-1,1,0,0,0,0,0,0,1,-1,0,0,0,0,0,0],
    [-1,-1,0,0,0,0,0,0,1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,1,0,0,0,0,0,0,1,1],
    [0,0,0,0,0,0,-1,1,0,0,0,0,0,0,-1,1],
    [0,0,0,0,-1,1,0,0,0,0,0,0,-1,1,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,-1,-1,0,0],
    [-1,-1,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0],
    [1,-1,0,0,0,0,0,0,1,-1,0,0,0,0,0,0],
    [0,0,-1,1,0,0,0,0,0,0,-1,1,0,0,0,0],
    [0,0,-1,-1,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,1,1,0,0],
    [0,0,0,0,1,-1,0,0,0,0,0,0,-1,1,0,0],
    [0,0,0,0,0,0,-1,1,0,0,0,0,0,0,1,-1],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,1,1]
  ], 2⟩

private def wt9 : Dyadic16 :=
  ⟨[
    [1,-1,1,1,0,0,0,0,-1,1,-1,-1,0,0,0,0],
    [1,1,-1,1,0,0,0,0,-1,-1,1,-1,0,0,0,0],
    [-1,1,1,1,0,0,0,0,1,-1,-1,-1,0,0,0,0],
    [-1,-1,-1,1,0,0,0,0,1,1,1,-1,0,0,0,0],
    [0,0,0,0,1,-1,1,1,0,0,0,0,1,-1,1,1],
    [0,0,0,0,1,1,-1,1,0,0,0,0,1,1,-1,1],
    [0,0,0,0,-1,1,1,1,0,0,0,0,-1,1,1,1],
    [0,0,0,0,-1,-1,-1,1,0,0,0,0,-1,-1,-1,1],
    [-1,-1,1,-1,0,0,0,0,-1,-1,1,-1,0,0,0,0],
    [1,-1,1,1,0,0,0,0,1,-1,1,1,0,0,0,0],
    [-1,-1,-1,1,0,0,0,0,-1,-1,-1,1,0,0,0,0],
    [1,-1,-1,-1,0,0,0,0,1,-1,-1,-1,0,0,0,0],
    [0,0,0,0,-1,-1,1,-1,0,0,0,0,1,1,-1,1],
    [0,0,0,0,1,-1,1,1,0,0,0,0,-1,1,-1,-1],
    [0,0,0,0,-1,-1,-1,1,0,0,0,0,1,1,1,-1],
    [0,0,0,0,1,-1,-1,-1,0,0,0,0,-1,1,1,1]
  ], 3⟩

private def wt10 : Dyadic16 :=
  ⟨[
    [0,1,-1,0,0,0,0,0,0,-1,1,0,0,0,0,0],
    [-1,0,0,-1,0,0,0,0,1,0,0,1,0,0,0,0],
    [1,0,0,-1,0,0,0,0,-1,0,0,1,0,0,0,0],
    [0,1,1,0,0,0,0,0,0,-1,-1,0,0,0,0,0],
    [0,0,0,0,0,1,-1,0,0,0,0,0,0,1,-1,0],
    [0,0,0,0,-1,0,0,-1,0,0,0,0,-1,0,0,-1],
    [0,0,0,0,1,0,0,-1,0,0,0,0,1,0,0,-1],
    [0,0,0,0,0,1,1,0,0,0,0,0,0,1,1,0],
    [0,1,-1,0,0,0,0,0,0,1,-1,0,0,0,0,0],
    [-1,0,0,-1,0,0,0,0,-1,0,0,-1,0,0,0,0],
    [1,0,0,-1,0,0,0,0,1,0,0,-1,0,0,0,0],
    [0,1,1,0,0,0,0,0,0,1,1,0,0,0,0,0],
    [0,0,0,0,0,1,-1,0,0,0,0,0,0,-1,1,0],
    [0,0,0,0,-1,0,0,-1,0,0,0,0,1,0,0,1],
    [0,0,0,0,1,0,0,-1,0,0,0,0,-1,0,0,1],
    [0,0,0,0,0,1,1,0,0,0,0,0,0,-1,-1,0]
  ], 2⟩

private def wt11 : Dyadic16 :=
  ⟨[
    [1,-1,1,1,0,0,0,0,-1,1,-1,-1,0,0,0,0],
    [1,1,-1,1,0,0,0,0,-1,-1,1,-1,0,0,0,0],
    [-1,-1,-1,1,0,0,0,0,1,1,1,-1,0,0,0,0],
    [1,-1,-1,-1,0,0,0,0,-1,1,1,1,0,0,0,0],
    [0,0,0,0,1,-1,1,1,0,0,0,0,1,-1,1,1],
    [0,0,0,0,1,1,-1,1,0,0,0,0,1,1,-1,1],
    [0,0,0,0,-1,-1,-1,1,0,0,0,0,-1,-1,-1,1],
    [0,0,0,0,1,-1,-1,-1,0,0,0,0,1,-1,-1,-1],
    [-1,-1,1,-1,0,0,0,0,-1,-1,1,-1,0,0,0,0],
    [1,-1,1,1,0,0,0,0,1,-1,1,1,0,0,0,0],
    [-1,1,1,1,0,0,0,0,-1,1,1,1,0,0,0,0],
    [-1,-1,-1,1,0,0,0,0,-1,-1,-1,1,0,0,0,0],
    [0,0,0,0,-1,-1,1,-1,0,0,0,0,1,1,-1,1],
    [0,0,0,0,1,-1,1,1,0,0,0,0,-1,1,-1,-1],
    [0,0,0,0,-1,1,1,1,0,0,0,0,1,-1,-1,-1],
    [0,0,0,0,-1,-1,-1,1,0,0,0,0,1,1,1,-1]
  ], 3⟩

private def wt12 : Dyadic16 :=
  ⟨[
    [0,0,1,1,0,0,0,0,-1,1,0,0,0,0,0,0],
    [0,0,-1,1,0,0,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,-1,1,0,0,0,0,1,1,0,0,0,0,0,0],
    [0,0,-1,-1,0,0,0,0,-1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,1,0,0,0,0,1,-1,0,0],
    [0,0,0,0,0,0,-1,1,0,0,0,0,1,1,0,0],
    [0,0,0,0,0,0,-1,1,0,0,0,0,-1,-1,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,1,-1,0,0],
    [-1,-1,0,0,0,0,0,0,0,0,1,-1,0,0,0,0],
    [1,-1,0,0,0,0,0,0,0,0,1,1,0,0,0,0],
    [-1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0],
    [-1,-1,0,0,0,0,0,0,0,0,-1,1,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,-1,1],
    [0,0,0,0,1,-1,0,0,0,0,0,0,0,0,-1,-1],
    [0,0,0,0,-1,1,0,0,0,0,0,0,0,0,-1,-1],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,1,-1]
  ], 2⟩

private def wt13 : Dyadic16 :=
  ⟨[
    [0,0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0],
    [0,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,-1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1]
  ], 1⟩

private def wt14 : Dyadic16 :=
  ⟨[
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
  ], 0⟩

private def wt15 : Dyadic16 :=
  ⟨[
    [0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0],
    [0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0],
    [0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0],
    [0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1]
  ], 1⟩

private def wt16 : Dyadic16 :=
  ⟨[
    [0,0,0,0,0,0,0,0,-1,-1,0,0,1,-1,0,0],
    [0,0,0,0,0,0,0,0,1,-1,0,0,1,1,0,0],
    [0,0,1,1,0,0,-1,1,0,0,0,0,0,0,0,0],
    [0,0,-1,1,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,1,0,0,1,-1,0,0],
    [0,0,0,0,0,0,0,0,-1,1,0,0,1,1,0,0],
    [0,0,-1,-1,0,0,-1,1,0,0,0,0,0,0,0,0],
    [0,0,1,-1,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [-1,-1,0,0,1,-1,0,0,0,0,0,0,0,0,0,0],
    [1,-1,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,1,0,0,-1,1],
    [0,0,0,0,0,0,0,0,0,0,-1,1,0,0,-1,-1],
    [1,1,0,0,1,-1,0,0,0,0,0,0,0,0,0,0],
    [-1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,-1,1],
    [0,0,0,0,0,0,0,0,0,0,1,-1,0,0,-1,-1]
  ], 2⟩

private def wt17 : Dyadic16 :=
  ⟨[
    [0,0,1,1,0,0,-1,1,-1,-1,0,0,1,-1,0,0],
    [0,0,1,-1,0,0,1,1,1,-1,0,0,1,1,0,0],
    [0,0,1,1,0,0,-1,1,1,1,0,0,-1,1,0,0],
    [0,0,-1,1,0,0,-1,-1,1,-1,0,0,1,1,0,0],
    [0,0,-1,-1,0,0,-1,1,1,1,0,0,1,-1,0,0],
    [0,0,-1,1,0,0,1,1,-1,1,0,0,1,1,0,0],
    [0,0,-1,-1,0,0,-1,1,-1,-1,0,0,-1,1,0,0],
    [0,0,1,-1,0,0,-1,-1,-1,1,0,0,1,1,0,0],
    [-1,-1,0,0,1,-1,0,0,0,0,1,1,0,0,-1,1],
    [1,-1,0,0,1,1,0,0,0,0,1,-1,0,0,1,1],
    [1,1,0,0,-1,1,0,0,0,0,1,1,0,0,-1,1],
    [1,-1,0,0,1,1,0,0,0,0,-1,1,0,0,-1,-1],
    [1,1,0,0,1,-1,0,0,0,0,-1,-1,0,0,-1,1],
    [-1,1,0,0,1,1,0,0,0,0,-1,1,0,0,1,1],
    [-1,-1,0,0,-1,1,0,0,0,0,-1,-1,0,0,-1,1],
    [-1,1,0,0,1,1,0,0,0,0,1,-1,0,0,-1,-1]
  ], 3⟩

private def wt18 : Dyadic16 :=
  ⟨[
    [0,0,-1,0,0,0,0,-1,0,1,0,0,-1,0,0,0],
    [0,0,0,1,0,0,-1,0,-1,0,0,0,0,-1,0,0],
    [0,0,0,-1,0,0,1,0,-1,0,0,0,0,-1,0,0],
    [0,0,1,0,0,0,0,1,0,1,0,0,-1,0,0,0],
    [0,0,1,0,0,0,0,-1,0,-1,0,0,-1,0,0,0],
    [0,0,0,-1,0,0,-1,0,1,0,0,0,0,-1,0,0],
    [0,0,0,1,0,0,1,0,1,0,0,0,0,-1,0,0],
    [0,0,-1,0,0,0,0,1,0,-1,0,0,-1,0,0,0],
    [1,0,0,0,0,1,0,0,0,0,0,-1,0,0,1,0],
    [0,1,0,0,-1,0,0,0,0,0,-1,0,0,0,0,-1],
    [0,-1,0,0,1,0,0,0,0,0,-1,0,0,0,0,-1],
    [-1,0,0,0,0,-1,0,0,0,0,0,-1,0,0,1,0],
    [-1,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0],
    [0,-1,0,0,-1,0,0,0,0,0,1,0,0,0,0,-1],
    [0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,-1],
    [1,0,0,0,0,-1,0,0,0,0,0,1,0,0,1,0]
  ], 2⟩

private def wt19 : Dyadic16 :=
  ⟨[
    [0,-1,-1,0,1,0,0,-1,0,1,-1,0,-1,0,0,-1],
    [-1,0,0,1,0,-1,-1,0,-1,0,0,-1,0,-1,1,0],
    [-1,0,0,-1,0,-1,1,0,-1,0,0,1,0,-1,-1,0],
    [0,-1,1,0,1,0,0,1,0,1,1,0,-1,0,0,1],
    [0,1,1,0,1,0,0,-1,0,-1,1,0,-1,0,0,-1],
    [1,0,0,-1,0,-1,-1,0,1,0,0,1,0,-1,1,0],
    [1,0,0,1,0,-1,1,0,1,0,0,-1,0,-1,-1,0],
    [0,1,-1,0,1,0,0,1,0,-1,-1,0,-1,0,0,1],
    [1,0,0,-1,0,1,1,0,-1,0,0,-1,0,-1,1,0],
    [0,1,1,0,-1,0,0,1,0,1,-1,0,-1,0,0,-1],
    [0,-1,1,0,1,0,0,1,0,-1,-1,0,1,0,0,-1],
    [-1,0,0,-1,0,-1,1,0,1,0,0,-1,0,1,1,0],
    [-1,0,0,1,0,1,1,0,1,0,0,1,0,-1,1,0],
    [0,-1,-1,0,-1,0,0,1,0,-1,1,0,-1,0,0,-1],
    [0,1,-1,0,1,0,0,1,0,1,1,0,1,0,0,-1],
    [1,0,0,1,0,-1,1,0,-1,0,0,1,0,1,1,0]
  ], 3⟩

private def wt20 : Dyadic16 :=
  ⟨[
    [1,1,1,-1,-1,1,1,1,1,-1,1,1,1,1,-1,1],
    [1,-1,-1,-1,1,1,1,-1,1,1,-1,1,-1,1,-1,-1],
    [1,-1,1,1,1,1,-1,1,1,1,1,-1,-1,1,1,1],
    [1,1,-1,1,-1,1,-1,-1,1,-1,-1,-1,1,1,1,-1],
    [-1,-1,-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1,1],
    [-1,1,1,1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1],
    [-1,1,-1,-1,1,1,-1,1,-1,-1,-1,1,-1,1,1,1],
    [-1,-1,1,-1,-1,1,-1,-1,-1,1,1,1,1,1,1,-1],
    [-1,-1,-1,1,1,-1,-1,-1,1,-1,1,1,1,1,-1,1],
    [1,-1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,-1,1,1],
    [-1,1,-1,-1,-1,-1,1,-1,1,1,1,-1,-1,1,1,1],
    [1,1,-1,1,-1,1,-1,-1,-1,1,1,1,-1,-1,-1,1],
    [1,1,1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1,1],
    [-1,1,1,1,1,1,1,-1,1,1,-1,1,1,-1,1,1],
    [1,-1,1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1,1],
    [-1,-1,1,-1,-1,1,-1,-1,1,-1,-1,-1,-1,-1,-1,1]
  ], 4⟩

private def wt21 : Dyadic16 :=
  ⟨[
    [0,1,0,-1,-1,0,1,0,0,-1,0,1,1,0,-1,0],
    [0,-1,0,-1,1,0,1,0,0,1,0,1,-1,0,-1,0],
    [1,0,1,0,0,1,0,1,1,0,1,0,0,1,0,1],
    [1,0,-1,0,0,1,0,-1,1,0,-1,0,0,1,0,-1],
    [0,-1,0,1,-1,0,1,0,0,1,0,-1,1,0,-1,0],
    [0,1,0,1,1,0,1,0,0,-1,0,-1,-1,0,-1,0],
    [-1,0,-1,0,0,1,0,1,-1,0,-1,0,0,1,0,1],
    [-1,0,1,0,0,1,0,-1,-1,0,1,0,0,1,0,-1],
    [0,-1,0,1,1,0,-1,0,0,-1,0,1,1,0,-1,0],
    [0,-1,0,-1,1,0,1,0,0,-1,0,-1,1,0,1,0],
    [-1,0,-1,0,0,-1,0,-1,1,0,1,0,0,1,0,1],
    [1,0,-1,0,0,1,0,-1,-1,0,1,0,0,-1,0,1],
    [0,1,0,-1,1,0,-1,0,0,1,0,-1,1,0,-1,0],
    [0,1,0,1,1,0,1,0,0,1,0,1,1,0,1,0],
    [1,0,1,0,0,-1,0,-1,-1,0,-1,0,0,1,0,1],
    [-1,0,1,0,0,1,0,-1,1,0,-1,0,0,-1,0,1]
  ], 3⟩

private def wt22 : Dyadic16 :=
  ⟨[
    [0,-1,0,0,1,0,0,0,0,1,0,0,-1,0,0,0],
    [0,0,0,1,0,0,-1,0,0,0,0,-1,0,0,1,0],
    [-1,0,0,0,0,-1,0,0,-1,0,0,0,0,-1,0,0],
    [0,0,1,0,0,0,0,1,0,0,1,0,0,0,0,1],
    [0,1,0,0,1,0,0,0,0,-1,0,0,-1,0,0,0],
    [0,0,0,-1,0,0,-1,0,0,0,0,1,0,0,1,0],
    [1,0,0,0,0,-1,0,0,1,0,0,0,0,-1,0,0],
    [0,0,-1,0,0,0,0,1,0,0,-1,0,0,0,0,1],
    [0,1,0,0,-1,0,0,0,0,1,0,0,-1,0,0,0],
    [0,0,0,1,0,0,-1,0,0,0,0,1,0,0,-1,0],
    [1,0,0,0,0,1,0,0,-1,0,0,0,0,-1,0,0],
    [0,0,1,0,0,0,0,1,0,0,-1,0,0,0,0,-1],
    [0,-1,0,0,-1,0,0,0,0,-1,0,0,-1,0,0,0],
    [0,0,0,-1,0,0,-1,0,0,0,0,-1,0,0,-1,0],
    [-1,0,0,0,0,1,0,0,1,0,0,0,0,-1,0,0],
    [0,0,-1,0,0,0,0,1,0,0,1,0,0,0,0,-1]
  ], 2⟩

private def wt23 : Dyadic16 :=
  ⟨[
    [0,1,0,-1,-1,0,1,0,0,-1,0,1,1,0,-1,0],
    [0,-1,0,-1,1,0,1,0,0,1,0,1,-1,0,-1,0],
    [1,0,1,0,0,1,0,1,1,0,1,0,0,1,0,1],
    [1,0,-1,0,0,1,0,-1,1,0,-1,0,0,1,0,-1],
    [0,-1,0,-1,-1,0,-1,0,0,1,0,1,1,0,1,0],
    [0,-1,0,1,-1,0,1,0,0,1,0,-1,1,0,-1,0],
    [-1,0,1,0,0,1,0,-1,-1,0,1,0,0,1,0,-1],
    [1,0,1,0,0,-1,0,-1,1,0,1,0,0,-1,0,-1],
    [0,-1,0,1,1,0,-1,0,0,-1,0,1,1,0,-1,0],
    [0,-1,0,-1,1,0,1,0,0,-1,0,-1,1,0,1,0],
    [-1,0,-1,0,0,-1,0,-1,1,0,1,0,0,1,0,1],
    [1,0,-1,0,0,1,0,-1,-1,0,1,0,0,-1,0,1],
    [0,1,0,1,1,0,1,0,0,1,0,1,1,0,1,0],
    [0,-1,0,1,-1,0,1,0,0,-1,0,1,-1,0,1,0],
    [1,0,-1,0,0,-1,0,1,-1,0,1,0,0,1,0,-1],
    [1,0,1,0,0,-1,0,-1,-1,0,-1,0,0,1,0,1]
  ], 3⟩

private def wt24 : Dyadic16 :=
  ⟨[
    [-1,1,-1,-1,-1,-1,1,-1,-1,-1,-1,1,1,-1,-1,-1],
    [-1,-1,1,-1,1,-1,1,1,-1,1,1,1,-1,-1,-1,1],
    [1,1,1,-1,-1,1,1,1,1,-1,1,1,1,1,-1,1],
    [1,-1,-1,-1,1,1,1,-1,1,1,-1,1,-1,1,-1,-1],
    [1,-1,-1,-1,-1,-1,-1,1,1,1,-1,1,1,-1,1,1],
    [-1,-1,-1,1,-1,1,1,1,-1,1,-1,-1,1,1,-1,1],
    [-1,-1,1,-1,-1,1,-1,-1,-1,1,1,1,1,1,1,-1],
    [1,-1,1,1,-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1],
    [1,-1,1,1,1,1,-1,1,-1,-1,-1,1,1,-1,-1,-1],
    [-1,-1,1,-1,1,-1,1,1,1,-1,-1,-1,1,1,1,-1],
    [-1,-1,-1,1,1,-1,-1,-1,1,-1,1,1,1,1,-1,1],
    [1,-1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,-1,1,1],
    [-1,1,1,1,1,1,1,-1,1,1,-1,1,1,-1,1,1],
    [-1,-1,-1,1,-1,1,1,1,1,-1,1,1,-1,-1,1,-1],
    [1,1,-1,1,1,-1,1,1,-1,1,1,1,1,1,1,-1],
    [1,-1,1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1,1]
  ], 4⟩

private def wt25 : Dyadic16 :=
  ⟨[
    [1,0,0,1,0,1,-1,0,1,0,0,-1,0,1,1,0],
    [0,1,-1,0,-1,0,0,-1,0,-1,-1,0,1,0,0,-1],
    [0,-1,-1,0,1,0,0,-1,0,1,-1,0,-1,0,0,-1],
    [-1,0,0,1,0,-1,-1,0,-1,0,0,-1,0,-1,1,0],
    [0,1,1,0,1,0,0,-1,0,-1,1,0,-1,0,0,-1],
    [1,0,0,-1,0,-1,-1,0,1,0,0,1,0,-1,1,0],
    [1,0,0,1,0,-1,1,0,1,0,0,-1,0,-1,-1,0],
    [0,1,-1,0,1,0,0,1,0,-1,-1,0,-1,0,0,1],
    [0,1,-1,0,-1,0,0,-1,0,1,1,0,-1,0,0,1],
    [1,0,0,1,0,1,-1,0,-1,0,0,1,0,-1,-1,0],
    [1,0,0,-1,0,1,1,0,-1,0,0,-1,0,-1,1,0],
    [0,1,1,0,-1,0,0,1,0,1,-1,0,-1,0,0,-1],
    [1,0,0,-1,0,-1,-1,0,-1,0,0,-1,0,1,-1,0],
    [0,1,1,0,1,0,0,-1,0,1,-1,0,1,0,0,1],
    [0,-1,1,0,-1,0,0,-1,0,-1,-1,0,-1,0,0,1],
    [-1,0,0,-1,0,1,-1,0,1,0,0,-1,0,-1,-1,0]
  ], 3⟩

private def wt26 : Dyadic16 :=
  ⟨[
    [1,0,0,0,0,1,0,0,0,0,0,-1,0,0,1,0],
    [0,1,0,0,-1,0,0,0,0,0,-1,0,0,0,0,-1],
    [0,-1,0,0,1,0,0,0,0,0,-1,0,0,0,0,-1],
    [-1,0,0,0,0,-1,0,0,0,0,0,-1,0,0,1,0],
    [0,0,1,0,0,0,0,-1,0,-1,0,0,-1,0,0,0],
    [0,0,0,-1,0,0,-1,0,1,0,0,0,0,-1,0,0],
    [0,0,0,1,0,0,1,0,1,0,0,0,0,-1,0,0],
    [0,0,-1,0,0,0,0,1,0,-1,0,0,-1,0,0,0],
    [0,0,-1,0,0,0,0,-1,0,1,0,0,-1,0,0,0],
    [0,0,0,1,0,0,-1,0,-1,0,0,0,0,-1,0,0],
    [0,0,0,-1,0,0,1,0,-1,0,0,0,0,-1,0,0],
    [0,0,1,0,0,0,0,1,0,1,0,0,-1,0,0,0],
    [1,0,0,0,0,-1,0,0,0,0,0,-1,0,0,-1,0],
    [0,1,0,0,1,0,0,0,0,0,-1,0,0,0,0,1],
    [0,-1,0,0,-1,0,0,0,0,0,-1,0,0,0,0,1],
    [-1,0,0,0,0,1,0,0,0,0,0,-1,0,0,-1,0]
  ], 2⟩

private def wt27 : Dyadic16 :=
  ⟨[
    [-1,-1,0,0,1,-1,0,0,0,0,1,1,0,0,-1,1],
    [1,-1,0,0,1,1,0,0,0,0,1,-1,0,0,1,1],
    [1,1,0,0,-1,1,0,0,0,0,1,1,0,0,-1,1],
    [1,-1,0,0,1,1,0,0,0,0,-1,1,0,0,-1,-1],
    [0,0,-1,1,0,0,1,1,-1,1,0,0,1,1,0,0],
    [0,0,1,1,0,0,1,-1,-1,-1,0,0,-1,1,0,0],
    [0,0,1,-1,0,0,-1,-1,-1,1,0,0,1,1,0,0],
    [0,0,1,1,0,0,1,-1,1,1,0,0,1,-1,0,0],
    [0,0,1,1,0,0,-1,1,-1,-1,0,0,1,-1,0,0],
    [0,0,1,-1,0,0,1,1,1,-1,0,0,1,1,0,0],
    [0,0,1,1,0,0,-1,1,1,1,0,0,-1,1,0,0],
    [0,0,-1,1,0,0,-1,-1,1,-1,0,0,1,1,0,0],
    [-1,1,0,0,1,1,0,0,0,0,-1,1,0,0,1,1],
    [-1,-1,0,0,-1,1,0,0,0,0,1,1,0,0,1,-1],
    [-1,1,0,0,1,1,0,0,0,0,1,-1,0,0,-1,-1],
    [1,1,0,0,1,-1,0,0,0,0,1,1,0,0,1,-1]
  ], 3⟩

private def wt28 : Dyadic16 :=
  ⟨[
    [0,0,0,0,0,0,0,0,0,0,1,1,0,0,-1,1],
    [0,0,0,0,0,0,0,0,0,0,1,-1,0,0,1,1],
    [1,1,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [1,-1,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,1,0,0,1,1,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,0,0,-1,1,0,0],
    [0,0,1,-1,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,1,1,0,0,1,-1,0,0,0,0,0,0,0,0],
    [0,0,1,1,0,0,-1,1,0,0,0,0,0,0,0,0],
    [0,0,1,-1,0,0,1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,1,0,0,-1,1,0,0],
    [0,0,0,0,0,0,0,0,1,-1,0,0,1,1,0,0],
    [-1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
    [-1,-1,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,-1,0,0,-1,-1],
    [0,0,0,0,0,0,0,0,0,0,1,1,0,0,1,-1]
  ], 2⟩

private def wt28_u0 : Dyadic16 :=
  ⟨[
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,0],
    [1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,-1,0,0,0],
    [0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,1,0,0,0],
    [-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,-1],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0]
  ], 1⟩

private def wt28_T : Dyadic16 :=
  ⟨[
    [0,0,1,1,0,0,0,0,0,0,0,0,-1,-1,0,0],
    [0,0,1,-1,0,0,0,0,0,0,0,0,1,-1,0,0],
    [0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,1,1,-1,0,0,0,0,0,0],
    [0,0,-1,1,0,0,0,0,0,0,0,0,1,-1,0,0],
    [0,0,1,1,0,0,0,0,0,0,0,0,1,1,0,0],
    [0,0,0,0,0,0,-1,1,-1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,1,1,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,1,1,0,0,0,0],
    [0,0,0,0,1,-1,0,0,0,0,1,-1,0,0,0,0],
    [1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
    [1,-1,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],
    [0,0,0,0,1,-1,0,0,0,0,-1,1,0,0,0,0],
    [0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0],
    [-1,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],
    [1,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1]
  ], 2⟩

/-- **Theorem 5 (`U_9 in G_E8 = <U_1..U_8>` over `ℝ`, `CRY-311`):**
the explicit length-28 `E8` word `w = weilWord wThetaWord` (using ONLY `U_0..U_7`) conjugates `U_0`
identically to `U_8` (`U_w * U_1 * U_wᵀ = U_9`)! Hence `G_E9 = G_E8`. -/
theorem U9_in_GE8_exact :
    (∀ k ∈ wThetaWord, k ≠ 8) ∧
    weilWord wThetaWord * weilU 0 * (weilWord wThetaWord)ᵀ = weilU 8 := by
  have hmem : ∀ k ∈ wThetaWord, k ≠ 8 := by decide
  have hs1 : dMul ⟨weilAL 2, 1⟩ ⟨oneL, 0⟩ = wt1 := by decide +kernel
  have hs2 : dMul ⟨weilAL 3, 1⟩ wt1 = wt2 := by decide +kernel
  have hs3 : dMul ⟨weilAL 1, 1⟩ wt2 = wt3 := by decide +kernel
  have hs4 : dMul ⟨weilAL 4, 1⟩ wt3 = wt4 := by decide +kernel
  have hs5 : dMul ⟨weilAL 3, 1⟩ wt4 = wt5 := by decide +kernel
  have hs6 : dMul ⟨weilAL 2, 1⟩ wt5 = wt6 := by decide +kernel
  have hs7 : dMul ⟨weilAL 5, 1⟩ wt6 = wt7 := by decide +kernel
  have hs8 : dMul ⟨weilAL 4, 1⟩ wt7 = wt8 := by decide +kernel
  have hs9 : dMul ⟨weilAL 3, 1⟩ wt8 = wt9 := by decide +kernel
  have hs10 : dMul ⟨weilAL 1, 1⟩ wt9 = wt10 := by decide +kernel
  have hs11 : dMul ⟨weilAL 6, 1⟩ wt10 = wt11 := by decide +kernel
  have hs12 : dMul ⟨weilAL 5, 1⟩ wt11 = wt12 := by decide +kernel
  have hs13 : dMul ⟨weilAL 4, 1⟩ wt12 = wt13 := by decide +kernel
  have hs14 : dMul ⟨weilAL 3, 1⟩ wt13 = wt14 := by decide +kernel
  have hs15 : dMul ⟨weilAL 2, 1⟩ wt14 = wt15 := by decide +kernel
  have hs16 : dMul ⟨weilAL 0, 1⟩ wt15 = wt16 := by decide +kernel
  have hs17 : dMul ⟨weilAL 7, 1⟩ wt16 = wt17 := by decide +kernel
  have hs18 : dMul ⟨weilAL 6, 1⟩ wt17 = wt18 := by decide +kernel
  have hs19 : dMul ⟨weilAL 5, 1⟩ wt18 = wt19 := by decide +kernel
  have hs20 : dMul ⟨weilAL 4, 1⟩ wt19 = wt20 := by decide +kernel
  have hs21 : dMul ⟨weilAL 3, 1⟩ wt20 = wt21 := by decide +kernel
  have hs22 : dMul ⟨weilAL 1, 1⟩ wt21 = wt22 := by decide +kernel
  have hs23 : dMul ⟨weilAL 2, 1⟩ wt22 = wt23 := by decide +kernel
  have hs24 : dMul ⟨weilAL 3, 1⟩ wt23 = wt24 := by decide +kernel
  have hs25 : dMul ⟨weilAL 4, 1⟩ wt24 = wt25 := by decide +kernel
  have hs26 : dMul ⟨weilAL 5, 1⟩ wt25 = wt26 := by decide +kernel
  have hs27 : dMul ⟨weilAL 6, 1⟩ wt26 = wt27 := by decide +kernel
  have hs28 : dMul ⟨weilAL 7, 1⟩ wt27 = wt28 := by decide +kernel
  have hword : weilWord wThetaWord = toR wt28 := by
    unfold weilWord wThetaWord
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← toR_oneD]
    rw [toR_step 2 _ _ hs1, toR_step 3 _ _ hs2, toR_step 1 _ _ hs3, toR_step 4 _ _ hs4, toR_step 3 _ _ hs5, toR_step 2 _ _ hs6, toR_step 5 _ _ hs7, toR_step 4 _ _ hs8, toR_step 3 _ _ hs9, toR_step 1 _ _ hs10, toR_step 6 _ _ hs11, toR_step 5 _ _ hs12, toR_step 4 _ _ hs13, toR_step 3 _ _ hs14, toR_step 2 _ _ hs15, toR_step 0 _ _ hs16, toR_step 7 _ _ hs17, toR_step 6 _ _ hs18, toR_step 5 _ _ hs19, toR_step 4 _ _ hs20, toR_step 3 _ _ hs21, toR_step 1 _ _ hs22, toR_step 2 _ _ hs23, toR_step 3 _ _ hs24, toR_step 4 _ _ hs25, toR_step 5 _ _ hs26, toR_step 6 _ _ hs27, toR_step 7 _ _ hs28]
  have hu0 : dMul wt28 ⟨weilAL 0, 1⟩ = wt28_u0 := by decide +kernel
  have htr : matTransL wt28.mat = wt28_T.mat := by decide +kernel
  have hconj : dMul wt28_u0 wt28_T = ⟨weilAL 8, 1⟩ := by decide +kernel
  refine ⟨hmem, ?_⟩
  rw [hword]
  have hT : (toR wt28)ᵀ = toR wt28_T := by
    rw [← toR_transpose]; change toR ⟨matTransL wt28.mat, 2⟩ = toR wt28_T; rw [htr]; rfl
  rw [hT]
  exact calc toR wt28 * weilU 0 * toR wt28_T
      = (toR wt28 * toR ⟨weilAL 0, 1⟩) * toR wt28_T := rfl
    _ = toR wt28_u0 * toR wt28_T := by rw [toR_mul_eq _ _ _ hu0]
    _ = toR ⟨weilAL 8, 1⟩ := toR_mul_eq _ _ _ hconj
    _ = weilU 8 := rfl

private def uf8_1 : Dyadic16 :=
  ⟨[
    [-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1]
  ], 1⟩

private def uf8_2 : Dyadic16 :=
  ⟨[
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
  ], 0⟩

private def uf8_3 : Dyadic16 :=
  ⟨[
    [-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1]
  ], 1⟩

private def ckUF8 : Dyadic16 :=
  ⟨[
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1]
  ], 0⟩

private def ug8_1 : Dyadic16 :=
  ⟨[
    [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0],
    [-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1],
    [0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1]
  ], 1⟩

private def ug8_2 : Dyadic16 :=
  ⟨[
    [1,0,-1,0,1,0,-1,0,0,0,0,0,0,0,0,0],
    [0,1,0,-1,0,1,0,-1,0,0,0,0,0,0,0,0],
    [1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0],
    [0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0],
    [-1,0,1,0,1,0,-1,0,0,0,0,0,0,0,0,0],
    [0,-1,0,1,0,1,0,-1,0,0,0,0,0,0,0,0],
    [-1,0,-1,0,1,0,1,0,0,0,0,0,0,0,0,0],
    [0,-1,0,-1,0,1,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,-1,0,1,0,-1,0],
    [0,0,0,0,0,0,0,0,0,1,0,-1,0,1,0,-1],
    [0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0],
    [0,0,0,0,0,0,0,0,0,1,0,1,0,1,0,1],
    [0,0,0,0,0,0,0,0,-1,0,1,0,1,0,-1,0],
    [0,0,0,0,0,0,0,0,0,-1,0,1,0,1,0,-1],
    [0,0,0,0,0,0,0,0,-1,0,-1,0,1,0,1,0],
    [0,0,0,0,0,0,0,0,0,-1,0,-1,0,1,0,1]
  ], 2⟩

private def ug8_3 : Dyadic16 :=
  ⟨[
    [1,0,-1,0,1,0,-1,0,1,0,1,0,1,0,1,0],
    [0,1,0,-1,0,1,0,-1,0,1,0,1,0,1,0,1],
    [1,0,1,0,1,0,1,0,-1,0,1,0,-1,0,1,0],
    [0,1,0,1,0,1,0,1,0,-1,0,1,0,-1,0,1],
    [-1,0,1,0,1,0,-1,0,-1,0,-1,0,1,0,1,0],
    [0,-1,0,1,0,1,0,-1,0,-1,0,-1,0,1,0,1],
    [-1,0,-1,0,1,0,1,0,1,0,-1,0,-1,0,1,0],
    [0,-1,0,-1,0,1,0,1,0,1,0,-1,0,-1,0,1],
    [1,0,1,0,1,0,1,0,1,0,-1,0,1,0,-1,0],
    [0,1,0,1,0,1,0,1,0,1,0,-1,0,1,0,-1],
    [-1,0,1,0,-1,0,1,0,1,0,1,0,1,0,1,0],
    [0,-1,0,1,0,-1,0,1,0,1,0,1,0,1,0,1],
    [-1,0,-1,0,1,0,1,0,-1,0,1,0,1,0,-1,0],
    [0,-1,0,-1,0,1,0,1,0,-1,0,1,0,1,0,-1],
    [1,0,-1,0,-1,0,1,0,-1,0,-1,0,1,0,1,0],
    [0,1,0,-1,0,-1,0,1,0,-1,0,-1,0,1,0,1]
  ], 3⟩

private def ckUG8 : Dyadic16 :=
  ⟨[
    [1,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0],
    [0,0,0,-1,0,0,0,-1,0,1,0,0,0,1,0,0],
    [0,0,1,0,0,0,1,0,-1,0,0,0,-1,0,0,0],
    [0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,1],
    [-1,0,0,0,1,0,0,0,0,0,-1,0,0,0,1,0],
    [0,0,0,1,0,0,0,-1,0,-1,0,0,0,1,0,0],
    [0,0,-1,0,0,0,1,0,1,0,0,0,-1,0,0,0],
    [0,-1,0,0,0,1,0,0,0,0,0,-1,0,0,0,1],
    [0,0,1,0,0,0,1,0,1,0,0,0,1,0,0,0],
    [0,1,0,0,0,1,0,0,0,0,0,-1,0,0,0,-1],
    [-1,0,0,0,-1,0,0,0,0,0,1,0,0,0,1,0],
    [0,0,0,1,0,0,0,1,0,1,0,0,0,1,0,0],
    [0,0,-1,0,0,0,1,0,-1,0,0,0,1,0,0,0],
    [0,-1,0,0,0,1,0,0,0,0,0,1,0,0,0,-1],
    [1,0,0,0,-1,0,0,0,0,0,-1,0,0,0,1,0],
    [0,0,0,-1,0,0,0,1,0,-1,0,0,0,1,0,0]
  ], 2⟩

private def uw8_1 : Dyadic16 :=
  ⟨[
    [0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,-1,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,-1],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,-1,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,-1]
  ], 1⟩

private def uw8_2 : Dyadic16 :=
  ⟨[
    [0,1,-1,0,1,0,0,-1,0,0,0,0,0,0,0,0],
    [-1,0,0,-1,0,1,1,0,0,0,0,0,0,0,0,0],
    [0,1,1,0,1,0,0,1,0,0,0,0,0,0,0,0],
    [-1,0,0,1,0,1,-1,0,0,0,0,0,0,0,0,0],
    [0,-1,1,0,1,0,0,-1,0,0,0,0,0,0,0,0],
    [1,0,0,1,0,1,1,0,0,0,0,0,0,0,0,0],
    [0,-1,-1,0,1,0,0,1,0,0,0,0,0,0,0,0],
    [1,0,0,-1,0,1,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,1,0,1,1,0],
    [0,0,0,0,0,0,0,0,0,1,-1,0,-1,0,0,1],
    [0,0,0,0,0,0,0,0,1,0,0,-1,0,1,-1,0],
    [0,0,0,0,0,0,0,0,0,1,1,0,-1,0,0,-1],
    [0,0,0,0,0,0,0,0,-1,0,0,-1,0,1,1,0],
    [0,0,0,0,0,0,0,0,0,-1,1,0,-1,0,0,1],
    [0,0,0,0,0,0,0,0,-1,0,0,1,0,1,-1,0],
    [0,0,0,0,0,0,0,0,0,-1,-1,0,-1,0,0,-1]
  ], 2⟩

private def uw8_3 : Dyadic16 :=
  ⟨[
    [0,1,-1,0,1,0,0,-1,1,0,0,-1,0,1,-1,0],
    [-1,0,0,-1,0,1,1,0,0,1,1,0,-1,0,0,-1],
    [0,1,1,0,1,0,0,1,-1,0,0,-1,0,-1,-1,0],
    [-1,0,0,1,0,1,-1,0,0,-1,1,0,1,0,0,-1],
    [0,-1,1,0,1,0,0,-1,-1,0,0,1,0,1,-1,0],
    [1,0,0,1,0,1,1,0,0,-1,-1,0,-1,0,0,-1],
    [0,-1,-1,0,1,0,0,1,1,0,0,1,0,-1,-1,0],
    [1,0,0,-1,0,1,-1,0,0,1,-1,0,1,0,0,-1],
    [0,1,1,0,1,0,0,1,1,0,0,1,0,1,1,0],
    [-1,0,0,1,0,1,-1,0,0,1,-1,0,-1,0,0,1],
    [0,-1,1,0,-1,0,0,1,1,0,0,-1,0,1,-1,0],
    [1,0,0,1,0,-1,-1,0,0,1,1,0,-1,0,0,-1],
    [0,-1,-1,0,1,0,0,1,-1,0,0,-1,0,1,1,0],
    [1,0,0,-1,0,1,-1,0,0,-1,1,0,-1,0,0,1],
    [0,1,-1,0,-1,0,0,1,-1,0,0,1,0,1,-1,0],
    [-1,0,0,-1,0,-1,-1,0,0,-1,-1,0,-1,0,0,-1]
  ], 3⟩

private def ckUW8 : Dyadic16 :=
  ⟨[
    [0,1,0,0,1,0,0,0,0,0,0,-1,0,0,-1,0],
    [0,0,0,-1,0,0,1,0,0,1,0,0,-1,0,0,0],
    [0,0,1,0,0,0,0,1,-1,0,0,0,0,-1,0,0],
    [-1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,-1],
    [0,-1,0,0,1,0,0,0,0,0,0,1,0,0,-1,0],
    [0,0,0,1,0,0,1,0,0,-1,0,0,-1,0,0,0],
    [0,0,-1,0,0,0,0,1,1,0,0,0,0,-1,0,0],
    [1,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,-1],
    [0,0,1,0,0,0,0,1,1,0,0,0,0,1,0,0],
    [-1,0,0,0,0,1,0,0,0,0,-1,0,0,0,0,1],
    [0,-1,0,0,-1,0,0,0,0,0,0,-1,0,0,-1,0],
    [0,0,0,1,0,0,-1,0,0,1,0,0,-1,0,0,0],
    [0,0,-1,0,0,0,0,1,-1,0,0,0,0,1,0,0],
    [1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1],
    [0,1,0,0,-1,0,0,0,0,0,0,1,0,0,-1,0],
    [0,0,0,-1,0,0,-1,0,0,-1,0,0,-1,0,0,0]
  ], 2⟩

private def ckUW8_2 : Dyadic16 :=
  ⟨[
    [0,-1,0,-1,1,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,-1,0,0,-1,0,1],
    [0,0,0,0,0,0,0,0,-1,0,-1,0,0,-1,0,-1],
    [0,-1,0,1,-1,0,1,0,0,0,0,0,0,0,0,0],
    [0,-1,0,1,1,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,1,0,0,-1,0,-1],
    [0,0,0,0,0,0,0,0,1,0,-1,0,0,1,0,-1],
    [0,1,0,1,1,0,1,0,0,0,0,0,0,0,0,0],
    [1,0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,1,-1,0,1,0],
    [0,0,0,0,0,0,0,0,0,-1,0,-1,1,0,1,0],
    [-1,0,1,0,0,1,0,-1,0,0,0,0,0,0,0,0],
    [1,0,-1,0,0,1,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,-1,-1,0,-1,0],
    [0,0,0,0,0,0,0,0,0,1,0,-1,-1,0,1,0],
    [1,0,1,0,0,-1,0,-1,0,0,0,0,0,0,0,0]
  ], 2⟩

private def ckUW8_3 : Dyadic16 :=
  ⟨[
    [1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1],
    [-1,1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,1,1,-1],
    [-1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1,1,-1],
    [-1,1,-1,1,-1,1,-1,1,1,-1,1,-1,1,-1,1,-1],
    [-1,-1,1,1,1,1,-1,-1,-1,-1,1,1,1,1,-1,-1],
    [-1,-1,1,1,-1,-1,1,1,1,1,-1,-1,1,1,-1,-1],
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    [-1,-1,-1,-1,1,1,1,1,1,1,1,1,-1,-1,-1,-1],
    [1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1],
    [1,1,1,1,-1,-1,-1,-1,1,1,1,1,-1,-1,-1,-1],
    [1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1],
    [-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1],
    [-1,1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1,-1,1],
    [1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1],
    [-1,1,1,-1,-1,1,1,-1,1,-1,-1,1,1,-1,-1,1],
    [-1,1,1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
  ], 4⟩

private def ckUW8_5 : Dyadic16 :=
  ⟨[
    [1,-1,1,1,1,1,1,-1,-1,1,1,1,1,1,-1,1],
    [-1,1,1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,-1,1],
    [-1,-1,-1,1,-1,1,-1,-1,1,1,-1,1,-1,1,1,1],
    [1,1,-1,1,-1,1,1,1,1,1,1,-1,1,-1,1,1],
    [-1,-1,-1,1,-1,1,-1,-1,-1,-1,1,-1,1,-1,-1,-1],
    [1,1,-1,1,-1,1,1,1,-1,-1,-1,1,-1,1,-1,-1],
    [1,-1,1,1,1,1,1,-1,1,-1,-1,-1,-1,-1,1,-1],
    [-1,1,1,1,1,1,-1,1,1,-1,1,1,1,1,1,-1],
    [-1,-1,-1,1,1,-1,1,1,1,1,-1,1,1,-1,-1,-1],
    [-1,-1,1,-1,-1,1,1,1,-1,-1,-1,1,1,-1,1,1],
    [-1,1,-1,-1,1,1,1,-1,1,-1,-1,-1,1,1,-1,1],
    [-1,1,1,1,-1,-1,1,-1,-1,1,-1,-1,1,1,1,-1],
    [1,-1,1,1,-1,-1,-1,1,1,-1,-1,-1,1,1,-1,1],
    [1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1,1,-1],
    [1,1,1,-1,-1,1,-1,-1,1,1,-1,1,1,-1,-1,-1],
    [1,1,-1,1,1,-1,-1,-1,-1,-1,-1,1,1,-1,1,1]
  ], 4⟩

private def ckUW8_10 : Dyadic16 :=
  ⟨[
    [1,-1,-1,1,-1,1,1,-1,-1,-1,-1,-1,1,1,1,1],
    [-1,1,-1,1,-1,1,-1,1,-1,-1,1,1,-1,-1,1,1],
    [1,1,-1,-1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1],
    [1,1,1,1,1,1,1,1,1,-1,-1,1,1,-1,-1,1],
    [1,1,-1,-1,-1,-1,1,1,1,-1,1,-1,-1,1,-1,1],
    [1,1,1,1,1,1,1,1,-1,1,1,-1,-1,1,1,-1],
    [1,-1,-1,1,-1,1,1,-1,1,1,1,1,-1,-1,-1,-1],
    [-1,1,-1,1,-1,1,-1,1,1,1,-1,-1,1,1,-1,-1],
    [-1,-1,1,1,-1,-1,1,1,1,-1,1,-1,1,-1,1,-1],
    [1,1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1,1,-1],
    [1,-1,-1,1,1,-1,-1,1,-1,-1,-1,-1,-1,-1,-1,-1],
    [1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,-1,-1,1,1],
    [1,-1,-1,1,1,-1,-1,1,1,1,1,1,1,1,1,1],
    [1,-1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1,-1,-1],
    [-1,-1,1,1,-1,-1,1,1,-1,1,-1,1,-1,1,-1,1],
    [1,1,1,1,-1,-1,-1,-1,-1,1,1,-1,1,-1,-1,1]
  ], 4⟩

private def ckUF9 : Dyadic16 :=
  ⟨[
    [-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1]
  ], 1⟩

private def uw9_1 : Dyadic16 :=
  ⟨[
    [-1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
    [-1,-1,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,1,0,0,-1,1,0,0,0,0,0,0,0,0],
    [0,0,-1,1,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [1,-1,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
    [1,1,0,0,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,-1,0,0,-1,1,0,0,0,0,0,0,0,0],
    [0,0,1,-1,0,0,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,1,0,0,-1,1,0,0],
    [0,0,0,0,0,0,0,0,-1,1,0,0,-1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,-1,0,0,-1,-1],
    [0,0,0,0,0,0,0,0,0,0,1,1,0,0,1,-1],
    [0,0,0,0,0,0,0,0,-1,-1,0,0,-1,1,0,0],
    [0,0,0,0,0,0,0,0,1,-1,0,0,-1,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,1,0,0,-1,-1],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,1,-1]
  ], 2⟩

private def uw9_2 : Dyadic16 :=
  ⟨[
    [-1,1,-1,-1,1,1,1,-1,0,0,0,0,0,0,0,0],
    [-1,-1,1,-1,-1,1,1,1,0,0,0,0,0,0,0,0],
    [-1,1,1,1,1,1,-1,1,0,0,0,0,0,0,0,0],
    [-1,-1,-1,1,-1,1,-1,-1,0,0,0,0,0,0,0,0],
    [1,-1,1,1,1,1,1,-1,0,0,0,0,0,0,0,0],
    [1,1,-1,1,-1,1,1,1,0,0,0,0,0,0,0,0],
    [1,-1,-1,-1,1,1,-1,1,0,0,0,0,0,0,0,0],
    [1,1,1,-1,-1,1,-1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,1,-1,1,-1,1,1,1],
    [0,0,0,0,0,0,0,0,-1,1,-1,-1,-1,-1,-1,1],
    [0,0,0,0,0,0,0,0,1,1,1,-1,-1,1,-1,-1],
    [0,0,0,0,0,0,0,0,-1,1,1,1,-1,-1,1,-1],
    [0,0,0,0,0,0,0,0,-1,-1,1,-1,-1,1,1,1],
    [0,0,0,0,0,0,0,0,1,-1,1,1,-1,-1,-1,1],
    [0,0,0,0,0,0,0,0,-1,-1,-1,1,-1,1,-1,-1],
    [0,0,0,0,0,0,0,0,1,-1,-1,-1,-1,-1,1,-1]
  ], 3⟩

private def uw9_3 : Dyadic16 :=
  ⟨[
    [-1,1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1,-1,-1],
    [-1,-1,1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1,-1],
    [-1,1,1,1,1,1,-1,1,-1,-1,1,-1,1,-1,-1,-1],
    [-1,-1,-1,1,-1,1,-1,-1,1,-1,1,1,1,1,1,-1],
    [1,-1,1,1,1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1],
    [1,1,-1,1,-1,1,1,1,1,-1,-1,-1,-1,-1,1,-1],
    [1,-1,-1,-1,1,1,-1,1,1,1,-1,1,1,-1,-1,-1],
    [1,1,1,-1,-1,1,-1,-1,-1,1,-1,-1,1,1,1,-1],
    [-1,1,1,1,1,1,-1,1,1,1,-1,1,-1,1,1,1],
    [-1,-1,-1,1,-1,1,-1,-1,-1,1,-1,-1,-1,-1,-1,1],
    [1,-1,1,1,-1,-1,-1,1,1,1,1,-1,-1,1,-1,-1],
    [1,1,-1,1,1,-1,-1,-1,-1,1,1,1,-1,-1,1,-1],
    [1,-1,-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1,1],
    [1,1,1,-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1],
    [-1,1,-1,-1,-1,-1,-1,1,-1,-1,-1,1,-1,1,-1,-1],
    [-1,-1,1,-1,1,-1,-1,-1,1,-1,-1,-1,-1,-1,1,-1]
  ], 4⟩

private def ckUW9 : Dyadic16 :=
  ⟨[
    [-1,1,0,0,1,1,0,0,0,0,1,-1,0,0,-1,-1],
    [0,0,1,-1,0,0,1,1,-1,1,0,0,-1,-1,0,0],
    [0,0,1,1,0,0,-1,1,-1,-1,0,0,1,-1,0,0],
    [-1,-1,0,0,-1,1,0,0,0,0,1,1,0,0,1,-1],
    [1,-1,0,0,1,1,0,0,0,0,-1,1,0,0,-1,-1],
    [0,0,-1,1,0,0,1,1,1,-1,0,0,-1,-1,0,0],
    [0,0,-1,-1,0,0,-1,1,1,1,0,0,1,-1,0,0],
    [1,1,0,0,-1,1,0,0,0,0,-1,-1,0,0,1,-1],
    [0,0,1,1,0,0,-1,1,1,1,0,0,-1,1,0,0],
    [-1,-1,0,0,-1,1,0,0,0,0,-1,-1,0,0,-1,1],
    [1,-1,0,0,-1,-1,0,0,0,0,1,-1,0,0,-1,-1],
    [0,0,-1,1,0,0,-1,-1,-1,1,0,0,-1,-1,0,0],
    [0,0,-1,-1,0,0,-1,1,-1,-1,0,0,-1,1,0,0],
    [1,1,0,0,-1,1,0,0,0,0,1,1,0,0,-1,1],
    [-1,1,0,0,-1,-1,0,0,0,0,-1,1,0,0,-1,-1],
    [0,0,1,-1,0,0,-1,-1,1,-1,0,0,-1,-1,0,0]
  ], 3⟩

private def ckUW9_2 : Dyadic16 :=
  ⟨[
    [1,-1,0,0,0,0,1,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,1,-1,0,0],
    [0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,1,-1],
    [0,0,-1,1,-1,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,1,1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,1,0,0,0,0,1,-1],
    [0,0,0,0,0,0,0,0,0,0,-1,-1,-1,1,0,0],
    [-1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0],
    [0,0,1,1,-1,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,-1,0,0,0,0,1,1],
    [0,0,0,0,0,0,0,0,0,0,1,-1,1,1,0,0],
    [-1,-1,0,0,0,0,1,-1,0,0,0,0,0,0,0,0],
    [1,1,0,0,0,0,1,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,-1,-1,-1,0,0],
    [0,0,0,0,0,0,0,0,-1,1,0,0,0,0,1,1],
    [0,0,1,1,1,-1,0,0,0,0,0,0,0,0,0,0]
  ], 2⟩

private def ckUW9_3 : Dyadic16 :=
  ⟨[
    [0,1,-1,0,0,1,-1,0,1,0,0,-1,1,0,0,-1],
    [-1,0,0,-1,1,0,0,1,0,-1,-1,0,0,1,1,0],
    [0,1,-1,0,0,-1,1,0,-1,0,0,1,1,0,0,-1],
    [-1,0,0,-1,-1,0,0,-1,0,1,1,0,0,1,1,0],
    [0,-1,-1,0,0,1,1,0,1,0,0,1,-1,0,0,-1],
    [-1,0,0,1,-1,0,0,1,0,1,-1,0,0,1,-1,0],
    [0,1,1,0,0,1,1,0,1,0,0,1,1,0,0,1],
    [1,0,0,-1,-1,0,0,1,0,1,-1,0,0,-1,1,0],
    [-1,0,0,1,-1,0,0,1,0,-1,1,0,0,-1,1,0],
    [0,1,1,0,0,-1,-1,0,1,0,0,1,-1,0,0,-1],
    [1,0,0,-1,-1,0,0,1,0,-1,1,0,0,1,-1,0],
    [0,-1,-1,0,0,-1,-1,0,1,0,0,1,1,0,0,1],
    [-1,0,0,-1,1,0,0,1,0,1,1,0,0,-1,-1,0],
    [0,-1,1,0,0,-1,1,0,1,0,0,-1,1,0,0,-1],
    [-1,0,0,-1,-1,0,0,-1,0,-1,-1,0,0,-1,-1,0],
    [0,-1,1,0,0,1,-1,0,-1,0,0,1,1,0,0,-1]
  ], 3⟩

private def ckUW9_4 : Dyadic16 :=
  ⟨[
    [0,0,0,0,0,0,1,1,0,0,0,0,-1,1,0,0],
    [1,1,0,0,0,0,0,0,0,0,-1,1,0,0,0,0],
    [0,0,-1,-1,0,0,0,0,-1,1,0,0,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,-1,1],
    [0,0,-1,1,0,0,0,0,1,1,0,0,0,0,0,0],
    [0,0,0,0,-1,1,0,0,0,0,0,0,0,0,1,1],
    [0,0,0,0,0,0,-1,1,0,0,0,0,-1,-1,0,0],
    [-1,1,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,1,-1],
    [0,0,1,1,0,0,0,0,-1,1,0,0,0,0,0,0],
    [1,1,0,0,0,0,0,0,0,0,1,-1,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,0,0,-1,1,0,0],
    [1,-1,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,-1,1,0,0,0,0,1,1,0,0],
    [0,0,0,0,1,-1,0,0,0,0,0,0,0,0,1,1],
    [0,0,-1,1,0,0,0,0,-1,-1,0,0,0,0,0,0]
  ], 2⟩

private def ckUW9_5 : Dyadic16 :=
  ⟨[
    [1,1,0,0,-1,1,0,0,1,1,0,0,1,-1,0,0],
    [-1,1,0,0,1,1,0,0,-1,1,0,0,-1,-1,0,0],
    [0,0,-1,-1,0,0,1,-1,0,0,-1,-1,0,0,-1,1],
    [0,0,1,-1,0,0,-1,-1,0,0,1,-1,0,0,1,1],
    [-1,-1,0,0,-1,1,0,0,1,1,0,0,-1,1,0,0],
    [-1,1,0,0,-1,-1,0,0,1,-1,0,0,-1,-1,0,0],
    [0,0,1,1,0,0,1,-1,0,0,-1,-1,0,0,1,-1],
    [0,0,1,-1,0,0,1,1,0,0,-1,1,0,0,1,1],
    [-1,1,0,0,-1,-1,0,0,-1,1,0,0,1,1,0,0],
    [-1,-1,0,0,-1,1,0,0,-1,-1,0,0,1,-1,0,0],
    [0,0,1,-1,0,0,1,1,0,0,1,-1,0,0,-1,-1],
    [0,0,1,1,0,0,1,-1,0,0,1,1,0,0,-1,1],
    [-1,1,0,0,1,1,0,0,1,-1,0,0,1,1,0,0],
    [1,1,0,0,-1,1,0,0,-1,-1,0,0,-1,1,0,0],
    [0,0,1,-1,0,0,-1,-1,0,0,-1,1,0,0,-1,-1],
    [0,0,-1,-1,0,0,1,-1,0,0,1,1,0,0,1,-1]
  ], 3⟩

private def ckUW9_6 : Dyadic16 :=
  ⟨[
    [-1,0,0,0,0,0,0,1,0,0,0,-1,-1,0,0,0],
    [0,-1,0,0,0,0,1,0,0,0,-1,0,0,-1,0,0],
    [0,0,0,-1,1,0,0,0,1,0,0,0,0,0,0,1],
    [0,0,1,0,0,-1,0,0,0,-1,0,0,0,0,-1,0],
    [0,0,0,1,-1,0,0,0,1,0,0,0,0,0,0,1],
    [0,0,1,0,0,-1,0,0,0,1,0,0,0,0,1,0],
    [-1,0,0,0,0,0,0,1,0,0,0,1,1,0,0,0],
    [0,1,0,0,0,0,-1,0,0,0,-1,0,0,-1,0,0],
    [0,0,0,-1,-1,0,0,0,-1,0,0,0,0,0,0,1],
    [0,0,-1,0,0,-1,0,0,0,-1,0,0,0,0,1,0],
    [1,0,0,0,0,0,0,1,0,0,0,-1,1,0,0,0],
    [0,-1,0,0,0,0,-1,0,0,0,1,0,0,-1,0,0],
    [1,0,0,0,0,0,0,1,0,0,0,1,-1,0,0,0],
    [0,1,0,0,0,0,1,0,0,0,1,0,0,-1,0,0],
    [0,0,0,1,1,0,0,0,-1,0,0,0,0,0,0,1],
    [0,0,-1,0,0,-1,0,0,0,1,0,0,0,0,-1,0]
  ], 2⟩

private def ckUW9_10 : Dyadic16 :=
  ⟨[
    [-1,1,0,0,0,0,0,0,0,0,0,0,1,-1,0,0],
    [-1,-1,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0],
    [0,0,-1,1,0,0,0,0,0,0,0,0,0,0,1,-1],
    [0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,-1,-1],
    [0,0,0,0,-1,-1,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,0,0,1,-1,0,0,-1,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,-1,-1,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,1,-1,0,0,-1,1,0,0,0,0],
    [0,0,0,0,1,1,0,0,-1,-1,0,0,0,0,0,0],
    [0,0,0,0,1,-1,0,0,1,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,1,0,0,-1,-1,0,0,0,0],
    [0,0,0,0,0,0,1,-1,0,0,1,-1,0,0,0,0],
    [-1,1,0,0,0,0,0,0,0,0,0,0,-1,1,0,0],
    [1,1,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0],
    [0,0,-1,1,0,0,0,0,0,0,0,0,0,0,-1,1],
    [0,0,1,1,0,0,0,0,0,0,0,0,0,0,-1,-1]
  ], 2⟩

private def ckUW9_15 : Dyadic16 :=
  ⟨[
    [-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0],
    [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,-1],
    [0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1]
  ], 1⟩

private def ckUF9_2 : Dyadic16 :=
  ⟨[
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0]
  ], 0⟩

private def ckUG8_2 : Dyadic16 :=
  ⟨[
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
    [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
    [0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    [0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  ], 0⟩

private theorem eval_wordUF8 : weilWord [1, 2, 4, 6] = toR ckUF8 := by
  have h1 : dMul ⟨weilAL 1, 1⟩ ⟨oneL, 0⟩ = uf8_1 := by decide +kernel
  have h2 : dMul ⟨weilAL 2, 1⟩ uf8_1 = uf8_2 := by decide +kernel
  have h3 : dMul ⟨weilAL 4, 1⟩ uf8_2 = uf8_3 := by decide +kernel
  have h4 : dMul ⟨weilAL 6, 1⟩ uf8_3 = ckUF8 := by decide +kernel
  unfold weilWord
  simp only [List.foldl_cons, List.foldl_nil]
  rw [← toR_oneD, toR_step 1 _ _ h1, toR_step 2 _ _ h2, toR_step 4 _ _ h3, toR_step 6 _ _ h4]

private theorem eval_wordUF9 : weilWord wordUF9 = toR ckUF9 := by
  have h1 : dMul ⟨weilAL 1, 1⟩ ⟨oneL, 0⟩ = uf8_1 := by decide +kernel
  have h2 : dMul ⟨weilAL 2, 1⟩ uf8_1 = uf8_2 := by decide +kernel
  have h3 : dMul ⟨weilAL 4, 1⟩ uf8_2 = uf8_3 := by decide +kernel
  have h4 : dMul ⟨weilAL 6, 1⟩ uf8_3 = ckUF8 := by decide +kernel
  have h5 : dMul ⟨weilAL 8, 1⟩ ckUF8 = ckUF9 := by decide +kernel
  unfold weilWord wordUF9
  simp only [List.foldl_cons, List.foldl_nil]
  rw [← toR_oneD, toR_step 1 _ _ h1, toR_step 2 _ _ h2, toR_step 4 _ _ h3, toR_step 6 _ _ h4,
      toR_step 8 _ _ h5]

private theorem eval_wordUG9 : weilWord wordUG9 = toR ckUG8 := by
  have h1 : dMul ⟨weilAL 0, 1⟩ ⟨oneL, 0⟩ = ug8_1 := by decide +kernel
  have h2 : dMul ⟨weilAL 3, 1⟩ ug8_1 = ug8_2 := by decide +kernel
  have h3 : dMul ⟨weilAL 5, 1⟩ ug8_2 = ug8_3 := by decide +kernel
  have h4 : dMul ⟨weilAL 7, 1⟩ ug8_3 = ckUG8 := by decide +kernel
  unfold weilWord wordUG9
  simp only [List.foldl_cons, List.foldl_nil]
  rw [← toR_oneD, toR_step 0 _ _ h1, toR_step 3 _ _ h2, toR_step 5 _ _ h3, toR_step 7 _ _ h4]

private theorem eval_wordUW8 : weilWord wordUW8 = toR ckUW8 := by
  have h1 : dMul ⟨weilAL 1, 1⟩ ⟨oneL, 0⟩ = uf8_1 := by decide +kernel
  have h2 : dMul ⟨weilAL 2, 1⟩ uf8_1 = uf8_2 := by decide +kernel
  have h3 : dMul ⟨weilAL 4, 1⟩ uf8_2 = uf8_3 := by decide +kernel
  have h4 : dMul ⟨weilAL 6, 1⟩ uf8_3 = ckUF8 := by decide +kernel
  have h5 : dMul ⟨weilAL 0, 1⟩ ckUF8 = uw8_1 := by decide +kernel
  have h6 : dMul ⟨weilAL 3, 1⟩ uw8_1 = uw8_2 := by decide +kernel
  have h7 : dMul ⟨weilAL 5, 1⟩ uw8_2 = uw8_3 := by decide +kernel
  have h8 : dMul ⟨weilAL 7, 1⟩ uw8_3 = ckUW8 := by decide +kernel
  unfold weilWord wordUW8
  simp only [List.foldl_cons, List.foldl_nil]
  rw [← toR_oneD, toR_step 1 _ _ h1, toR_step 2 _ _ h2, toR_step 4 _ _ h3, toR_step 6 _ _ h4,
      toR_step 0 _ _ h5, toR_step 3 _ _ h6, toR_step 5 _ _ h7, toR_step 7 _ _ h8]

private theorem eval_wordUW9 : weilWord wordUW9 = toR ckUW9 := by
  have h1 : dMul ⟨weilAL 1, 1⟩ ⟨oneL, 0⟩ = uf8_1 := by decide +kernel
  have h2 : dMul ⟨weilAL 2, 1⟩ uf8_1 = uf8_2 := by decide +kernel
  have h3 : dMul ⟨weilAL 4, 1⟩ uf8_2 = uf8_3 := by decide +kernel
  have h4 : dMul ⟨weilAL 6, 1⟩ uf8_3 = ckUF8 := by decide +kernel
  have h5 : dMul ⟨weilAL 8, 1⟩ ckUF8 = ckUF9 := by decide +kernel
  have h6 : dMul ⟨weilAL 0, 1⟩ ckUF9 = uw9_1 := by decide +kernel
  have h7 : dMul ⟨weilAL 3, 1⟩ uw9_1 = uw9_2 := by decide +kernel
  have h8 : dMul ⟨weilAL 5, 1⟩ uw9_2 = uw9_3 := by decide +kernel
  have h9 : dMul ⟨weilAL 7, 1⟩ uw9_3 = ckUW9 := by decide +kernel
  unfold weilWord wordUW9
  simp only [List.foldl_cons, List.foldl_nil]
  rw [← toR_oneD, toR_step 1 _ _ h1, toR_step 2 _ _ h2, toR_step 4 _ _ h3, toR_step 6 _ _ h4,
      toR_step 8 _ _ h5, toR_step 0 _ _ h6, toR_step 3 _ _ h7, toR_step 5 _ _ h8, toR_step 7 _ _ h9]

/-- **Theorem 6 (Exact order 15 of `E8`'s lifted day `U_W8` over `ℝ`, `CRY-290`):**
`U_W8^15 = +1`, `U_W8^3 ≠ 1`, and `U_W8^5 ≠ 1`. -/
theorem UW8_exact_order_15 :
    (weilWord wordUW8) ^ 15 = 1 ∧
    (weilWord wordUW8) ^ 3 ≠ 1 ∧
    (weilWord wordUW8) ^ 5 ≠ 1 := by
  have hm2 : dMul ckUW8 ckUW8 = ckUW8_2 := by decide +kernel
  have hm3 : dMul ckUW8_2 ckUW8 = ckUW8_3 := by decide +kernel
  have hm5 : dMul ckUW8_3 ckUW8_2 = ckUW8_5 := by decide +kernel
  have hm10 : dMul ckUW8_5 ckUW8_5 = ckUW8_10 := by decide +kernel
  have hm15 : dMul ckUW8_10 ckUW8_5 = ⟨oneL, 0⟩ := by decide +kernel
  have hp2 : (toR ckUW8) ^ 2 = toR ckUW8_2 := by rw [sq, toR_mul_eq _ _ _ hm2]
  have hp3 : (toR ckUW8) ^ 3 = toR ckUW8_3 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hp2, toR_mul_eq _ _ _ hm3]
  have hp5 : (toR ckUW8) ^ 5 = toR ckUW8_5 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, hp3, hp2, toR_mul_eq _ _ _ hm5]
  have hp10 : (toR ckUW8) ^ 10 = toR ckUW8_10 := by
    rw [show (10 : ℕ) = 5 + 5 by rfl, pow_add, hp5, toR_mul_eq _ _ _ hm10]
  have hp15 : (toR ckUW8) ^ 15 = 1 := by
    rw [show (15 : ℕ) = 10 + 5 by rfl, pow_add, hp10, hp5, toR_mul_eq _ _ _ hm15, toR_oneD]
  have h3_nz : toMat16 ckUW8_3.mat 0 1 ≠ 0 := by decide +kernel
  have h5_nz : toMat16 ckUW8_5.mat 0 1 ≠ 0 := by decide +kernel
  rw [eval_wordUW8]
  exact ⟨hp15,
    by rw [hp3]; exact (toR_ne_pm_one_of_offdiag _ 0 1 (by decide) h3_nz).1,
    by rw [hp5]; exact (toR_ne_pm_one_of_offdiag _ 0 1 (by decide) h5_nz).1⟩

/-- **Theorem 7 (Exact order 30 of `E9`'s lifted day `U_W9` and non-scalar `P_F`-commuting involution at `k = 15` over `ℝ`, `CRY-294`, `CRY-301`, `CRY-305`):** -/
theorem UW9_exact_order_30_and_halfday :
    (weilWord wordUW9) ^ 30 = 1 ∧
    (weilWord wordUW9) ^ 15 ≠ 1 ∧
    (weilWord wordUW9) ^ 15 ≠ -1 ∧
    (weilWord wordUW9) ^ 10 ≠ 1 ∧
    (weilWord wordUW9) ^ 6 ≠ 1 ∧
    intToR PF16 * (weilWord wordUW9) ^ 15 = (weilWord wordUW9) ^ 15 * intToR PF16 := by
  have hm2 : dMul ckUW9 ckUW9 = ckUW9_2 := by decide +kernel
  have hm3 : dMul ckUW9_2 ckUW9 = ckUW9_3 := by decide +kernel
  have hm4 : dMul ckUW9_2 ckUW9_2 = ckUW9_4 := by decide +kernel
  have hm5 : dMul ckUW9_3 ckUW9_2 = ckUW9_5 := by decide +kernel
  have hm6 : dMul ckUW9_3 ckUW9_3 = ckUW9_6 := by decide +kernel
  have hm10 : dMul ckUW9_6 ckUW9_4 = ckUW9_10 := by decide +kernel
  have hm15 : dMul ckUW9_10 ckUW9_5 = ckUW9_15 := by decide +kernel
  have hm30 : dMul ckUW9_15 ckUW9_15 = ⟨oneL, 0⟩ := by decide +kernel
  have hp2 : (toR ckUW9) ^ 2 = toR ckUW9_2 := by rw [sq, toR_mul_eq _ _ _ hm2]
  have hp3 : (toR ckUW9) ^ 3 = toR ckUW9_3 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hp2, toR_mul_eq _ _ _ hm3]
  have hp4 : (toR ckUW9) ^ 4 = toR ckUW9_4 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hp2, toR_mul_eq _ _ _ hm4]
  have hp5 : (toR ckUW9) ^ 5 = toR ckUW9_5 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, hp3, hp2, toR_mul_eq _ _ _ hm5]
  have hp6 : (toR ckUW9) ^ 6 = toR ckUW9_6 := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, hp3, toR_mul_eq _ _ _ hm6]
  have hp10 : (toR ckUW9) ^ 10 = toR ckUW9_10 := by
    rw [show (10 : ℕ) = 6 + 4 by rfl, pow_add, hp6, hp4, toR_mul_eq _ _ _ hm10]
  have hp15 : (toR ckUW9) ^ 15 = toR ckUW9_15 := by
    rw [show (15 : ℕ) = 10 + 5 by rfl, pow_add, hp10, hp5, toR_mul_eq _ _ _ hm15]
  have hp30 : (toR ckUW9) ^ 30 = 1 := by
    rw [show (30 : ℕ) = 15 + 15 by rfl, pow_add, hp15, toR_mul_eq _ _ _ hm30, toR_oneD]
  have h15_comm : matMulL pf16L ckUW9_15.mat = matMulL ckUW9_15.mat pf16L := by decide +kernel
  have h15_off : toMat16 ckUW9_15.mat 0 4 ≠ 0 := by decide +kernel
  have h10_off : toMat16 ckUW9_10.mat 0 1 ≠ 0 := by decide +kernel
  have h6_off : toMat16 ckUW9_6.mat 0 7 ≠ 0 := by decide +kernel
  have hPF : intToR PF16 = toR ⟨pf16L, 0⟩ := by rw [toR_zero_exp, toMat16_pf16L]
  rw [eval_wordUW9]
  refine ⟨hp30, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp15]; exact (toR_ne_pm_one_of_offdiag _ 0 4 (by decide) h15_off).1
  · rw [hp15]; exact (toR_ne_pm_one_of_offdiag _ 0 4 (by decide) h15_off).2
  · rw [hp10]; exact (toR_ne_pm_one_of_offdiag _ 0 1 (by decide) h10_off).1
  · rw [hp6]; exact (toR_ne_pm_one_of_offdiag _ 0 7 (by decide) h6_off).1
  · rw [hp15, hPF, ← toR_rawMul, ← toR_rawMul, h15_comm]; simp

/-- **Theorem 8 (Lifted `E9` half-steps `U_F9^4 = -1` (order 8) and `U_G9^4 = +1` (order 4) over `ℝ`, `CRY-301`):** -/
theorem UF9_order_8_and_UG9_order_4 :
    (weilWord wordUF9) ^ 4 = -1 ∧
    (weilWord wordUF9) ^ 8 = 1 ∧
    (weilWord wordUG9) ^ 4 = 1 ∧
    (weilWord wordUG9) ^ 2 ≠ 1 ∧
    intToR PF16 * weilWord wordUF9 = weilWord wordUF9 * intToR PF16 := by
  have hf2 : dMul ckUF9 ckUF9 = ckUF9_2 := by decide +kernel
  have hf4 : dMul ckUF9_2 ckUF9_2 = ⟨negOneL, 0⟩ := by decide +kernel
  have hg2 : dMul ckUG8 ckUG8 = ckUG8_2 := by decide +kernel
  have hg4 : dMul ckUG8_2 ckUG8_2 = ⟨oneL, 0⟩ := by decide +kernel
  have hpf : matMulL pf16L ckUF9.mat = matMulL ckUF9.mat pf16L := by decide +kernel
  have hg2_off : toMat16 ckUG8_2.mat 0 14 ≠ 0 := by decide +kernel
  have hPF : intToR PF16 = toR ⟨pf16L, 0⟩ := by rw [toR_zero_exp, toMat16_pf16L]
  have hF2 : (toR ckUF9) ^ 2 = toR ckUF9_2 := by rw [sq, toR_mul_eq _ _ _ hf2]
  have hF4 : (toR ckUF9) ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hF2, toR_mul_eq _ _ _ hf4, toR_negOneD]
  have hF8 : (toR ckUF9) ^ 8 = 1 := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, hF4]; simp
  have hG2 : (toR ckUG8) ^ 2 = toR ckUG8_2 := by rw [sq, toR_mul_eq _ _ _ hg2]
  have hG4 : (toR ckUG8) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hG2, toR_mul_eq _ _ _ hg4, toR_oneD]
  rw [eval_wordUF9, eval_wordUG9]
  refine ⟨hF4, hF8, hG4, ?_, ?_⟩
  · rw [hG2]; exact (toR_ne_pm_one_of_offdiag _ 0 14 (by decide) hg2_off).1
  · rw [hPF, ← toR_rawMul, ← toR_rawMul, hpf]; simp

/-! ## Axiom check on every headline theorem -/

#print axioms sqBasisMask_eq_B8
#print axioms quadQMask_eq_q8
#print axioms hatT_skew_and_sq
#print axioms hatT_comm_anticomm
#print axioms PF16_comm_and_sole_mixer
#print axioms weilU_orthog_and_order
#print axioms weilU_comm_and_braid
#print axioms weilU_PF_and_U9_U7
#print axioms weilU_symm_sums
#print axioms U9_in_GE8_exact
#print axioms UW8_exact_order_15
#print axioms UW9_exact_order_30_and_halfday
#print axioms UF9_order_8_and_UG9_order_4

end Physics.Stack.Weil16
