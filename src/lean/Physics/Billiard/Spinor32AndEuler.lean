import Physics.Stack.RecurrenceAndLadder
import Mathlib

/-!
# `32D` `SO(32)` `W(E_{10})` spinor realization (`O^+(10, 2)`, order `31`, `E_{11}`/`E_{12}` Schur obstructions), direct `1,024`-subset `chi(W(E_{10})) = 0` orbifold Euler ladder, `A_9`/`D_9`/`E_6`/`F_2^8` symmetries, and `|w| = 11` `9`-node edge-contraction theorem

**Records:** CRY-270, CRY-367, CRY-381, CRY-391
**Shows:**
- §1 `32D` `SO(32)` `W(E_{10})`, `O^+(10, 2)`, order `31`, and `E_{11}`/`E_{12}` obstructions (`CRY-362`, `CRY-363`): `T32_eq_kron`, `T32_skew_sq_and_edges`, `U32_SO32_braid_and_comm`, `UW10_exact_order_31`, `H10_F2_quad_496_528_and_MW10_order_31`, `comm_E9_32D_eq_span_I_Z32`, `comm_E10_32D_and_E11_E12_obstructions`.
- §2 Direct `adjCN` orbifold Euler ladder (`CRY-360`): `orbifold_euler_E8_E9_E10_E11`.
- §3 `A_9`/`D_9`/`E_6` exact Weyl involutions & `F_2^8` `3`-orbit exhaustion (`CRY-335`, `CRY-338`): `A9_weyl_involution_odd_l_PF_flip`, `D9_weyl_involution_and_E6_v6_even`, `F2_8_three_orbits_exact`.
- §4 Exact `|w| = 11` `9`-node edge-contraction theorem (`CRY-365`): `E10_edge_contraction_in_A9_D9_E9`.
**Does not show:**
- `Weil16.hatT 0..8` (`16D` Basis B generators), `PocketLadder.adjCN` / `cartanCN`, and `RecurrenceAndLadder.comm_E8_16D_eq_scalar`.
- All physics labels (`spinor`, `SO(32)`, `Clifford`, `W(E_{10})`, `P_F`, `weak`, `orbifold Euler`) are marked `shape, not a result`. **Textbook vs model's own.**
- Textbook: `Cl(9, 1)` `32D` spinor doubling, `O^+(10, 2)` quadratic form & transvections, Serre/Chiswell orbifold Euler characteristic `sum_{J finite} (-1)^{|J|} / |W_J|`, prime-order group elements, and finite/affine ADE Cartan matrices.
- model's own: exact `32D` `SO(32)` `W(E_{10})` realization from `Weil16.hatT 0..8`, exact order `31 = 2^5 - 1` of `U_{W10}` (`UW10_R ^ 31 = 1`, `orderOf UW10_R = 31`, `trace = 1`) and `M_{W10}` on `F_2^{10}` (`496` skew / `528` sym Paulis), field-independent (`2 ≠ 0`) `32D` `E_9` commutant and `E_{11}`/`E_{12}`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.Spinor32AndEuler

open Physics.E8.Storeys Matrix Physics.Billiard.PocketLadder Physics.Stack.Weil16
  Physics.Billiard.WeilMatterO8C Physics.Stack.RecurrenceAndLadder

/-! ## §1 `32D` `SO(32)` `W(E_{10})` Spinor Realization, `O^+(10, 2)`, Order `31`, and Schur Obstructions -/

/-- Bit test helper on `Fin 32`. -/
def bit32 (a : Fin 32) (k : ℕ) : Bool := a.val.testBit k

/-- XOR mask for each of the `10` `32D` generators `T_1..T_{10}` (0-based `0..9`). -/
def T32Mask (k : Fin 10) : ℕ :=
  match k.val with
  | 0 => 8
  | 1 => 2
  | 2 => 2
  | 3 => 4
  | 4 => 2
  | 5 => 20
  | 6 => 2
  | 7 => 4
  | 8 => 2
  | 9 => 1
  | _ => 0

/-- Row sign bit (`true` means `-1`, `false` means `+1`) for each `32D` generator `T_1..T_{10}`. -/
def T32Sgn (k : Fin 10) (a : Fin 32) : Bool :=
  match k.val with
  | 0 => bit32 a 3
  | 1 => xor (xor (bit32 a 1) (bit32 a 2)) (bit32 a 4)
  | 2 => !(xor (xor (xor (bit32 a 1) (bit32 a 2)) (bit32 a 3)) (bit32 a 4))
  | 3 => !(bit32 a 2)
  | 4 => !(xor (bit32 a 1) (bit32 a 2))
  | 5 => bit32 a 2
  | 6 => !(xor (bit32 a 1) (bit32 a 4))
  | 7 => xor (bit32 a 1) (bit32 a 2)
  | 8 => xor (bit32 a 1) (bit32 a 0)
  | 9 => !(bit32 a 0)
  | _ => false

/-- Signed-permutation `32 x 32` integer matrix `(a, b) ↦ (-1)^(sgn a)` when `b = a ^^^ mask`, else `0`. -/
def signedPerm32 (mask : ℕ) (sgn : Fin 32 → Bool) : Matrix (Fin 32) (Fin 32) ℤ :=
  Matrix.of fun a b => if b.val = a.val ^^^ mask then (if sgn a then -1 else 1) else 0

/-- The `10` exact `32 x 32` integer skew-symmetric orthogonal generators `T32 0..9` of `W(E_{10})`. -/
def T32 (k : Fin 10) : Matrix (Fin 32) (Fin 32) ℤ :=
  signedPerm32 (T32Mask k) (T32Sgn k)

/-- The `32 x 32` diagonal chirality/doubling operator `Z_{32} = I_{16} ⊗ σ_z`. -/
def Z32 : Matrix (Fin 32) (Fin 32) ℤ :=
  Matrix.of fun a b => if a = b then (if a.val % 2 = 0 then 1 else -1) else 0

/-- `2 x 2` identity, Pauli `σ_z`, and real skew-symmetric `J_2 = [[0, -1], [1, 0]]`. -/
def matI2 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, 1]]
def matSZ : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, -1]]
def matJ2 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, 0]]

/-- Explicit `16 x 2` Kronecker product on `Fin 32` (`a = 2 * i + p`). -/
def kron16x2 (A : Matrix (Fin 16) (Fin 16) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 32) (Fin 32) ℤ :=
  Matrix.of fun a b =>
    A ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ *
    B ⟨a.val % 2, by omega⟩ ⟨b.val % 2, by omega⟩

/-- **Exact Kronecker identification (`CRY-362`):**
`T32 k = hatT k ⊗ I_2` (`k = 0..7`), `T32 8 = hatT 8 ⊗ σ_z`, `T32 9 = I_{16} ⊗ J_2`, and
`Z32 = I_{16} ⊗ σ_z`. -/
theorem T32_eq_kron :
    (∀ k : Fin 8, T32 ⟨k.val, by omega⟩ = kron16x2 (Physics.Stack.Weil16.hatT ⟨k.val, by omega⟩) matI2) ∧
    T32 8 = kron16x2 (Physics.Stack.Weil16.hatT 8) matSZ ∧
    T32 9 = kron16x2 (1 : Matrix (Fin 16) (Fin 16) ℤ) matJ2 ∧
    Z32 = kron16x2 (1 : Matrix (Fin 16) (Fin 16) ℤ) matSZ := by
  have h1 : ((List.finRange 8).all fun k =>
      (List.finRange 32).all fun a => (List.finRange 32).all fun b =>
        T32 ⟨k.val, by omega⟩ a b == kron16x2 (Physics.Stack.Weil16.hatT ⟨k.val, by omega⟩) matI2 a b) = true := by
    decide +kernel
  have h2 : ((List.finRange 32).all fun a => (List.finRange 32).all fun b =>
      T32 8 a b == kron16x2 (Physics.Stack.Weil16.hatT 8) matSZ a b) = true := by decide +kernel
  have h3 : ((List.finRange 32).all fun a => (List.finRange 32).all fun b =>
      T32 9 a b == kron16x2 (1 : Matrix (Fin 16) (Fin 16) ℤ) matJ2 a b) = true := by decide +kernel
  have h4 : ((List.finRange 32).all fun a => (List.finRange 32).all fun b =>
      Z32 a b == kron16x2 (1 : Matrix (Fin 16) (Fin 16) ℤ) matSZ a b) = true := by decide +kernel
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩
  · ext a b
    rw [List.all_eq_true] at h1
    have hk := h1 k (List.mem_finRange k)
    rw [List.all_eq_true] at hk
    have ha := hk a (List.mem_finRange a)
    rw [List.all_eq_true] at ha
    exact beq_iff_eq.mp (ha b (List.mem_finRange b))
  · ext a b
    rw [List.all_eq_true] at h2
    have ha := h2 a (List.mem_finRange a)
    rw [List.all_eq_true] at ha
    exact beq_iff_eq.mp (ha b (List.mem_finRange b))
  · ext a b
    rw [List.all_eq_true] at h3
    have ha := h3 a (List.mem_finRange a)
    rw [List.all_eq_true] at ha
    exact beq_iff_eq.mp (ha b (List.mem_finRange b))
  · ext a b
    rw [List.all_eq_true] at h4
    have ha := h4 a (List.mem_finRange a)
    rw [List.all_eq_true] at ha
    exact beq_iff_eq.mp (ha b (List.mem_finRange b))

private lemma T32Mask_lt32 (k : Fin 10) : T32Mask k < 32 := by
  fin_cases k <;> decide

private lemma xor_lt32 (a : Fin 32) (m : ℕ) (hm : m < 32) : a.val ^^^ m < 32 := by
  have ha : a.val < 2 ^ 5 := a.isLt
  have hm' : m < 2 ^ 5 := hm
  exact Nat.xor_lt_two_pow ha hm'

private def T32Col (k : Fin 10) (a : Fin 32) : Fin 32 :=
  ⟨a.val ^^^ T32Mask k, xor_lt32 a (T32Mask k) (T32Mask_lt32 k)⟩

private def sgnInt (b : Bool) : ℤ := if b then -1 else 1

private theorem T32_mul_apply (i j : Fin 10) (a b : Fin 32) :
    (T32 i * T32 j) a b =
      if b = T32Col j (T32Col i a) then sgnInt (T32Sgn i a) * sgnInt (T32Sgn j (T32Col i a)) else 0 := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (T32Col i a)]
  · simp only [T32, signedPerm32, Matrix.of_apply, T32Col, sgnInt, ite_true]
    by_cases hb : b = ⟨(a.val ^^^ T32Mask i) ^^^ T32Mask j,
        xor_lt32 ⟨a.val ^^^ T32Mask i, xor_lt32 a (T32Mask i) (T32Mask_lt32 i)⟩
          (T32Mask j) (T32Mask_lt32 j)⟩
    · subst hb; simp only [ite_true]; rfl
    · have hne : b.val ≠ (a.val ^^^ T32Mask i) ^^^ T32Mask j :=
        fun h => hb (Fin.ext h)
      simp only [hb, hne, ite_false, mul_zero]
  · intro c _ hne
    have hval : c.val ≠ a.val ^^^ T32Mask i := fun h => hne (Fin.ext h)
    simp only [T32, signedPerm32, Matrix.of_apply, hval, ite_false, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact skew-symmetry, squaring to `-I_{32}`, and all `45` `E_{10}` edge/non-edge relations (`CRY-362`):**
for all `k : Fin 10`, `(T32 k)ᵀ = -T32 k` and `T32 k * T32 k = -1`; and for all `i, j : Fin 10`,
`T32 i * T32 j = -(T32 j * T32 i)` on all `9` `E_{10}` edges (`adjCN i j = true`) and
`T32 i * T32 j = +(T32 j * T32 i)` on all `36` non-edges and diagonal (`adjCN i j = false`). -/
theorem T32_skew_sq_and_edges :
    (∀ k : Fin 10, (T32 k)ᵀ = -T32 k ∧ T32 k * T32 k = -1) ∧
    (∀ i j : Fin 10, T32 i * T32 j = (if adjCN i.val j.val then (-1 : ℤ) else 1) • (T32 j * T32 i)) := by
  have hskew : ((List.finRange 10).all fun k => (List.finRange 32).all fun a =>
      T32Sgn k (T32Col k a) == !T32Sgn k a) = true := by decide +kernel
  have hcomm : ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
      (List.finRange 32).all fun a =>
        (T32Col j (T32Col i a) == T32Col i (T32Col j a)) &&
        (sgnInt (T32Sgn i a) * sgnInt (T32Sgn j (T32Col i a)) ==
         (if adjCN i.val j.val then -1 else 1) *
         (sgnInt (T32Sgn j a) * sgnInt (T32Sgn i (T32Col j a))))) = true := by decide +kernel
  constructor
  · intro k
    have hsk : ∀ a : Fin 32, T32Sgn k (T32Col k a) = !T32Sgn k a := by
      intro a
      rw [List.all_eq_true] at hskew
      have hk := hskew k (List.mem_finRange k)
      rw [List.all_eq_true] at hk
      exact beq_iff_eq.mp (hk a (List.mem_finRange a))
    have hcol2 : ∀ a : Fin 32, T32Col k (T32Col k a) = a := by
      intro a; apply Fin.ext; simp [T32Col]
    constructor
    · ext a b
      simp only [Matrix.transpose_apply, Matrix.neg_apply, T32, signedPerm32, Matrix.of_apply]
      by_cases hab : a.val = b.val ^^^ T32Mask k
      · have hba : b.val = a.val ^^^ T32Mask k := by
          rw [hab, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hbeq : b = T32Col k a := Fin.ext hba
        rw [if_pos hab, if_pos hba, hbeq, hsk a]
        cases T32Sgn k a <;> decide
      · have hba : b.val ≠ a.val ^^^ T32Mask k := by
          intro h; exact hab (by rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
        rw [if_neg hab, if_neg hba, neg_zero]
    · ext a b
      rw [T32_mul_apply, hcol2 a, hsk a]
      simp only [Matrix.neg_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp only [ite_true, sgnInt]; cases T32Sgn k a <;> decide
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
  · intro i j
    ext a b
    rw [T32_mul_apply, Matrix.smul_apply, T32_mul_apply, smul_eq_mul]
    rw [List.all_eq_true] at hcomm
    have hi := hcomm i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    have hj := hi j (List.mem_finRange j)
    rw [List.all_eq_true] at hj
    have ha := Bool.and_eq_true _ _ |>.mp (hj a (List.mem_finRange a))
    have hcol : T32Col j (T32Col i a) = T32Col i (T32Col j a) := beq_iff_eq.mp ha.1
    have hsgn : sgnInt (T32Sgn i a) * sgnInt (T32Sgn j (T32Col i a)) =
        (if adjCN i.val j.val then -1 else 1) *
        (sgnInt (T32Sgn j a) * sgnInt (T32Sgn i (T32Col j a))) := beq_iff_eq.mp ha.2
    rw [hcol]
    by_cases hb : b = T32Col i (T32Col j a)
    · simp only [hb, ite_true, hsgn]
    · simp [hb]

/-- Real `32 x 32` integer cast of `T32 k`. -/
noncomputable def T32R (k : Fin 10) : Matrix (Fin 32) (Fin 32) ℝ :=
  (T32 k).map Int.cast

/-- Genuine real `SO(32)` Weil mirrors `U32 k = (I_{32} + T32 k) / √2` (`k = 0..9`). -/
noncomputable def U32 (k : Fin 10) : Matrix (Fin 32) (Fin 32) ℝ :=
  (1 / Real.sqrt 2) • ((1 : Matrix (Fin 32) (Fin 32) ℝ) + T32R k)

private lemma T32R_mul (A B : Matrix (Fin 32) (Fin 32) ℤ) :
    A.map (Int.cast : ℤ → ℝ) * B.map Int.cast = (A * B).map Int.cast := by
  ext i j; simp [Matrix.mul_apply]

/-- **Genuine real `O(32)` `W(E_{10})` braid & commutation theorem (`CRY-362`):**
over `ℝ`, all `10` mirrors `U32 0..9` are real orthogonal (`U_k U_kᵀ = 1`), satisfy `U_k^2 = T_k`
and `U_k^4 = -1`, satisfy BOTH `U_i U_j U_i = U_j U_i U_j` and `(U_i U_j)^3 = -1` on all `9`
`E_{10}` edges, and satisfy `U_i U_j = U_j U_i` on all `36` non-edges! -/
theorem U32_SO32_braid_and_comm :
    (∀ k : Fin 10, U32 k * (U32 k)ᵀ = 1 ∧ U32 k ^ 2 = T32R k ∧ U32 k ^ 4 = -1) ∧
    (∀ i j : Fin 10, adjCN i.val j.val = true →
      U32 i * U32 j * U32 i = U32 j * U32 i * U32 j ∧ (U32 i * U32 j) ^ 3 = -1) ∧
    (∀ i j : Fin 10, adjCN i.val j.val = false → U32 i * U32 j = U32 j * U32 i) := by
  have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hTskew : ∀ k : Fin 10, (T32R k)ᵀ = -T32R k := by
    intro k; ext a b
    have h := congrFun (congrFun (T32_skew_sq_and_edges.1 k).1 a) b
    simp only [T32R, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply] at h ⊢
    exact_mod_cast h
  have hTsq : ∀ k : Fin 10, T32R k * T32R k = -1 := by
    intro k; unfold T32R; rw [T32R_mul, (T32_skew_sq_and_edges.1 k).2]
    ext a b; simp [Matrix.one_apply]
  have hTrel : ∀ i j : Fin 10,
      T32R i * T32R j = (if adjCN i.val j.val then (-1 : ℝ) else 1) • (T32R j * T32R i) := by
    intro i j
    have h := T32_skew_sq_and_edges.2 i j
    unfold T32R; rw [T32R_mul, T32R_mul, h]
    ext a b; by_cases hadj : adjCN i.val j.val <;> simp [hadj]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have horth : U32 k * (U32 k)ᵀ = 1 := by
      unfold U32
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, hTskew k,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2]
      simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, hTsq k]
      ext a b; simp [Matrix.one_apply]; ring
    have hsq : U32 k ^ 2 = T32R k := by
      rw [sq]; unfold U32
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2]
      simp only [add_mul, mul_add, one_mul, mul_one, hTsq k]
      ext a b; simp [Matrix.one_apply]; ring
    have h4 : U32 k ^ 4 = -1 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hsq, hTsq k]
    exact ⟨horth, hsq, h4⟩
  · intro i j hadj
    have hanti : T32R j * T32R i = -(T32R i * T32R j) := by
      have h := hTrel i j; simp only [hadj, ite_true, neg_smul, one_smul] at h
      rw [h, neg_neg]
    have hTi2 := hTsq i
    have hTj2 := hTsq j
    have hbraid : U32 i * U32 j * U32 i = U32 j * U32 i * U32 j := by
      unfold U32
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      have hiji : T32R i * T32R j * T32R i = T32R j := by
        rw [mul_assoc, hanti, mul_neg, ← mul_assoc, hTi2, neg_mul, one_mul, neg_neg]
      have hjij : T32R j * T32R i * T32R j = T32R i := by
        have hanti' : T32R i * T32R j = -(T32R j * T32R i) := by rw [hanti, neg_neg]
        rw [mul_assoc, hanti', mul_neg, ← mul_assoc, hTj2, neg_mul, one_mul, neg_neg]
      have hL : (1 + T32R i) * (1 + T32R j) * (1 + T32R i) =
          (2 : ℝ) • (T32R i + T32R j) := by
        simp only [add_mul, mul_add, one_mul, mul_one, ← mul_assoc, hTi2, hanti, hiji]
        ext a b; simp [Matrix.one_apply]; ring
      have hijj : T32R i * T32R j * T32R j = -T32R i := by
        rw [mul_assoc, hTj2, mul_neg, mul_one]
      have hR : (1 + T32R j) * (1 + T32R i) * (1 + T32R j) =
          (2 : ℝ) • (T32R i + T32R j) := by
        simp only [add_mul, mul_add, one_mul, mul_one, ← mul_assoc, hTj2, hanti, neg_mul, hjij, hijj]
        ext a b; simp [Matrix.one_apply]; ring
      rw [hL, hR]
    have hcube : (U32 i * U32 j) ^ 3 = -1 := by
      have hM : U32 i * U32 j = (1 / 2 : ℝ) • (1 + T32R i + T32R j + T32R i * T32R j) := by
        unfold U32
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2]
        congr 1; simp only [add_mul, mul_add, one_mul, mul_one]; abel
      set X := T32R i + T32R j + T32R i * T32R j
      have hX2 : X * X = (-3 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ) := by
        have h1 : T32R i * (T32R i * T32R j) = -T32R j := by
          rw [← mul_assoc, hTi2, neg_mul, one_mul]
        have h2 : T32R j * (T32R i * T32R j) = T32R i := by
          rw [← mul_assoc, hanti, neg_mul, mul_assoc, hTj2, mul_neg, mul_one, neg_neg]
        have h3 : T32R i * T32R j * T32R i = T32R j := by
          rw [mul_assoc, hanti, mul_neg, ← mul_assoc, hTi2, neg_mul, one_mul, neg_neg]
        have h4 : T32R i * T32R j * T32R j = -T32R i := by
          rw [mul_assoc, hTj2, mul_neg, mul_one]
        have h5 : T32R i * T32R j * (T32R i * T32R j) = -1 := by
          rw [← mul_assoc (T32R i * T32R j), h3, hTj2]
        dsimp only [X]
        rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
            hTi2, hTj2, hanti, h1, h2, h3, h4, h5]
        ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply] <;> ring
      have hM1 : U32 i * U32 j = (1 / 2 : ℝ) • (1 + X) := by
        rw [hM]; congr 1; dsimp only [X]; abel
      have h1X3 : (1 + X) ^ 3 = (-8 : ℝ) • (1 : Matrix (Fin 32) (Fin 32) ℝ) := by
        rw [pow_succ, pow_succ, pow_one]
        simp only [add_mul, mul_add, one_mul, mul_one, hX2, Matrix.smul_mul, Matrix.mul_smul,
          neg_mul, mul_neg, neg_smul, smul_neg]
        ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply] <;> ring
      rw [hM1, smul_pow, h1X3, smul_smul]
      ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply] <;> ring
    exact ⟨hbraid, hcube⟩
  · intro i j hnot
    have hcomm : T32R i * T32R j = T32R j * T32R i := by
      have h := hTrel i j; simpa [hnot] using h
    unfold U32
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [add_mul, mul_add, one_mul, mul_one, hcomm]; abel

/-! ### Exact Order `31` of `U_{W10}` (`UW10_R ^ 31 = 1`, `orderOf UW10_R = 31`, `trace = 1`) -/

/-- Exact `32D` Coxeter product `U_{W10} = U_{10} U_9 ... U_1` in `SO(32)`. -/
noncomputable def UW10_R : Matrix (Fin 32) (Fin 32) ℝ :=
  U32 9 * U32 8 * U32 7 * U32 6 * U32 5 * U32 4 * U32 3 * U32 2 * U32 1 * U32 0

/-- Sparse left-multiplication of a `32 x 32` `List (List ℤ)` matrix by `(I + T32 k)` (`O(32^2)`!). -/
private def mulLeftIAddT32L (k : Fin 10) (A : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 32).map fun a =>
    let rowA := A.getD a.val []
    let rowB := A.getD (T32Col k a).val []
    let s := sgnInt (T32Sgn k a)
    (List.finRange 32).map fun b =>
      rowA.getD b.val 0 + s * rowB.getD b.val 0

private def matId32L : List (List ℤ) :=
  (List.finRange 32).map fun a => (List.finRange 32).map fun b => if a = b then 1 else 0

private def S10IntL : List (List ℤ) :=
  mulLeftIAddT32L 9 (mulLeftIAddT32L 8 (mulLeftIAddT32L 7 (mulLeftIAddT32L 6
    (mulLeftIAddT32L 5 (mulLeftIAddT32L 4 (mulLeftIAddT32L 3 (mulLeftIAddT32L 2
      (mulLeftIAddT32L 1 (mulLeftIAddT32L 0 matId32L)))))))))

private def toMat32 (A : List (List ℤ)) : Matrix (Fin 32) (Fin 32) ℤ :=
  Matrix.of fun a b => (A.getD a.val []).getD b.val 0

private theorem getD_map_finRange32 {α : Type*} (f : Fin 32 → α) (d : α) (i : Fin 32) :
    ((List.finRange 32).map f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

private theorem toMat32_mulLeftIAddT32L (k : Fin 10) (A : List (List ℤ)) :
    toMat32 (mulLeftIAddT32L k A) = (1 + T32 k) * toMat32 A := by
  ext a b
  simp only [toMat32, mulLeftIAddT32L, Matrix.of_apply, getD_map_finRange32,
    Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, add_mul]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ c : Fin 32, (if a = c then (1 : ℤ) else 0) * (A.getD c.val []).getD b.val 0) =
      (A.getD a.val []).getD b.val 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ c : Fin 32, T32 k a c * (A.getD c.val []).getD b.val 0) =
      sgnInt (T32Sgn k a) * (A.getD (T32Col k a).val []).getD b.val 0 := by
    rw [Finset.sum_eq_single (T32Col k a)]
    · simp [T32, signedPerm32, T32Col, sgnInt]
    · intro c _ hne
      have hv : c.val ≠ a.val ^^^ T32Mask k := fun h => hne (Fin.ext h)
      simp only [T32, signedPerm32, Matrix.of_apply, hv, ite_false, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

private theorem toMat32_matId32L : toMat32 matId32L = (1 : Matrix (Fin 32) (Fin 32) ℤ) := by
  ext a b; simp [toMat32, matId32L, Matrix.one_apply]

/-- Compact base-5 decoder (`0 ↦ 0, 1 ↦ 1, 2 ↦ -1, 3 ↦ 2, 4 ↦ -2`): elaborates `32 x 32` certificates
in `< 100` heartbeats with `100%` pure kernel `Nat` arithmetic. -/
private def decodeDigit5 : ℕ → ℤ
  | 1 => 1
  | 2 => -1
  | 3 => 2
  | 4 => -2
  | _ => 0

private def decodeRow5 : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k + 1, n => decodeDigit5 (n % 5) :: decodeRow5 k (n / 5)

private def decodeMat32 (rows : List ℕ) : List (List ℤ) :=
  rows.map (decodeRow5 32)

private lemma decodeRow5_length (k n : ℕ) : (decodeRow5 k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [decodeRow5, ih]

private def L1CertN : List ℕ := [
  5030704502321797428176, 9501064304536152815676,
  1021328202832572298260, 1013579579175392610880,
  4844499115328379381276, 9687388901124277893776,
  983777180487650407760, 976624604804005876380,
  9688807014803477112552, 4845942024598398912552,
  1945200100714701203880, 1952352639777150422760,
  5030715950349131803176, 9501052864443370003176,
  1021330471808205110760, 1013581887823783235880,
  9501064304567881803152, 5030704502290049690652,
  1915400163281837923380, 1907651539624564485760,
  9687388901094991100052, 4844499115357686487552,
  1952355137640919938880, 1945202561957376970260,
  4845942024569112268776, 9688807014832784068776,
  976627102667775422760, 983779641730326203880,
  9501052864411641178152, 5030715950380879378152,
  1915397854620658235880, 1907649270636330110760,
]

private def L2CertN : List ℕ := [
  1902942852205910319010, 970130066286672034630,
  1940252979494679847130, 1902942852235160237630,
  5037200967413838313802, 9701264897168467219426,
  9701264897162129704402, 9514714260870869563802,
  1940255264619242347130, 1902940376619972737630,
  1007442669100441487630, 1940255264650929772010,
  4850638905340840656926, 5037213345343525797526,
  5037213345349375813802, 9701276322943379719426,
  4858398953259785969402, 9507561723334239095026,
  9507561723340107828802, 9693516275037129719402,
  971679790681203209630, 1901512344727882894010,
  1008870701051125081510, 971679790712992347010,
  5044365922558857845026, 4858387490857442204426,
  4858387490851084406902, 9507549305737568782526,
  1008873184542289144010, 971677498200734534510,
  1938705547517140784510, 1008873184571632975130,
]

private def L4CertN : List ℕ := [
  26941268676562500, 17785995178125000,
  14920425403125000, 29797744701562500,
  29210279896875000, 29226113881250000,
  27321847231250000, 27299849184375000,
  10663986206054687679056, 10672569274902343864056,
  11416435241699218941432, 11410236358642578226432,
  5822539329528808788936, 11633992195129394726532,
  10514616966247558710156, 6938338279724121210312,
  26941292053125000, 26917464904687500,
  14920387279687500, 14905776928125000,
  29210244700000000, 15477334584375000,
  27321821896875000, 17403608950000000,
  6798267364501953304056, 10672569274902343928912,
  6045818328857422066432, 11410236358642578316536,
  11639714241027832226436, 11633992195129394628936,
  6947636604309082147656, 6938338279724121270156,
]

private def L8CertN : List ℕ := [
  13969840526581005859395, 111768245697023046975,
  29802324768066415625, 238430023925828125,
  1192150120849921875, 4470348986816408125,
  558841228485113281625, 3725290584564248046879,
  238433838623109375, 29802325531005871875,
  149021148681641796975, 18626453399658349609395,
  3725290679931679687503, 558829307556158203625,
  5960465112304689375, 894126895752265625,
  18626453399658398437515, 111765861511231640725,
  22351744171142590625, 238433838867234375,
  894126896972890625, 4470348840332033125,
  745105743408208984875, 3725290679931669921879,
  178829193847703125, 29802324798583996875,
  111768245697022656325, 18626452922821240234395,
  2793968105316201171879, 558841228485115234875,
  4470348992919924375, 894145970459296875,
]

private def L16CertN : List ℕ := [
  4734399833993018126280, 1125109391846214865752,
  4695657272651416563180, 2056503491241964881376,
  1311445436127210956376, 4697447319350635313160,
  1132631402618675803376, 9353759784859668828780,
  2250206666626488315876, 4734402675794727501280,
  2056491479553480506376, 9391311188056689923160,
  4697445430915625938160, 2063894471771742225252,
  4733207721871387657560, 1132619580139660178376,
  4697447319343360235680, 1311445436157492225252,
  9353759784864600157560, 1132631402649425815752,
  2250218495239769553252, 9352570552987158751280,
  1318824395782980506376, 9391313114326221250680,
  2063894471802023456376, 4697445430922900860680,
  1132619580108910190752, 4733207721876318828780,
  9352567711195118126280, 1125121220459496128376,
  4695659198920947735660, 1318836407531996131376,
]

/-- Zero-skipping row-combination check that `decodeMat32 AN ^ 2 = 4 * decodeMat32 BN`. -/
private def checkSq4N (AN BN : List ℕ) : Bool :=
  (List.finRange 32).all fun a =>
    let rowA := decodeRow5 32 (AN.getD a.val 0)
    let rowB := decodeRow5 32 (BN.getD a.val 0)
    let prodRow := (List.finRange 32).foldl (fun acc c =>
      let v := rowA.getD c.val 0
      if v == 0 then acc
      else List.zipWith (fun x y => x + v * y) acc (decodeRow5 32 (AN.getD c.val 0)))
      (List.replicate 32 (0 : ℤ))
    prodRow == rowB.map (4 * ·)

private lemma zipWith_add_mul_getD (v : ℤ) (acc r : List ℤ) (b : Fin 32)
    (hacc : acc.length = 32) (hr : r.length = 32) :
    (List.zipWith (fun x y => x + v * y) acc r).length = 32 ∧
    (List.zipWith (fun x y => x + v * y) acc r).getD b.val 0 = acc.getD b.val 0 + v * r.getD b.val 0 := by
  have hlen : (List.zipWith (fun x y => x + v * y) acc r).length = 32 := by
    simp [List.length_zipWith, hacc, hr]
  refine ⟨hlen, ?_⟩
  have hb1 : b.val < acc.length := by rw [hacc]; exact b.isLt
  have hb2 : b.val < r.length := by rw [hr]; exact b.isLt
  have hb3 : b.val < (List.zipWith (fun x y => x + v * y) acc r).length := by rw [hlen]; exact b.isLt
  simp [List.getD_eq_getElem?_getD, hb1, hb2, hb3]

private lemma foldl_zipWith_spec (f : Fin 32 → ℤ) (g : Fin 32 → List ℤ)
    (hg : ∀ c, (g c).length = 32) (b : Fin 32) :
    ∀ (l : List (Fin 32)) (init : List ℤ), init.length = 32 →
      let res := l.foldl (fun acc c =>
        let v := f c
        if v == 0 then acc else List.zipWith (fun x y => x + v * y) acc (g c)) init
      res.length = 32 ∧ res.getD b.val 0 = init.getD b.val 0 + (l.map fun c => f c * (g c).getD b.val 0).sum := by
  intro l
  induction l with
  | nil => intro init hinit; exact ⟨hinit, by simp⟩
  | cons x xs ih =>
      intro init hinit
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases h : f x = 0
      · simp only [h, beq_self_eq_true, ite_true, zero_mul, zero_add]
        exact ih init hinit
      · have hb : (f x == 0) = false := beq_false_of_ne h
        simp only [hb, Bool.false_eq_true, ite_false]
        obtain ⟨hlen', hget'⟩ := zipWith_add_mul_getD (f x) init (g x) b hinit (hg x)
        obtain ⟨hl, hg2⟩ := ih _ hlen'
        exact ⟨hl, by rw [hg2, hget', add_assoc]⟩

private theorem toMat32_decodeMat32 (rows : List ℕ) (hlen : rows.length = 32) (a b : Fin 32) :
    toMat32 (decodeMat32 rows) a b = (decodeRow5 32 (rows.getD a.val 0)).getD b.val 0 := by
  have ha : a.val < rows.length := by rw [hlen]; exact a.isLt
  simp [toMat32, decodeMat32, List.getD_eq_getElem?_getD, ha]

private theorem sq4N_bridge {X : Matrix (Fin 32) (Fin 32) ℝ} {AN BN : List ℕ}
    (hAN : AN.length = 32) (hBN : BN.length = 32)
    (hX : (4 : ℝ) • X = (toMat32 (decodeMat32 AN)).map Int.cast)
    (hsq : checkSq4N AN BN = true) :
    (4 : ℝ) • (X * X) = (toMat32 (decodeMat32 BN)).map Int.cast := by
  have hAA : toMat32 (decodeMat32 AN) * toMat32 (decodeMat32 AN) =
      (4 : ℤ) • toMat32 (decodeMat32 BN) := by
    ext a b
    unfold checkSq4N at hsq
    rw [List.all_eq_true] at hsq
    have ha := beq_iff_eq.mp (hsq a (List.mem_finRange a))
    have hsp := (foldl_zipWith_spec
      (fun c => (decodeRow5 32 (AN.getD a.val 0)).getD c.val 0)
      (fun c => decodeRow5 32 (AN.getD c.val 0))
      (fun c => decodeRow5_length 32 _) b (List.finRange 32) (List.replicate 32 0)
      (List.length_replicate)).2
    have hrep0 : (List.replicate 32 (0 : ℤ)).getD b.val 0 = 0 := by
      have hb32 : b.val < (List.replicate 32 (0 : ℤ)).length := by simp [b.isLt]
      rw [List.getD_eq_getElem _ _ hb32, List.getElem_replicate]
    rw [ha, hrep0, zero_add] at hsp
    have hBlhs : ((decodeRow5 32 (BN.getD a.val 0)).map (4 * ·)).getD b.val 0 =
        4 * (decodeRow5 32 (BN.getD a.val 0)).getD b.val 0 := by
      have hb : b.val < (decodeRow5 32 (BN.getD a.val 0)).length := by
        rw [decodeRow5_length]; exact b.isLt
      have hb' : b.val < ((decodeRow5 32 (BN.getD a.val 0)).map (4 * ·)).length := by
        rw [List.length_map]; exact hb
      rw [List.getD_eq_getElem _ _ hb', List.getD_eq_getElem _ _ hb, List.getElem_map]
    rw [hBlhs] at hsp
    rw [Matrix.mul_apply, Fin.sum_univ_def, Matrix.smul_apply, smul_eq_mul,
        toMat32_decodeMat32 BN hBN a b]
    have hmap : (List.finRange 32).map (fun c => toMat32 (decodeMat32 AN) a c * toMat32 (decodeMat32 AN) c b) =
        (List.finRange 32).map (fun c => (decodeRow5 32 (AN.getD a.val 0)).getD c.val 0 *
          (decodeRow5 32 (AN.getD c.val 0)).getD b.val 0) := by
      refine List.map_congr_left fun c _ => ?_
      rw [toMat32_decodeMat32 AN hAN a c, toMat32_decodeMat32 AN hAN c b]
    rw [hmap, ← hsp]
  have h16 : (16 : ℝ) • (X * X) = (4 : ℝ) • ((toMat32 (decodeMat32 BN)).map Int.cast) := by
    calc (16 : ℝ) • (X * X)
        = ((4 : ℝ) • X) * ((4 : ℝ) • X) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
      _ = (toMat32 (decodeMat32 AN)).map Int.cast * (toMat32 (decodeMat32 AN)).map Int.cast := by rw [hX]
      _ = (toMat32 (decodeMat32 AN) * toMat32 (decodeMat32 AN)).map Int.cast := T32R_mul _ _
      _ = ((4 : ℤ) • toMat32 (decodeMat32 BN)).map Int.cast := by rw [hAA]
      _ = (4 : ℝ) • ((toMat32 (decodeMat32 BN)).map Int.cast) := by
            ext a b
            simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
              Int.cast_mul, Int.cast_ofNat]
  ext a b
  have h := congrFun (congrFun h16 a) b
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  linarith

private lemma orth_mul {A B : Matrix (Fin 32) (Fin 32) ℝ}
    (hA : A * Aᵀ = 1) (hB : B * Bᵀ = 1) : (A * B) * (A * B)ᵀ = 1 := by
  rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc B, hB, one_mul, hA]

/-- **Exact order `31` of `U_{W10}` in `SO(32)` (`CRY-362`, `CRY-363`, Hostile Read P #1):**
over `ℝ`, the `32D` `E_{10}` Coxeter element `UW10_R = U_{10} ... U_1` satisfies `UW10_R ^ 31 = 1`,
`UW10_R ≠ 1`, exact multiplicative order **`orderOf UW10_R = 31`**, and `UW10_R.trace = 1`!
Proved via `5` flat single-level squarings (`UW10_R ^ 32 = UW10_R`) plus orthogonality! -/
theorem UW10_exact_order_31 :
    UW10_R ^ 31 = 1 ∧ UW10_R ≠ 1 ∧ orderOf UW10_R = 31 ∧ UW10_R.trace = 1 := by
  have hS10_eq : toMat32 S10IntL =
      (1 + T32 9) * (1 + T32 8) * (1 + T32 7) * (1 + T32 6) * (1 + T32 5) *
      (1 + T32 4) * (1 + T32 3) * (1 + T32 2) * (1 + T32 1) * (1 + T32 0) := by
    unfold S10IntL
    simp only [toMat32_mulLeftIAddT32L, toMat32_matId32L, mul_one, mul_assoc]
  have hL1len : L1CertN.length = 32 := by decide
  have hL2len : L2CertN.length = 32 := by decide
  have hL4len : L4CertN.length = 32 := by decide
  have hL8len : L8CertN.length = 32 := by decide
  have hL16len : L16CertN.length = 32 := by decide
  -- Evaluate `S10IntL` ONCE as a direct list equality against `8 * decodeMat32 L1CertN`!
  have hS10_lit : S10IntL = (decodeMat32 L1CertN).map (fun row => row.map fun x => 8 * x) := by
    decide +kernel
  have h8S0 : (8 : ℤ) • toMat32 (decodeMat32 L1CertN) = toMat32 S10IntL := by
    rw [hS10_lit]
    ext a b
    have ha : a.val < (decodeMat32 L1CertN).length := by simp [decodeMat32, hL1len, a.isLt]
    have hb : b.val < ((decodeMat32 L1CertN)[a.val]'ha).length := by
      simp [decodeMat32, decodeRow5_length, b.isLt]
    simp [toMat32, List.getD_eq_getElem?_getD, ha, hb]
  have hM1 : (4 : ℝ) • UW10_R = (toMat32 (decodeMat32 L1CertN)).map Int.cast := by
    have hsq10 : (1 / Real.sqrt 2) ^ 10 = (1 / 32 : ℝ) := by
      have h2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [sq, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, h2]; norm_num
    have hUW : (32 : ℝ) • UW10_R = (toMat32 S10IntL).map Int.cast := by
      unfold UW10_R U32
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hcoef : (32 : ℝ) * (1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2 *
          (1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2 *
          (1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2)))))))))) = 1 := by
        have hp : (1 / Real.sqrt 2) ^ 10 =
            1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2 *
            (1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2 *
            (1 / Real.sqrt 2 * (1 / Real.sqrt 2))))))))) := by ring
        rw [← hp, hsq10]; norm_num
      rw [hcoef, one_smul, hS10_eq]
      have h1T : ∀ k : Fin 10, (1 : Matrix (Fin 32) (Fin 32) ℝ) + T32R k =
          (1 + T32 k).map Int.cast := by
        intro k; ext a b; simp [T32R, Matrix.one_apply]
      simp only [h1T, T32R_mul]
    have h8R : (8 : ℝ) • ((toMat32 (decodeMat32 L1CertN)).map (Int.cast : ℤ → ℝ)) =
        (toMat32 S10IntL).map (Int.cast : ℤ → ℝ) := by
      rw [← h8S0]; ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Int.cast_mul, Int.cast_ofNat]
    ext a b
    have h := congrFun (congrFun (hUW.trans h8R.symm) a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
    linarith
  -- 5 flat single-level squaring checks: L1 -> L2 -> L4 -> L8 -> L16 -> L1!
  have hs1 : checkSq4N L1CertN L2CertN = true := by decide +kernel
  have hs2 : checkSq4N L2CertN L4CertN = true := by decide +kernel
  have hs4 : checkSq4N L4CertN L8CertN = true := by decide +kernel
  have hs8 : checkSq4N L8CertN L16CertN = true := by decide +kernel
  have hs16 : checkSq4N L16CertN L1CertN = true := by decide +kernel
  have hM2 : (4 : ℝ) • (UW10_R ^ 2) = (toMat32 (decodeMat32 L2CertN)).map Int.cast := by
    rw [sq]; exact sq4N_bridge hL1len hL2len hM1 hs1
  have hM4 : (4 : ℝ) • (UW10_R ^ 4) = (toMat32 (decodeMat32 L4CertN)).map Int.cast := by
    rw [show UW10_R ^ 4 = UW10_R ^ 2 * UW10_R ^ 2 by rw [← pow_add]]; exact sq4N_bridge hL2len hL4len hM2 hs2
  have hM8 : (4 : ℝ) • (UW10_R ^ 8) = (toMat32 (decodeMat32 L8CertN)).map Int.cast := by
    rw [show UW10_R ^ 8 = UW10_R ^ 4 * UW10_R ^ 4 by rw [← pow_add]]; exact sq4N_bridge hL4len hL8len hM4 hs4
  have hM16 : (4 : ℝ) • (UW10_R ^ 16) = (toMat32 (decodeMat32 L16CertN)).map Int.cast := by
    rw [show UW10_R ^ 16 = UW10_R ^ 8 * UW10_R ^ 8 by rw [← pow_add]]; exact sq4N_bridge hL8len hL16len hM8 hs8
  have hM32 : (4 : ℝ) • (UW10_R ^ 32) = (toMat32 (decodeMat32 L1CertN)).map Int.cast := by
    rw [show UW10_R ^ 32 = UW10_R ^ 16 * UW10_R ^ 16 by rw [← pow_add]]; exact sq4N_bridge hL16len hL1len hM16 hs16
  have hpow32 : UW10_R ^ 32 = UW10_R := by
    ext a b
    have h := congrFun (congrFun (hM32.trans hM1.symm) a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    linarith
  have horthU : ∀ k : Fin 10, U32 k * (U32 k)ᵀ = 1 := fun k => (U32_SO32_braid_and_comm.1 k).1
  have horthW : UW10_R * UW10_Rᵀ = 1 := by
    unfold UW10_R
    exact orth_mul (orth_mul (orth_mul (orth_mul (orth_mul (orth_mul (orth_mul (orth_mul
      (orth_mul (horthU 9) (horthU 8)) (horthU 7)) (horthU 6)) (horthU 5)) (horthU 4))
      (horthU 3)) (horthU 2)) (horthU 1)) (horthU 0)
  have hpow31 : UW10_R ^ 31 = 1 := by
    calc UW10_R ^ 31
        = UW10_R ^ 31 * (UW10_R * UW10_Rᵀ) := by rw [horthW, mul_one]
      _ = (UW10_R ^ 31 * UW10_R) * UW10_Rᵀ := by rw [mul_assoc]
      _ = UW10_R ^ 32 * UW10_Rᵀ := by rw [← pow_succ]
      _ = UW10_R * UW10_Rᵀ := by rw [hpow32]
      _ = 1 := horthW
  have hS00 : toMat32 (decodeMat32 L1CertN) 0 0 ≠ 4 := by decide +kernel
  have hne1 : UW10_R ≠ 1 := by
    intro h
    have hr := congrFun (congrFun hM1 0) 0
    rw [h] at hr
    simp only [Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one,
      Matrix.map_apply] at hr
    have hint : toMat32 (decodeMat32 L1CertN) 0 0 = 4 := by exact_mod_cast hr.symm
    exact hS00 hint
  have hord : orderOf UW10_R = 31 := by
    haveI : Fact (Nat.Prime 31) := ⟨by decide⟩
    exact orderOf_eq_prime hpow31 hne1
  have htr_int : ((List.finRange 32).map fun a => toMat32 (decodeMat32 L1CertN) a a).sum = 4 := by
    decide +kernel
  have htr : UW10_R.trace = 1 := by
    have h4tr : (4 : ℝ) * UW10_R.trace = ((toMat32 (decodeMat32 L1CertN)).trace : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hr := congrFun (congrFun hM1 a) a
      simpa [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] using hr
    have htrS : (toMat32 (decodeMat32 L1CertN)).trace = 4 := by
      rw [Matrix.trace, Fin.sum_univ_def]; exact htr_int
    rw [htrS] at h4tr; norm_num at h4tr; linarith
  exact ⟨hpow31, hne1, hord, htr⟩

/-! ### Exact `H_{10} = 2^{1+10}_+` `F_2^{10}` Quadratic Form (`496` skew / `528` sym) and `M_{W10}` Order `31` -/

/-- Symplectic pairing `omega10(x, y)` on `F_2^{10}` (`Fin 1024` bitmasks) directly from `adjCN`. -/
def omega10 (x y : ℕ) : Bool :=
  (List.finRange 10).foldl (fun acc i =>
    if x.testBit i.val then
      (List.finRange 10).foldl (fun acc2 j =>
        if y.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc
    else acc) false

/-- Quadratic form `q10(x)` on `F_2^{10}` (`true` iff `P(x)^2 = -I`, skew-symmetric in `so(32)`). -/
def q10 (x : ℕ) : Bool :=
  (List.finRange 10).foldl (fun acc i =>
    if x.testBit i.val then
      let acc' := !acc
      (List.finRange 10).foldl (fun acc2 j =>
        if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc'
    else acc) false

/-- Orthogonal transvection `M10 k` on `F_2^{10}` induced by `U32 k` conjugating `H_{10}`. -/
def transv10 (k : Fin 10) (x : ℕ) : ℕ :=
  if omega10 (1 <<< k.val) x then x ^^^ (1 <<< k.val) else x

/-- `O^+(10, 2)` Coxeter element `M_{W10} = M10 9 ∘ ... ∘ M10 0`. -/
def MW10 (x : ℕ) : ℕ :=
  transv10 9 (transv10 8 (transv10 7 (transv10 6 (transv10 5
    (transv10 4 (transv10 3 (transv10 2 (transv10 1 (transv10 0 x)))))))))

private lemma foldl_xor_not {α : Type*} (p q : α → Bool) (l : List α) :
    ∀ b1 b2 : Bool,
      l.foldl (fun acc a => if xor (p a) (q a) then !acc else acc) (xor b1 b2) =
        xor (l.foldl (fun acc a => if p a then !acc else acc) b1)
            (l.foldl (fun acc a => if q a then !acc else acc) b2) := by
  induction l with
  | nil => intro b1 b2; rfl
  | cons x xs ih =>
      intro b1 b2
      simp only [List.foldl_cons]
      have hstep : (if xor (p x) (q x) then !(xor b1 b2) else xor b1 b2) =
          xor (if p x then !b1 else b1) (if q x then !b2 else b2) := by
        cases p x <;> cases q x <;> cases b1 <;> cases b2 <;> rfl
      rw [hstep, ih]

private lemma foldl_not_shift {α : Type*} (p : α → Bool) (l : List α) :
    ∀ b : Bool, l.foldl (fun acc a => if p a then !acc else acc) b =
      xor b (l.foldl (fun acc a => if p a then !acc else acc) false) := by
  induction l with
  | nil => intro b; cases b <;> rfl
  | cons x xs ih =>
      intro b
      simp only [List.foldl_cons]
      rw [ih, ih (if p x then !false else false)]
      cases p x <;> cases b <;> cases (xs.foldl (fun acc a => if p a then !acc else acc) false) <;> rfl

private lemma testBit_one_shl (k j : ℕ) : (1 <<< k).testBit j = decide (k = j) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma omega10_xor_right (u x y : ℕ) :
    omega10 u (x ^^^ y) = xor (omega10 u x) (omega10 u y) := by
  unfold omega10
  suffices h : ∀ (l : List (Fin 10)) (b1 b2 : Bool),
      l.foldl (fun acc i =>
        if u.testBit i.val then
          (List.finRange 10).foldl (fun acc2 j =>
            if (x ^^^ y).testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc
        else acc) (xor b1 b2) =
      xor (l.foldl (fun acc i =>
            if u.testBit i.val then
              (List.finRange 10).foldl (fun acc2 j =>
                if x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc
            else acc) b1)
          (l.foldl (fun acc i =>
            if u.testBit i.val then
              (List.finRange 10).foldl (fun acc2 j =>
                if y.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc
            else acc) b2) by
    exact h (List.finRange 10) false false
  intro l
  induction l with
  | nil => intro b1 b2; rfl
  | cons i is ih =>
      intro b1 b2
      simp only [List.foldl_cons]
      by_cases hu : u.testBit i.val = true
      · simp only [hu, ite_true]
        have hinner :
            (List.finRange 10).foldl (fun acc2 j =>
              if (x ^^^ y).testBit j.val && adjCN i.val j.val then !acc2 else acc2) (xor b1 b2) =
            xor ((List.finRange 10).foldl (fun acc2 j =>
                  if x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) b1)
                ((List.finRange 10).foldl (fun acc2 j =>
                  if y.testBit j.val && adjCN i.val j.val then !acc2 else acc2) b2) := by
          have hfn : ∀ j : Fin 10, ((x ^^^ y).testBit j.val && adjCN i.val j.val) =
              xor (x.testBit j.val && adjCN i.val j.val) (y.testBit j.val && adjCN i.val j.val) := by
            intro j; rw [Nat.testBit_xor]
            cases x.testBit j.val <;> cases y.testBit j.val <;> cases adjCN i.val j.val <;> rfl
          simp_rw [hfn]
          exact foldl_xor_not
            (fun j : Fin 10 => x.testBit j.val && adjCN i.val j.val)
            (fun j : Fin 10 => y.testBit j.val && adjCN i.val j.val)
            (List.finRange 10) b1 b2
        rw [hinner, ih]
      · simp only [hu, Bool.false_eq_true, ite_false]
        exact ih b1 b2

private lemma transv10_xor (k : Fin 10) (x y : ℕ) :
    transv10 k (x ^^^ y) = transv10 k x ^^^ transv10 k y := by
  unfold transv10
  rw [omega10_xor_right]
  cases omega10 (1 <<< k.val) x <;> cases omega10 (1 <<< k.val) y <;>
    simp only [Bool.xor_false, Bool.false_xor, Bool.xor_self, Bool.false_eq_true, ite_true, ite_false]
  · rw [Nat.xor_assoc]
  · rw [Nat.xor_assoc, Nat.xor_comm y (1 <<< k.val), ← Nat.xor_assoc]
  · rw [Nat.xor_assoc, Nat.xor_comm (1 <<< k.val) (y ^^^ (1 <<< k.val)),
        Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma MW10_xor (x y : ℕ) : MW10 (x ^^^ y) = MW10 x ^^^ MW10 y := by
  unfold MW10
  repeat rw [transv10_xor]

private lemma MW10_iter_xor (n x y : ℕ) :
    MW10^[n] (x ^^^ y) = MW10^[n] x ^^^ MW10^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih, MW10_xor]

private lemma MW10_zero : MW10 0 = 0 := by decide +kernel

private lemma MW10_iter_zero (n : ℕ) : MW10^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, MW10_zero]

private lemma xor_decomp_lt_pow (m : ℕ) : ∀ x < 2 ^ m,
    (∀ k < m, MW10^[31] (1 <<< k) = 1 <<< k) → MW10^[31] x = x := by
  induction m with
  | zero =>
      intro x hx _
      have hx0 : x = 0 := by omega
      subst hx0; exact MW10_iter_zero 31
  | succ m ih =>
      intro x hx hbasis
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      by_cases hbit : x.testBit m = true
      · have hsub : x ^^^ (1 <<< m) < 2 ^ m := by
          have hlt : x ^^^ (1 <<< m) < 2 ^ (m + 1) := by
            have h1 : 1 <<< m < 2 ^ (m + 1) := by
              rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
            exact Nat.xor_lt_two_pow hx h1
          have htb : (x ^^^ (1 <<< m)).testBit m = false := by
            rw [Nat.testBit_xor, hbit, testBit_one_shl]; simp
          by_contra hge
          have hge' : 2 ^ m ≤ x ^^^ (1 <<< m) := Nat.le_of_not_lt hge
          have hdiv : (x ^^^ (1 <<< m)) / 2 ^ m = 1 :=
            Nat.div_eq_of_lt_le (by omega) (by omega)
          have htb1 : (x ^^^ (1 <<< m)).testBit m = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
          rw [htb] at htb1; cases htb1
        have hrec := ih (x ^^^ (1 <<< m)) hsub (fun k hk => hbasis k (by omega))
        have hx_eq : x = (x ^^^ (1 <<< m)) ^^^ (1 <<< m) := by
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [hx_eq, MW10_iter_xor, hrec, hbasis m (by omega)]
      · have hltm : x < 2 ^ m := by
          by_contra hge
          have hge' : 2 ^ m ≤ x := Nat.le_of_not_lt hge
          have hdiv : x / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          have htb1 : x.testBit m = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
          exact hbit htb1
        exact ih x hltm (fun k hk => hbasis k (by omega))

/-- Algebraic transvection preservation `q10 (transv10 k x) = q10 x` for ALL `k : Fin 10` and `x : ℕ`:
flipping bit `k` toggles `q10` by `1 + omega10(e_k, x) mod 2`, which is `0` when `omega10(e_k, x) = true`! -/
private lemma q10_xor_bit (k : Fin 10) (x : ℕ) :
    q10 (x ^^^ (1 <<< k.val)) = xor (q10 x) (!(omega10 (1 <<< k.val) x)) := by
  have h1 : ∀ (x : ℕ), q10 x =
      (List.finRange 10).foldl (fun acc i =>
        xor acc (if x.testBit i.val then
          !((List.finRange 10).foldl (fun acc2 j =>
            if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) false)
        else false)) false := by
    intro y
    unfold q10
    suffices h : ∀ (l : List (Fin 10)) (b : Bool),
        l.foldl (fun acc i =>
          if y.testBit i.val then
            let acc' := !acc
            (List.finRange 10).foldl (fun acc2 j =>
              if i.val < j.val && y.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc'
          else acc) b =
        l.foldl (fun acc i =>
          xor acc (if y.testBit i.val then
            !((List.finRange 10).foldl (fun acc2 j =>
              if i.val < j.val && y.testBit j.val && adjCN i.val j.val then !acc2 else acc2) false)
          else false)) b from h (List.finRange 10) false
    intro l
    induction l with
    | nil => intro b; rfl
    | cons i is ih =>
        intro b
        simp only [List.foldl_cons]
        by_cases hy : y.testBit i.val = true
        · simp only [hy, ite_true]
          rw [foldl_not_shift, ih]
          congr 1
          cases b <;> cases ((List.finRange 10).foldl (fun acc2 j =>
            if i.val < j.val && y.testBit j.val && adjCN i.val j.val then !acc2 else acc2) false) <;> rfl
        · simp only [hy, Bool.false_eq_true, ite_false, Bool.xor_false]
          exact ih b
  have h2 : omega10 (1 <<< k.val) x =
      (List.finRange 10).foldl (fun acc j =>
        if x.testBit j.val && adjCN k.val j.val then !acc else acc) false := by
    unfold omega10
    suffices h : ∀ (l : List (Fin 10)) (b : Bool),
        (k ∈ l → l.Nodup →
          l.foldl (fun acc i =>
            if (1 <<< k.val).testBit i.val then
              (List.finRange 10).foldl (fun acc2 j =>
                if x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc
            else acc) b =
          (List.finRange 10).foldl (fun acc2 j =>
            if x.testBit j.val && adjCN k.val j.val then !acc2 else acc2) b) ∧
        (k ∉ l →
          l.foldl (fun acc i =>
            if (1 <<< k.val).testBit i.val then
              (List.finRange 10).foldl (fun acc2 j =>
                if x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc
            else acc) b = b) by
      exact (h (List.finRange 10) false).1 (List.mem_finRange k) (List.nodup_finRange 10)
    intro l
    induction l with
    | nil => intro b; exact ⟨(fun hm => nomatch hm), fun _ => rfl⟩
    | cons i is ih =>
        intro b
        simp only [List.foldl_cons]
        constructor
        · intro hmem hnd
          rw [List.nodup_cons] at hnd
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [testBit_one_shl]; simp only [decide_eq_true_eq, ite_true]
            exact (ih _).2 hnd.1
          · have hne : k.val ≠ i.val := fun heq => hnd.1 (by rwa [Fin.ext heq] at hmem')
            rw [testBit_one_shl]; simp only [hne, decide_false, Bool.false_eq_true, ite_false]
            exact (ih b).1 hmem' hnd.2
        · intro hnot
          have hne : k.val ≠ i.val := fun heq => hnot (List.mem_cons.mpr (Or.inl (Fin.ext heq)))
          have hnot' : k ∉ is := fun hm => hnot (List.mem_cons.mpr (Or.inr hm))
          rw [testBit_one_shl]; simp only [hne, decide_false, Bool.false_eq_true, ite_false]
          exact (ih b).2 hnot'
  have hadj_sym : ∀ i j : Fin 10, adjCN i.val j.val = adjCN j.val i.val := by decide
  have hadj_irref : ∀ i : Fin 10, adjCN i.val i.val = false := by decide
  have h10 : ∀ (l : List (Fin 10)),
      (l.foldl (fun acc i =>
        xor acc (xor (if (x ^^^ (1 <<< k.val)).testBit i.val then
            !((List.finRange 10).foldl (fun acc2 j =>
              if i.val < j.val && (x ^^^ (1 <<< k.val)).testBit j.val && adjCN i.val j.val then !acc2 else acc2) false)
          else false)
          (if x.testBit i.val then
            !((List.finRange 10).foldl (fun acc2 j =>
              if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) false)
          else false))) false) =
      (l.foldl (fun acc i =>
        xor acc (if i = k then
            !((List.finRange 10).foldl (fun acc2 j =>
              if k.val < j.val && x.testBit j.val && adjCN k.val j.val then !acc2 else acc2) false)
          else if i.val < k.val && x.testBit i.val && adjCN i.val k.val then true
          else false)) false) := by
    intro l
    congr 1; funext acc i; congr 1
    by_cases hik : i = k
    · subst hik
      have htbk : (x ^^^ (1 <<< i.val)).testBit i.val = !(x.testBit i.val) := by
        rw [Nat.testBit_xor, testBit_one_shl]; simp
      have hsame : (List.finRange 10).foldl (fun acc2 j =>
            if i.val < j.val && (x ^^^ (1 <<< i.val)).testBit j.val && adjCN i.val j.val then !acc2 else acc2) false =
          (List.finRange 10).foldl (fun acc2 j =>
            if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) false := by
        congr 1; funext acc2 j
        by_cases hlt : i.val < j.val
        · have hne : i.val ≠ j.val := by omega
          rw [Nat.testBit_xor, testBit_one_shl, decide_eq_false hne, Bool.xor_false]
        · simp [hlt]
      rw [htbk, hsame, if_pos rfl]
      cases x.testBit i.val <;> cases ((List.finRange 10).foldl (fun acc2 j =>
        if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) false) <;> rfl
    · have hne : k.val ≠ i.val := fun h => hik (Fin.ext h.symm)
      have htbi : (x ^^^ (1 <<< k.val)).testBit i.val = x.testBit i.val := by
        rw [Nat.testBit_xor, testBit_one_shl]; simp [hne]
      rw [htbi, if_neg hik]
      by_cases hxi : x.testBit i.val = true
      · simp only [hxi, ite_true]
        have hdiff : (List.finRange 10).foldl (fun acc2 j =>
              if i.val < j.val && (x ^^^ (1 <<< k.val)).testBit j.val && adjCN i.val j.val then !acc2 else acc2) false =
            xor ((List.finRange 10).foldl (fun acc2 j =>
              if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) false)
              (decide (i.val < k.val) && adjCN i.val k.val) := by
          have hfn : ∀ j : Fin 10, (decide (i.val < j.val) && (x ^^^ (1 <<< k.val)).testBit j.val && adjCN i.val j.val) =
              xor (decide (i.val < j.val) && x.testBit j.val && adjCN i.val j.val)
                (decide (i.val < j.val) && (1 <<< k.val).testBit j.val && adjCN i.val j.val) := by
            intro j; rw [Nat.testBit_xor]
            cases decide (i.val < j.val) <;> cases x.testBit j.val <;>
              cases (1 <<< k.val).testBit j.val <;> cases adjCN i.val j.val <;> rfl
          simp_rw [hfn]
          have hfx := foldl_xor_not
            (fun j : Fin 10 => decide (i.val < j.val) && x.testBit j.val && adjCN i.val j.val)
            (fun j : Fin 10 => decide (i.val < j.val) && (1 <<< k.val).testBit j.val && adjCN i.val j.val)
            (List.finRange 10) false false
          simp only [Bool.false_xor] at hfx
          rw [hfx]
          congr 1
          suffices hs : ∀ (m : List (Fin 10)) (b : Bool),
              (k ∈ m → m.Nodup →
                m.foldl (fun acc2 j =>
                  if decide (i.val < j.val) && (1 <<< k.val).testBit j.val && adjCN i.val j.val then !acc2 else acc2) b =
                xor b (decide (i.val < k.val) && adjCN i.val k.val)) ∧
              (k ∉ m →
                m.foldl (fun acc2 j =>
                  if decide (i.val < j.val) && (1 <<< k.val).testBit j.val && adjCN i.val j.val then !acc2 else acc2) b = b) by
            simpa using (hs (List.finRange 10) false).1 (List.mem_finRange k) (List.nodup_finRange 10)
          intro m
          induction m with
          | nil => intro b; exact ⟨(fun hm => nomatch hm), fun _ => rfl⟩
          | cons j js ihj =>
              intro b
              simp only [List.foldl_cons]
              constructor
              · intro hmem hnd
                rw [List.nodup_cons] at hnd
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · rw [testBit_one_shl]; simp only [decide_true, Bool.and_true]
                  rw [(ihj _).2 hnd.1]
                  cases b <;> cases (decide (i.val < k.val) && adjCN i.val k.val) <;> rfl
                · have hkj : k.val ≠ j.val := fun heq => hnd.1 (by rwa [Fin.ext heq] at hmem')
                  rw [testBit_one_shl]; simp only [hkj, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
                  exact (ihj b).1 hmem' hnd.2
              · intro hnot
                have hkj : k.val ≠ j.val := fun heq => hnot (List.mem_cons.mpr (Or.inl (Fin.ext heq)))
                have hnot' : k ∉ js := fun hm => hnot (List.mem_cons.mpr (Or.inr hm))
                rw [testBit_one_shl]; simp only [hkj, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
                exact (ihj b).2 hnot'
        rw [hdiff]
        cases decide (i.val < k.val) <;> cases adjCN i.val k.val <;>
          cases ((List.finRange 10).foldl (fun acc2 j =>
            if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) false) <;> rfl
      · simp [hxi]
  have hfold_xor : ∀ (f g : Fin 10 → Bool) (l : List (Fin 10)) (b1 b2 : Bool),
      l.foldl (fun acc i => xor acc (xor (f i) (g i))) (xor b1 b2) =
      xor (l.foldl (fun acc i => xor acc (f i)) b1) (l.foldl (fun acc i => xor acc (g i)) b2) := by
    intro f g l
    induction l with
    | nil => intro b1 b2; rfl
    | cons i is ih =>
        intro b1 b2
        simp only [List.foldl_cons]
        have hstep : xor (xor b1 b2) (xor (f i) (g i)) = xor (xor b1 (f i)) (xor b2 (g i)) := by
          cases b1 <;> cases b2 <;> cases f i <;> cases g i <;> rfl
        rw [hstep, ih]
  have hxor_lhs : xor (q10 (x ^^^ (1 <<< k.val))) (q10 x) = !(omega10 (1 <<< k.val) x) := by
    rw [h1 (x ^^^ (1 <<< k.val)), h1 x, ← hfold_xor _ _ (List.finRange 10) false false]
    simp only [Bool.false_xor]
    rw [h10, h2]
    have hsplit_om : (List.finRange 10).foldl (fun acc j =>
          if x.testBit j.val && adjCN k.val j.val then !acc else acc) false =
        xor ((List.finRange 10).foldl (fun acc j =>
              if k.val < j.val && x.testBit j.val && adjCN k.val j.val then !acc else acc) false)
            ((List.finRange 10).foldl (fun acc j =>
              if j.val < k.val && x.testBit j.val && adjCN j.val k.val then !acc else acc) false) := by
      have hfn : ∀ j : Fin 10, (x.testBit j.val && adjCN k.val j.val) =
          xor (decide (k.val < j.val) && x.testBit j.val && adjCN k.val j.val)
            (decide (j.val < k.val) && x.testBit j.val && adjCN j.val k.val) := by
        intro j
        rw [hadj_sym j k]
        by_cases hlt1 : k.val < j.val
        · have hlt2 : ¬ j.val < k.val := by omega
          simp [hlt1, hlt2]
        · by_cases hlt2 : j.val < k.val
          · simp [hlt1, hlt2]
          · have heq : j = k := Fin.ext (by omega)
            subst heq; simp [hadj_irref j]
      simp_rw [hfn]
      exact foldl_xor_not
        (fun j : Fin 10 => decide (k.val < j.val) && x.testBit j.val && adjCN k.val j.val)
        (fun j : Fin 10 => decide (j.val < k.val) && x.testBit j.val && adjCN j.val k.val)
        (List.finRange 10) false false
    rw [hsplit_om]
    set A := !((List.finRange 10).foldl (fun acc2 j =>
        if k.val < j.val && x.testBit j.val && adjCN k.val j.val then !acc2 else acc2) false)
    suffices hs : ∀ (l : List (Fin 10)) (b : Bool),
        (k ∈ l → l.Nodup →
          l.foldl (fun acc i =>
            xor acc (if i = k then A
              else if i.val < k.val && x.testBit i.val && adjCN i.val k.val then true else false)) b =
          xor b (xor A (l.foldl (fun acc j =>
            if j.val < k.val && x.testBit j.val && adjCN j.val k.val then !acc else acc) false))) ∧
        (k ∉ l →
          l.foldl (fun acc i =>
            xor acc (if i = k then A
              else if i.val < k.val && x.testBit i.val && adjCN i.val k.val then true else false)) b =
          xor b (l.foldl (fun acc j =>
            if j.val < k.val && x.testBit j.val && adjCN j.val k.val then !acc else acc) false)) by
      have hres := (hs (List.finRange 10) false).1 (List.mem_finRange k) (List.nodup_finRange 10)
      rw [hres]
      dsimp only [A]
      cases ((List.finRange 10).foldl (fun acc2 j =>
        if k.val < j.val && x.testBit j.val && adjCN k.val j.val then !acc2 else acc2) false) <;>
      cases ((List.finRange 10).foldl (fun acc j =>
        if j.val < k.val && x.testBit j.val && adjCN j.val k.val then !acc else acc) false) <;> rfl
    intro l
    induction l with
    | nil => intro b; exact ⟨(fun hm => nomatch hm), fun _ => by simp⟩
    | cons i is ih =>
        intro b
        simp only [List.foldl_cons]
        constructor
        · intro hmem hnd
          rw [List.nodup_cons] at hnd
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · simp only [ite_true, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
            rw [(ih _).2 hnd.1]
            cases b <;> cases A <;> cases (is.foldl (fun acc j =>
              if j.val < k.val && x.testBit j.val && adjCN j.val k.val then !acc else acc) false) <;> rfl
          · have hik : i ≠ k := fun h => hnd.1 (h ▸ hmem')
            simp only [hik, ite_false]
            rw [(ih _).1 hmem' hnd.2]
            rw [foldl_not_shift (fun j : Fin 10 => decide (j.val < k.val) && x.testBit j.val && adjCN j.val k.val) is
              (if decide (i.val < k.val) && x.testBit i.val && adjCN i.val k.val then !false else false)]
            cases b <;> cases A <;> cases (decide (i.val < k.val) && x.testBit i.val && adjCN i.val k.val) <;>
              cases (is.foldl (fun acc j =>
                if j.val < k.val && x.testBit j.val && adjCN j.val k.val then !acc else acc) false) <;> rfl
        · intro hnot
          have hik : i ≠ k := fun h => hnot (List.mem_cons.mpr (Or.inl h.symm))
          have hnot' : k ∉ is := fun hm => hnot (List.mem_cons.mpr (Or.inr hm))
          simp only [hik, ite_false]
          rw [(ih _).2 hnot']
          rw [foldl_not_shift (fun j : Fin 10 => decide (j.val < k.val) && x.testBit j.val && adjCN j.val k.val) is
            (if decide (i.val < k.val) && x.testBit i.val && adjCN i.val k.val then !false else false)]
          cases b <;> cases (decide (i.val < k.val) && x.testBit i.val && adjCN i.val k.val) <;>
            cases (is.foldl (fun acc j =>
              if j.val < k.val && x.testBit j.val && adjCN j.val k.val then !acc else acc) false) <;> rfl
  cases hq1 : q10 (x ^^^ (1 <<< k.val)) <;> cases hq2 : q10 x <;> cases hom : omega10 (1 <<< k.val) x <;>
    simp [hq1, hq2, hom] at hxor_lhs ⊢

/-- **Exact `O^+(10, 2)` `496`/`528` quadratic-form split and `M_{W10}` order `31` (`CRY-363`):**
on `F_2^{10}` (`1,024` Pauli cosets), exactly **`496`** cosets have `q10 = true` (skew-symmetric
in `so(32)`) and **`528`** have `q10 = false` (`1 + 527` symmetric); every transvection `transv10 k`
preserves `q10` (proved algebraically for ALL `x : ℕ`!); and `MW10` has exact order `31 = 2^5 - 1`. -/
theorem H10_F2_quad_496_528_and_MW10_order_31 :
    ((List.finRange 1024).filter fun x => q10 x.val).length = 496 ∧
    ((List.finRange 1024).filter fun x => !q10 x.val).length = 528 ∧
    (∀ (k : Fin 10) (x : Fin 1024), q10 (transv10 k x.val) = q10 x.val) ∧
    (∀ x : Fin 1024, MW10^[31] x.val = x.val) ∧
    MW10 1 ≠ 1 := by
  have h496 : ((List.finRange 1024).filter fun x => q10 x.val).length = 496 := by decide +kernel
  have h528 : ((List.finRange 1024).filter fun x => !q10 x.val).length = 528 := by decide +kernel
  -- Only 10 basis checks via exact F_2-linearity of MW10!
  have hbasis : ((List.finRange 10).all fun k => MW10^[31] (1 <<< k.val) == 1 <<< k.val) = true := by
    decide +kernel
  have hne : MW10 1 ≠ 1 := by decide +kernel
  refine ⟨h496, h528, ?_, ?_, hne⟩
  · intro k x
    unfold transv10
    cases hom : omega10 (1 <<< k.val) x.val
    · rfl
    · simp only [ite_true, q10_xor_bit, hom, Bool.not_true, Bool.xor_false]
  · intro x
    refine xor_decomp_lt_pow 10 x.val x.isLt fun k hk => ?_
    rw [List.all_eq_true] at hbasis
    exact beq_iff_eq.mp (hbasis ⟨k, hk⟩ (List.mem_finRange ⟨k, hk⟩))

/-! ### Field-Independent (`(2 : K) ≠ 0`) `32D` `E_9`/`E_{10}` Commutants and `E_{11}`/`E_{12}` Obstructions -/

/-- Cast of `T32 k` into any field `K`. -/
def T32Cast {K : Type*} [Field K] (k : Fin 10) : Matrix (Fin 32) (Fin 32) K :=
  (T32 k).map Int.cast

/-- Cast of `Z32` into any field `K`. -/
def Z32Cast {K : Type*} [Field K] : Matrix (Fin 32) (Fin 32) K :=
  Z32.map Int.cast

/-- Extract the `(p, q) ∈ Fin 2 × Fin 2` `16 x 16` parity block of a `32 x 32` matrix `X`. -/
def block16 {K : Type*} (X : Matrix (Fin 32) (Fin 32) K) (p q : Fin 2) : Matrix (Fin 16) (Fin 16) K :=
  Matrix.of fun i j => X ⟨2 * i.val + p.val, by omega⟩ ⟨2 * j.val + q.val, by omega⟩

private lemma mul_kron_I2 {K : Type*} [Field K] (X : Matrix (Fin 32) (Fin 32) K)
    (A : Matrix (Fin 16) (Fin 16) ℤ) (p q : Fin 2) (i j : Fin 16) :
    (X * (kron16x2 A matI2).map (Int.cast : ℤ → K))
        ⟨2 * i.val + p.val, by omega⟩ ⟨2 * j.val + q.val, by omega⟩ =
      (block16 X p q * A.map (Int.cast : ℤ → K)) i j := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  have hsplit : ∀ (f : Fin 32 → K),
      (∑ c : Fin 32, f c) =
        ∑ r : Fin 16, (f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩) := by
    intro f
    have hbij : ∑ c : Fin 32, f c =
        ∑ rc : Fin 16 × Fin 2, f ⟨2 * rc.1.val + rc.2.val, by omega⟩ := by
      refine Finset.sum_bij (fun c _ => (⟨c.val / 2, by omega⟩, ⟨c.val % 2, by omega⟩)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c1 _ c2 _ h12
        have hq : c1.val / 2 = c2.val / 2 := congrArg (fun x => x.1.val) h12
        have hr : c1.val % 2 = c2.val % 2 := congrArg (fun x => x.2.val) h12
        exact Fin.ext (by omega)
      · intro rc _
        refine ⟨⟨2 * rc.1.val + rc.2.val, by omega⟩, Finset.mem_univ _, ?_⟩
        ext <;> dsimp <;> omega
      · intro c _; congr 1; apply Fin.ext; dsimp; omega
    rw [hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => by simp [Fin.sum_univ_two]
  rw [hsplit]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h0 : (2 * r.val) / 2 = r.val ∧ (2 * r.val) % 2 = 0 := by omega
  have h1 : (2 * r.val + 1) / 2 = r.val ∧ (2 * r.val + 1) % 2 = 1 := by omega
  have hj : (2 * j.val + q.val) / 2 = j.val ∧ (2 * j.val + q.val) % 2 = q.val := by omega
  fin_cases q <;>
    simp [block16, kron16x2, matI2, h0.1, h0.2, h1.1, h1.2, hj.1, hj.2]

private lemma kron_I2_mul {K : Type*} [Field K] (X : Matrix (Fin 32) (Fin 32) K)
    (A : Matrix (Fin 16) (Fin 16) ℤ) (p q : Fin 2) (i j : Fin 16) :
    ((kron16x2 A matI2).map (Int.cast : ℤ → K) * X)
        ⟨2 * i.val + p.val, by omega⟩ ⟨2 * j.val + q.val, by omega⟩ =
      (A.map (Int.cast : ℤ → K) * block16 X p q) i j := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  have hsplit : ∀ (f : Fin 32 → K),
      (∑ c : Fin 32, f c) =
        ∑ r : Fin 16, (f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩) := by
    intro f
    have hbij : ∑ c : Fin 32, f c =
        ∑ rc : Fin 16 × Fin 2, f ⟨2 * rc.1.val + rc.2.val, by omega⟩ := by
      refine Finset.sum_bij (fun c _ => (⟨c.val / 2, by omega⟩, ⟨c.val % 2, by omega⟩)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c1 _ c2 _ h12
        have hq : c1.val / 2 = c2.val / 2 := congrArg (fun x => x.1.val) h12
        have hr : c1.val % 2 = c2.val % 2 := congrArg (fun x => x.2.val) h12
        exact Fin.ext (by omega)
      · intro rc _
        refine ⟨⟨2 * rc.1.val + rc.2.val, by omega⟩, Finset.mem_univ _, ?_⟩
        ext <;> dsimp <;> omega
      · intro c _; congr 1; apply Fin.ext; dsimp; omega
    rw [hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => by simp [Fin.sum_univ_two]
  rw [hsplit]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h0 : (2 * r.val) / 2 = r.val ∧ (2 * r.val) % 2 = 0 := by omega
  have h1 : (2 * r.val + 1) / 2 = r.val ∧ (2 * r.val + 1) % 2 = 1 := by omega
  have hi : (2 * i.val + p.val) / 2 = i.val ∧ (2 * i.val + p.val) % 2 = p.val := by omega
  fin_cases p <;>
    simp [block16, kron16x2, matI2, h0.1, h0.2, h1.1, h1.2, hi.1, hi.2]

/-- **Field-independent `32D` `E_9` commutant theorem (`CRY-362`, Hostile Read P #1):**
over EVERY field `K` with `(2 : K) ≠ 0`, any `32 x 32` matrix `X` commuting with `T32 0..8`
lies in the `2D` commutative diagonal algebra `K • 1 + K • Z32Cast`! -/
theorem comm_E9_32D_eq_span_I_Z32 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (X : Matrix (Fin 32) (Fin 32) K)
    (hcomm : ∀ k : Fin 9, X * T32Cast ⟨k.val, by omega⟩ = T32Cast ⟨k.val, by omega⟩ * X) :
    X = (((X 0 0 + X 1 1) / 2) • (1 : Matrix (Fin 32) (Fin 32) K) +
         ((X 0 0 - X 1 1) / 2) • Z32Cast) := by
  have hblk : ∀ p q : Fin 2, block16 X p q = (X ⟨p.val, by omega⟩ ⟨q.val, by omega⟩) •
      (1 : Matrix (Fin 16) (Fin 16) K) := by
    intro p q
    have hE8 : ∀ k : Fin 8,
        block16 X p q * hatTCast ⟨k.val, by omega⟩ = hatTCast ⟨k.val, by omega⟩ * block16 X p q := by
      intro k
      ext i j
      have hk := congrFun (congrFun (hcomm ⟨k.val, by omega⟩)
        ⟨2 * i.val + p.val, by omega⟩) ⟨2 * j.val + q.val, by omega⟩
      unfold T32Cast at hk
      rw [T32_eq_kron.1 k] at hk
      rw [mul_kron_I2, kron_I2_mul] at hk
      exact hk
    have hsc := comm_E8_16D_eq_scalar h2 (block16 X p q) hE8
    simpa [block16] using hsc
  have h8 : X * T32Cast 8 = T32Cast 8 * X := hcomm 8
  have hXent : ∀ (a b : Fin 32),
      X a b = if a.val / 2 = b.val / 2 then X ⟨a.val % 2, by omega⟩ ⟨b.val % 2, by omega⟩ else 0 := by
    intro a b
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have h := congrFun (congrFun (hblk ⟨a.val % 2, by omega⟩ ⟨b.val % 2, by omega⟩)
      ⟨a.val / 2, by omega⟩) ⟨b.val / 2, by omega⟩
    have ha : (⟨2 * (a.val / 2) + a.val % 2, by omega⟩ : Fin 32) = a := Fin.ext (by dsimp; omega)
    have hb : (⟨2 * (b.val / 2) + b.val % 2, by omega⟩ : Fin 32) = b := Fin.ext (by dsimp; omega)
    simp only [block16, Matrix.of_apply, ha, hb, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.ext_iff] at h
    by_cases heq : a.val / 2 = b.val / 2
    · simp only [heq, ite_true, mul_one] at h ⊢; exact h
    · simp only [heq, ite_false, mul_zero] at h ⊢; exact h
  have hT8_col : ∀ a : Fin 32, (T32 8) a (T32Col 8 a) = sgnInt (T32Sgn 8 a) := by
    intro a; simp [T32, signedPerm32, T32Col, sgnInt]
  have hmul8R : ∀ a b : Fin 32,
      (X * T32Cast (K := K) 8) a b = X a (T32Col 8 b) * (sgnInt (T32Sgn 8 (T32Col 8 b)) : K) := by
    intro a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (T32Col 8 b)]
    · have hcol : T32Col 8 (T32Col 8 b) = b := by
        apply Fin.ext; simp [T32Col]
      have h := hT8_col (T32Col 8 b)
      rw [hcol] at h
      simp [T32Cast, Matrix.map_apply, h]
    · intro c _ hne
      have hv : b.val ≠ c.val ^^^ T32Mask 8 := by
        intro heq; apply hne; apply Fin.ext
        dsimp [T32Col]; rw [heq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      simp only [T32Cast, T32, signedPerm32, Matrix.map_apply, Matrix.of_apply, hv, ite_false,
        Int.cast_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul8L : ∀ a b : Fin 32,
      (T32Cast (K := K) 8 * X) a b = (sgnInt (T32Sgn 8 a) : K) * X (T32Col 8 a) b := by
    intro a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (T32Col 8 a)]
    · simp [T32Cast, Matrix.map_apply, hT8_col a]
    · intro c _ hne
      have hv : c.val ≠ a.val ^^^ T32Mask 8 := fun heq => hne (Fin.ext heq)
      simp only [T32Cast, T32, signedPerm32, Matrix.map_apply, Matrix.of_apply, hv, ite_false,
        Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h01 : X 0 1 = 0 := by
    have h := congrFun (congrFun h8 0) 3
    rw [hmul8R, hmul8L] at h
    have hc1 : T32Col 8 3 = 1 := by decide
    have hc2 : T32Col 8 0 = 2 := by decide
    have hs1 : sgnInt (T32Sgn 8 1) = -1 := by decide
    have hs2 : sgnInt (T32Sgn 8 0) = 1 := by decide
    rw [hc1, hc2, hs1, hs2] at h
    have hx23 : X 2 3 = X 0 1 := by rw [hXent 2 3]; simp
    rw [hx23] at h
    have h2x : (2 : K) * X 0 1 = 0 := by push_cast at h; linear_combination -h
    exact (mul_eq_zero.mp h2x).resolve_left h2
  have h10 : X 1 0 = 0 := by
    have h := congrFun (congrFun h8 1) 2
    rw [hmul8R, hmul8L] at h
    have hc1 : T32Col 8 2 = 0 := by decide
    have hc2 : T32Col 8 1 = 3 := by decide
    have hs1 : sgnInt (T32Sgn 8 0) = 1 := by decide
    have hs2 : sgnInt (T32Sgn 8 1) = -1 := by decide
    rw [hc1, hc2, hs1, hs2] at h
    have hx32 : X 3 2 = X 1 0 := by rw [hXent 3 2]; simp
    rw [hx32] at h
    have h2x : (2 : K) * X 1 0 = 0 := by push_cast at h; linear_combination h
    exact (mul_eq_zero.mp h2x).resolve_left h2
  ext a b
  rw [hXent a b]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Z32Cast, Z32, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    have hmod : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hX00 : X ⟨a.val % 2, by omega⟩ ⟨a.val % 2, by omega⟩ = X 0 0 := by
        congr 1 <;> exact Fin.ext h0
      rw [hX00]
      simp only [ite_true, h0, Int.cast_one, mul_one]
      field_simp [h2]; ring
    · have hX11 : X ⟨a.val % 2, by omega⟩ ⟨a.val % 2, by omega⟩ = X 1 1 := by
        congr 1 <;> exact Fin.ext h1
      have hne0 : a.val % 2 ≠ 0 := by omega
      rw [hX11]
      simp only [ite_true, hne0, ite_false, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
      field_simp [h2]; ring
  · simp only [hab, ite_false, mul_zero]
    by_cases hq : a.val / 2 = b.val / 2
    · simp only [hq, ite_true]
      have hmod : (a.val % 2 = 0 ∧ b.val % 2 = 1) ∨ (a.val % 2 = 1 ∧ b.val % 2 = 0) := by
        have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        omega
      rcases hmod with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
      · have hX01 : X ⟨a.val % 2, by omega⟩ ⟨b.val % 2, by omega⟩ = X 0 1 := by
          congr 1; exact Fin.ext ha0; exact Fin.ext hb1
        rw [hX01, h01]; simp
      · have hX10 : X ⟨a.val % 2, by omega⟩ ⟨b.val % 2, by omega⟩ = X 1 0 := by
          congr 1; exact Fin.ext ha1; exact Fin.ext hb0
        rw [hX10, h10]; simp
    · simp [hq]

/-- **Field-independent `32D` `E_{10}` irreducibility, real `E_{11}` obstruction, and universal `E_{12}` obstruction (`CRY-362`, Hostile Read P #1):**
over EVERY field `K` with `(2 : K) ≠ 0` (including `ℚ`, `ℝ`, `ℂ`):
(1) `Comm_{M_{32}(K)}(T32 0..9) = K • 1` (`32D` `W(E_{10})` is irreducible!);
(2) NO nonzero skew-symmetric (`Yᵀ = -Y`) matrix commutes with `T32 0..8` (blocking real `O(32)` `E_{11}`!);
(3) NO nonzero matrix commutes with `T32 0..9` and anticommutes with `Z32` (blocking `E_{12}` even over `ℂ`!). -/
theorem comm_E10_32D_and_E11_E12_obstructions {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ X : Matrix (Fin 32) (Fin 32) K,
      (∀ k : Fin 10, X * T32Cast k = T32Cast k * X) →
      X = (X 0 0) • (1 : Matrix (Fin 32) (Fin 32) K)) ∧
    (∀ Y : Matrix (Fin 32) (Fin 32) K,
      (∀ k : Fin 9, Y * T32Cast ⟨k.val, by omega⟩ = T32Cast ⟨k.val, by omega⟩ * Y) →
      Yᵀ = -Y → Y = 0) ∧
    (∀ W : Matrix (Fin 32) (Fin 32) K,
      (∀ k : Fin 10, W * T32Cast k = T32Cast k * W) →
      W * Z32Cast + Z32Cast * W = 0 → W = 0) := by
  have hE10 : ∀ X : Matrix (Fin 32) (Fin 32) K,
      (∀ k : Fin 10, X * T32Cast k = T32Cast k * X) →
      X = (X 0 0) • (1 : Matrix (Fin 32) (Fin 32) K) := by
    intro X hcomm
    have h9 := comm_E9_32D_eq_span_I_Z32 h2 X (fun k => hcomm ⟨k.val, by omega⟩)
    have hc9 := hcomm 9
    rw [h9] at hc9
    have hZ9 : Z32 * T32 9 + T32 9 * Z32 = 0 := by
      ext a b
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply]
      have hL : ∑ c : Fin 32, Z32 a c * T32 9 c b =
          (if a.val % 2 = 0 then 1 else -1) * T32 9 a b := by
        rw [Finset.sum_eq_single a]
        · simp [Z32]
        · intro c _ hca; simp [Z32, hca.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∑ c : Fin 32, T32 9 a c * Z32 c b =
          T32 9 a b * (if b.val % 2 = 0 then 1 else -1) := by
        rw [Finset.sum_eq_single b]
        · simp [Z32]
        · intro c _ hcb; simp [Z32, hcb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR]
      by_cases hab : b.val = a.val ^^^ 1
      · have hbit0 : b.val.testBit 0 = !(a.val.testBit 0) := by
          rw [hab, Nat.testBit_xor]; simp [Nat.testBit_zero]
        have hmod : (a.val % 2 = 0 ∧ b.val % 2 = 1) ∨ (a.val % 2 = 1 ∧ b.val % 2 = 0) := by
          simp only [Nat.testBit_zero] at hbit0
          by_cases ha : a.val % 2 = 1
          · simp [ha] at hbit0; right; omega
          · simp [ha] at hbit0; left; omega
        rcases hmod with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
        · have hbne : b.val % 2 ≠ 0 := by omega
          simp [ha0, hbne]
        · have hane : a.val % 2 ≠ 0 := by omega
          simp [hane, hb0]
      · have h0 : T32 9 a b = 0 := by simp [T32, signedPerm32, T32Mask, hab]
        simp [h0]
    have hZ9K : Z32Cast (K := K) * T32Cast 9 = -(T32Cast 9 * Z32Cast) := by
      have hcast : ∀ A B : Matrix (Fin 32) (Fin 32) ℤ,
          A.map (Int.cast : ℤ → K) * B.map Int.cast = (A * B).map Int.cast := by
        intro A B; ext i j; simp [Matrix.mul_apply]
      unfold Z32Cast T32Cast
      rw [hcast, hcast]
      ext a b
      have hij := congrFun (congrFun hZ9 a) b
      simp only [Matrix.add_apply, Matrix.zero_apply] at hij
      simp only [Matrix.neg_apply, Matrix.map_apply]
      have : (Z32 * T32 9) a b = -((T32 9 * Z32) a b) := by omega
      rw [this, Int.cast_neg]
    have hT9_01 : T32 9 0 1 = -1 := by decide
    have hent := congrFun (congrFun hc9 0) 1
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      hZ9K, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hent
    have hTZ01 : ((T32Cast (K := K) 9) * (Z32Cast (K := K))) 0 1 = 1 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (1 : Fin 32)]
      · have hZ11 : Z32 1 1 = -1 := by decide
        simp [T32Cast, Z32Cast, Matrix.map_apply, hT9_01, hZ11]
      · intro c _ hc1; simp [Z32Cast, Z32, Matrix.map_apply, hc1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hTZ01] at hent
    have hdiff0 : X 0 0 = X 1 1 := by
      have hsub : (X 0 0 - X 1 1) / 2 * (-1) = (X 0 0 - X 1 1) / 2 * 1 := by
        linear_combination hent
      have hd : X 0 0 - X 1 1 = 0 := by
        have : 2 * ((X 0 0 - X 1 1) / 2) = 0 := by linear_combination -hsub
        rwa [mul_div_cancel₀ _ h2] at this
      exact sub_eq_zero.mp hd
    rw [hdiff0, sub_self, zero_div, zero_smul, add_zero] at h9
    have havg : (X 1 1 + X 1 1) / 2 = X 1 1 := by
      field_simp [h2]; ring
    rw [havg] at h9
    simpa [hdiff0] using h9
  refine ⟨hE10, ?_, ?_⟩
  · intro Y hcomm hskew
    have h9 := comm_E9_32D_eq_span_I_Z32 h2 Y hcomm
    have hsym : Yᵀ = Y := by
      rw [h9]
      have hZt : (Z32Cast (K := K))ᵀ = Z32Cast := by
        ext a b
        simp only [Z32Cast, Z32, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
        by_cases h : a = b
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
          Matrix.transpose_one, hZt]
    rw [hsym] at hskew
    ext a b
    have h := congrFun (congrFun hskew a) b
    simp only [Matrix.neg_apply, Matrix.zero_apply] at h ⊢
    have h2y : (2 : K) * Y a b = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2y).resolve_left h2
  · intro W hcomm hanti
    have hsc := hE10 W hcomm
    rw [hsc] at hanti
    have hZ00 : Z32 0 0 = 1 := by decide
    have hent := congrFun (congrFun hanti 0) 0
    simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Z32Cast, Matrix.map_apply,
      hZ00, Int.cast_one, mul_one] at hent
    have hw0 : W 0 0 = 0 := by
      have h2w : (2 : K) * W 0 0 = 0 := by linear_combination hent
      exact (mul_eq_zero.mp h2w).resolve_left h2
    rw [hw0, zero_smul] at hsc
    exact hsc

/-! ## §2 Direct `adjCN` Orbifold Euler Ladder `chi(W(E_8..E_{11}))` (`CRY-360`, Hostile Read P #2) -/

/-- Neighbors of node `u` inside bitmask `J` of `{0..N-1}` directly from `adjCN`. -/
def maskDeg (N J u : ℕ) : ℕ :=
  ((List.range N).filter fun v => J.testBit v && adjCN u v).length

/-- Connected component of `u` inside bitmask `J` via early-exit reachability directly from `adjCN`. -/
def reachStep (N J cur : ℕ) : ℕ :=
  (List.range N).foldl (fun acc w =>
    if cur.testBit w then
      (List.range N).foldl (fun acc2 v =>
        if J.testBit v && adjCN w v then acc2 ||| (1 <<< v) else acc2) acc
    else acc) cur

def compMaskGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, cur => cur
  | fuel + 1, N, J, cur =>
      let nxt := reachStep N J cur
      if nxt == cur then cur else compMaskGo fuel N J nxt

def compMask (N J u : ℕ) : ℕ :=
  compMaskGo N N J (1 <<< u)

/-- Walk a straight arm starting at `cur` coming from `prev` inside component bitmask `C`. -/
def armLenGo : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, N, C, prev, cur =>
      match (List.range N).find? (fun z => C.testBit z && z != prev && adjCN cur z) with
      | none => 1
      | some nxt => 1 + armLenGo fuel N C cur nxt

/-- Pure structural sort of a 3-element arm-length list (zero `WellFounded` overhead in kernel!). -/
def sort3 : List ℕ → List ℕ
  | [a, b, c] =>
      let x := min a (min b c)
      let z := max a (max b c)
      let y := a + b + c - x - z
      [x, y, z]
  | xs => xs

/-- Exact finite ADE Weyl group order of a connected component `C` of `adjCN` (`0` iff infinite). -/
def compWeylOrder (N C : ℕ) : ℕ :=
  let nodes := (List.range N).filter fun v => C.testBit v
  let k := nodes.length
  if k = 0 then 1
  else
    match nodes.find? (fun v => maskDeg N C v == 3) with
    | none => Nat.factorial (k + 1) -- straight chain A_k
    | some br =>
        let nbs := nodes.filter fun v => adjCN br v
        let arms := sort3 (nbs.map fun nb => armLenGo N N C br nb)
        match arms with
        | [1, 1, _] => 2 ^ (k - 1) * Nat.factorial k -- D_k
        | [1, 2, 2] => 51840 -- E_6
        | [1, 2, 3] => 2903040 -- E_7
        | [1, 2, 4] => 696729600 -- E_8
        | _ => 0 -- infinite (E_9, E_{10}, E_{11}, ...)

/-- Exact Weyl group order `|W_J|` of subset `J ⊆ {0..N-1}` directly from `adjCN` (`0` iff infinite). -/
def subsetWeylOrder (N J : ℕ) : ℕ :=
  let go := (List.range N).foldl (fun (st : ℕ × ℕ) u =>
    if J.testBit u && !(st.1.testBit u) then
      let C := compMask N J u
      (st.1 ||| C, st.2 * compWeylOrder N C)
    else st) (0, 1)
  go.2

/-- Exact orbifold Euler characteristic `χ(W(E_N)) = ∑_{J finite} (-1)^{|J|} / |W_J|` over `ℚ`. -/
def orbifoldEulerQ (N : ℕ) : ℚ :=
  ∑ J : Fin (2 ^ N),
    let w := subsetWeylOrder N J.val
    if w = 0 then 0
    else
      let sz := ((List.range N).filter fun i => J.val.testBit i).length
      (if sz % 2 = 0 then (1 : ℚ) else -1) / (w : ℚ)

private def L11 : ℕ := 183936614400

private def orbifoldEulerScaled (N : ℕ) : ℤ :=
  ((List.range (2 ^ N)).map fun J =>
    let w := subsetWeylOrder N J
    if w = 0 then (0 : ℤ)
    else
      let sz := ((List.range N).filter fun i => J.testBit i).length
      let q : ℤ := (L11 / w : ℕ)
      if sz % 2 = 0 then q else -q).sum

private lemma finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

private theorem orbifoldEulerQ_eq_scaled (N : ℕ)
    (hdvd : ((List.range (2 ^ N)).all fun J =>
      let w := subsetWeylOrder N J
      w == 0 || L11 % w == 0) = true) :
    orbifoldEulerQ N = (orbifoldEulerScaled N : ℚ) / (L11 : ℚ) := by
  have hL : (L11 : ℚ) ≠ 0 := by unfold L11; norm_num
  have hmul : (L11 : ℚ) * orbifoldEulerQ N = (orbifoldEulerScaled N : ℚ) := by
    unfold orbifoldEulerQ orbifoldEulerScaled
    rw [Finset.mul_sum, Fin.sum_univ_def, Int.cast_list_sum, List.map_map]
    have hfr : ((List.finRange (2 ^ N)).map fun J : Fin (2 ^ N) =>
        (L11 : ℚ) * (let w := subsetWeylOrder N J.val; if w = 0 then 0 else
          let sz := ((List.range N).filter fun i => J.val.testBit i).length
          (if sz % 2 = 0 then (1 : ℚ) else -1) / (w : ℚ))) =
        (List.range (2 ^ N)).map fun J =>
          (L11 : ℚ) * (let w := subsetWeylOrder N J; if w = 0 then 0 else
            let sz := ((List.range N).filter fun i => J.testBit i).length
            (if sz % 2 = 0 then (1 : ℚ) else -1) / (w : ℚ)) := by
      rw [← finRange_map_val (2 ^ N), List.map_map]; rfl
    rw [hfr]
    congr 1
    refine List.map_congr_left fun J hJ => ?_
    rw [List.all_eq_true] at hdvd
    have hJd := hdvd J hJ
    dsimp only [Function.comp_apply]
    by_cases hw : subsetWeylOrder N J = 0
    · simp [hw]
    · have hwq : (subsetWeylOrder N J : ℚ) ≠ 0 := by exact_mod_cast hw
      have hmod : L11 % subsetWeylOrder N J = 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hJd
        exact hJd.resolve_left hw
      have hmulN : (L11 / subsetWeylOrder N J) * subsetWeylOrder N J = L11 :=
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      have hdivQ : (L11 : ℚ) / (subsetWeylOrder N J : ℚ) = ((L11 / subsetWeylOrder N J : ℕ) : ℚ) := by
        rw [div_eq_iff hwq]; exact_mod_cast hmulN.symm
      by_cases hev : ((List.range N).filter fun i => J.testBit i).length % 2 = 0
      · simp only [hw, ite_false, hev, ite_true, mul_one_div, hdivQ, Int.cast_natCast]
      · simp only [hw, ite_false, hev, ite_false]
        have hneg : (L11 : ℚ) * ((-1 : ℚ) / (subsetWeylOrder N J : ℚ)) =
            -((L11 : ℚ) / (subsetWeylOrder N J : ℚ)) := by ring
        rw [hneg, hdivQ, Int.cast_neg, Int.cast_natCast]
  rw [eq_div_iff hL, mul_comm]; exact hmul

private def orbifoldCheckGo (N : ℕ) (Js : List ℕ) : Option ℤ :=
  Js.foldl (fun st J =>
    match st with
    | none => none
    | some acc =>
        let w := subsetWeylOrder N J
        if w == 0 then some acc
        else if L11 % w == 0 then
          let sz := ((List.range N).filter fun i => J.testBit i).length
          let q : ℤ := (L11 / w : ℕ)
          some (if sz % 2 = 0 then acc + q else acc - q)
        else none) (some 0)

private theorem orbifoldCheckGo_eq (N : ℕ) (Js : List ℕ) (s : ℤ)
    (h : orbifoldCheckGo N Js = some s) :
    (∀ J ∈ Js, let w := subsetWeylOrder N J; w = 0 ∨ L11 % w = 0) ∧
    (Js.map fun J =>
      let w := subsetWeylOrder N J
      if w = 0 then (0 : ℤ)
      else
        let sz := ((List.range N).filter fun i => J.testBit i).length
        let q : ℤ := (L11 / w : ℕ)
        if sz % 2 = 0 then q else -q).sum = s := by
  suffices gen : ∀ (l : List ℕ) (init s : ℤ),
      l.foldl (fun st J =>
        match st with
        | none => none
        | some acc =>
            let w := subsetWeylOrder N J
            if w == 0 then some acc
            else if L11 % w == 0 then
              let sz := ((List.range N).filter fun i => J.testBit i).length
              let q : ℤ := (L11 / w : ℕ)
              some (if sz % 2 = 0 then acc + q else acc - q)
            else none) (some init) = some s →
      (∀ J ∈ l, subsetWeylOrder N J = 0 ∨ L11 % subsetWeylOrder N J = 0) ∧
      init + (l.map fun J =>
        let w := subsetWeylOrder N J
        if w = 0 then (0 : ℤ)
        else
          let sz := ((List.range N).filter fun i => J.testBit i).length
          let q : ℤ := (L11 / w : ℕ)
          if sz % 2 = 0 then q else -q).sum = s by
    have h0 := gen Js 0 s h
    simpa using h0
  intro l
  induction l with
  | nil =>
      intro init s h
      simp only [List.foldl_nil, Option.some.injEq] at h
      exact ⟨(fun _ hm => nomatch hm), by simp [h]⟩
  | cons J Js ih =>
      intro init s h
      simp only [List.foldl_cons] at h
      by_cases hw : subsetWeylOrder N J = 0
      · simp only [hw, beq_self_eq_true, ite_true] at h
        obtain ⟨hd, hsum⟩ := ih init s h
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl hw
          · exact hd x hx'
        · simpa [hw] using hsum
      · have hwb : (subsetWeylOrder N J == 0) = false := beq_false_of_ne hw
        simp only [hwb, Bool.false_eq_true, ite_false] at h
        by_cases hm : L11 % subsetWeylOrder N J = 0
        · simp only [hm, beq_self_eq_true, ite_true] at h
          let sz := ((List.range N).filter fun i => J.testBit i).length
          let q : ℤ := (L11 / subsetWeylOrder N J : ℕ)
          obtain ⟨hd, hsum⟩ := ih (if sz % 2 = 0 then init + q else init - q) s h
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inr hm
            · exact hd x hx'
          · simp only [List.map_cons, List.sum_cons, hw, ite_false]
            by_cases hev : sz % 2 = 0
            · simp only [sz, q, hev, ite_true] at hsum ⊢; linarith
            · simp only [sz, q, hev, ite_false] at hsum ⊢; linarith
        · have hmb : (L11 % subsetWeylOrder N J == 0) = false := beq_false_of_ne hm
          simp only [hmb, Bool.false_eq_true, ite_false] at h
          have hnone : ∀ (t : List ℕ),
              t.foldl (fun st K =>
                match st with
                | none => none
                | some acc =>
                    let w := subsetWeylOrder N K
                    if w == 0 then some acc
                    else if L11 % w == 0 then
                      let sz := ((List.range N).filter fun i => K.testBit i).length
                      let q : ℤ := (L11 / w : ℕ)
                      some (if sz % 2 = 0 then acc + q else acc - q)
                    else none) none = none := by
            intro t; induction t with | nil => rfl | cons _ _ iht => exact iht
          rw [hnone] at h; cases h

private theorem orbifoldEulerQ_of_check (N : ℕ) (s : ℤ)
    (hchk : orbifoldCheckGo N (List.range (2 ^ N)) = some s) :
    orbifoldEulerQ N = (s : ℚ) / (L11 : ℚ) := by
  obtain ⟨hd, hsum⟩ := orbifoldCheckGo_eq N (List.range (2 ^ N)) s hchk
  have hdvd : ((List.range (2 ^ N)).all fun J =>
      let w := subsetWeylOrder N J
      w == 0 || L11 % w == 0) = true := by
    rw [List.all_eq_true]
    intro J hJ
    rcases hd J hJ with hw | hm
    · simp [hw]
    · simp [hm]
  rw [orbifoldEulerQ_eq_scaled N hdvd]
  unfold orbifoldEulerScaled
  rw [hsum]

set_option maxHeartbeats 800000 in
/-- **Direct `adjCN` orbifold Euler characteristic theorem (`CRY-360`, Hostile Read P #2):**
summing `(-1)^{|J|} / |W_J|` directly over all `2^N` parabolic subsets of `adjCN` proves:
* `χ(W(E_8)) = +1 / 696,729,600` (`256/256` finite),
* `χ(W(E_9)) = 0` (`511/512` finite),
* **`χ(W(E_{10})) = 0` identically** (`1,022/1,024` finite, refuting `P1b`!),
* **`χ(W(E_{11})) = -1 / 183,936,614,400`** (`2,044/2,048` finite, first nonzero after `E_8`!). -/
theorem orbifold_euler_E8_E9_E10_E11 :
    orbifoldEulerQ 8 = 1 / 696729600 ∧
    orbifoldEulerQ 9 = 0 ∧
    orbifoldEulerQ 10 = 0 ∧
    orbifoldEulerQ 11 = -1 / 183936614400 := by
  have hc8 : orbifoldCheckGo 8 (List.range (2 ^ 8)) = some 264 := by decide +kernel
  have hc9 : orbifoldCheckGo 9 (List.range (2 ^ 9)) = some 0 := by decide +kernel
  have hc10 : orbifoldCheckGo 10 (List.range (2 ^ 10)) = some 0 := by decide +kernel
  have hc11 : orbifoldCheckGo 11 (List.range (2 ^ 11)) = some (-1) := by decide +kernel
  rw [orbifoldEulerQ_of_check 8 264 hc8, orbifoldEulerQ_of_check 9 0 hc9,
      orbifoldEulerQ_of_check 10 0 hc10, orbifoldEulerQ_of_check 11 (-1) hc11]
  unfold L11
  norm_num

/-! ## §3 Exact `W(A_9)` / `W(D_9)` Weyl Involutions, `E_6` `v_6 = 8`, and `F_2^8` `3`-Orbit Exhaustion (`CRY-335`, `CRY-338`, Hostile Read N #2) -/

/-- Simple reflection matrix `s_k` of `cartanCN 10` on `Fin 10 → ℤ`. -/
def reflMat10 (k : Fin 10) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then cartanCN 10 k j else 0)

/-- Product of a list of simple reflections `s_{k_1} ... s_{k_r}` in `W(E_{10})`. -/
def weylWord10 : List (Fin 10) → Matrix (Fin 10) (Fin 10) ℤ
  | [] => 1
  | k :: ks => reflMat10 k * weylWord10 ks

/-- Materialized `List (List ℤ)` reflection step on `Fin 10` for instant kernel reduction. -/
private def reflStep10L (k : Fin 10) (A : List (List ℤ)) : List (List ℤ) :=
  (List.finRange 10).map fun i =>
    if i = k then
      (List.finRange 10).map fun j =>
        ((List.finRange 10).map fun c => reflMat10 k k c * (A.getD c.val []).getD j.val 0).sum
    else A.getD i.val []

private def matId10L : List (List ℤ) :=
  (List.finRange 10).map fun i => (List.finRange 10).map fun j => if i = j then 1 else 0

private def weylWord10L : List (Fin 10) → List (List ℤ)
  | [] => matId10L
  | k :: ks => reflStep10L k (weylWord10L ks)

private def toMat10 (A : List (List ℤ)) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => (A.getD i.val []).getD j.val 0

private theorem getD_map_finRange10 {α : Type*} (f : Fin 10 → α) (d : α) (i : Fin 10) :
    ((List.finRange 10).map f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

private theorem toMat10_weylWord10L (w : List (Fin 10)) :
    toMat10 (weylWord10L w) = weylWord10 w := by
  induction w with
  | nil =>
      ext i j; simp [toMat10, weylWord10L, weylWord10, matId10L, Matrix.one_apply]
  | cons k ks ih =>
      simp only [weylWord10L, weylWord10, ← ih]
      ext i j
      simp only [toMat10, reflStep10L, Matrix.of_apply, getD_map_finRange10, Matrix.mul_apply]
      by_cases hik : i = k
      · subst hik
        simp only [ite_true, getD_map_finRange10, Fin.sum_univ_def]
      · simp only [hik, ite_false]
        rw [Finset.sum_eq_single i]
        · simp [reflMat10, hik]
        · intro c _ hci; simp [reflMat10, hik, hci.symm]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact `25`-step `W(A_9)` word (avoiding node `1`!) realizing `σ = (1 6)(2 7)(3 8)(4 9)(5 10)`. -/
def wordA9Inv : List (Fin 10) :=
  [5, 4, 3, 2, 0, 6, 5, 4, 3, 2, 7, 6, 5, 4, 3, 8, 7, 6, 5, 4, 9, 8, 7, 6, 5]

/-- Flat literal certificate for `weylWord10L wordA9Inv` (evaluated ONCE in `decide +kernel`). -/
private def A9Cert : List (List ℤ) := [
  [0, 1, 0, 0, 0, -1, 1, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 0, 0, -1, 0, 1, 0, 0],
  [0, 3, 0, 0, 0, -1, 0, 0, 1, 0],
  [0, 3, 0, 0, 0, -1, 0, 0, 0, 1],
  [0, 3, 0, 0, 0, -1, 0, 0, 0, 0],
  [1, 2, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
]

/-- **Exact `A_9` odd-level `50/50` `P_F` Weyl-involution theorem (`CRY-335`, Hostile Read N #2):**
`W_A9 = weylWord10 wordA9Inv` uses ONLY `W(A_9)` reflections (never touches node `1`), is an
involution (`W_A9 * W_A9 = 1`), preserves `l = v 1`, and satisfies
**`(W_A9 *ᵥ v) 5 + v 5 = 3 * v 1` for EVERY `v : Fin 10 → ℤ`**! Hence at every odd level `l`,
`v 5` and `(W_A9 *ᵥ v) 5` have opposite parity (`P_F` flips sign!). -/
theorem A9_weyl_involution_odd_l_PF_flip :
    (∀ k ∈ wordA9Inv, k ≠ 1) ∧
    weylWord10 wordA9Inv * weylWord10 wordA9Inv = 1 ∧
    (∀ v : Fin 10 → ℤ, (weylWord10 wordA9Inv *ᵥ v) 1 = v 1) ∧
    (∀ v : Fin 10 → ℤ, (weylWord10 wordA9Inv *ᵥ v) 5 + v 5 = 3 * v 1) := by
  have hno1 : ∀ k ∈ wordA9Inv, k ≠ 1 := by decide
  have hcert : weylWord10L wordA9Inv = A9Cert := by decide +kernel
  have hsq : ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
      ((List.finRange 10).map fun c =>
        toMat10 A9Cert i c * toMat10 A9Cert c j).sum ==
      (if i = j then 1 else 0)) = true := by decide +kernel
  have hrow1 : ((List.finRange 10).all fun j =>
      toMat10 A9Cert 1 j == (if j = 1 then 1 else 0)) = true := by decide
  have hrow5 : ((List.finRange 10).all fun j =>
      toMat10 A9Cert 5 j + (if j = 5 then 1 else 0) ==
        (if j = 1 then 3 else 0)) = true := by decide
  rw [← toMat10_weylWord10L, hcert]
  refine ⟨hno1, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_def, Matrix.one_apply]
    rw [List.all_eq_true] at hsq
    have hi := hsq i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    exact beq_iff_eq.mp (hi j (List.mem_finRange j))
  · intro v
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (1 : Fin 10)]
    · rw [List.all_eq_true] at hrow1
      have h1 := beq_iff_eq.mp (hrow1 1 (List.mem_finRange 1))
      simp [h1]
    · intro j _ hj1
      rw [List.all_eq_true] at hrow1
      have hj := beq_iff_eq.mp (hrow1 j (List.mem_finRange j))
      simp [hj, hj1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro v
    have hsum : (toMat10 A9Cert *ᵥ v) 5 + v 5 =
        ∑ j : Fin 10, (toMat10 A9Cert 5 j + (if j = 5 then 1 else 0)) * v j := by
      simp only [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (5 : Fin 10)]
      · simp
      · intro j _ hj5; simp [hj5]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Finset.sum_eq_single (1 : Fin 10)]
    · rw [List.all_eq_true] at hrow5
      have h1 := beq_iff_eq.mp (hrow5 1 (List.mem_finRange 1))
      rw [h1]; simp
    · intro j _ hj1
      rw [List.all_eq_true] at hrow5
      have hj := beq_iff_eq.mp (hrow5 j (List.mem_finRange j))
      simp [hj, hj1]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact `30`-step `W(D_9)` word (avoiding node `0`!) realizing `L <-> l_{D9} - L`. -/
def wordD9Inv : List (Fin 10) :=
  [9, 8, 7, 6, 5, 4, 3, 1, 9, 8, 7, 6, 5, 4, 3, 2, 3, 4, 5, 6, 7, 8, 9, 1, 3, 4, 5, 6, 7, 8]

/-- Flat literal certificate for `weylWord10L wordD9Inv` (evaluated ONCE in `decide +kernel`). -/
private def D9Cert : List (List ℤ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 0, -1, 0],
  [1, 0, 1, 0, 0, 0, 0, 0, -1, 0],
  [2, 0, 0, 1, 0, 0, 0, 0, -2, 0],
  [2, 0, 0, 0, 1, 0, 0, 0, -2, 0],
  [2, 0, 0, 0, 0, 1, 0, 0, -2, 0],
  [2, 0, 0, 0, 0, 0, 1, 0, -2, 0],
  [2, 0, 0, 0, 0, 0, 0, 1, -2, 0],
  [2, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, -1],
]

/-- **Exact `D_9` web-symmetry involution & `E_6` `v_6 = 8` parity theorem (`CRY-335`, Hostile Read N #2):**
`W_D9 = weylWord10 wordD9Inv` uses ONLY `W(D_9)` reflections (never touches node `0`), is an
involution (`W_D9 * W_D9 = 1`), preserves `l_{D9} = v 0`, and satisfies
**`(W_D9 *ᵥ v) 9 + v 9 = v 0` for EVERY `v : Fin 10 → ℤ`** (`L <-> l_{D9} - L`)!
Moreover, `cartanCN 6 *ᵥ ![4, 6, 8, 12, 10, 8] = ![0, 0, 0, 0, 0, 6]` (`C_{E_6}^{-1}(6*e_6)[5] = 8` even). -/
theorem D9_weyl_involution_and_E6_v6_even :
    (∀ k ∈ wordD9Inv, k ≠ 0) ∧
    weylWord10 wordD9Inv * weylWord10 wordD9Inv = 1 ∧
    (∀ v : Fin 10 → ℤ, (weylWord10 wordD9Inv *ᵥ v) 0 = v 0) ∧
    (∀ v : Fin 10 → ℤ, (weylWord10 wordD9Inv *ᵥ v) 9 + v 9 = v 0) ∧
    cartanCN 6 *ᵥ (![4, 6, 8, 12, 10, 8] : Fin 6 → ℤ) = ![0, 0, 0, 0, 0, 6] := by
  have hno0 : ∀ k ∈ wordD9Inv, k ≠ 0 := by decide
  have hcert : weylWord10L wordD9Inv = D9Cert := by decide +kernel
  have hsq : ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
      ((List.finRange 10).map fun c =>
        toMat10 D9Cert i c * toMat10 D9Cert c j).sum ==
      (if i = j then 1 else 0)) = true := by decide +kernel
  have hrow0 : ((List.finRange 10).all fun j =>
      toMat10 D9Cert 0 j == (if j = 0 then 1 else 0)) = true := by decide
  have hrow9 : ((List.finRange 10).all fun j =>
      toMat10 D9Cert 9 j + (if j = 9 then 1 else 0) ==
        (if j = 0 then 1 else 0)) = true := by decide
  have hE6 : cartanCN 6 *ᵥ (![4, 6, 8, 12, 10, 8] : Fin 6 → ℤ) = ![0, 0, 0, 0, 0, 6] := by
    ext i
    have h : ((List.finRange 6).all fun r =>
        ((List.finRange 6).map fun c => cartanCN 6 r c * (![4, 6, 8, 12, 10, 8] : Fin 6 → ℤ) c).sum ==
        (![0, 0, 0, 0, 0, 6] : Fin 6 → ℤ) r) = true := by decide +kernel
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_def]
    rw [List.all_eq_true] at h
    exact beq_iff_eq.mp (h i (List.mem_finRange i))
  rw [← toMat10_weylWord10L, hcert]
  refine ⟨hno0, ?_, ?_, ?_, hE6⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_def, Matrix.one_apply]
    rw [List.all_eq_true] at hsq
    have hi := hsq i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    exact beq_iff_eq.mp (hi j (List.mem_finRange j))
  · intro v
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (0 : Fin 10)]
    · rw [List.all_eq_true] at hrow0
      have h0 := beq_iff_eq.mp (hrow0 0 (List.mem_finRange 0))
      simp [h0]
    · intro j _ hj0
      rw [List.all_eq_true] at hrow0
      have hj := beq_iff_eq.mp (hrow0 j (List.mem_finRange j))
      simp [hj, hj0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro v
    have hsum : (toMat10 D9Cert *ᵥ v) 9 + v 9 =
        ∑ j : Fin 10, (toMat10 D9Cert 9 j + (if j = 9 then 1 else 0)) * v j := by
      simp only [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (9 : Fin 10)]
      · simp
      · intro j _ hj9; simp [hj9]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Finset.sum_eq_single (0 : Fin 10)]
    · rw [List.all_eq_true] at hrow9
      have h0 := beq_iff_eq.mp (hrow9 0 (List.mem_finRange 0))
      rw [h0]; simp
    · intro j _ hj0
      rw [List.all_eq_true] at hrow9
      have hj := beq_iff_eq.mp (hrow9 j (List.mem_finRange j))
      simp [hj, hj0]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `W(E_8)` simple reflection `s_k mod 2` on `F_2^8` (`Fin 256` bitmasks) directly from `adjCN`. -/
def refl8F2 (k : Fin 8) (x : ℕ) : ℕ :=
  let par := (List.finRange 8).foldl (fun acc j =>
    if x.testBit j.val && adjCN k.val j.val then !acc else acc) false
  if par then x ^^^ (1 <<< k.val) else x

/-- `F_2^8` quadratic form `q8(x) = (x^T C_8 x / 2) mod 2` directly from `adjCN`. -/
def q8 (x : ℕ) : Bool :=
  (List.finRange 8).foldl (fun acc i =>
    if x.testBit i.val then
      let acc' := !acc
      (List.finRange 8).foldl (fun acc2 j =>
        if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc'
    else acc) false

/-- Exact `W(E_8)` orbit reachability on `F_2^8` generated by the `8` simple reflections `refl8F2`. -/
inductive Reach8 (x : ℕ) : ℕ → Prop
  | refl : Reach8 x x
  | step {y : ℕ} (k : Fin 8) : Reach8 x y → Reach8 x (refl8F2 k y)

private lemma Reach8.trans {x y z : ℕ} (h1 : Reach8 x y) (h2 : Reach8 y z) : Reach8 x z := by
  induction h2 with
  | refl => exact h1
  | step k _ ih => exact Reach8.step k ih

private lemma refl8F2_invol (k : Fin 8) (x : Fin 256) : refl8F2 k (refl8F2 k x.val) = x.val := by
  have h : ((List.finRange 8).all fun g => (List.finRange 256).all fun y =>
      refl8F2 g (refl8F2 g y.val) == y.val) = true := by decide +kernel
  rw [List.all_eq_true] at h
  have hk := h k (List.mem_finRange k)
  rw [List.all_eq_true] at hk
  exact beq_iff_eq.mp (hk x (List.mem_finRange x))

private lemma refl8F2_lt256 (k : Fin 8) (x : Fin 256) : refl8F2 k x.val < 256 := by
  have h : ((List.finRange 8).all fun g => (List.finRange 256).all fun y =>
      decide (refl8F2 g y.val < 256)) = true := by decide +kernel
  rw [List.all_eq_true] at h
  have hk := h k (List.mem_finRange k)
  rw [List.all_eq_true] at hk
  exact of_decide_eq_true (hk x (List.mem_finRange x))

private lemma Reach8.lt256 {a b : ℕ} (h : Reach8 a b) (ha : a < 256) : b < 256 := by
  induction h with
  | refl => exact ha
  | step k _ ih => exact refl8F2_lt256 k ⟨_, ih⟩

private lemma Reach8.symm_fin {x y : Fin 256} (h : Reach8 x.val y.val) : Reach8 y.val x.val := by
  suffices gen : ∀ a b, Reach8 a b → a < 256 → Reach8 b a from gen x.val y.val h x.isLt
  intro a b hab ha
  induction hab with
  | refl => exact Reach8.refl
  | @step v k huv ih =>
      have hv_lt : v < 256 := huv.lt256 ha
      have hback : Reach8 (refl8F2 k v) v := by
        have h1 : Reach8 (refl8F2 k v) (refl8F2 k (refl8F2 k v)) := Reach8.step k Reach8.refl
        rwa [refl8F2_invol k ⟨v, hv_lt⟩] at h1
      exact hback.trans ih

/-- BFS distance and parent reflection table for `W(E_8)` orbits of `0`, `2` (`weak`), and `18` (`P_F`). -/
private def dist8Cert : List ℕ :=
  [0, 6, 0, 14, 4, 5, 16, 15, 2, 12, 1, 13, 3, 4, 2, 3,
   4, 10, 0, 6, 8, 9, 4, 5, 3, 11, 2, 12, 4, 5, 3, 4,
   6, 8, 2, 8, 6, 7, 6, 7, 4, 10, 3, 9, 5, 6, 4, 5,
   5, 9, 1, 7, 7, 8, 5, 6, 4, 10, 3, 11, 5, 6, 4, 5,
   8, 10, 4, 10, 8, 9, 8, 9, 6, 12, 5, 11, 7, 8, 6, 7,
   8, 14, 28, 10, 16, 15, 8, 9, 7, 13, 6, 12, 8, 9, 7, 8,
   7, 9, 3, 9, 7, 8, 7, 8, 5, 11, 4, 10, 6, 7, 5, 6,
   6, 10, 2, 8, 8, 9, 6, 7, 5, 11, 4, 12, 6, 7, 5, 6,
   10, 12, 6, 12, 10, 11, 10, 11, 8, 14, 7, 13, 9, 10, 8, 9,
   10, 16, 26, 12, 18, 17, 10, 11, 9, 15, 8, 14, 10, 11, 9, 10,
   12, 18, 24, 14, 20, 19, 12, 13, 22, 16, 23, 15, 21, 20, 22, 21,
   11, 17, 25, 13, 19, 18, 11, 12, 10, 16, 9, 15, 11, 12, 10, 11,
   9, 11, 5, 11, 9, 10, 9, 10, 7, 13, 6, 12, 8, 9, 7, 8,
   9, 15, 27, 11, 17, 16, 9, 10, 8, 14, 7, 13, 9, 10, 8, 9,
   8, 10, 4, 10, 8, 9, 8, 9, 6, 12, 5, 11, 7, 8, 6, 7,
   7, 11, 3, 9, 9, 10, 7, 8, 6, 12, 5, 13, 7, 8, 6, 7]

private def gen8Cert : List ℕ :=
  [0, 2, 0, 3, 3, 3, 0, 2, 1, 4, 3, 4, 2, 0, 2, 0,
   3, 5, 0, 2, 5, 5, 3, 3, 4, 5, 4, 5, 4, 4, 4, 4,
   4, 2, 4, 4, 3, 3, 4, 4, 1, 1, 3, 3, 2, 0, 2, 0,
   5, 4, 5, 5, 4, 4, 5, 5, 5, 3, 5, 1, 5, 5, 5, 5,
   5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
   3, 3, 7, 2, 0, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4,
   6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
   6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
   6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
   6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
   4, 4, 3, 4, 4, 4, 4, 4, 2, 1, 2, 3, 3, 3, 1, 1,
   5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
   7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
   7, 7, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
   7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
   7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]

/-- **Exact `F_2^8` `3`-orbit exhaustion theorem (`CRY-338`, Hostile Read N #2):**
under the `8` simple reflections `s_0..s_7 mod 2` of `E_8`, all `256` cosets of `Q(E_8)/2Q(E_8)`
partition into EXACTLY THREE `W(E_8)` orbits (`Reach8` equivalence classes):
* `{0}` (cardinality **`1`**),
* `O_weak = {x | q8 x = true}` = orbit of `alpha_2` (mask `2`, cardinality **`120`**),
* `O_PF = {x | x ≠ 0 ∧ q8 x = false}` = orbit of `alpha_2 + alpha_5` (mask `18`, cardinality **`135`**). -/
theorem F2_8_three_orbits_exact :
    ((List.finRange 256).filter fun x => q8 x.val).length = 120 ∧
    ((List.finRange 256).filter fun x => x.val != 0 && !q8 x.val).length = 135 ∧
    (∀ x : Fin 256, Reach8 0 x.val ↔ x.val = 0) ∧
    (∀ x : Fin 256, Reach8 2 x.val ↔ q8 x.val = true) ∧
    (∀ x : Fin 256, Reach8 18 x.val ↔ x.val ≠ 0 ∧ q8 x.val = false) := by
  have hc120 : ((List.finRange 256).filter fun x => q8 x.val).length = 120 := by decide +kernel
  have hc135 : ((List.finRange 256).filter fun x => x.val != 0 && !q8 x.val).length = 135 := by
    decide +kernel
  have hqpres : ((List.finRange 8).all fun k => (List.finRange 256).all fun x =>
      q8 (refl8F2 k x.val) == q8 x.val) = true := by decide +kernel
  have h0fix : ((List.finRange 8).all fun k => refl8F2 k 0 == 0) = true := by decide
  have hq2 : q8 2 = true := by decide
  have hq18 : q8 18 = false := by decide
  have hstep_dec : ((List.finRange 256).all fun x =>
      let d := dist8Cert.getD x.val 99
      let g := gen8Cert.getD x.val 0
      if x.val == 0 || x.val == 2 || x.val == 18 then d == 0
      else decide (g < 8) && decide (dist8Cert.getD (refl8F2 ⟨g % 8, Nat.mod_lt _ (by omega)⟩ x.val) 99 < d)) = true := by
    decide +kernel
  have hq_inv : ∀ k : Fin 8, ∀ x : Fin 256, q8 (refl8F2 k x.val) = q8 x.val := by
    intro k x
    rw [List.all_eq_true] at hqpres
    have hk := hqpres k (List.mem_finRange k)
    rw [List.all_eq_true] at hk
    exact beq_iff_eq.mp (hk x (List.mem_finRange x))
  have h0_inv : ∀ k : Fin 8, refl8F2 k 0 = 0 := by
    intro k
    rw [List.all_eq_true] at h0fix
    exact beq_iff_eq.mp (h0fix k (List.mem_finRange k))
  have hreach_q : ∀ a b : ℕ, Reach8 a b → a < 256 → q8 b = q8 a ∧ (b = 0 ↔ a = 0) := by
    intro a b hab ha
    induction hab with
    | refl => exact ⟨rfl, Iff.rfl⟩
    | @step v k huv ih =>
        obtain ⟨hqv, hv0⟩ := ih
        have hv_lt : v < 256 := huv.lt256 ha
        refine ⟨(hq_inv k ⟨v, hv_lt⟩).trans hqv, ?_⟩
        constructor
        · intro h0
          have hv : v = 0 := by
            have := refl8F2_invol k ⟨v, hv_lt⟩
            rw [h0, h0_inv k] at this; exact this.symm
          exact hv0.mp hv
        · intro hu0
          rw [hv0.mpr hu0, h0_inv k]
  have hto_seed : ∀ (d : ℕ) (x : Fin 256), dist8Cert.getD x.val 99 ≤ d →
      Reach8 x.val 0 ∨ Reach8 x.val 2 ∨ Reach8 x.val 18 := by
    intro d
    induction d with
    | zero =>
        intro x hd
        rw [List.all_eq_true] at hstep_dec
        have hx := hstep_dec x (List.mem_finRange x)
        by_cases hs : x.val = 0 ∨ x.val = 2 ∨ x.val = 18
        · rcases hs with h | h | h
          · left; rw [h]; exact Reach8.refl
          · right; left; rw [h]; exact Reach8.refl
          · right; right; rw [h]; exact Reach8.refl
        · have hb : (x.val == 0 || x.val == 2 || x.val == 18) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            omega
          simp only [hb, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hx
          omega
    | succ d ih =>
        intro x hd
        by_cases hs : x.val = 0 ∨ x.val = 2 ∨ x.val = 18
        · rcases hs with h | h | h
          · left; rw [h]; exact Reach8.refl
          · right; left; rw [h]; exact Reach8.refl
          · right; right; rw [h]; exact Reach8.refl
        · rw [List.all_eq_true] at hstep_dec
          have hx := hstep_dec x (List.mem_finRange x)
          have hb : (x.val == 0 || x.val == 2 || x.val == 18) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            omega
          simp only [hb, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hx
          let k : Fin 8 := ⟨gen8Cert.getD x.val 0 % 8, Nat.mod_lt _ (by omega)⟩
          let y : Fin 256 := ⟨refl8F2 k x.val, refl8F2_lt256 k x⟩
          have hdy : dist8Cert.getD y.val 99 ≤ d := by dsimp only [y, k]; omega
          have hxy : Reach8 x.val y.val := Reach8.step k Reach8.refl
          rcases ih y hdy with h0 | h2 | h18
          · left; exact hxy.trans h0
          · right; left; exact hxy.trans h2
          · right; right; exact hxy.trans h18
  refine ⟨hc120, hc135, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro h; exact (hreach_q 0 x.val h (by omega)).2.mpr rfl
    · intro hx; rw [hx]; exact Reach8.refl
  · intro x
    constructor
    · intro h; exact (hreach_q 2 x.val h (by omega)).1.trans hq2
    · intro hqx
      rcases hto_seed (dist8Cert.getD x.val 99) x le_rfl with h0 | h2 | h18
      · have := (hreach_q x.val 0 h0 x.isLt).1; rw [hqx] at this; exact absurd this (by decide)
      · exact Reach8.symm_fin (x := x) (y := ⟨2, by omega⟩) h2
      · have := (hreach_q x.val 18 h18 x.isLt).1; rw [hqx, hq18] at this; cases this
  · intro x
    constructor
    · intro h
      have hq := hreach_q 18 x.val h (by omega)
      exact ⟨fun hx0 => by have := hq.2.mp hx0; omega, hq.1.trans hq18⟩
    · rintro ⟨hne0, hqx⟩
      rcases hto_seed (dist8Cert.getD x.val 99) x le_rfl with h0 | h2 | h18
      · exact absurd ((hreach_q x.val 0 h0 x.isLt).2.mp rfl) hne0
      · have := (hreach_q x.val 2 h2 x.isLt).1; rw [hqx, hq2] at this; cases this
      · exact Reach8.symm_fin (x := x) (y := ⟨18, by omega⟩) h18

/-! ## §4 Exact `|w| = 11` `9`-Node Edge-Contraction Theorem (`CRY-365`, Wave 17C) -/

/-- Exact `9 x 9` Cartan matrix of `D_9` (fork `0, 1` attached to `2`, chain `2-3-4-5-6-7-8`). -/
def cartanD9 : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else
      let a := min i.val j.val
      let b := max i.val j.val
      if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (2 ≤ a ∧ b = a + 1) then -1 else 0

/-- Given a directed `E_{10}` edge `(r, a)`, the `9` contracted roots in `ℤ^{10}` are
`s_r(alpha_a) = alpha_a + alpha_r` at node `a` and `alpha_i` at all `i ≠ r, a`, ordered by `ord`. -/
def contractRoot (r a node : Fin 10) : Fin 10 → ℤ :=
  fun x => (if x = node then 1 else 0) + (if node = a ∧ x = r then 1 else 0)

/-- Exact `9 x 9` Gram matrix of the `9` contracted roots in `cartanCN 10` ordered by `ord`. -/
def contractGram (r a : Fin 10) (ord : Fin 9 → Fin 10) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    dotProduct (contractRoot r a (ord i)) (cartanCN 10 *ᵥ contractRoot r a (ord j))

/-- Canonical vertex ordering of `Fin 10 \ {r}` witnessing the isomorphism to `A_9`, `D_9`, or `E_9`. -/
def contractOrd (r a : Fin 10) : Fin 9 → Fin 10 :=
  if r.val = 0 ∧ a.val = 2 then ![1, 2, 3, 4, 5, 6, 7, 8, 9]
  else if r.val = 3 ∧ a.val = 1 then ![0, 2, 1, 4, 5, 6, 7, 8, 9]
  else fun i => if h : i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

/-- Exact target `9`-node Cartan type of contracting directed edge `(r, a)` in `E_{10}`:
`(1, 3)`/`(3, 1)` -> `A_9`; `(0, 2)`/`(2, 0)`/`(2, 3)`/`(3, 2)` -> `D_9`; all other `12` -> `E_9`. -/
def contractTarget (r a : Fin 10) : Matrix (Fin 9) (Fin 9) ℤ :=
  let u := min r.val a.val
  let v := max r.val a.val
  if u = 1 ∧ v = 3 then cartanAm 9
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then cartanD9
  else cartanCN 9

/-- **Exact `|w| = 11` `9`-node edge-contraction theorem (`CRY-365`, Wave 17C):**
for EVERY directed edge `(r, a)` of `E_{10}` (`adjCN r a = true`, all `18` directed pairs),
the `9` contracted roots `{s_r(alpha_a)} ∪ {alpha_j : j ≠ r, a}` are `9` distinct vertices of
`Fin 10 \ {r}` whose exact Gram matrix in `cartanCN 10` equals **`cartanAm 9` (`A_9`)**,
**`cartanD9` (`D_9`)**, or **`cartanCN 9` (`E_9`)**! Since `A_9` and `D_9` are finite and `E_9`
is affine, every `|w| = 11` word `w = (s_r u s_r) v` has `μ = 1` identically! -/
theorem E10_edge_contraction_in_A9_D9_E9 :
    ∀ r a : Fin 10, adjCN r.val a.val = true →
      Function.Injective (contractOrd r a) ∧
      (∀ i : Fin 9, contractOrd r a i ≠ r) ∧
      contractGram r a (contractOrd r a) = contractTarget r a := by
  have hall : ((List.finRange 10).all fun r => (List.finRange 10).all fun a =>
      if adjCN r.val a.val then
        let ord := contractOrd r a
        ((List.finRange 9).all fun i => ord i != r) &&
        ((List.finRange 9).all fun i => (List.finRange 9).all fun j =>
          (ord i != ord j || i == j) &&
          (((List.finRange 10).map fun x =>
              contractRoot r a (ord i) x *
              ((List.finRange 10).map fun y =>
                cartanCN 10 x y * contractRoot r a (ord j) y).sum).sum ==
            contractTarget r a i j))
      else true) = true := by decide +kernel
  intro r a hadj
  rw [List.all_eq_true] at hall
  have hr := hall r (List.mem_finRange r)
  rw [List.all_eq_true] at hr
  have hra := hr a (List.mem_finRange a)
  simp only [hadj, ite_true, Bool.and_eq_true] at hra
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have h2 := hra.2
    rw [List.all_eq_true] at h2
    have hi := h2 i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    have hj := Bool.and_eq_true _ _ |>.mp (hi j (List.mem_finRange j))
    have hor := Bool.or_eq_true _ _ |>.mp hj.1
    rcases hor with hne | heq
    · exfalso; exact (bne_iff_ne.mp hne) hij
    · exact beq_iff_eq.mp heq
  · intro i
    have h1 := hra.1
    rw [List.all_eq_true] at h1
    exact bne_iff_ne.mp (h1 i (List.mem_finRange i))
  · ext i j
    have h2 := hra.2
    rw [List.all_eq_true] at h2
    have hi := h2 i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    have hj := Bool.and_eq_true _ _ |>.mp (hi j (List.mem_finRange j))
    have heq := beq_iff_eq.mp hj.2
    simpa [contractGram, Matrix.of_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_def] using heq

/-! ## Axiom check on every headline theorem -/

#print axioms T32_eq_kron
#print axioms T32_skew_sq_and_edges
#print axioms U32_SO32_braid_and_comm
#print axioms UW10_exact_order_31
#print axioms H10_F2_quad_496_528_and_MW10_order_31
#print axioms comm_E9_32D_eq_span_I_Z32
#print axioms comm_E10_32D_and_E11_E12_obstructions
#print axioms orbifold_euler_E8_E9_E10_E11
#print axioms A9_weyl_involution_odd_l_PF_flip
#print axioms D9_weyl_involution_and_E6_v6_even
#print axioms F2_8_three_orbits_exact
#print axioms E10_edge_contraction_in_A9_D9_E9

end Physics.Billiard.Spinor32AndEuler
