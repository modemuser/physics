import Physics.Stack.Weil16
import Physics.Billiard.LadderKernels
import Mathlib

/-!
# Exact `O(8, C)` Weil-matter root-sum cancellation (via `560` `D_4`-rectangle quadruples), complete `v = 1..4` graph deletions & ADE Coxeter orders from `cartanCN`, universal Plastic-number polynomial bound, and `K_neutral` storey-5 fixed roots

**Records:** CRY-343
**Shows:**
- §1 Exact `O(8, C)` Weil-matter root-sum cancellation over `Z`, any commutative ring `R`, and `C` (`CRY-336`): `matterSpec_certified`, `hatTMatter_props_and_block`, `matterBlock_orthog`, `matterBlock_D4_quad_structure`, `matterBlock_sum_buckets_zero`, `weilMatter_char_orthog`, `weilMatter_exp_O8C`, `M0_sum_orthog`,.
- §2 Complete `v = 1..4` graph deletions from `adjCN` and exact ADE Coxeter orders `5, 8, 12, 18, 30` directly from `cartanCN` (Hostile Read M #1): `adjCN_del_1_to_4_structure`, `cartanCN_left_coxeter_orders`.
- §3 Universal `E_N` Plastic-number polynomial identity & upper bound (`CRY-330`, Hostile Read M #2) and `K_neutral` exact `8` storey-5 fixed roots (`CRY-332`, Hostile Read M #2): `plastic_poly_identity`, `chiEN_10_eq_lehmer`, `chiEN_pos_above_plastic`, `K_neutral_fixes_exact_8_storey5_roots`.
**Does not show:**
- Basis B extraspecial generators `Weil16.hatT 0..7` and `Weil16.PF16`, ladder adjacency `adjCN` and `cartanCN N` (`PocketLadder`), and certified `E8Storeys.rootList`.
- The `64` positive `P_F = -1` matter roots with their Basis B Tits-cocycle sign bits (`matterSpec`, certified directly against `E8Storeys.rootList` and `Weil16.hatT 0..7`), plus the four storey-5 mass-pairing roots `A1, B1, A2, B2` (`model/sixteen.py`; all physics labels `matter`, `P_F`, `chirality`, `Kramers`, `O(8,.
- Textbook: complex orthogonal matrices `O(8, C)`, real skew-symmetric matrices, Coxeter element orders of finite ADE diagrams (`A_4, D_5, E_6, E_7, E_8`), and the Plastic number (`x^3 - x - 1 = 0`).
- model's own: exact sign-reversing involution on all `4,032` distinct ordered pairs of the `64` positive `P_F = -1` matter roots (`896` unordered `(r_p, r_q) = +-1` self-cancelling pairs + `1,120` unordered orthogonal pairs partitioned into `560` exact `D_4`-rectangle quadruples with `pair8(r_p1 - r_p2, r_p1 - r_p2) =.
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.WeilMatterO8C

open Physics.E8.Storeys Matrix Physics.Billiard.Ten Physics.Billiard.WebMotion Physics.SpaceTime.TitsShift
  Physics.Particles.EdgeAxes Physics.Billiard.LevelOneLockout Physics.Stack.Weil16
  Physics.Tick.HalfDayWeakpair Physics.Billiard.PocketLadder Physics.Billiard.LadderKernels

/-! ## §1 Exact `O(8, C)` Weil-matter root-sum cancellation (`CRY-336`) -/

/-- Exact `64` positive `P_F = -1` (`r 5` odd) `E_8` roots together with their Basis B Tits-cocycle
sign relative to `hatT 7 ^ (r_7 % 2) * ... * hatT 0 ^ (r_0 % 2)`. -/
def matterSpec (k : Fin 64) : (Fin 8 → ℤ) × Bool :=
  match k.val with
  | 0 => (![0, 0, 0, 0, 0, 1, 0, 0], false)
  | 1 => (![0, 0, 0, 0, 1, 1, 0, 0], true)
  | 2 => (![0, 0, 0, 1, 1, 1, 0, 0], true)
  | 3 => (![0, 0, 1, 1, 1, 1, 0, 0], false)
  | 4 => (![0, 1, 0, 1, 1, 1, 0, 0], false)
  | 5 => (![0, 1, 1, 1, 1, 1, 0, 0], true)
  | 6 => (![0, 1, 1, 2, 1, 1, 0, 0], false)
  | 7 => (![0, 1, 1, 2, 2, 1, 0, 0], false)
  | 8 => (![1, 0, 1, 1, 1, 1, 0, 0], false)
  | 9 => (![1, 1, 1, 1, 1, 1, 0, 0], true)
  | 10 => (![1, 1, 1, 2, 1, 1, 0, 0], false)
  | 11 => (![1, 1, 1, 2, 2, 1, 0, 0], false)
  | 12 => (![1, 1, 2, 2, 1, 1, 0, 0], true)
  | 13 => (![1, 1, 2, 2, 2, 1, 0, 0], true)
  | 14 => (![1, 1, 2, 3, 2, 1, 0, 0], false)
  | 15 => (![1, 2, 2, 3, 2, 1, 0, 0], false)
  | 16 => (![0, 0, 0, 0, 0, 1, 1, 0], false)
  | 17 => (![0, 0, 0, 0, 1, 1, 1, 0], true)
  | 18 => (![0, 0, 0, 1, 1, 1, 1, 0], true)
  | 19 => (![0, 0, 1, 1, 1, 1, 1, 0], false)
  | 20 => (![0, 1, 0, 1, 1, 1, 1, 0], false)
  | 21 => (![0, 1, 1, 1, 1, 1, 1, 0], true)
  | 22 => (![0, 1, 1, 2, 1, 1, 1, 0], false)
  | 23 => (![0, 1, 1, 2, 2, 1, 1, 0], false)
  | 24 => (![1, 0, 1, 1, 1, 1, 1, 0], false)
  | 25 => (![1, 1, 1, 1, 1, 1, 1, 0], true)
  | 26 => (![1, 1, 1, 2, 1, 1, 1, 0], false)
  | 27 => (![1, 1, 1, 2, 2, 1, 1, 0], false)
  | 28 => (![1, 1, 2, 2, 1, 1, 1, 0], true)
  | 29 => (![1, 1, 2, 2, 2, 1, 1, 0], true)
  | 30 => (![1, 1, 2, 3, 2, 1, 1, 0], false)
  | 31 => (![1, 2, 2, 3, 2, 1, 1, 0], false)
  | 32 => (![0, 0, 0, 0, 0, 1, 1, 1], true)
  | 33 => (![0, 0, 0, 0, 1, 1, 1, 1], false)
  | 34 => (![0, 0, 0, 1, 1, 1, 1, 1], false)
  | 35 => (![0, 0, 1, 1, 1, 1, 1, 1], true)
  | 36 => (![0, 1, 0, 1, 1, 1, 1, 1], true)
  | 37 => (![0, 1, 1, 1, 1, 1, 1, 1], false)
  | 38 => (![0, 1, 1, 2, 1, 1, 1, 1], true)
  | 39 => (![0, 1, 1, 2, 2, 1, 1, 1], true)
  | 40 => (![1, 0, 1, 1, 1, 1, 1, 1], true)
  | 41 => (![1, 1, 1, 1, 1, 1, 1, 1], false)
  | 42 => (![1, 1, 1, 2, 1, 1, 1, 1], true)
  | 43 => (![1, 1, 1, 2, 2, 1, 1, 1], true)
  | 44 => (![1, 1, 2, 2, 1, 1, 1, 1], false)
  | 45 => (![1, 1, 2, 2, 2, 1, 1, 1], false)
  | 46 => (![1, 1, 2, 3, 2, 1, 1, 1], true)
  | 47 => (![1, 1, 2, 3, 3, 3, 2, 1], true)
  | 48 => (![1, 2, 2, 3, 2, 1, 1, 1], true)
  | 49 => (![1, 2, 2, 3, 3, 3, 2, 1], true)
  | 50 => (![1, 2, 2, 4, 3, 3, 2, 1], false)
  | 51 => (![1, 2, 2, 4, 4, 3, 2, 1], false)
  | 52 => (![1, 2, 3, 4, 3, 3, 2, 1], false)
  | 53 => (![1, 2, 3, 4, 4, 3, 2, 1], false)
  | 54 => (![1, 2, 3, 5, 4, 3, 2, 1], true)
  | 55 => (![1, 3, 3, 5, 4, 3, 2, 1], false)
  | 56 => (![2, 2, 3, 4, 3, 3, 2, 1], true)
  | 57 => (![2, 2, 3, 4, 4, 3, 2, 1], true)
  | 58 => (![2, 2, 3, 5, 4, 3, 2, 1], false)
  | 59 => (![2, 2, 4, 5, 4, 3, 2, 1], false)
  | 60 => (![2, 3, 3, 5, 4, 3, 2, 1], true)
  | 61 => (![2, 3, 4, 5, 4, 3, 2, 1], true)
  | 62 => (![2, 3, 4, 6, 4, 3, 2, 1], true)
  | 63 => (![2, 3, 4, 6, 5, 3, 2, 1], false)
  | _ => (![0, 0, 0, 0, 0, 0, 0, 0], false)

def matterRoot (k : Fin 64) : Fin 8 → ℤ := (matterSpec k).1
def matterSign (k : Fin 64) : Bool := (matterSpec k).2

/-- Fast signed-permutation representation of `16 x 16` extraspecial `2^(1+8)_+` elements
`(row i ↦ (col, sign))` matching `Weil16.signedPerm16`. -/
abbrev SP16 := Fin 16 → Fin 16 × ℤ

def sp16Id : SP16 := fun i => (i, 1)

def sp16Mul (A B : SP16) : SP16 :=
  fun i => let (k, s1) := A i; let (j, s2) := B k; (j, s1 * s2)

def sp16Neg (A : SP16) : SP16 :=
  fun i => let (j, s) := A i; (j, -s)

def sp16ToMat (A : SP16) : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j => if j = (A i).1 then (A i).2 else 0

theorem sp16ToMat_id : sp16ToMat sp16Id = (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
  ext i j
  simp only [sp16ToMat, sp16Id, Matrix.of_apply, Matrix.one_apply, eq_comm]

theorem sp16ToMat_neg (A : SP16) : sp16ToMat (sp16Neg A) = -(sp16ToMat A) := by
  ext i j
  simp only [sp16ToMat, sp16Neg, Matrix.of_apply, Matrix.neg_apply]
  by_cases h : j = (A i).1 <;> simp [h]

theorem sp16ToMat_mul (A B : SP16) : sp16ToMat (sp16Mul A B) = sp16ToMat A * sp16ToMat B := by
  ext i j
  simp only [sp16ToMat, sp16Mul, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (A i).1]
  · simp only [ite_true]
    by_cases h : j = (B (A i).1).1 <;> simp [h]
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem xor_lt_16 (i : Fin 16) (m : ℕ) (hm : m < 16) : Nat.xor i.val m < 16 :=
  Nat.xor_lt_two_pow (n := 4) i.isLt hm

/-- Fast `SP16` form of the `8` Basis B generators `Weil16.hatT 0..7`. -/
def hatTSP16 (k : Fin 8) : SP16 :=
  match k with
  | 0 => fun i => (⟨Nat.xor i.val 4, xor_lt_16 i 4 (by omega)⟩, if Physics.Stack.Weil16.bitAt i 2 then -1 else 1)
  | 1 => fun i => (⟨Nat.xor i.val 1, xor_lt_16 i 1 (by omega)⟩, if xor (xor (Physics.Stack.Weil16.bitAt i 0) (Physics.Stack.Weil16.bitAt i 1)) (Physics.Stack.Weil16.bitAt i 3) then -1 else 1)
  | 2 => fun i => (⟨Nat.xor i.val 1, xor_lt_16 i 1 (by omega)⟩, if !(xor (xor (xor (Physics.Stack.Weil16.bitAt i 0) (Physics.Stack.Weil16.bitAt i 1)) (Physics.Stack.Weil16.bitAt i 2)) (Physics.Stack.Weil16.bitAt i 3)) then -1 else 1)
  | 3 => fun i => (⟨Nat.xor i.val 2, xor_lt_16 i 2 (by omega)⟩, if !(Physics.Stack.Weil16.bitAt i 1) then -1 else 1)
  | 4 => fun i => (⟨Nat.xor i.val 1, xor_lt_16 i 1 (by omega)⟩, if !(xor (Physics.Stack.Weil16.bitAt i 0) (Physics.Stack.Weil16.bitAt i 1)) then -1 else 1)
  | 5 => fun i => (⟨Nat.xor i.val 10, xor_lt_16 i 10 (by omega)⟩, if Physics.Stack.Weil16.bitAt i 1 then -1 else 1)
  | 6 => fun i => (⟨Nat.xor i.val 1, xor_lt_16 i 1 (by omega)⟩, if !(xor (Physics.Stack.Weil16.bitAt i 0) (Physics.Stack.Weil16.bitAt i 3)) then -1 else 1)
  | 7 => fun i => (⟨Nat.xor i.val 2, xor_lt_16 i 2 (by omega)⟩, if xor (Physics.Stack.Weil16.bitAt i 0) (Physics.Stack.Weil16.bitAt i 1) then -1 else 1)

theorem sp16ToMat_hatTSP16 (k : Fin 8) :
    sp16ToMat (hatTSP16 k) = Physics.Stack.Weil16.hatT ⟨k.val, by omega⟩ := by
  fin_cases k <;> ext i j <;>
    simp only [sp16ToMat, hatTSP16, Physics.Stack.Weil16.hatT, Physics.Stack.Weil16.signedPerm16, Matrix.of_apply, Fin.ext_iff]

/-- Exact Basis B `16 x 16` skew-symmetric operator `hatTMatterSP k` built directly from
`hatTSP16 0..7` (i.e. `Weil16.hatT 0..7`) for each of the `64` positive `P_F = -1` roots. -/
def hatTMatterSP (k : Fin 64) : SP16 :=
  let r := matterRoot k
  let base :=
    (List.finRange 8).reverse.foldl
      (fun acc i => if r i % 2 = 0 then acc else sp16Mul acc (hatTSP16 i))
      sp16Id
  if matterSign k then sp16Neg base else base

/-- Exact `16 x 16` matrix form of `hatTMatterSP k`. -/
def hatTMatterMat (k : Fin 64) : Matrix (Fin 16) (Fin 16) ℤ :=
  sp16ToMat (hatTMatterSP k)

/-- Exact upper-right `8 x 8` orthogonal block `M_r` (`0..7` x `8..15`) of `hatTMatterMat k`. -/
def matterBlock (k : Fin 64) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => hatTMatterMat k ⟨i.val, by omega⟩ ⟨j.val + 8, by omega⟩

/-- Precomputed `O(1)` row signed-permutation table of `matterBlock k` (`row i ↦ (col j, sign)`),
certified equal to `hatTMatterSP k` below. -/
def matterRowSP (k : Fin 64) : Fin 8 → Fin 8 × ℤ :=
  match k.val with
  | 0 => ![(2, 1), (3, 1), (0, -1), (1, -1), (6, 1), (7, 1), (4, -1), (5, -1)]
  | 1 => ![(3, -1), (2, 1), (1, -1), (0, 1), (7, -1), (6, 1), (5, -1), (4, 1)]
  | 2 => ![(1, -1), (0, 1), (3, 1), (2, -1), (5, -1), (4, 1), (7, 1), (6, -1)]
  | 3 => ![(0, -1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1), (6, 1), (7, 1)]
  | 4 => ![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1)]
  | 5 => ![(1, -1), (0, 1), (3, 1), (2, -1), (5, 1), (4, -1), (7, -1), (6, 1)]
  | 6 => ![(3, 1), (2, -1), (1, 1), (0, -1), (7, -1), (6, 1), (5, -1), (4, 1)]
  | 7 => ![(2, 1), (3, 1), (0, -1), (1, -1), (6, -1), (7, -1), (4, 1), (5, 1)]
  | 8 => ![(4, -1), (5, -1), (6, -1), (7, -1), (0, -1), (1, -1), (2, -1), (3, -1)]
  | 9 => ![(5, -1), (4, 1), (7, 1), (6, -1), (1, -1), (0, 1), (3, 1), (2, -1)]
  | 10 => ![(7, 1), (6, -1), (5, 1), (4, -1), (3, 1), (2, -1), (1, 1), (0, -1)]
  | 11 => ![(6, 1), (7, 1), (4, -1), (5, -1), (2, 1), (3, 1), (0, -1), (1, -1)]
  | 12 => ![(6, 1), (7, 1), (4, -1), (5, -1), (2, -1), (3, -1), (0, 1), (1, 1)]
  | 13 => ![(7, -1), (6, 1), (5, -1), (4, 1), (3, 1), (2, -1), (1, 1), (0, -1)]
  | 14 => ![(5, -1), (4, 1), (7, 1), (6, -1), (1, 1), (0, -1), (3, -1), (2, 1)]
  | 15 => ![(4, 1), (5, 1), (6, 1), (7, 1), (0, -1), (1, -1), (2, -1), (3, -1)]
  | 16 => ![(3, -1), (2, 1), (1, 1), (0, -1), (7, -1), (6, 1), (5, 1), (4, -1)]
  | 17 => ![(2, -1), (3, -1), (0, -1), (1, -1), (6, -1), (7, -1), (4, -1), (5, -1)]
  | 18 => ![(0, -1), (1, -1), (2, 1), (3, 1), (4, -1), (5, -1), (6, 1), (7, 1)]
  | 19 => ![(1, 1), (0, -1), (3, 1), (2, -1), (5, -1), (4, 1), (7, -1), (6, 1)]
  | 20 => ![(1, -1), (0, 1), (3, -1), (2, 1), (5, -1), (4, 1), (7, -1), (6, 1)]
  | 21 => ![(0, -1), (1, -1), (2, 1), (3, 1), (4, 1), (5, 1), (6, -1), (7, -1)]
  | 22 => ![(2, 1), (3, 1), (0, 1), (1, 1), (6, -1), (7, -1), (4, -1), (5, -1)]
  | 23 => ![(3, -1), (2, 1), (1, 1), (0, -1), (7, 1), (6, -1), (5, -1), (4, 1)]
  | 24 => ![(5, 1), (4, -1), (7, 1), (6, -1), (1, 1), (0, -1), (3, 1), (2, -1)]
  | 25 => ![(4, -1), (5, -1), (6, 1), (7, 1), (0, -1), (1, -1), (2, 1), (3, 1)]
  | 26 => ![(6, 1), (7, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (1, 1)]
  | 27 => ![(7, -1), (6, 1), (5, 1), (4, -1), (3, -1), (2, 1), (1, 1), (0, -1)]
  | 28 => ![(7, -1), (6, 1), (5, 1), (4, -1), (3, 1), (2, -1), (1, -1), (0, 1)]
  | 29 => ![(6, -1), (7, -1), (4, -1), (5, -1), (2, 1), (3, 1), (0, 1), (1, 1)]
  | 30 => ![(4, -1), (5, -1), (6, 1), (7, 1), (0, 1), (1, 1), (2, -1), (3, -1)]
  | 31 => ![(5, -1), (4, 1), (7, -1), (6, 1), (1, 1), (0, -1), (3, 1), (2, -1)]
  | 32 => ![(1, -1), (0, -1), (3, -1), (2, -1), (5, -1), (4, -1), (7, -1), (6, -1)]
  | 33 => ![(0, 1), (1, -1), (2, -1), (3, 1), (4, 1), (5, -1), (6, -1), (7, 1)]
  | 34 => ![(2, -1), (3, 1), (0, -1), (1, 1), (6, -1), (7, 1), (4, -1), (5, 1)]
  | 35 => ![(3, -1), (2, -1), (1, 1), (0, 1), (7, 1), (6, 1), (5, -1), (4, -1)]
  | 36 => ![(3, 1), (2, 1), (1, -1), (0, -1), (7, 1), (6, 1), (5, -1), (4, -1)]
  | 37 => ![(2, -1), (3, 1), (0, -1), (1, 1), (6, 1), (7, -1), (4, 1), (5, -1)]
  | 38 => ![(0, -1), (1, 1), (2, 1), (3, -1), (4, 1), (5, -1), (6, -1), (7, 1)]
  | 39 => ![(1, -1), (0, -1), (3, -1), (2, -1), (5, 1), (4, 1), (7, 1), (6, 1)]
  | 40 => ![(7, -1), (6, -1), (5, 1), (4, 1), (3, -1), (2, -1), (1, 1), (0, 1)]
  | 41 => ![(6, -1), (7, 1), (4, -1), (5, 1), (2, -1), (3, 1), (0, -1), (1, 1)]
  | 42 => ![(4, -1), (5, 1), (6, 1), (7, -1), (0, -1), (1, 1), (2, 1), (3, -1)]
  | 43 => ![(5, -1), (4, -1), (7, -1), (6, -1), (1, -1), (0, -1), (3, -1), (2, -1)]
  | 44 => ![(5, -1), (4, -1), (7, -1), (6, -1), (1, 1), (0, 1), (3, 1), (2, 1)]
  | 45 => ![(4, 1), (5, -1), (6, -1), (7, 1), (0, -1), (1, 1), (2, 1), (3, -1)]
  | 46 => ![(6, -1), (7, 1), (4, -1), (5, 1), (2, 1), (3, -1), (0, 1), (1, -1)]
  | 47 => ![(6, -1), (7, 1), (4, 1), (5, -1), (2, 1), (3, -1), (0, -1), (1, 1)]
  | 48 => ![(7, 1), (6, 1), (5, -1), (4, -1), (3, -1), (2, -1), (1, 1), (0, 1)]
  | 49 => ![(7, 1), (6, 1), (5, 1), (4, 1), (3, -1), (2, -1), (1, -1), (0, -1)]
  | 50 => ![(5, 1), (4, 1), (7, -1), (6, -1), (1, -1), (0, -1), (3, 1), (2, 1)]
  | 51 => ![(4, -1), (5, 1), (6, -1), (7, 1), (0, 1), (1, -1), (2, 1), (3, -1)]
  | 52 => ![(4, -1), (5, 1), (6, -1), (7, 1), (0, -1), (1, 1), (2, -1), (3, 1)]
  | 53 => ![(5, -1), (4, -1), (7, 1), (6, 1), (1, -1), (0, -1), (3, 1), (2, 1)]
  | 54 => ![(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]
  | 55 => ![(6, 1), (7, -1), (4, -1), (5, 1), (2, 1), (3, -1), (0, -1), (1, 1)]
  | 56 => ![(0, 1), (1, -1), (2, 1), (3, -1), (4, -1), (5, 1), (6, -1), (7, 1)]
  | 57 => ![(1, 1), (0, 1), (3, -1), (2, -1), (5, -1), (4, -1), (7, 1), (6, 1)]
  | 58 => ![(3, -1), (2, -1), (1, -1), (0, -1), (7, 1), (6, 1), (5, 1), (4, 1)]
  | 59 => ![(2, 1), (3, -1), (0, -1), (1, 1), (6, 1), (7, -1), (4, -1), (5, 1)]
  | 60 => ![(2, -1), (3, 1), (0, 1), (1, -1), (6, 1), (7, -1), (4, -1), (5, 1)]
  | 61 => ![(3, -1), (2, -1), (1, -1), (0, -1), (7, -1), (6, -1), (5, -1), (4, -1)]
  | 62 => ![(1, -1), (0, -1), (3, 1), (2, 1), (5, -1), (4, -1), (7, 1), (6, 1)]
  | 63 => ![(0, 1), (1, -1), (2, 1), (3, -1), (4, 1), (5, -1), (6, 1), (7, -1)]
  | _ => fun i => (i, 1)

/-- Precomputed `O(1)` column signed-permutation table of `matterBlock k` (`col j ↦ (row i, sign)`),
certified equal to `hatTMatterSP k` below. -/
def matterColSP (k : Fin 64) : Fin 8 → Fin 8 × ℤ :=
  match k.val with
  | 0 => ![(2, -1), (3, -1), (0, 1), (1, 1), (6, -1), (7, -1), (4, 1), (5, 1)]
  | 1 => ![(3, 1), (2, -1), (1, 1), (0, -1), (7, 1), (6, -1), (5, 1), (4, -1)]
  | 2 => ![(1, 1), (0, -1), (3, -1), (2, 1), (5, 1), (4, -1), (7, -1), (6, 1)]
  | 3 => ![(0, -1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1), (6, 1), (7, 1)]
  | 4 => ![(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1)]
  | 5 => ![(1, 1), (0, -1), (3, -1), (2, 1), (5, -1), (4, 1), (7, 1), (6, -1)]
  | 6 => ![(3, -1), (2, 1), (1, -1), (0, 1), (7, 1), (6, -1), (5, 1), (4, -1)]
  | 7 => ![(2, -1), (3, -1), (0, 1), (1, 1), (6, 1), (7, 1), (4, -1), (5, -1)]
  | 8 => ![(4, -1), (5, -1), (6, -1), (7, -1), (0, -1), (1, -1), (2, -1), (3, -1)]
  | 9 => ![(5, 1), (4, -1), (7, -1), (6, 1), (1, 1), (0, -1), (3, -1), (2, 1)]
  | 10 => ![(7, -1), (6, 1), (5, -1), (4, 1), (3, -1), (2, 1), (1, -1), (0, 1)]
  | 11 => ![(6, -1), (7, -1), (4, 1), (5, 1), (2, -1), (3, -1), (0, 1), (1, 1)]
  | 12 => ![(6, 1), (7, 1), (4, -1), (5, -1), (2, -1), (3, -1), (0, 1), (1, 1)]
  | 13 => ![(7, -1), (6, 1), (5, -1), (4, 1), (3, 1), (2, -1), (1, 1), (0, -1)]
  | 14 => ![(5, -1), (4, 1), (7, 1), (6, -1), (1, 1), (0, -1), (3, -1), (2, 1)]
  | 15 => ![(4, -1), (5, -1), (6, -1), (7, -1), (0, 1), (1, 1), (2, 1), (3, 1)]
  | 16 => ![(3, -1), (2, 1), (1, 1), (0, -1), (7, -1), (6, 1), (5, 1), (4, -1)]
  | 17 => ![(2, -1), (3, -1), (0, -1), (1, -1), (6, -1), (7, -1), (4, -1), (5, -1)]
  | 18 => ![(0, -1), (1, -1), (2, 1), (3, 1), (4, -1), (5, -1), (6, 1), (7, 1)]
  | 19 => ![(1, -1), (0, 1), (3, -1), (2, 1), (5, 1), (4, -1), (7, 1), (6, -1)]
  | 20 => ![(1, 1), (0, -1), (3, 1), (2, -1), (5, 1), (4, -1), (7, 1), (6, -1)]
  | 21 => ![(0, -1), (1, -1), (2, 1), (3, 1), (4, 1), (5, 1), (6, -1), (7, -1)]
  | 22 => ![(2, 1), (3, 1), (0, 1), (1, 1), (6, -1), (7, -1), (4, -1), (5, -1)]
  | 23 => ![(3, -1), (2, 1), (1, 1), (0, -1), (7, 1), (6, -1), (5, -1), (4, 1)]
  | 24 => ![(5, -1), (4, 1), (7, -1), (6, 1), (1, -1), (0, 1), (3, -1), (2, 1)]
  | 25 => ![(4, -1), (5, -1), (6, 1), (7, 1), (0, -1), (1, -1), (2, 1), (3, 1)]
  | 26 => ![(6, 1), (7, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (1, 1)]
  | 27 => ![(7, -1), (6, 1), (5, 1), (4, -1), (3, -1), (2, 1), (1, 1), (0, -1)]
  | 28 => ![(7, 1), (6, -1), (5, -1), (4, 1), (3, -1), (2, 1), (1, 1), (0, -1)]
  | 29 => ![(6, 1), (7, 1), (4, 1), (5, 1), (2, -1), (3, -1), (0, -1), (1, -1)]
  | 30 => ![(4, 1), (5, 1), (6, -1), (7, -1), (0, -1), (1, -1), (2, 1), (3, 1)]
  | 31 => ![(5, -1), (4, 1), (7, -1), (6, 1), (1, 1), (0, -1), (3, 1), (2, -1)]
  | 32 => ![(1, -1), (0, -1), (3, -1), (2, -1), (5, -1), (4, -1), (7, -1), (6, -1)]
  | 33 => ![(0, 1), (1, -1), (2, -1), (3, 1), (4, 1), (5, -1), (6, -1), (7, 1)]
  | 34 => ![(2, -1), (3, 1), (0, -1), (1, 1), (6, -1), (7, 1), (4, -1), (5, 1)]
  | 35 => ![(3, 1), (2, 1), (1, -1), (0, -1), (7, -1), (6, -1), (5, 1), (4, 1)]
  | 36 => ![(3, -1), (2, -1), (1, 1), (0, 1), (7, -1), (6, -1), (5, 1), (4, 1)]
  | 37 => ![(2, -1), (3, 1), (0, -1), (1, 1), (6, 1), (7, -1), (4, 1), (5, -1)]
  | 38 => ![(0, -1), (1, 1), (2, 1), (3, -1), (4, 1), (5, -1), (6, -1), (7, 1)]
  | 39 => ![(1, -1), (0, -1), (3, -1), (2, -1), (5, 1), (4, 1), (7, 1), (6, 1)]
  | 40 => ![(7, 1), (6, 1), (5, -1), (4, -1), (3, 1), (2, 1), (1, -1), (0, -1)]
  | 41 => ![(6, -1), (7, 1), (4, -1), (5, 1), (2, -1), (3, 1), (0, -1), (1, 1)]
  | 42 => ![(4, -1), (5, 1), (6, 1), (7, -1), (0, -1), (1, 1), (2, 1), (3, -1)]
  | 43 => ![(5, -1), (4, -1), (7, -1), (6, -1), (1, -1), (0, -1), (3, -1), (2, -1)]
  | 44 => ![(5, 1), (4, 1), (7, 1), (6, 1), (1, -1), (0, -1), (3, -1), (2, -1)]
  | 45 => ![(4, -1), (5, 1), (6, 1), (7, -1), (0, 1), (1, -1), (2, -1), (3, 1)]
  | 46 => ![(6, 1), (7, -1), (4, 1), (5, -1), (2, -1), (3, 1), (0, -1), (1, 1)]
  | 47 => ![(6, -1), (7, 1), (4, 1), (5, -1), (2, 1), (3, -1), (0, -1), (1, 1)]
  | 48 => ![(7, 1), (6, 1), (5, -1), (4, -1), (3, -1), (2, -1), (1, 1), (0, 1)]
  | 49 => ![(7, -1), (6, -1), (5, -1), (4, -1), (3, 1), (2, 1), (1, 1), (0, 1)]
  | 50 => ![(5, -1), (4, -1), (7, 1), (6, 1), (1, 1), (0, 1), (3, -1), (2, -1)]
  | 51 => ![(4, 1), (5, -1), (6, 1), (7, -1), (0, -1), (1, 1), (2, -1), (3, 1)]
  | 52 => ![(4, -1), (5, 1), (6, -1), (7, 1), (0, -1), (1, 1), (2, -1), (3, 1)]
  | 53 => ![(5, -1), (4, -1), (7, 1), (6, 1), (1, -1), (0, -1), (3, 1), (2, 1)]
  | 54 => ![(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]
  | 55 => ![(6, -1), (7, 1), (4, 1), (5, -1), (2, -1), (3, 1), (0, 1), (1, -1)]
  | 56 => ![(0, 1), (1, -1), (2, 1), (3, -1), (4, -1), (5, 1), (6, -1), (7, 1)]
  | 57 => ![(1, 1), (0, 1), (3, -1), (2, -1), (5, -1), (4, -1), (7, 1), (6, 1)]
  | 58 => ![(3, -1), (2, -1), (1, -1), (0, -1), (7, 1), (6, 1), (5, 1), (4, 1)]
  | 59 => ![(2, -1), (3, 1), (0, 1), (1, -1), (6, -1), (7, 1), (4, 1), (5, -1)]
  | 60 => ![(2, 1), (3, -1), (0, -1), (1, 1), (6, -1), (7, 1), (4, 1), (5, -1)]
  | 61 => ![(3, -1), (2, -1), (1, -1), (0, -1), (7, -1), (6, -1), (5, -1), (4, -1)]
  | 62 => ![(1, -1), (0, -1), (3, 1), (2, 1), (5, -1), (4, -1), (7, 1), (6, 1)]
  | 63 => ![(0, 1), (1, -1), (2, 1), (3, -1), (4, 1), (5, -1), (6, 1), (7, -1)]
  | _ => fun i => (i, 1)

/-- Helper: integer height of an `E_8` root vector. -/
def rootHeight8 (v : Fin 8 → ℤ) : ℤ := ∑ i : Fin 8, v i

/-- **Certification of `matterSpec` (`64` positive `P_F = -1` roots of `E_8`):**
all `64` entries are distinct, lie in `E8Storeys.rootList`, have positive height and odd 6th
coordinate, and exhaust ALL `64` such roots in `E8Storeys.rootList`. -/
theorem matterSpec_certified :
    ((List.finRange 64).map matterRoot).Nodup ∧
    (∀ k : Fin 64, matterRoot k ∈ rootList (k := 8) P8 ∧
      0 < rootHeight8 (matterRoot k) ∧ matterRoot k 5 % 2 ≠ 0) ∧
    ((rootList (k := 8) P8).filter
      (fun r => decide (0 < rootHeight8 r) && decide (r 5 % 2 ≠ 0))).length = 64 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Exact `16 x 16` Basis B properties of `hatTMatterMat k` (`k : Fin 64`):**
every `hatTMatterMat k` (built directly from `Weil16.hatT 0..7`) is skew-symmetric (`T^T = -T`),
squares to `-I_16`, anticommutes with `Weil16.PF16`, and maps `V_+` (`0..7`) bijectively into `V_-`
(`8..15`). -/
theorem hatTMatter_props_and_block :
    (∀ k : Fin 64, ∀ i : Fin 16,
      ((hatTMatterSP k i).2 = 1 ∨ (hatTMatterSP k i).2 = -1) ∧
      hatTMatterSP k (hatTMatterSP k i).1 = (i, -(hatTMatterSP k i).2) ∧
      ((i.val < 8) ↔ (8 ≤ (hatTMatterSP k i).1.val))) ∧
    (∀ k : Fin 64,
      (hatTMatterMat k)ᵀ = -(hatTMatterMat k) ∧
      hatTMatterMat k * hatTMatterMat k = -(1 : Matrix (Fin 16) (Fin 16) ℤ) ∧
      hatTMatterMat k * PF16 = -(PF16 * hatTMatterMat k)) := by
  have hsp : ∀ k : Fin 64, ∀ i : Fin 16,
      ((hatTMatterSP k i).2 = 1 ∨ (hatTMatterSP k i).2 = -1) ∧
      hatTMatterSP k (hatTMatterSP k i).1 = (i, -(hatTMatterSP k i).2) ∧
      ((i.val < 8) ↔ (8 ≤ (hatTMatterSP k i).1.val)) := by decide +kernel
  refine ⟨hsp, fun k => ?_⟩
  have hskew : (hatTMatterMat k)ᵀ = -(hatTMatterMat k) := by
    ext i j
    simp only [hatTMatterMat, sp16ToMat, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    rcases hsp k j with ⟨_, hinv, _⟩
    by_cases hij : i = (hatTMatterSP k j).1
    · subst hij
      have hji : (hatTMatterSP k (hatTMatterSP k j).1).1 = j := congrArg Prod.fst hinv
      have hjs : (hatTMatterSP k (hatTMatterSP k j).1).2 = -(hatTMatterSP k j).2 := congrArg Prod.snd hinv
      simp [hji, hjs]
    · have hji : j ≠ (hatTMatterSP k i).1 := by
        intro heq
        rcases hsp k i with ⟨_, hinvi, _⟩
        have h1 : (hatTMatterSP k j).1 = i := by rw [heq]; exact congrArg Prod.fst hinvi
        exact hij h1.symm
      simp [hij, hji]
  have hsq : hatTMatterMat k * hatTMatterMat k = -(1 : Matrix (Fin 16) (Fin 16) ℤ) := by
    unfold hatTMatterMat
    rw [← sp16ToMat_mul]
    ext i j
    change (if j = (hatTMatterSP k (hatTMatterSP k i).1).1 then
        (hatTMatterSP k i).2 * (hatTMatterSP k (hatTMatterSP k i).1).2 else 0) =
      -(if i = j then (1 : ℤ) else 0)
    rcases hsp k i with ⟨hs, hinv, _⟩
    have h1 : (hatTMatterSP k (hatTMatterSP k i).1).1 = i := congrArg Prod.fst hinv
    have h2 : (hatTMatterSP k (hatTMatterSP k i).1).2 = -(hatTMatterSP k i).2 := congrArg Prod.snd hinv
    have hs2 : (hatTMatterSP k i).2 * -(hatTMatterSP k i).2 = -1 := by
      rcases hs with h1s | hm1s
      · rw [h1s]; decide
      · rw [hm1s]; decide
    rw [h1, h2, hs2, eq_comm]
    by_cases hij : i = j <;> simp [hij, ne_comm]
  have hpf : hatTMatterMat k * PF16 = -(PF16 * hatTMatterMat k) := by
    ext i j
    simp only [hatTMatterMat, sp16ToMat, PF16, Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
    · simp only [ite_true]
      by_cases hj : j = (hatTMatterSP k i).1
      · subst hj
        have hflip := (hsp k i).2.2
        by_cases hi : i.val < 8
        · have hj8 : ¬ (hatTMatterSP k i).1.val < 8 := by have := hflip.mp hi; omega
          simp [hi, hj8]
        · have hj8 : (hatTMatterSP k i).1.val < 8 := by
            by_contra hge
            exact hi (hflip.mpr (by omega))
          simp [hi, hj8]
      · simp [hj]
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨hskew, hsq, hpf⟩

/-- Certification that `matterRowSP` and `matterColSP` exactly encode `matterBlock k`. -/
theorem matterRowColSP_cert :
    (∀ k : Fin 64, ∀ i : Fin 8,
      hatTMatterSP k ⟨i.val, by omega⟩ = (⟨(matterRowSP k i).1.val + 8, by omega⟩, (matterRowSP k i).2) ∧
      matterColSP k (matterRowSP k i).1 = (i, (matterRowSP k i).2)) ∧
    (∀ k : Fin 64, ∀ j : Fin 8,
      matterRowSP k (matterColSP k j).1 = (j, (matterColSP k j).2)) := by
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem matterBlock_eq_row (k : Fin 64) (i j : Fin 8) :
    matterBlock k i j = if j = (matterRowSP k i).1 then (matterRowSP k i).2 else 0 := by
  have h := (matterRowColSP_cert.1 k i).1
  change (if (⟨j.val + 8, by omega⟩ : Fin 16) = (hatTMatterSP k ⟨i.val, by omega⟩).1 then
      (hatTMatterSP k ⟨i.val, by omega⟩).2 else 0) =
    if j = (matterRowSP k i).1 then (matterRowSP k i).2 else 0
  rw [h]
  by_cases hj : j = (matterRowSP k i).1
  · subst hj; simp
  · have hne : (⟨j.val + 8, by omega⟩ : Fin 16) ≠ ⟨(matterRowSP k i).1.val + 8, by omega⟩ := by
      intro heq
      have hv : j.val + 8 = (matterRowSP k i).1.val + 8 := congrArg Fin.val heq
      exact hj (Fin.ext (by omega))
    simp [hj, hne]

theorem matterBlock_eq_col (k : Fin 64) (i j : Fin 8) :
    matterBlock k i j = if i = (matterColSP k j).1 then (matterColSP k j).2 else 0 := by
  rw [matterBlock_eq_row]
  have hcol := matterRowColSP_cert.2 k j
  by_cases hi : i = (matterColSP k j).1
  · subst hi; simp [hcol]
  · have hj : j ≠ (matterRowSP k i).1 := by
      intro heq
      have hr := (matterRowColSP_cert.1 k i).2
      rw [← heq] at hr
      exact hi (congrArg Prod.fst hr).symm
    simp [hi, hj]

/-- **Orthogonality of every `8 x 8` matter block `M_r` (`k : Fin 64`):**
`M_r^T * M_r = I_8` and `M_r * M_r^T = I_8`. -/
theorem matterBlock_orthog (k : Fin 64) :
    (matterBlock k)ᵀ * matterBlock k = (1 : Matrix (Fin 8) (Fin 8) ℤ) ∧
    matterBlock k * (matterBlock k)ᵀ = (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  have hsgn : ∀ k : Fin 64, ∀ i : Fin 8, (matterRowSP k i).2 ^ 2 = 1 ∧ (matterColSP k i).2 ^ 2 = 1 := by
    decide +kernel
  constructor
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, matterBlock_eq_col, Matrix.one_apply]
    rw [Finset.sum_eq_single (matterColSP k a).1]
    · simp only [ite_true]
      by_cases hab : a = b
      · subst hab; simp [← sq, (hsgn k a).2]
      · have hne : (matterColSP k a).1 ≠ (matterColSP k b).1 := by
          intro heq
          have ha := matterRowColSP_cert.2 k a
          have hb := matterRowColSP_cert.2 k b
          rw [heq] at ha
          exact hab (congrArg Prod.fst (ha.symm.trans hb))
        simp [hab, hne]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, matterBlock_eq_row, Matrix.one_apply]
    rw [Finset.sum_eq_single (matterRowSP k a).1]
    · simp only [ite_true]
      by_cases hab : a = b
      · subst hab; simp [← sq, (hsgn k a).1]
      · have hne : (matterRowSP k a).1 ≠ (matterRowSP k b).1 := by
          intro heq
          have ha := (matterRowColSP_cert.1 k a).2
          have hb := (matterRowColSP_cert.1 k b).2
          rw [heq] at ha
          exact hab (congrArg Prod.fst (ha.symm.trans hb))
        simp [hab, hne]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `O(1)` signed-permutation product `(M_p^T * M_q)` row map (`row a ↦ (col b, sign)`). -/
def spTMulRow (p q : Fin 64) (a : Fin 8) : Fin 8 × ℤ :=
  let (i, s1) := matterColSP p a
  let (b, s2) := matterRowSP q i
  (b, s1 * s2)

/-- `O(1)` signed-permutation product `(M_p * M_q^T)` row map (`row a ↦ (col b, sign)`). -/
def spMulTRow (p q : Fin 64) (a : Fin 8) : Fin 8 × ℤ :=
  let (j, s1) := matterRowSP p a
  let (b, s2) := matterColSP q j
  (b, s1 * s2)

theorem matterBlock_tMul_eq (p q : Fin 64) (a b : Fin 8) :
    ((matterBlock p)ᵀ * matterBlock q) a b =
      if b = (spTMulRow p q a).1 then (spTMulRow p q a).2 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, spTMulRow]
  rw [Finset.sum_eq_single (matterColSP p a).1]
  · rw [matterBlock_eq_col p _ a, matterBlock_eq_row q _ b]
    simp only [ite_true]
    by_cases h : b = (matterRowSP q (matterColSP p a).1).1 <;> simp [h]
  · intro i _ hi
    rw [matterBlock_eq_col p i a]
    simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem matterBlock_mulT_eq (p q : Fin 64) (a b : Fin 8) :
    (matterBlock p * (matterBlock q)ᵀ) a b =
      if b = (spMulTRow p q a).1 then (spMulTRow p q a).2 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, spMulTRow]
  rw [Finset.sum_eq_single (matterRowSP p a).1]
  · rw [matterBlock_eq_row p a _, matterBlock_eq_col q b _]
    simp only [ite_true]
    by_cases h : b = (matterColSP q (matterRowSP p a).1).1 <;> simp [h]
  · intro j _ hj
    rw [matterBlock_eq_row p a j]
    simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

def spRowEqNeg (f g : Fin 8 → Fin 8 × ℤ) : Bool :=
  (List.finRange 8).all fun a =>
    (f a).1 == (g a).1 && (f a).2 + (g a).2 == 0

theorem mat_add_eq_zero_of_spRowEqNeg {M N : Matrix (Fin 8) (Fin 8) ℤ}
    {f g : Fin 8 → Fin 8 × ℤ}
    (hM : ∀ a b, M a b = if b = (f a).1 then (f a).2 else 0)
    (hN : ∀ a b, N a b = if b = (g a).1 then (g a).2 else 0)
    (heq : spRowEqNeg f g = true) :
    M + N = 0 := by
  ext a b
  simp only [Matrix.add_apply, Matrix.zero_apply, hM, hN]
  unfold spRowEqNeg at heq
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq a (List.mem_finRange a) with ⟨hcol, hsgn⟩
  rw [← hcol]
  split_ifs
  · exact hsgn
  · simp

/-- Exact `560` unordered `D_4`-rectangle quadruples `(p1, q1, p2, q2)` partitioning all `1,120`
unordered orthogonal pairs of the `64` positive `P_F = -1` roots, such that `r_p1 + r_q1 = r_p2 + r_q2`,
`pair8 (r_p1 - r_p2) (r_p1 - r_p2) = 2` (an `E_8` root!), and BOTH `M_p1^T M_q1 + M_p2^T M_q2 = 0`
and `M_p1 M_q1^T + M_p2 M_q2^T = 0` hold simultaneously! -/
def orthoQuads : List (Fin 64 × Fin 64 × Fin 64 × Fin 64) := [
    (0, 17, 1, 16), (0, 33, 1, 32), (16, 33, 17, 32), (0, 18, 2, 16), (0, 34, 2, 32),
    (16, 34, 18, 32), (1, 18, 2, 17), (1, 34, 2, 33), (17, 34, 18, 33), (0, 19, 3, 16),
    (0, 35, 3, 32), (16, 35, 19, 32), (1, 19, 3, 17), (1, 35, 3, 33), (17, 35, 19, 33),
    (2, 19, 3, 18), (2, 35, 3, 34), (18, 35, 19, 34), (0, 20, 4, 16), (0, 36, 4, 32),
    (16, 36, 20, 32), (1, 20, 4, 17), (1, 36, 4, 33), (17, 36, 20, 33), (2, 20, 4, 18),
    (2, 36, 4, 34), (18, 36, 20, 34), (0, 21, 5, 16), (0, 37, 5, 32), (16, 37, 21, 32),
    (1, 21, 5, 17), (1, 37, 5, 33), (17, 37, 21, 33), (0, 22, 6, 16), (0, 38, 6, 32),
    (16, 38, 22, 32), (0, 7, 1, 6), (2, 5, 3, 4), (16, 23, 17, 22), (18, 21, 19, 20),
    (32, 39, 33, 38), (34, 37, 35, 36), (1, 23, 7, 17), (1, 39, 7, 33), (17, 39, 23, 33),
    (2, 22, 6, 18), (2, 38, 6, 34), (18, 38, 22, 34), (2, 23, 7, 18), (2, 39, 7, 34),
    (18, 39, 23, 34), (3, 21, 5, 19), (3, 37, 5, 35), (19, 37, 21, 35), (3, 22, 6, 19),
    (3, 38, 6, 35), (19, 38, 22, 35), (3, 23, 7, 19), (3, 39, 7, 35), (19, 39, 23, 35),
    (4, 21, 5, 20), (4, 37, 5, 36), (20, 37, 21, 36), (4, 22, 6, 20), (4, 38, 6, 36),
    (20, 38, 22, 36), (4, 23, 7, 20), (4, 39, 7, 36), (20, 39, 23, 36), (5, 22, 6, 21),
    (5, 38, 6, 37), (21, 38, 22, 37), (5, 23, 7, 21), (5, 39, 7, 37), (21, 39, 23, 37),
    (6, 23, 7, 22), (6, 39, 7, 38), (22, 39, 23, 38), (0, 24, 8, 16), (0, 40, 8, 32),
    (16, 40, 24, 32), (1, 24, 8, 17), (1, 40, 8, 33), (17, 40, 24, 33), (2, 24, 8, 18),
    (2, 40, 8, 34), (18, 40, 24, 34), (3, 24, 8, 19), (3, 40, 8, 35), (19, 40, 24, 35),
    (0, 25, 9, 16), (0, 41, 9, 32), (16, 41, 25, 32), (1, 25, 9, 17), (1, 41, 9, 33),
    (17, 41, 25, 33), (0, 26, 10, 16), (0, 42, 10, 32), (16, 42, 26, 32), (0, 11, 1, 10),
    (2, 9, 4, 8), (16, 27, 17, 26), (18, 25, 20, 24), (32, 43, 33, 42), (34, 41, 36, 40),
    (1, 27, 11, 17), (1, 43, 11, 33), (17, 43, 27, 33), (2, 26, 10, 18), (2, 42, 10, 34),
    (18, 42, 26, 34), (2, 27, 11, 18), (2, 43, 11, 34), (18, 43, 27, 34), (0, 28, 12, 16),
    (0, 44, 12, 32), (16, 44, 28, 32), (0, 13, 1, 12), (3, 9, 5, 8), (16, 29, 17, 28),
    (19, 25, 21, 24), (32, 45, 33, 44), (35, 41, 37, 40), (1, 29, 13, 17), (1, 45, 13, 33),
    (17, 45, 29, 33), (0, 14, 2, 12), (3, 10, 6, 8), (16, 30, 18, 28), (19, 26, 22, 24),
    (32, 46, 34, 44), (35, 42, 38, 40), (1, 14, 2, 13), (3, 11, 7, 8), (17, 30, 18, 29),
    (19, 27, 23, 24), (33, 46, 34, 45), (35, 43, 39, 40), (2, 30, 14, 18), (2, 46, 14, 34),
    (18, 46, 30, 34), (3, 28, 12, 19), (3, 44, 12, 35), (19, 44, 28, 35), (3, 29, 13, 19),
    (3, 45, 13, 35), (19, 45, 29, 35), (3, 30, 14, 19), (3, 46, 14, 35), (19, 46, 30, 35),
    (4, 25, 9, 20), (4, 41, 9, 36), (20, 41, 25, 36), (4, 26, 10, 20), (4, 42, 10, 36),
    (20, 42, 26, 36), (4, 27, 11, 20), (4, 43, 11, 36), (20, 43, 27, 36), (5, 25, 9, 21),
    (5, 41, 9, 37), (21, 41, 25, 37), (0, 15, 4, 12), (5, 10, 6, 9), (16, 31, 20, 28),
    (21, 26, 22, 25), (32, 48, 36, 44), (37, 42, 38, 41), (1, 15, 4, 13), (5, 11, 7, 9),
    (17, 31, 20, 29), (21, 27, 23, 25), (33, 48, 36, 45), (37, 43, 39, 41), (6, 26, 10, 22),
    (6, 42, 10, 38), (22, 42, 26, 38), (2, 15, 4, 14), (6, 11, 7, 10), (18, 31, 20, 30),
    (22, 27, 23, 26), (34, 48, 36, 46), (38, 43, 39, 42), (7, 27, 11, 23), (7, 43, 11, 39),
    (23, 43, 27, 39), (0, 51, 1, 50), (2, 49, 4, 47), (16, 51, 17, 50), (18, 49, 20, 47),
    (32, 51, 33, 50), (34, 49, 36, 47), (5, 28, 12, 21), (5, 44, 12, 37), (21, 44, 28, 37),
    (5, 29, 13, 21), (5, 45, 13, 37), (21, 45, 29, 37), (6, 28, 12, 22), (6, 44, 12, 38),
    (22, 44, 28, 38), (3, 15, 5, 14), (6, 13, 7, 12), (19, 31, 21, 30), (22, 29, 23, 28),
    (35, 48, 37, 46), (38, 45, 39, 44), (7, 29, 13, 23), (7, 45, 13, 39), (23, 45, 29, 39),
    (0, 53, 1, 52), (3, 49, 5, 47), (16, 53, 17, 52), (19, 49, 21, 47), (32, 53, 33, 52),
    (35, 49, 37, 47), (6, 30, 14, 22), (6, 46, 14, 38), (22, 46, 30, 38), (7, 30, 14, 23),
    (7, 46, 14, 39), (23, 46, 30, 39), (0, 54, 2, 52), (3, 50, 6, 47), (16, 54, 18, 52),
    (19, 50, 22, 47), (32, 54, 34, 52), (35, 50, 38, 47), (1, 54, 2, 53), (3, 51, 7, 47),
    (17, 54, 18, 53), (19, 51, 23, 47), (33, 54, 34, 53), (35, 51, 39, 47), (4, 31, 15, 20),
    (4, 48, 15, 36), (20, 48, 31, 36), (5, 31, 15, 21), (5, 48, 15, 37), (21, 48, 31, 37),
    (6, 31, 15, 22), (6, 48, 15, 38), (22, 48, 31, 38), (7, 31, 15, 23), (7, 48, 15, 39),
    (23, 48, 31, 39), (0, 55, 4, 52), (5, 50, 6, 49), (16, 55, 20, 52), (21, 50, 22, 49),
    (32, 55, 36, 52), (37, 50, 38, 49), (1, 55, 4, 53), (5, 51, 7, 49), (17, 55, 20, 53),
    (21, 51, 23, 49), (33, 55, 36, 53), (37, 51, 39, 49), (2, 55, 4, 54), (6, 51, 7, 50),
    (18, 55, 20, 54), (22, 51, 23, 50), (34, 55, 36, 54), (38, 51, 39, 50), (3, 55, 5, 54),
    (6, 53, 7, 52), (19, 55, 21, 54), (22, 53, 23, 52), (35, 55, 37, 54), (38, 53, 39, 52),
    (8, 25, 9, 24), (8, 41, 9, 40), (24, 41, 25, 40), (8, 26, 10, 24), (8, 42, 10, 40),
    (24, 42, 26, 40), (8, 27, 11, 24), (8, 43, 11, 40), (24, 43, 27, 40), (8, 28, 12, 24),
    (8, 44, 12, 40), (24, 44, 28, 40), (8, 29, 13, 24), (8, 45, 13, 40), (24, 45, 29, 40),
    (8, 30, 14, 24), (8, 46, 14, 40), (24, 46, 30, 40), (9, 26, 10, 25), (9, 42, 10, 41),
    (25, 42, 26, 41), (9, 27, 11, 25), (9, 43, 11, 41), (25, 43, 27, 41), (10, 27, 11, 26),
    (10, 43, 11, 42), (26, 43, 27, 42), (9, 28, 12, 25), (9, 44, 12, 41), (25, 44, 28, 41),
    (9, 29, 13, 25), (9, 45, 13, 41), (25, 45, 29, 41), (10, 28, 12, 26), (10, 44, 12, 42),
    (26, 44, 28, 42), (8, 15, 9, 14), (10, 13, 11, 12), (24, 31, 25, 30), (26, 29, 27, 28),
    (40, 48, 41, 46), (42, 45, 43, 44), (11, 29, 13, 27), (11, 45, 13, 43), (27, 45, 29, 43),
    (0, 57, 1, 56), (8, 49, 9, 47), (16, 57, 17, 56), (24, 49, 25, 47), (32, 57, 33, 56),
    (40, 49, 41, 47), (10, 30, 14, 26), (10, 46, 14, 42), (26, 46, 30, 42), (11, 30, 14, 27),
    (11, 46, 14, 43), (27, 46, 30, 43), (0, 58, 2, 56), (8, 50, 10, 47), (16, 58, 18, 56),
    (24, 50, 26, 47), (32, 58, 34, 56), (40, 50, 42, 47), (1, 58, 2, 57), (8, 51, 11, 47),
    (17, 58, 18, 57), (24, 51, 27, 47), (33, 58, 34, 57), (40, 51, 43, 47), (12, 29, 13, 28),
    (12, 45, 13, 44), (28, 45, 29, 44), (12, 30, 14, 28), (12, 46, 14, 44), (28, 46, 30, 44),
    (13, 30, 14, 29), (13, 46, 14, 45), (29, 46, 30, 45), (0, 59, 3, 56), (8, 52, 12, 47),
    (16, 59, 19, 56), (24, 52, 28, 47), (32, 59, 35, 56), (40, 52, 44, 47), (1, 59, 3, 57),
    (8, 53, 13, 47), (17, 59, 19, 57), (24, 53, 29, 47), (33, 59, 35, 57), (40, 53, 45, 47),
    (2, 59, 3, 58), (8, 54, 14, 47), (18, 59, 19, 58), (24, 54, 30, 47), (34, 59, 35, 58),
    (40, 54, 46, 47), (9, 31, 15, 25), (9, 48, 15, 41), (25, 48, 31, 41), (10, 31, 15, 26),
    (10, 48, 15, 42), (26, 48, 31, 42), (11, 31, 15, 27), (11, 48, 15, 43), (27, 48, 31, 43),
    (0, 60, 4, 56), (9, 50, 10, 49), (16, 60, 20, 56), (25, 50, 26, 49), (32, 60, 36, 56),
    (41, 50, 42, 49), (1, 60, 4, 57), (9, 51, 11, 49), (17, 60, 20, 57), (25, 51, 27, 49),
    (33, 60, 36, 57), (41, 51, 43, 49), (2, 60, 4, 58), (10, 51, 11, 50), (18, 60, 20, 58),
    (26, 51, 27, 50), (34, 60, 36, 58), (42, 51, 43, 50), (12, 31, 15, 28), (12, 48, 15, 44),
    (28, 48, 31, 44), (13, 31, 15, 29), (13, 48, 15, 45), (29, 48, 31, 45), (0, 61, 5, 56),
    (9, 52, 12, 49), (16, 61, 21, 56), (25, 52, 28, 49), (32, 61, 37, 56), (41, 52, 44, 49),
    (1, 61, 5, 57), (9, 53, 13, 49), (17, 61, 21, 57), (25, 53, 29, 49), (33, 61, 37, 57),
    (41, 53, 45, 49), (14, 31, 15, 30), (14, 48, 15, 46), (30, 48, 31, 46), (0, 62, 6, 56),
    (10, 52, 12, 50), (16, 62, 22, 56), (26, 52, 28, 50), (32, 62, 38, 56), (42, 52, 44, 50),
    (1, 63, 7, 57), (11, 53, 13, 51), (17, 63, 23, 57), (27, 53, 29, 51), (33, 63, 39, 57),
    (43, 53, 45, 51), (2, 62, 6, 58), (10, 54, 14, 50), (18, 62, 22, 58), (26, 54, 30, 50),
    (34, 62, 38, 58), (42, 54, 46, 50), (2, 63, 7, 58), (11, 54, 14, 51), (18, 63, 23, 58),
    (27, 54, 30, 51), (34, 63, 39, 58), (43, 54, 46, 51), (3, 61, 5, 59), (12, 53, 13, 52),
    (19, 61, 21, 59), (28, 53, 29, 52), (35, 61, 37, 59), (44, 53, 45, 52), (3, 62, 6, 59),
    (12, 54, 14, 52), (19, 62, 22, 59), (28, 54, 30, 52), (35, 62, 38, 59), (44, 54, 46, 52),
    (3, 63, 7, 59), (13, 54, 14, 53), (19, 63, 23, 59), (29, 54, 30, 53), (35, 63, 39, 59),
    (45, 54, 46, 53), (4, 61, 5, 60), (9, 55, 15, 49), (20, 61, 21, 60), (25, 55, 31, 49),
    (36, 61, 37, 60), (41, 55, 48, 49), (4, 62, 6, 60), (10, 55, 15, 50), (20, 62, 22, 60),
    (26, 55, 31, 50), (36, 62, 38, 60), (42, 55, 48, 50), (4, 63, 7, 60), (11, 55, 15, 51),
    (20, 63, 23, 60), (27, 55, 31, 51), (36, 63, 39, 60), (43, 55, 48, 51), (5, 62, 6, 61),
    (12, 55, 15, 52), (21, 62, 22, 61), (28, 55, 31, 52), (37, 62, 38, 61), (44, 55, 48, 52),
    (5, 63, 7, 61), (13, 55, 15, 53), (21, 63, 23, 61), (29, 55, 31, 53), (37, 63, 39, 61),
    (45, 55, 48, 53), (6, 63, 7, 62), (14, 55, 15, 54), (22, 63, 23, 62), (30, 55, 31, 54),
    (38, 63, 39, 62), (46, 55, 48, 54), (47, 55, 49, 54), (50, 53, 51, 52), (8, 60, 9, 58),
    (10, 57, 11, 56), (24, 60, 25, 58), (26, 57, 27, 56), (40, 60, 41, 58), (42, 57, 43, 56),
    (8, 61, 9, 59), (12, 57, 13, 56), (24, 61, 25, 59), (28, 57, 29, 56), (40, 61, 41, 59),
    (44, 57, 45, 56), (8, 62, 10, 59), (12, 58, 14, 56), (24, 62, 26, 59), (28, 58, 30, 56),
    (40, 62, 42, 59), (44, 58, 46, 56), (8, 63, 11, 59), (13, 58, 14, 57), (24, 63, 27, 59),
    (29, 58, 30, 57), (40, 63, 43, 59), (45, 58, 46, 57), (9, 62, 10, 61), (12, 60, 15, 56),
    (25, 62, 26, 61), (28, 60, 31, 56), (41, 62, 42, 61), (44, 60, 48, 56), (9, 63, 11, 61),
    (13, 60, 15, 57), (25, 63, 27, 61), (29, 60, 31, 57), (41, 63, 43, 61), (45, 60, 48, 57),
    (10, 63, 11, 62), (14, 60, 15, 58), (26, 63, 27, 62), (30, 60, 31, 58), (42, 63, 43, 62),
    (46, 60, 48, 58), (47, 60, 49, 58), (50, 57, 51, 56), (12, 63, 13, 62), (14, 61, 15, 59),
    (28, 63, 29, 62), (30, 61, 31, 59), (44, 63, 45, 62), (46, 61, 48, 59), (47, 61, 49, 59),
    (52, 57, 53, 56), (47, 62, 50, 59), (52, 58, 54, 56), (47, 63, 51, 59), (53, 58, 54, 57),
    (49, 62, 50, 61), (52, 60, 55, 56), (49, 63, 51, 61), (53, 60, 55, 57), (50, 63, 51, 62),
    (54, 60, 55, 58), (52, 63, 53, 62), (54, 61, 55, 59), (56, 63, 57, 62), (58, 61, 59, 60)
  ]

def quadPairs : List (Fin 64 × Fin 64) :=
  orthoQuads.flatMap fun (p1, q1, p2, q2) => [(p1, q1), (p2, q2)]

def pairMask (l : List (Fin 64 × Fin 64)) : ℕ :=
  l.foldl (fun acc pq => acc ||| (1 <<< (pq.1.val * 64 + pq.2.val))) 0

theorem pairMask_foldl_testBit (l : List (Fin 64 × Fin 64)) (init n : ℕ) :
    (l.foldl (fun acc pq => acc ||| (1 <<< (pq.1.val * 64 + pq.2.val))) init).testBit n = true →
    init.testBit n = true ∨ ∃ pq ∈ l, pq.1.val * 64 + pq.2.val = n := by
  induction l generalizing init with
  | nil => intro h; exact Or.inl h
  | cons x xs ih =>
      intro h
      simp only [List.foldl_cons] at h
      rcases ih (init ||| (1 <<< (x.1.val * 64 + x.2.val))) h with h1 | ⟨pq, hpq, hn⟩
      · rw [Nat.testBit_lor, Bool.or_eq_true] at h1
        rcases h1 with hinit | hbit
        · exact Or.inl hinit
        · rw [Nat.testBit_shiftLeft] at hbit
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
          have hsub : n - (x.1.val * 64 + x.2.val) = 0 :=
            Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit.2
          exact Or.inr ⟨x, List.mem_cons_self .., by omega⟩
      · exact Or.inr ⟨pq, List.mem_cons_of_mem _ hpq, hn⟩

theorem mem_of_testBit_pairMask {l : List (Fin 64 × Fin 64)} {p q : Fin 64}
    (h : (pairMask l).testBit (p.val * 64 + q.val) = true) :
    (p, q) ∈ l := by
  rcases pairMask_foldl_testBit l 0 (p.val * 64 + q.val) h with h0 | ⟨⟨p', q'⟩, hmem, hval⟩
  · simp at h0
  · dsimp only at hval
    have hp1 := p'.isLt; have hq1 := q'.isLt; have hp2 := p.isLt; have hq2 := q.isLt
    have hp : p' = p := Fin.ext (by omega)
    have hq : q' = q := Fin.ext (by omega)
    subst hp; subst hq; exact hmem

def isOrthoUnord (p q : Fin 64) : Bool :=
  decide (p.val < q.val) && decide (pair8 (matterRoot p) (matterRoot q) = 0)

def orthoPairsList : List (Fin 64 × Fin 64) :=
  (List.finRange 64).flatMap fun p =>
    (List.finRange 64).filterMap fun q => if isOrthoUnord p q then some (p, q) else none

theorem orthoPairsList_nodup_and_mem :
    orthoPairsList.Nodup ∧
    (∀ pq : Fin 64 × Fin 64, pq ∈ orthoPairsList ↔ isOrthoUnord pq.1 pq.2 = true) := by
  constructor
  · unfold orthoPairsList
    refine List.nodup_flatMap.mpr ⟨fun p _ => ?_, ?_⟩
    · refine List.Nodup.filterMap (fun a b x ha hb => ?_) (List.nodup_finRange 64)
      split_ifs at ha hb
      · cases ha; cases hb; rfl
      · cases hb
      · cases ha
      · cases ha
    · refine (List.nodup_finRange 64).imp ?_
      intro p1 p2 hne pq h1 h2
      simp only [List.mem_filterMap] at h1 h2
      rcases h1 with ⟨q1, _, hq1⟩
      rcases h2 with ⟨q2, _, hq2⟩
      split_ifs at hq1 hq2
      cases hq1; cases hq2; exact hne rfl
  · intro ⟨p, q⟩
    simp only [orthoPairsList, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨p', q', h⟩
      split_ifs at h with ho
      cases h; exact ho
    · intro ho
      exact ⟨p, q, by simp [ho]⟩

/-- **Exact `D_4`-rectangle quadruple and sign-reversing involution theorem (`CRY-336`):**
1. All `896` unordered non-orthogonal pairs (`pair8 = +-1`) self-cancel under swap `(p, q) <-> (q, p)`:
   `M_p^T M_q + M_q^T M_p = 0` and `M_p M_q^T + M_q M_p^T = 0`.
2. All `1,120` unordered orthogonal pairs (`pair8 = 0`) partition bijectively (`Nodup`) into `560`
   `D_4`-rectangle quadruples `(p1, q1, p2, q2) ∈ orthoQuads` where `r_p1 + r_q1 = r_p2 + r_q2`,
   `pair8 (r_p1 - r_p2) (r_p1 - r_p2) = 2` (exact `E_8` root difference!), and BOTH
   `M_p1^T M_q1 + M_p2^T M_q2 = 0` and `M_p1 M_q1^T + M_p2 M_q2^T = 0` hold simultaneously! -/
theorem matterBlock_D4_quad_structure :
    (∀ p q : Fin 64, p.val < q.val → pair8 (matterRoot p) (matterRoot q) ≠ 0 →
      (matterBlock p)ᵀ * matterBlock q + (matterBlock q)ᵀ * matterBlock p = 0 ∧
      matterBlock p * (matterBlock q)ᵀ + matterBlock q * (matterBlock p)ᵀ = 0) ∧
    (orthoQuads.length = 560 ∧ quadPairs.Nodup ∧
      (∀ pq : Fin 64 × Fin 64, pq ∈ quadPairs ↔ isOrthoUnord pq.1 pq.2 = true) ∧
      (∀ t ∈ orthoQuads,
        let (p1, q1, p2, q2) := t
        matterRoot p1 + matterRoot q1 = matterRoot p2 + matterRoot q2 ∧
        pair8 (matterRoot p1 - matterRoot p2) (matterRoot p1 - matterRoot p2) = 2 ∧
        (matterBlock p1)ᵀ * matterBlock q1 + (matterBlock p2)ᵀ * matterBlock q2 = 0 ∧
        matterBlock p1 * (matterBlock q1)ᵀ + matterBlock p2 * (matterBlock q2)ᵀ = 0)) := by
  have hnon : ∀ p q : Fin 64, p.val < q.val → pair8 (matterRoot p) (matterRoot q) ≠ 0 →
      spRowEqNeg (spTMulRow p q) (spTMulRow q p) = true ∧
      spRowEqNeg (spMulTRow p q) (spMulTRow q p) = true := by decide +kernel
  have hquad_chk : orthoQuads.all (fun (p1, q1, p2, q2) =>
      isOrthoUnord p1 q1 && isOrthoUnord p2 q2 &&
      decide (matterRoot p1 + matterRoot q1 = matterRoot p2 + matterRoot q2) &&
      decide (pair8 (matterRoot p1 - matterRoot p2) (matterRoot p1 - matterRoot p2) = 2) &&
      spRowEqNeg (spTMulRow p1 q1) (spTMulRow p2 q2) &&
      spRowEqNeg (spMulTRow p1 q1) (spMulTRow p2 q2)) = true := by decide +kernel
  have hlen : orthoQuads.length = 560 := by decide +kernel
  have hqlen : quadPairs.length = 1120 := by decide +kernel
  have hcov : ∀ p q : Fin 64, isOrthoUnord p q = true →
      (pairMask quadPairs).testBit (p.val * 64 + q.val) = true := by decide +kernel
  have hol_len : orthoPairsList.length = 1120 := by decide +kernel
  have hquad_all : ∀ t ∈ orthoQuads,
      let (p1, q1, p2, q2) := t
      isOrthoUnord p1 q1 = true ∧ isOrthoUnord p2 q2 = true ∧
      matterRoot p1 + matterRoot q1 = matterRoot p2 + matterRoot q2 ∧
      pair8 (matterRoot p1 - matterRoot p2) (matterRoot p1 - matterRoot p2) = 2 ∧
      spRowEqNeg (spTMulRow p1 q1) (spTMulRow p2 q2) = true ∧
      spRowEqNeg (spMulTRow p1 q1) (spMulTRow p2 q2) = true := by
    intro t ht
    rw [List.all_eq_true] at hquad_chk
    have h := hquad_chk t ht
    rcases t with ⟨p1, q1, p2, q2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hsub1 : ∀ pq ∈ quadPairs, isOrthoUnord pq.1 pq.2 = true := by
    intro pq hpq
    simp only [quadPairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with ⟨⟨p1, q1, p2, q2⟩, ht, rfl | rfl⟩
    · exact (hquad_all _ ht).1
    · exact (hquad_all _ ht).2.1
  have hsub2 : ∀ pq : Fin 64 × Fin 64, isOrthoUnord pq.1 pq.2 = true → pq ∈ quadPairs := by
    intro ⟨p, q⟩ h
    exact mem_of_testBit_pairMask (hcov p q h)
  have hmem_iff : ∀ pq : Fin 64 × Fin 64, pq ∈ quadPairs ↔ isOrthoUnord pq.1 pq.2 = true :=
    fun pq => ⟨hsub1 pq, hsub2 pq⟩
  have htoFinset : quadPairs.toFinset = orthoPairsList.toFinset := by
    ext pq; simp [hmem_iff, orthoPairsList_nodup_and_mem.2]
  have hnodup : quadPairs.Nodup := by
    have hdedup_len : quadPairs.dedup.length = quadPairs.length := by
      rw [← List.card_toFinset, htoFinset, List.toFinset_card_of_nodup orthoPairsList_nodup_and_mem.1,
        hol_len, hqlen]
    exact List.dedup_eq_self.mp (List.Sublist.eq_of_length (List.dedup_sublist quadPairs) hdedup_len)
  refine ⟨fun p q hlt hne => ?_, hlen, hnodup, hmem_iff, fun t ht => ?_⟩
  · rcases hnon p q hlt hne with ⟨h1, h2⟩
    exact ⟨mat_add_eq_zero_of_spRowEqNeg (matterBlock_tMul_eq p q) (matterBlock_tMul_eq q p) h1,
           mat_add_eq_zero_of_spRowEqNeg (matterBlock_mulT_eq p q) (matterBlock_mulT_eq q p) h2⟩
  · rcases t with ⟨p1, q1, p2, q2⟩
    rcases hquad_all _ ht with ⟨_, _, hsum, hdiff, h1, h2⟩
    exact ⟨hsum, hdiff,
      mat_add_eq_zero_of_spRowEqNeg (matterBlock_tMul_eq p1 q1) (matterBlock_tMul_eq p2 q2) h1,
      mat_add_eq_zero_of_spRowEqNeg (matterBlock_mulT_eq p1 q1) (matterBlock_mulT_eq p2 q2) h2⟩

/-- **Exact `O(8, C)` root-sum bucket cancellation theorem (`CRY-336`):**
for EVERY vector `w : Fin 8 → ℤ`, summing `M_p^T * M_q` and `M_p * M_q^T` over ALL distinct pairs
`p ≠ q` in `matterPos64` with `matterRoot p + matterRoot q = w` gives the exact zero matrix `0`! -/
theorem matterBlock_sum_buckets_zero (w : Fin 8 → ℤ) :
    (∑ p : Fin 64, ∑ q : Fin 64,
      if p ≠ q ∧ matterRoot p + matterRoot q = w then (matterBlock p)ᵀ * matterBlock q else 0) = 0 ∧
    (∑ p : Fin 64, ∑ q : Fin 64,
      if p ≠ q ∧ matterRoot p + matterRoot q = w then matterBlock p * (matterBlock q)ᵀ else 0) = 0 := by
  rcases matterBlock_D4_quad_structure with ⟨hnon, _, hnodup, hmem_iff, hquads⟩
  have hgen : ∀ (F : Fin 64 → Fin 64 → Matrix (Fin 8) (Fin 8) ℤ),
      (∀ p q, (F p q)ᵀ = F q p) →
      (∀ p q, p.val < q.val → pair8 (matterRoot p) (matterRoot q) ≠ 0 → F p q + F q p = 0) →
      (∀ t ∈ orthoQuads, let (p1, q1, p2, q2) := t; F p1 q1 + F p2 q2 = 0) →
      (∑ p : Fin 64, ∑ q : Fin 64,
        if p ≠ q ∧ matterRoot p + matterRoot q = w then F p q else 0) = 0 := by
    intro F htr hself hqF
    have hpair_lt : (∑ p : Fin 64, ∑ q : Fin 64,
        if p ≠ q ∧ matterRoot p + matterRoot q = w then F p q else 0) =
        ∑ p : Fin 64, ∑ q : Fin 64,
          if p.val < q.val ∧ matterRoot p + matterRoot q = w then F p q + F q p else 0 := by
      have hsplit1 : ∀ p q : Fin 64,
          (if p ≠ q ∧ matterRoot p + matterRoot q = w then F p q else 0) =
          (if p.val < q.val ∧ matterRoot p + matterRoot q = w then F p q else 0) +
          (if q.val < p.val ∧ matterRoot p + matterRoot q = w then F p q else 0) := by
        intro p q
        by_cases hw : matterRoot p + matterRoot q = w
        · rcases lt_trichotomy p.val q.val with hlt | heq | hgt
          · have hne : p ≠ q := fun h => by subst h; omega
            have hngt : ¬ q.val < p.val := by omega
            simp [hw, hlt, hne, hngt]
          · have hpeq : p = q := Fin.ext heq
            subst hpeq; simp
          · have hne : p ≠ q := fun h => by subst h; omega
            have hnlt : ¬ p.val < q.val := by omega
            simp [hw, hgt, hne, hnlt]
        · simp [hw]
      simp_rw [hsplit1, Finset.sum_add_distrib]
      have hswap : (∑ p : Fin 64, ∑ q : Fin 64,
          if q.val < p.val ∧ matterRoot p + matterRoot q = w then F p q else 0) =
          ∑ p : Fin 64, ∑ q : Fin 64,
            if p.val < q.val ∧ matterRoot p + matterRoot q = w then F q p else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [add_comm (matterRoot q) (matterRoot p)]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [hpair_lt]
    have hortho_only : (∑ p : Fin 64, ∑ q : Fin 64,
        if p.val < q.val ∧ matterRoot p + matterRoot q = w then F p q + F q p else 0) =
        ∑ pq ∈ Finset.univ.filter (fun pq : Fin 64 × Fin 64 => isOrthoUnord pq.1 pq.2 = true),
          if matterRoot pq.1 + matterRoot pq.2 = w then F pq.1 pq.2 + F pq.2 pq.1 else 0 := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨p, q⟩ _ => ?_
      by_cases hlt : p.val < q.val
      · by_cases hw : matterRoot p + matterRoot q = w
        · by_cases hip : pair8 (matterRoot p) (matterRoot q) = 0
          · simp [isOrthoUnord, hlt, hw, hip]
          · simp [isOrthoUnord, hlt, hw, hip, hself p q hlt hip]
        · simp [isOrthoUnord, hlt, hw]
      · simp [isOrthoUnord, hlt]
    rw [hortho_only]
    have hfin_eq : Finset.univ.filter (fun pq : Fin 64 × Fin 64 => isOrthoUnord pq.1 pq.2 = true) =
        quadPairs.toFinset := by
      ext pq; simp [hmem_iff]
    rw [hfin_eq, List.sum_toFinset _ hnodup]
    have hflat : ∀ (qs : List (Fin 64 × Fin 64 × Fin 64 × Fin 64))
        (g : Fin 64 × Fin 64 → Matrix (Fin 8) (Fin 8) ℤ),
        ((qs.flatMap fun (p1, q1, p2, q2) => [(p1, q1), (p2, q2)]).map g).sum =
        (qs.map fun (p1, q1, p2, q2) => g (p1, q1) + g (p2, q2)).sum := by
      intro qs g
      induction qs with
      | nil => simp
      | cons t ts ih =>
          rcases t with ⟨p1, q1, p2, q2⟩
          simp [List.flatMap_cons, ih, add_assoc]
    rw [quadPairs, hflat]
    refine List.sum_eq_zero fun M hM => ?_
    rw [List.mem_map] at hM
    rcases hM with ⟨⟨p1, q1, p2, q2⟩, ht, rfl⟩
    dsimp only
    have hsum_eq : matterRoot p1 + matterRoot q1 = matterRoot p2 + matterRoot q2 := (hquads _ ht).1
    have hF1 : F p1 q1 + F p2 q2 = 0 := hqF _ ht
    have hF2 : F q1 p1 + F q2 p2 = 0 := by
      rw [← htr p1 q1, ← htr p2 q2, ← Matrix.transpose_add, hF1, Matrix.transpose_zero]
    rw [hsum_eq]
    by_cases hw : matterRoot p2 + matterRoot q2 = w
    · simp only [hw, ite_true]
      calc (F p1 q1 + F q1 p1) + (F p2 q2 + F q2 p2)
          = (F p1 q1 + F p2 q2) + (F q1 p1 + F q2 p2) := by abel
        _ = 0 + 0 := by rw [hF1, hF2]
        _ = 0 := add_zero 0
    · simp [hw]
  constructor
  · exact hgen (fun p q => (matterBlock p)ᵀ * matterBlock q)
      (fun p q => by simp [Matrix.transpose_mul])
      (fun p q hlt hne => (hnon p q hlt hne).1)
      (fun t ht => (hquads t ht).2.2.1)
  · exact hgen (fun p q => matterBlock p * (matterBlock q)ᵀ)
      (fun p q => by simp [Matrix.transpose_mul])
      (fun p q hlt hne => (hnon p q hlt hne).2)
      (fun t ht => (hquads t ht).2.2.2)

/-- Cast an integer `8 x 8` matrix to any commutative ring `R`. -/
def matIntCast {R : Type*} [CommRing R] (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) R :=
  M.map Int.cast

/-- **Universal `O(8, C)` / character-weighted Weil-matter orthogonality theorem (`CRY-336`):**
for EVERY commutative ring `R` and EVERY multiplicative character `χ : (Fin 8 → ℤ) → R`
(`∀ u v, χ (u + v) = χ u * χ v`), defining `Z(χ) := ∑ k : Fin 64, χ (matterRoot k) • M_k`:
`Z(χ)^T * Z(χ) = (∑ k, χ(r_k)^2) • I_8` AND `Z(χ) * Z(χ)^T = (∑ k, χ(r_k)^2) • I_8`! -/
theorem weilMatter_char_orthog {R : Type*} [CommRing R]
    (χ : (Fin 8 → ℤ) → R) (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    let Z : Matrix (Fin 8) (Fin 8) R := ∑ k : Fin 64, χ (matterRoot k) • matIntCast (matterBlock k)
    let α : R := ∑ k : Fin 64, χ (matterRoot k) ^ 2
    Zᵀ * Z = α • (1 : Matrix (Fin 8) (Fin 8) R) ∧
    Z * Zᵀ = α • (1 : Matrix (Fin 8) (Fin 8) R) := by
  intro Z α
  have hcast_mul : ∀ (A B : Matrix (Fin 8) (Fin 8) ℤ),
      matIntCast (R := R) A * matIntCast B = matIntCast (A * B) := by
    intro A B; ext i j; simp [matIntCast, Matrix.mul_apply]
  have hcast_tr : ∀ (A : Matrix (Fin 8) (Fin 8) ℤ),
      (matIntCast (R := R) A)ᵀ = matIntCast Aᵀ := by
    intro A; ext i j; simp [matIntCast]
  have hcast_one : matIntCast (R := R) (1 : Matrix (Fin 8) (Fin 8) ℤ) = 1 := by
    ext i j; simp [matIntCast, Matrix.one_apply]
  have hcast_zero : matIntCast (R := R) (0 : Matrix (Fin 8) (Fin 8) ℤ) = 0 := by
    ext i j; simp [matIntCast]
  have hcast_sum : ∀ (f : Fin 64 → Matrix (Fin 8) (Fin 8) ℤ),
      ∑ x : Fin 64, matIntCast (R := R) (f x) = matIntCast (∑ x : Fin 64, f x) := by
    intro f; ext i j; simp [matIntCast, Matrix.sum_apply]
  have hgen : ∀ (F : Fin 64 → Fin 64 → Matrix (Fin 8) (Fin 8) ℤ),
      (∀ p : Fin 64, F p p = 1) →
      (∀ w : Fin 8 → ℤ,
        (∑ p : Fin 64, ∑ q : Fin 64,
          if p ≠ q ∧ matterRoot p + matterRoot q = w then F p q else 0) = 0) →
      (∑ p : Fin 64, ∑ q : Fin 64,
        (χ (matterRoot p) * χ (matterRoot q)) • matIntCast (R := R) (F p q)) =
        α • (1 : Matrix (Fin 8) (Fin 8) R) := by
    intro F hdiag hbuck
    have hsplit : (∑ p : Fin 64, ∑ q : Fin 64,
        (χ (matterRoot p) * χ (matterRoot q)) • matIntCast (R := R) (F p q)) =
        (∑ p : Fin 64, (χ (matterRoot p) ^ 2) • (1 : Matrix (Fin 8) (Fin 8) R)) +
        (∑ p : Fin 64, ∑ q : Fin 64,
          if p ≠ q then χ (matterRoot p + matterRoot q) • matIntCast (R := R) (F p q) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hdiag_term : (χ (matterRoot p) * χ (matterRoot p)) • matIntCast (R := R) (F p p) =
          (χ (matterRoot p) ^ 2) • (1 : Matrix (Fin 8) (Fin 8) R) := by
        rw [sq, hdiag p, hcast_one]
      rw [hdiag_term]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin 64 => p ≠ q)]
      have hnot : ∑ q ∈ Finset.univ.filter (fun q : Fin 64 => ¬ p ≠ q),
          (if p ≠ q then χ (matterRoot p + matterRoot q) • matIntCast (R := R) (F p q) else 0) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        simp [(Finset.mem_filter.mp hq).2]
      rw [hnot, add_zero]
      have hfilt_eq : Finset.univ.filter (fun q : Fin 64 => p ≠ q) = Finset.univ.erase p := by
        ext q; simp [ne_comm]
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
      simp [hpq, hχ]
    rw [hsplit, ← Finset.sum_smul]
    have hoff : (∑ p : Fin 64, ∑ q : Fin 64,
        if p ≠ q then χ (matterRoot p + matterRoot q) • matIntCast (R := R) (F p q) else 0) = 0 := by
      let fsum : Fin 64 × Fin 64 → (Fin 8 → ℤ) := fun pq => matterRoot pq.1 + matterRoot pq.2
      obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 8 → ℤ), ∀ p q : Fin 64, matterRoot p + matterRoot q ∈ S :=
        ⟨(Set.finite_range fsum).toFinset, fun p q => (Set.Finite.mem_toFinset _).mpr ⟨(p, q), rfl⟩⟩
      have hgroup : (∑ p : Fin 64, ∑ q : Fin 64,
          if p ≠ q then χ (matterRoot p + matterRoot q) • matIntCast (R := R) (F p q) else 0) =
          ∑ w ∈ S, χ w • (∑ p : Fin 64, ∑ q : Fin 64,
            if p ≠ q ∧ matterRoot p + matterRoot q = w then matIntCast (R := R) (F p q) else 0) := by
        simp_rw [Finset.smul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (matterRoot p + matterRoot q)]
        · by_cases hpq : p ≠ q <;> simp [hpq]
        · intro w _ hw
          have hne : matterRoot p + matterRoot q ≠ w := hw.symm
          simp [hne]
        · intro h; exact absurd (hS p q) h
      rw [hgroup]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hz : (∑ p : Fin 64, ∑ q : Fin 64,
          if p ≠ q ∧ matterRoot p + matterRoot q = w then matIntCast (R := R) (F p q) else 0) = 0 := by
        have h1 : (∑ p : Fin 64, ∑ q : Fin 64,
            if p ≠ q ∧ matterRoot p + matterRoot q = w then matIntCast (R := R) (F p q) else 0) =
            ∑ p : Fin 64, ∑ q : Fin 64,
              matIntCast (R := R) (if p ≠ q ∧ matterRoot p + matterRoot q = w then F p q else 0) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          by_cases h : p ≠ q ∧ matterRoot p + matterRoot q = w
          · simp [h]
          · simp [h, hcast_zero]
        rw [h1]
        simp_rw [hcast_sum]
        rw [hbuck w, hcast_zero]
      rw [hz, smul_zero]
    rw [hoff, add_zero]
  constructor
  · have hexp : Zᵀ * Z = ∑ p : Fin 64, ∑ q : Fin 64,
        (χ (matterRoot p) * χ (matterRoot q)) • matIntCast (R := R) ((matterBlock p)ᵀ * matterBlock q) := by
      simp only [Z, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Finset.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcast_tr, hcast_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm]
    rw [hexp]
    exact hgen (fun p q => (matterBlock p)ᵀ * matterBlock q)
      (fun p => (matterBlock_orthog p).1) (fun w => (matterBlock_sum_buckets_zero w).1)
  · have hexp : Z * Zᵀ = ∑ p : Fin 64, ∑ q : Fin 64,
        (χ (matterRoot p) * χ (matterRoot q)) • matIntCast (R := R) (matterBlock p * (matterBlock q)ᵀ) := by
      simp only [Z, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul, Finset.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcast_tr, hcast_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm]
    rw [hexp]
    exact hgen (fun p q => matterBlock p * (matterBlock q)ᵀ)
      (fun p => (matterBlock_orthog p).2) (fun w => (matterBlock_sum_buckets_zero w).2)

/-- **Complex exponential `O(8, C)` Weil-matter theorem (`CRY-336`):**
for ALL `z : ℂ` and ALL `k : Fin 8 → ℂ`, `Z(z, k) = ∑ r, exp(z * (k · r)) • M_r` satisfies
`Z^T * Z = Z * Z^T = (∑ r, exp(2 * z * (k · r))) • I_8` identically! -/
theorem weilMatter_exp_O8C (z : ℂ) (k : Fin 8 → ℂ) :
    let χ : (Fin 8 → ℤ) → ℂ := fun r => Complex.exp (z * ∑ i : Fin 8, k i * (r i : ℂ))
    let Z : Matrix (Fin 8) (Fin 8) ℂ := ∑ p : Fin 64, χ (matterRoot p) • matIntCast (matterBlock p)
    let α : ℂ := ∑ p : Fin 64, Complex.exp (2 * z * ∑ i : Fin 8, k i * (matterRoot p i : ℂ))
    Zᵀ * Z = α • (1 : Matrix (Fin 8) (Fin 8) ℂ) ∧
    Z * Zᵀ = α • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  intro χ Z α
  have hχ : ∀ u v : Fin 8 → ℤ, χ (u + v) = χ u * χ v := by
    intro u v
    simp only [χ, ← Complex.exp_add]
    congr 1
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  have hα : (∑ p : Fin 64, χ (matterRoot p) ^ 2) = α := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [χ, sq, ← Complex.exp_add]
    congr 1; ring
  have h := weilMatter_char_orthog χ hχ
  rw [hα] at h
  exact h

/-- **Linear-limit sum orthogonality (`CRY-336`):**
`M_0 = ∑ p : Fin 64, M_p` satisfies `M_0^T * M_0 = M_0 * M_0^T = 64 • I_8` over `ℤ`. -/
theorem M0_sum_orthog :
    let M0 : Matrix (Fin 8) (Fin 8) ℤ := ∑ p : Fin 64, matterBlock p
    M0ᵀ * M0 = (64 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) ∧
    M0 * M0ᵀ = (64 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  have hcast_id : ∀ M : Matrix (Fin 8) (Fin 8) ℤ, matIntCast (R := ℤ) M = M := by
    intro M; ext i j; simp [matIntCast]
  have h := weilMatter_char_orthog (R := ℤ) (fun _ => (1 : ℤ)) (fun _ _ => by simp)
  simpa [hcast_id] using h

/-- **`O(8, C)` skew-squared identity forcing `2`-fold degeneracy per chirality (`CRY-336`):**
for ANY real `8 x 8` matrices `C, S` satisfying `C^T S + S^T C = 0` and `C C^T - S S^T = 1`
(the real/imaginary parts of `W = C + i S ∈ O(8, C)`), `A = C^T * S` is real skew-symmetric
(`A^T = -A`) and `X = S^T * S` satisfies `X + X * X = -(A * A)`! -/
theorem O8C_skew_and_quad_eq (C S : Matrix (Fin 8) (Fin 8) ℝ)
    (h2 : Cᵀ * S + Sᵀ * C = 0)
    (h3 : C * Cᵀ - S * Sᵀ = 1) :
    let A := Cᵀ * S
    let X := Sᵀ * S
    Aᵀ = -A ∧ X + X * X = -(A * A) := by
  intro A X
  have hskew : Aᵀ = -A := by
    have htr : Aᵀ = Sᵀ * C := by simp [A, Matrix.transpose_mul]
    rw [htr]
    exact eq_neg_of_add_eq_zero_right h2
  have hCC : C * Cᵀ = 1 + S * Sᵀ := eq_add_of_sub_eq h3
  have hquad : X + X * X = -(A * A) := by
    have hnegA : -(A * A) = Aᵀ * A := by rw [hskew, neg_mul]
    rw [hnegA, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Sᵀ * S + (Sᵀ * S) * (Sᵀ * S)
        = Sᵀ * ((1 + S * Sᵀ) * S) := by
            simp only [add_mul, one_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = Sᵀ * (C * Cᵀ * S) := by rw [hCC]
      _ = (Sᵀ * C) * (Cᵀ * S) := by simp only [Matrix.mul_assoc]
  exact ⟨hskew, hquad⟩

/-! ## §2 Complete `v = 1..4` graph deletions from `adjCN` and exact ADE Coxeter orders from `cartanCN` (Hostile Read M #1) -/

/-- **Complete `v = 1..4` graph-deletion structure directly from `adjCN` (closing Hostile Read M #1):**
1. Deleting `v = 1` (`0`): `{1..N-1}` is connected (`D_{N-1}`: hub `3` meets `{1, 2, 4}`, path `4..N-1`).
2. Deleting `v = 2` (`1`): `{0, 2, 3, ..., N-1}` is a single straight `A_{N-1}` path (`0 - 2 - 3 - ...`).
3. Deleting `v = 3` (`2`): node `0` (`A_1`) is completely isolated from `{1, 3, 4, ..., N-1}` (`A_{N-2}`).
4. Deleting `v = 4` (`3`): `{0, 2}` (`A_2`), `{1}` (`A_1`), and `{4, ..., N-1}` (`A_{N-4}`) are pairwise
   disconnected in `adjCN`! -/
theorem adjCN_del_1_to_4_structure :
    (∀ j : ℕ, j ≠ 2 → adjCN 0 j = false) ∧
    (∀ i j : ℕ, (i = 0 ∨ i = 2) → j = 1 → adjCN i j = false) ∧
    (∀ i j : ℕ, (i = 0 ∨ i = 1 ∨ i = 2) → 4 ≤ j → adjCN i j = false) ∧
    (∀ i j : ℕ, 3 ≤ i → 3 ≤ j → adjCN i j = ((j == i + 1) || (i == j + 1))) ∧
    (adjCN 0 2 = true ∧ adjCN 2 3 = true ∧ adjCN 1 3 = true ∧ adjCN 3 4 = true) := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro j hj
    unfold adjCN adjCNDir
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_false_iff_not, not_le]
    omega
  · intro i j hi hj
    rcases hi with rfl | rfl <;> subst hj <;> decide
  · intro i j hi hj
    rcases hi with rfl | rfl | rfl <;>
    · unfold adjCN adjCNDir
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        decide_eq_false_iff_not, not_le]
      omega
  · intro i j hi hj
    by_cases hij : j = i + 1
    · subst hij
      unfold adjCN adjCNDir
      by_cases h3 : i = 3; · subst h3; decide
      by_cases h4 : i = 4; · subst h4; decide
      by_cases h5 : i = 5; · subst h5; decide
      by_cases h6 : i = 6; · subst h6; decide
      have h7 : 7 ≤ i := by omega
      simp [h7]
    by_cases hji : i = j + 1
    · subst hji
      unfold adjCN adjCNDir
      by_cases h3 : j = 3; · subst h3; decide
      by_cases h4 : j = 4; · subst h4; decide
      by_cases h5 : j = 5; · subst h5; decide
      by_cases h6 : j = 6; · subst h6; decide
      have h7 : 7 ≤ j := by omega
      simp [h7]
    have hrhs : ((j == i + 1) || (i == j + 1)) = false := by simp [hij, hji]
    rw [hrhs]
    unfold adjCN adjCNDir
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_false_iff_not, not_le]
    omega

/-- Simple reflection matrix `s_i` built directly from `cartanCN k` on `Fin k`. -/
def reflMatCN (k : ℕ) (i : Fin k) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun r c => (if r = c then 1 else 0) - (if r = i then cartanCN k i c else 0)

/-- Bipartition `A = {0, 3, 5, 7}`, `B = {1, 2, 4, 6}` of Bourbaki `E_8` (`0..7`). -/
def inBipA (i : ℕ) : Bool := i == 0 || i == 3 || i == 5 || i == 7

/-- Bipartite Coxeter element `T_k = G_k * F_k` built DIRECTLY from `cartanCN k` (`k <= 8`). -/
def coxeterMatCN (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  let F := (List.finRange k).foldl
    (fun M i => if inBipA i.val then reflMatCN k i * M else M) 1
  let G := (List.finRange k).foldl
    (fun M i => if !inBipA i.val then reflMatCN k i * M else M) 1
  G * F

/-- Materialized `k x k` integer matrix (as `List (List ℤ)`) to avoid exponential closure blowup in
iterated matrix powers inside the kernel. -/
def matToList {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : List (List ℤ) :=
  (List.finRange k).map fun i => (List.finRange k).map fun j => M i j

def listToMat (k : ℕ) (L : List (List ℤ)) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => (L.getD i.val []).getD j.val 0

def matMulL (k : ℕ) (A B : List (List ℤ)) : List (List ℤ) :=
  (List.finRange k).map fun i =>
    (List.finRange k).map fun j =>
      ((List.finRange k).map fun t => ((A.getD i.val []).getD t.val 0) * ((B.getD t.val []).getD j.val 0)).sum

def matIdL (k : ℕ) : List (List ℤ) :=
  (List.finRange k).map fun i => (List.finRange k).map fun j => if i = j then 1 else 0

theorem getD_map_finRange {α : Type} {k : ℕ} (f : Fin k → α) (d : α) (i : Fin k) :
    ((List.finRange k).map f).getD i.val d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt])]
  simp

theorem listToMat_matToList {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) :
    listToMat k (matToList M) = M := by
  ext i j
  simp only [listToMat, matToList, Matrix.of_apply, getD_map_finRange]

theorem listToMat_matIdL (k : ℕ) : listToMat k (matIdL k) = (1 : Matrix (Fin k) (Fin k) ℤ) := by
  ext i j
  simp only [listToMat, matIdL, Matrix.of_apply, Matrix.one_apply, getD_map_finRange]

theorem listToMat_matMulL (k : ℕ) (A B : List (List ℤ)) :
    listToMat k (matMulL k A B) = listToMat k A * listToMat k B := by
  ext i j
  simp only [listToMat, matMulL, Matrix.of_apply, Matrix.mul_apply, getD_map_finRange,
    Fin.sum_univ_def]

def matPowL (k : ℕ) (A : List (List ℤ)) : ℕ → List (List ℤ)
  | 0 => matIdL k
  | n + 1 => matMulL k (matPowL k A n) A

def coxeterMatL (k : ℕ) : List (List ℤ) :=
  let F := (List.finRange k).foldl
    (fun L i => if inBipA i.val then matMulL k (matToList (reflMatCN k i)) L else L) (matIdL k)
  let G := (List.finRange k).foldl
    (fun L i => if !inBipA i.val then matMulL k (matToList (reflMatCN k i)) L else L) (matIdL k)
  matMulL k G F

theorem listToMat_coxeterMatL (k : ℕ) : listToMat k (coxeterMatL k) = coxeterMatCN k := by
  unfold coxeterMatL coxeterMatCN
  rw [listToMat_matMulL]
  have hfold : ∀ (l : List (Fin k)) (p : ℕ → Bool) (L : List (List ℤ)),
      listToMat k (l.foldl (fun acc i => if p i.val then matMulL k (matToList (reflMatCN k i)) acc else acc) L) =
      l.foldl (fun acc i => if p i.val then reflMatCN k i * acc else acc) (listToMat k L) := by
    intro l p
    induction l with
    | nil => intro L; rfl
    | cons x xs ih =>
        intro L
        simp only [List.foldl_cons]
        by_cases hp : p x.val = true
        · simp [hp, ih, listToMat_matMulL, listToMat_matToList]
        · simp [hp, ih]
  rw [hfold (List.finRange k) (fun n => !inBipA n), hfold (List.finRange k) inBipA, listToMat_matIdL]

def checkOrderL (k : ℕ) (A : List (List ℤ)) (h : ℕ) : Bool :=
  (matPowL k A h == matIdL k) &&
  ((List.range h).all fun m => m == 0 || (matPowL k A m != matIdL k))

theorem exact_order_of_checkOrderL {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (A : List (List ℤ))
    (hA : listToMat k A = M) (h : ℕ)
    (hchk : checkOrderL k A h = true) :
    M ^ h = 1 ∧ ∀ m : ℕ, 0 < m → m < h → M ^ m ≠ 1 := by
  have hpow : ∀ n, listToMat k (matPowL k A n) = M ^ n := by
    intro n
    induction n with
    | zero => simp [matPowL, listToMat_matIdL]
    | succ n ih => rw [matPowL, listToMat_matMulL, ih, hA, pow_succ]
  unfold checkOrderL at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne] at hchk
  constructor
  · rw [← hpow h, hchk.1, listToMat_matIdL]
  · intro m hmpos hmlt heq
    have hneq : matPowL k A m ≠ matIdL k := by
      rcases hchk.2 m hmlt with h0 | hne
      · omega
      · exact hne
    have hmat_eq : listToMat k (matPowL k A m) = listToMat k (matIdL k) := by
      rw [hpow m, listToMat_matIdL, heq]
    have hshape : ∀ (X : List (List ℤ)),
        (X = matIdL k ∨ ∃ U V, X = matMulL k U V) →
        matToList (listToMat k X) = X := by
      intro X hX
      rcases hX with rfl | ⟨U, V, rfl⟩
      · simp only [matToList, matIdL, listToMat, Matrix.of_apply, getD_map_finRange]
      · simp only [matToList, matMulL, listToMat, Matrix.of_apply, getD_map_finRange]
    have hm_shape : matPowL k A m = matIdL k ∨ ∃ U V, matPowL k A m = matMulL k U V := by
      cases m with
      | zero => omega
      | succ m' => exact Or.inr ⟨matPowL k A m', A, rfl⟩
    have h1 := hshape (matPowL k A m) hm_shape
    have h2 := hshape (matIdL k) (Or.inl rfl)
    rw [hmat_eq, h2] at h1
    exact hneq h1.symm

/-- **Exact finite ADE Coxeter numbers `(5, 8, 12, 18, 30)` derived DIRECTLY from `cartanCN k`
(`k = 4, 5, 6, 7, 8`, Hostile Read M #1):**
the bipartite Coxeter element `coxeterMatCN k` of `{0..v-2}` (`v = 5, 6, 7, 8, 9`) has exact
multiplicative order `5` (`A_4`), `8` (`D_5`), `12` (`E_6`), `18` (`E_7`), and `30` (`E_8`)! -/
theorem cartanCN_left_coxeter_orders :
    (coxeterMatCN 4 ^ 5 = 1 ∧ ∀ m, 0 < m → m < 5 → coxeterMatCN 4 ^ m ≠ 1) ∧
    (coxeterMatCN 5 ^ 8 = 1 ∧ ∀ m, 0 < m → m < 8 → coxeterMatCN 5 ^ m ≠ 1) ∧
    (coxeterMatCN 6 ^ 12 = 1 ∧ ∀ m, 0 < m → m < 12 → coxeterMatCN 6 ^ m ≠ 1) ∧
    (coxeterMatCN 7 ^ 18 = 1 ∧ ∀ m, 0 < m → m < 18 → coxeterMatCN 7 ^ m ≠ 1) ∧
    (coxeterMatCN 8 ^ 30 = 1 ∧ ∀ m, 0 < m → m < 30 → coxeterMatCN 8 ^ m ≠ 1) := by
  refine ⟨
    exact_order_of_checkOrderL (coxeterMatCN 4) (coxeterMatL 4) (listToMat_coxeterMatL 4) 5 (by decide +kernel),
    exact_order_of_checkOrderL (coxeterMatCN 5) (coxeterMatL 5) (listToMat_coxeterMatL 5) 8 (by decide +kernel),
    exact_order_of_checkOrderL (coxeterMatCN 6) (coxeterMatL 6) (listToMat_coxeterMatL 6) 12 (by decide +kernel),
    exact_order_of_checkOrderL (coxeterMatCN 7) (coxeterMatL 7) (listToMat_coxeterMatL 7) 18 (by decide +kernel),
    exact_order_of_checkOrderL (coxeterMatCN 8) (coxeterMatL 8) (listToMat_coxeterMatL 8) 30 (by decide +kernel)⟩

/-! ## §3 Universal `E_N` Plastic-number polynomial bound (`CRY-330`) & `K_neutral` storey-5 fixed roots (`CRY-332`) -/

/-- Universal `E_N` Coxeter characteristic polynomial (`N >= 6`):
`chiEN N x = x^N + x^(N-1) - sum_{k = 3}^{N-3} x^k + x + 1`. -/
def chiEN (N : ℕ) (x : ℝ) : ℝ :=
  x ^ N + x ^ (N - 1) - (∑ k ∈ Finset.Icc 3 (N - 3), x ^ k) + x + 1

/-- **Universal `E_N` Plastic-number polynomial identity (`CRY-330`, Hostile Read M #2):**
for EVERY `N >= 6` and EVERY `x : ℝ`,
`(x - 1) * chiEN N x = x^(N - 2) * (x^3 - x - 1) + (x^3 + x^2 - 1)`! -/
theorem plastic_poly_identity (N : ℕ) (hN : 6 ≤ N) (x : ℝ) :
    (x - 1) * chiEN N x = x ^ (N - 2) * (x ^ 3 - x - 1) + (x ^ 3 + x ^ 2 - 1) := by
  have hgeom : (x - 1) * (∑ k ∈ Finset.Icc 3 (N - 3), x ^ k) = x ^ (N - 2) - x ^ 3 := by
    have hshift : ∑ k ∈ Finset.Icc 3 (N - 3), x ^ k =
        ∑ j ∈ Finset.range (N - 5), x ^ (j + 3) := by
      refine Finset.sum_bij (fun k _ => k - 3) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨j + 3, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk; congr 1; omega
    rw [hshift]
    have hpow : ∀ m : ℕ, (x - 1) * (∑ j ∈ Finset.range m, x ^ (j + 3)) = x ^ (m + 3) - x ^ 3 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          have h1 : x ^ (m + 1 + 3) = x * x ^ (m + 3) := by
            rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ']
          rw [h1]; ring
    rw [hpow (N - 5)]
    congr 2; omega
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  have hN0 : N = (N - 2) + 2 := by omega
  have hN3 : x ^ N = x ^ (N - 2) * x ^ 2 := by
    conv_lhs => rw [hN0]
    rw [pow_add]
  have hN2 : x ^ (N - 1) = x ^ (N - 2) * x := by
    conv_lhs => rw [hN1]
    rw [pow_succ]
  unfold chiEN
  calc (x - 1) * (x ^ N + x ^ (N - 1) - (∑ k ∈ Finset.Icc 3 (N - 3), x ^ k) + x + 1)
      = (x - 1) * (x ^ N + x ^ (N - 1) + x + 1) - (x - 1) * (∑ k ∈ Finset.Icc 3 (N - 3), x ^ k) := by ring
    _ = (x - 1) * (x ^ (N - 2) * x ^ 2 + x ^ (N - 2) * x + x + 1) - (x ^ (N - 2) - x ^ 3) := by
        rw [hN3, hN2, hgeom]
    _ = x ^ (N - 2) * (x ^ 3 - x - 1) + (x ^ 3 + x ^ 2 - 1) := by ring

/-- At `N = 10`, `chiEN 10 x` is literally Lehmer's exact degree-10 Salem polynomial! -/
theorem chiEN_10_eq_lehmer (x : ℝ) :
    chiEN 10 x = x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 := by
  unfold chiEN
  have hsum : ∑ k ∈ Finset.Icc 3 7, x ^ k = x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 := by
    have hIcc : Finset.Icc 3 7 = ({3, 4, 5, 6, 7} : Finset ℕ) := by decide
    rw [hIcc]
    simp [Finset.sum_insert, Finset.sum_singleton]
    ring
  rw [show 10 - 3 = 7 by decide, hsum]
  ring

/-- **Permanent Plastic-number upper bound (`CRY-330`):**
for EVERY `N >= 6` and EVERY `x : ℝ` with `x > 1` and `x^3 - x - 1 ≥ 0` (i.e. `x ≥ ρ`, where
`ρ = 1.3247179572...` is the Plastic number), `chiEN N x > 0` strictly! Hence every real root
`lambda_{E_N}` stays strictly below the Plastic number for ALL `N >= 6` to infinity. -/
theorem chiEN_pos_above_plastic (N : ℕ) (hN : 6 ≤ N) (x : ℝ)
    (hx1 : 1 < x) (hpl : 0 ≤ x ^ 3 - x - 1) :
    0 < chiEN N x := by
  have hid := plastic_poly_identity N hN x
  have hpos1 : 0 ≤ x ^ (N - 2) * (x ^ 3 - x - 1) :=
    mul_nonneg (pow_nonneg (by linarith) _) hpl
  have hpos2 : 0 < x ^ 3 + x ^ 2 - 1 := by
    have hx2 : 1 < x ^ 2 := by nlinarith
    have hx3 : 1 < x ^ 3 := by nlinarith
    linarith
  have hprod : 0 < (x - 1) * chiEN N x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  nlinarith

/-- The four storey-5 mass-pairing roots `A1, B1, A2, B2` of `tower/sixteen.py` (`shape, not a result`). -/
def storey5MassRoots : List (Fin 8 → ℤ) :=
  [![1, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0],
   ![1, 1, 2, 2, 1, 0, 0, 0], ![-1, -1, -2, -2, -1, 0, 0, 0],
   ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0],
   ![0, 1, 0, 1, 1, 0, 0, 0], ![0, -1, 0, -1, -1, 0, 0, 0]]

/-- **`K_neutral` fixes EXACTLY the `8` storey-5 mass-pairing roots `+-A1, +-B1, +-A2, +-B2`
(`CRY-332`, Hostile Read M #2; `shape, not a result`):**
across all `240` certified roots of `E_8`, a root commutes with ALL generators of `K_neutral`
(`gensKNeutM`) under `symp8Mask` IF AND ONLY IF it belongs to `storey5MassRoots`! -/
theorem K_neutral_fixes_exact_8_storey5_roots :
    ((rootList (k := 8) P8).filter
      (fun r => gensKNeutM.all (fun g => !symp8Mask g (vecToMask r)))).length = 8 ∧
    (∀ r ∈ rootList (k := 8) P8,
      gensKNeutM.all (fun g => !symp8Mask g (vecToMask r)) = decide (r ∈ storey5MassRoots)) := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-! ## Axiom check on every headline theorem -/

#print axioms matterSpec_certified
#print axioms hatTMatter_props_and_block
#print axioms matterBlock_orthog
#print axioms matterBlock_D4_quad_structure
#print axioms matterBlock_sum_buckets_zero
#print axioms weilMatter_char_orthog
#print axioms weilMatter_exp_O8C
#print axioms M0_sum_orthog
#print axioms O8C_skew_and_quad_eq
#print axioms adjCN_del_1_to_4_structure
#print axioms cartanCN_left_coxeter_orders
#print axioms plastic_poly_identity
#print axioms chiEN_10_eq_lehmer
#print axioms chiEN_pos_above_plastic
#print axioms K_neutral_fixes_exact_8_storey5_roots

end Physics.Billiard.WeilMatterO8C
