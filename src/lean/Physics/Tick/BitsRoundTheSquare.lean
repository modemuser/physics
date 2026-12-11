import Mathlib
import Physics.Tick.TheSquareOfTheCopies
import Physics.Tick.TheJoint

/-!
# Bits Round the Square (`BitsRoundTheSquare`)

**Records:** CRY-1527
**Shows:**
- §1 `b8_shift_b7`, `b0_shift_b8`, `b_simple_sums`: over the `30` ticks `t : Fin 30` (`W^t`), `b8` is a 1-tick cyclic shift of `b7`, and `b0 = bit(-theta)` is a 1-tick cyclic shift of `b8`, each summing to `-1`.
- §2 `diff_copy_only_on_ladder`: on all `128` odd-`v 5` ladder roots, `bitseq(C4 *ᵥ v) - bitseq v` depends only on the `A3` sector (`-b7`, `-b8`, `-b0`, or `b7 + b8 + b0`).
- §3 `const_4sum_iff_a3Roots`: over all `240` roots, the 4-copy tickwise bit sum `∑_{k=0}^3 bit(C4^k *ᵥ v, t)` is constant across `t : Fin 30` on **exact `12` roots**, namely `a3RootsList` (where it vanishes at every tick).
**Does not show:**
- Standard outward tick `W`, `theta`, `C4 = s_theta s_8 s_7`, `a3RootsList`, `rl`.
- Reading B species names (the same 4-copy bit-difference split holds label-free by `A3` sector).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.BitsRoundTheSquare

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta W_pow_30)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq pair8 pair_eq_pair8 E8Tab E8_eq_E8Tab)
open Physics.Tick.TheSquareOfTheCopies (C4 C4_2 C4inv C4_2_eq_sq C4inv_eq_cube)
open Physics.Tick.TheJoint (a3RootsList)

set_option maxHeartbeats 4000000

/-! ## §1 Tick functional `row7W t`, `b7`, `b8`, `b0` -/

def dot8 (a v : Vec8) : ℤ :=
  a 0 * v 0 + a 1 * v 1 + a 2 * v 2 + a 3 * v 3 +
  a 4 * v 4 + a 5 * v 5 + a 6 * v 6 + a 7 * v 7

def wVecMul (r : Vec8) : Vec8 :=
  ![r 2,
    -r 0 - 3 * r 1 - 3 * r 2 - 5 * r 3 - 4 * r 4 - 3 * r 5 - 2 * r 6 - r 7,
    -2 * r 0 - 2 * r 1 - 4 * r 2 - 5 * r 3 - 4 * r 4 - 3 * r 5 - 2 * r 6 - r 7,
    r 0 + 2 * r 1 + 3 * r 2 + 5 * r 3 + 4 * r 4 + 3 * r 5 + 2 * r 6 + r 7,
    r 0 + r 1 + r 2 + r 3,
    r 4,
    r 5,
    r 6]

private def e8 (j : Fin 8) : Vec8 := fun r => if r = j then 1 else 0

private lemma dot8_add_left (a b v : Vec8) : dot8 (a + b) v = dot8 a v + dot8 b v := by
  simp only [dot8, Pi.add_apply]; ring

private lemma dot8_add_right (r a b : Vec8) : dot8 r (a + b) = dot8 r a + dot8 r b := by
  simp only [dot8, Pi.add_apply]; ring

private lemma dot8_smul_left (c : ℤ) (a v : Vec8) : dot8 (c • a) v = c * dot8 a v := by
  simp only [dot8, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot8_smul_right (c : ℤ) (r v : Vec8) : dot8 r (c • v) = c * dot8 r v := by
  simp only [dot8, Pi.smul_apply, smul_eq_mul]; ring

private lemma mulVec8_add (M : Mat8) (u v : Vec8) : mulVec8 M (u + v) = mulVec8 M u + mulVec8 M v := by
  ext i; simp only [mulVec8, Pi.add_apply, mul_add]; ring

private lemma mulVec8_smul (M : Mat8) (c : ℤ) (u : Vec8) : mulVec8 M (c • u) = c • mulVec8 M u := by
  ext i; simp only [mulVec8, Pi.smul_apply, smul_eq_mul, mul_left_comm]; ring

private lemma wVecMul_add (a b : Vec8) : wVecMul (a + b) = wVecMul a + wVecMul b := by
  ext i; fin_cases i <;> simp [wVecMul] <;> ring

private lemma wVecMul_smul (c : ℤ) (a : Vec8) : wVecMul (c • a) = c • wVecMul a := by
  ext i; fin_cases i <;> simp [wVecMul, smul_eq_mul] <;> ring

private lemma dot8_W_basis :
    ∀ i j : Fin 8, dot8 (e8 i) (mulVec8 W (e8 j)) = dot8 (wVecMul (e8 i)) (e8 j) := by
  decide +kernel

lemma dot8_mulVec8_W (r v : Vec8) : dot8 r (mulVec8 W v) = dot8 (wVecMul r) v := by
  have hr : r = ∑ i : Fin 8, r i • e8 i := by ext k; simp [e8, Finset.sum_apply]
  have hv : v = ∑ j : Fin 8, v j • e8 j := by ext k; simp [e8, Finset.sum_apply]
  have hdL : ∀ s : Finset (Fin 8), ∀ (f : Fin 8 → Vec8) (u : Vec8),
      dot8 (∑ i ∈ s, f i) u = ∑ i ∈ s, dot8 (f i) u := by
    intro s f u; classical
    induction s using Finset.induction with
    | empty => simp [dot8]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dot8_add_left, ih]
  have hdR : ∀ s : Finset (Fin 8), ∀ (u : Vec8) (f : Fin 8 → Vec8),
      dot8 u (∑ j ∈ s, f j) = ∑ j ∈ s, dot8 u (f j) := by
    intro s u f; classical
    induction s using Finset.induction with
    | empty => simp [dot8]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dot8_add_right, ih]
  have hmS : ∀ s : Finset (Fin 8), ∀ (M : Mat8) (f : Fin 8 → Vec8),
      mulVec8 M (∑ j ∈ s, f j) = ∑ j ∈ s, mulVec8 M (f j) := by
    intro s M f; classical
    induction s using Finset.induction with
    | empty => ext k; simp [mulVec8]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec8_add, ih]
  have hwS : ∀ s : Finset (Fin 8), ∀ (f : Fin 8 → Vec8),
      wVecMul (∑ i ∈ s, f i) = ∑ i ∈ s, wVecMul (f i) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty => ext k; fin_cases k <;> simp [wVecMul]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wVecMul_add, ih]
  conv_lhs => rw [hr, hv, hmS, hdL]
  conv_rhs => rw [hr, hv, hwS, hdL]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot8_smul_left, wVecMul_smul, dot8_smul_left, hdR, hdR]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec8_smul, dot8_smul_right, dot8_smul_right, dot8_W_basis i j]

def row7At : ℕ → Vec8
  | 0 => ![0, 0, 0, 0, 0, 0, 0, 1]
  | k + 1 => wVecMul (row7At k)

def wPowMat : ℕ → Mat8
  | 0 => 1
  | k + 1 => mulMat8 W (wPowMat k)

lemma wPowMat_eq (k : ℕ) : wPowMat k = W ^ k := by
  induction k with
  | zero => simp [wPowMat]
  | succ k ih => rw [wPowMat, ih, ← mulMat8_eq, pow_succ']

lemma bit_eq_dot8 (k : ℕ) (v : Vec8) :
    pair ((W ^ k) *ᵥ v) theta = dot8 (row7At k) v := by
  have hth : ∀ u : Vec8, pair u theta = dot8 ![0, 0, 0, 0, 0, 0, 0, 1] u := by
    intro u
    rw [pair_eq_pair8]
    simp [pair8, dot8, theta, E8Tab, Fin.sum_univ_eight]
  rw [hth]
  clear hth
  induction k generalizing v with
  | zero => simp [row7At]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih (W *ᵥ v), mulVec8_eq, dot8_mulVec8_W, row7At]

def bitseq (v : Vec8) : List ℤ :=
  (List.range 30).map fun t => dot8 (row7At t) v

def b7Seq : List ℤ := bitseq (node 6)
def b8Seq : List ℤ := bitseq (node 7)
def b0Seq : List ℤ := bitseq (-theta)

def cycShift1 (l : List ℤ) : List ℤ :=
  match l with
  | [] => []
  | a :: t => t ++ [a]

theorem b8_shift_b7 : cycShift1 b8Seq = b7Seq := by decide +kernel
theorem b0_shift_b8 : cycShift1 b0Seq = b8Seq := by decide +kernel
theorem b_simple_sums : b7Seq.sum = -1 ∧ b8Seq.sum = -1 ∧ b0Seq.sum = -1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## §2 Matter bit differences depend only on copy sector -/

def subSeq (a b : List ℤ) : List ℤ := List.zipWith (· - ·) a b
def addSeq (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b
def negSeq (a : List ℤ) : List ℤ := a.map (-·)

private def isDiffCopyOnly (v : Vec8) : Bool :=
  if v 5 % 2 != 0 then
    let d := subSeq (bitseq (mulVec8 C4 v)) (bitseq v)
    let p7 := dot8 ![0, 0, 0, 0, 0, -1, 2, -1] v
    let p8 := dot8 ![0, 0, 0, 0, 0, 0, -1, 2] v
    let p0 := -dot8 ![0, 0, 0, 0, 0, 0, 0, 1] v
    if (p7, p8, p0) == (-1, 0, 0) then d == addSeq b7Seq (addSeq b8Seq b0Seq)
    else if (p7, p8, p0) == (1, 0, 0) then d == negSeq (addSeq b7Seq (addSeq b8Seq b0Seq))
    else if (p7, p8, p0) == (-1, 1, 0) then d == b7Seq
    else if (p7, p8, p0) == (1, -1, 0) then d == negSeq b7Seq
    else if (p7, p8, p0) == (0, -1, 1) then d == b8Seq
    else if (p7, p8, p0) == (0, 1, -1) then d == negSeq b8Seq
    else if (p7, p8, p0) == (0, 0, -1) then d == b0Seq
    else if (p7, p8, p0) == (0, 0, 1) then d == negSeq b0Seq
    else false
  else true

private lemma ladder_diff_check : rl.all isDiffCopyOnly = true := by decide +kernel

theorem diff_copy_only_on_ladder (v : Vec8) (hv : v ∈ rl) (hodd : v 5 % 2 ≠ 0) :
    let d := subSeq (bitseq (mulVec8 C4 v)) (bitseq v)
    d = negSeq b7Seq ∨ d = negSeq b8Seq ∨ d = negSeq b0Seq ∨
    d = addSeq b7Seq (addSeq b8Seq b0Seq) ∨
    d = b7Seq ∨ d = b8Seq ∨ d = b0Seq ∨
    d = negSeq (addSeq b7Seq (addSeq b8Seq b0Seq)) := by
  have h := List.all_eq_true.mp ladder_diff_check v hv
  have hcond : (v 5 % 2 != 0) = true := by simp [hodd]
  dsimp only [isDiffCopyOnly] at h
  simp only [hcond, ↓reduceIte] at h
  split_ifs at h <;> simp_all

/-! ## §3 Exact 12 roots with constant 4-copy tickwise bit sum -/

def sum4Seq (v : Vec8) : List ℤ :=
  addSeq (addSeq (bitseq v) (bitseq (mulVec8 C4 v)))
         (addSeq (bitseq (mulVec8 C4_2 v)) (bitseq (mulVec8 C4inv v)))

private def isZero30 : List ℤ := List.replicate 30 0

private def allEqual (l : List ℤ) : Bool :=
  match l with
  | [] => true
  | a :: t => t.all (· == a)

private lemma const4_check :
    rl.all (fun v => decide (allEqual (sum4Seq v) = decide (v ∈ a3RootsList))) = true ∧
    a3RootsList.all (fun v => decide (sum4Seq v = isZero30)) = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem const_4sum_iff_a3Roots (v : Vec8) (hv : v ∈ rl) :
    allEqual (sum4Seq v) = true ↔ v ∈ a3RootsList := by
  have h := of_decide_eq_true (List.all_eq_true.mp const4_check.1 v hv)
  simp [h]

theorem a3Roots_4sum_zero (v : Vec8) (hv : v ∈ a3RootsList) :
    sum4Seq v = isZero30 :=
  of_decide_eq_true (List.all_eq_true.mp const4_check.2 v hv)

end Physics.Tick.BitsRoundTheSquare
