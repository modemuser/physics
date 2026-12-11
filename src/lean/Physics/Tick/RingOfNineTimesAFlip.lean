import Mathlib
import Physics.Tick.TheOrderOfTheNine
import Physics.Tick.TheTickIsTheSquareTimesTheRest

/-!
# The Ring of Nine Times a Flip (`RingOfNineTimesAFlip`)

**Records:** CRY-1616
**Shows:**
- Proves the main results (gen9Mat_eight, toV8_ofV8, ofV8_toV8, ofV8_eq_iff, stepV8_toV8, mulVec8_mulMat8, mulMat8_assoc, evalOrd8From_eq_mul) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.RingOfNineTimesAFlip

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq sMat E8Tab)
open Physics.Tick.NoFamilySafeTickFrame (chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7 entries256)
open Physics.Tick.TheTickIsTheSquareTimesTheRest (gen9Mat evalOrd8 evalOrd8From)

set_option maxHeartbeats 8000000

private def sThetaMat8 : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0, -2;
     0, 1, 0, 0, 0, 0, 0, -3;
     0, 0, 1, 0, 0, 0, 0, -4;
     0, 0, 0, 1, 0, 0, 0, -6;
     0, 0, 0, 0, 1, 0, 0, -5;
     0, 0, 0, 0, 0, 1, 0, -4;
     0, 0, 0, 0, 0, 0, 1, -3;
     0, 0, 0, 0, 0, 0, 0, -1]

private lemma gen9Mat_eight : gen9Mat 8 = sThetaMat8 := by decide

def ringOrd : List ℕ := [0, 2, 3, 4, 5, 6, 7, 8]
def R9 : Mat8 := evalOrd8 ringOrd
def Wring : Mat8 := mulMat8 R9 (sMat 1)

private structure V8 where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  x5 : ℤ
  x6 : ℤ
  x7 : ℤ
  deriving DecidableEq

private def toV8 (v : Vec8) : V8 := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩
private def ofV8 (u : V8) : Vec8
  | 0 => u.x0 | 1 => u.x1 | 2 => u.x2 | 3 => u.x3
  | 4 => u.x4 | 5 => u.x5 | 6 => u.x6 | 7 => u.x7
private def e8 (j : Fin 8) : Vec8 := fun r => if r = j then 1 else 0
private def eV8 (j : Fin 8) : V8 := toV8 (e8 j)

private def stepV8 (k : ℕ) (v : V8) : V8 :=
  match k with
  | 0 => ⟨-v.x0 + v.x2, v.x1, v.x2, v.x3, v.x4, v.x5, v.x6, v.x7⟩
  | 1 => ⟨v.x0, -v.x1 + v.x3, v.x2, v.x3, v.x4, v.x5, v.x6, v.x7⟩
  | 2 => ⟨v.x0, v.x1, v.x0 - v.x2 + v.x3, v.x3, v.x4, v.x5, v.x6, v.x7⟩
  | 3 => ⟨v.x0, v.x1, v.x2, v.x1 + v.x2 - v.x3 + v.x4, v.x4, v.x5, v.x6, v.x7⟩
  | 4 => ⟨v.x0, v.x1, v.x2, v.x3, v.x3 - v.x4 + v.x5, v.x5, v.x6, v.x7⟩
  | 5 => ⟨v.x0, v.x1, v.x2, v.x3, v.x4, v.x4 - v.x5 + v.x6, v.x6, v.x7⟩
  | 6 => ⟨v.x0, v.x1, v.x2, v.x3, v.x4, v.x5, v.x5 - v.x6 + v.x7, v.x7⟩
  | 7 => ⟨v.x0, v.x1, v.x2, v.x3, v.x4, v.x5, v.x6, v.x6 - v.x7⟩
  | 8 => ⟨v.x0 - 2 * v.x7, v.x1 - 3 * v.x7, v.x2 - 4 * v.x7, v.x3 - 6 * v.x7,
          v.x4 - 5 * v.x7, v.x5 - 4 * v.x7, v.x6 - 3 * v.x7, -v.x7⟩
  | _ => v

private def applyV8 (ord : List ℕ) (v : V8) : V8 := ord.foldl (fun cur k => stepV8 k cur) v
private lemma toV8_ofV8 (u : V8) : toV8 (ofV8 u) = u := by cases u; rfl

private lemma ofV8_toV8 (v : Vec8) : ofV8 (toV8 v) = v := by ext i; fin_cases i <;> simp [ofV8, toV8]

private lemma ofV8_eq_iff (u : V8) (v : Vec8) : ofV8 u = v ↔ u = toV8 v :=
  ⟨fun h => by rw [← h, toV8_ofV8], fun h => by rw [h, ofV8_toV8]⟩

private lemma stepV8_toV8 (k : ℕ) (v : Vec8) :
    ofV8 (stepV8 k (toV8 v)) = mulVec8 (gen9Mat k) v := by
  by_cases hk : k < 9
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hg : gen9Mat 0 = sMat 0 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 1 = sMat 1 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 2 = sMat 2 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 3 = sMat 3 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 4 = sMat 4 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 5 = sMat 5 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 6 = sMat 6 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · have hg : gen9Mat 7 = sMat 7 := rfl
      rw [hg]; ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sMat, E8Tab] <;> ring
    · rw [gen9Mat_eight]
      ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sThetaMat8] <;> ring
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · rw [← mulVec8_eq, show gen9Mat (n + 9) = 1 from rfl, Matrix.one_mulVec]
      ext i; fin_cases i <;> rfl

private lemma mulVec8_mulMat8 (A B : Mat8) (v : Vec8) :
    mulVec8 (mulMat8 A B) v = mulVec8 A (mulVec8 B v) := by
  rw [← mulVec8_eq, ← mulMat8_eq, ← Matrix.mulVec_mulVec, mulVec8_eq, mulVec8_eq]

private lemma mulMat8_assoc (A B C : Mat8) :
    mulMat8 (mulMat8 A B) C = mulMat8 A (mulMat8 B C) := by
  rw [← mulMat8_eq, ← mulMat8_eq, ← mulMat8_eq, ← mulMat8_eq, Matrix.mul_assoc]

private lemma evalOrd8From_eq_mul (l : List ℕ) (B acc : Mat8) :
    evalOrd8From l (mulMat8 B acc) = mulMat8 (evalOrd8From l B) acc := by
  induction l generalizing B acc with
  | nil => rfl
  | cons k t ih =>
    simp only [evalOrd8From, List.foldl_cons]
    rw [← mulMat8_assoc]
    exact ih (mulMat8 (gen9Mat k) B) acc

private lemma evalOrd8_append (l1 l2 : List ℕ) :
    evalOrd8 (l1 ++ l2) = mulMat8 (evalOrd8 l2) (evalOrd8 l1) := by
  have hmul : evalOrd8From l2 (mulMat8 1 (evalOrd8From l1 1)) =
      mulMat8 (evalOrd8From l2 1) (evalOrd8From l1 1) :=
    evalOrd8From_eq_mul l2 1 (evalOrd8From l1 1)
  have h1 : mulMat8 (1 : Mat8) (evalOrd8From l1 1) = evalOrd8From l1 1 := by
    rw [← mulMat8_eq, Matrix.one_mul]
  rw [h1] at hmul
  change List.foldl (fun M k => mulMat8 (gen9Mat k) M) 1 (l1 ++ l2) =
    mulMat8 (evalOrd8From l2 1) (evalOrd8From l1 1)
  rw [List.foldl_append]
  exact hmul

private lemma evalOrd8_cons (k : ℕ) (l : List ℕ) :
    evalOrd8 (k :: l) = mulMat8 (evalOrd8 l) (gen9Mat k) := by
  rw [show k :: l = [k] ++ l from rfl, evalOrd8_append]
  have h1 : evalOrd8 [k] = gen9Mat k := by
    simp only [evalOrd8, evalOrd8From, List.foldl_cons, List.foldl_nil, ← mulMat8_eq, Matrix.mul_one]
  rw [h1]

private lemma mulVec8_evalOrd8 (ord : List ℕ) (v : Vec8) :
    mulVec8 (evalOrd8 ord) v = ofV8 (applyV8 ord (toV8 v)) := by
  induction ord using List.reverseRecOn with
  | nil =>
    change mulVec8 (1 : Mat8) v = ofV8 (toV8 v)
    rw [← mulVec8_eq, Matrix.one_mulVec]
    exact (ofV8_toV8 v).symm
  | append_singleton xs k ih =>
    have hev : evalOrd8 (xs ++ [k]) = mulMat8 (gen9Mat k) (evalOrd8 xs) := by
      simp [evalOrd8, evalOrd8From, List.foldl_append]
    rw [hev, mulVec8_mulMat8, ih, ← stepV8_toV8 k _, toV8_ofV8]
    simp [applyV8, List.foldl_append]

private def iterApply (ord : List ℕ) : ℕ → V8 → V8
  | 0, u => u
  | n + 1, u => iterApply ord n (applyV8 ord u)

private lemma mulVec8_pow_evalOrd8 (ord : List ℕ) (n : ℕ) (v : Vec8) :
    mulVec8 (evalOrd8 ord ^ n) v = ofV8 (iterApply ord n (toV8 v)) := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero, ← mulVec8_eq, Matrix.one_mulVec]
    exact (ofV8_toV8 v).symm
  | succ n ih =>
    rw [pow_succ, ← mulVec8_eq, ← Matrix.mulVec_mulVec, mulVec8_eq, mulVec8_eq, ih,
      mulVec8_evalOrd8, toV8_ofV8]
    rfl

private lemma mulVec8_e8_col (M : Mat8) (i j : Fin 8) :
    mulVec8 M (e8 j) i = M i j := by
  fin_cases j <;> simp [mulVec8, e8]

private lemma pow_evalOrd8_eq_one_iff (ord : List ℕ) (n : ℕ) :
    evalOrd8 ord ^ n = 1 ↔ (List.finRange 8).all (fun j =>
      decide (iterApply ord n (eV8 j) = eV8 j)) = true := by
  constructor
  · intro h
    rw [List.all_eq_true]; intro j _; rw [decide_eq_true_eq]
    have hj := mulVec8_pow_evalOrd8 ord n (e8 j)
    rw [h, ← mulVec8_eq, Matrix.one_mulVec] at hj
    have h2 : toV8 (e8 j) = toV8 (ofV8 (iterApply ord n (eV8 j))) := congrArg toV8 hj
    rw [toV8_ofV8] at h2
    exact h2.symm
  · intro h
    rw [List.all_eq_true] at h
    ext i j
    have hj := of_decide_eq_true (h j (List.mem_finRange j))
    have hm := congrFun (mulVec8_pow_evalOrd8 ord n (e8 j)) i
    have hev : toV8 (e8 j) = eV8 j := rfl
    rw [hev, hj] at hm
    rw [mulVec8_e8_col] at hm
    have ho : ofV8 (eV8 j) i = e8 j i := congrFun (ofV8_toV8 (e8 j)) i
    rw [ho] at hm
    simpa [e8, Matrix.one_apply] using hm

private def iter9 (u : V8) : List V8 :=
  let u1 := applyV8 ringOrd u
  let u2 := applyV8 ringOrd u1
  let u3 := applyV8 ringOrd u2
  let u4 := applyV8 ringOrd u3
  let u5 := applyV8 ringOrd u4
  let u6 := applyV8 ringOrd u5
  let u7 := applyV8 ringOrd u6
  let u8 := applyV8 ringOrd u7
  [u, u1, u2, u3, u4, u5, u6, u7, u8]

private def leV8 (a b : V8) : Bool :=
  if a.x0 ≠ b.x0 then decide (a.x0 < b.x0)
  else if a.x1 ≠ b.x1 then decide (a.x1 < b.x1)
  else if a.x2 ≠ b.x2 then decide (a.x2 < b.x2)
  else if a.x3 ≠ b.x3 then decide (a.x3 < b.x3)
  else if a.x4 ≠ b.x4 then decide (a.x4 < b.x4)
  else if a.x5 ≠ b.x5 then decide (a.x5 < b.x5)
  else if a.x6 ≠ b.x6 then decide (a.x6 < b.x6)
  else decide (a.x7 ≤ b.x7)

private def isCanonRingRep (u : V8) : Bool :=
  (iter9 u).all fun w => leV8 u w

private def rlV8 : List V8 := rl.map toV8
private def canonReps : List V8 := rlV8.filter isCanonRingRep

private lemma R9_pow_9_eq_1 : R9 ^ 9 = 1 ∧ R9 ^ 3 ≠ 1 := by
  refine ⟨(pow_evalOrd8_eq_one_iff ringOrd 9).mpr (by decide +kernel), ?_⟩
  intro h
  exact absurd ((pow_evalOrd8_eq_one_iff ringOrd 3).mp h) (by decide +kernel)

private lemma Wring_ord_30 :
    Wring ^ 30 = 1 ∧ Wring ^ 15 ≠ 1 ∧ Wring ^ 10 ≠ 1 ∧ Wring ^ 6 ≠ 1 := by
  have hwr : Wring = evalOrd8 (1 :: ringOrd) := by
    rw [Wring, R9, evalOrd8_cons]; rfl
  rw [hwr]
  refine ⟨(pow_evalOrd8_eq_one_iff (1 :: ringOrd) 30).mpr (by decide +kernel), ?_, ?_, ?_⟩
  · intro h; exact absurd ((pow_evalOrd8_eq_one_iff _ 15).mp h) (by decide)
  · intro h; exact absurd ((pow_evalOrd8_eq_one_iff _ 10).mp h) (by decide)
  · intro h; exact absurd ((pow_evalOrd8_eq_one_iff _ 6).mp h) (by decide)

private def hasOrd9V8 (w : List ℕ) : Bool :=
  (List.finRange 8).all (fun j => decide (iterApply w 9 (eV8 j) = eV8 j)) &&
  !((List.finRange 8).all (fun j => decide (iterApply w 3 (eV8 j) = eV8 j)))

private lemma c0_ord9 : (chunk0.all fun e => hasOrd9V8 (e.1.filter (· ≠ 1))) = true := by decide +kernel
private lemma c1_ord9 : (chunk1.all fun e => hasOrd9V8 (e.1.filter (· ≠ 1))) = true := by decide +kernel
private lemma c2_ord9 : (chunk2.all fun e => hasOrd9V8 (e.1.filter (· ≠ 1))) = true := by decide +kernel
private lemma c3_ord9 : (chunk3.all fun e => hasOrd9V8 (e.1.filter (· ≠ 1))) = true := by decide +kernel
private lemma c4_ord9 : (chunk4.all fun e => hasOrd9V8 (e.1.filter (· ≠ 1))) = true := by decide +kernel
private lemma c5_ord9 : (chunk5.all fun e => hasOrd9V8 (e.1.filter (· ≠ 1))) = true := by decide +kernel
private lemma c6_ord9 : (chunk6.all fun e => hasOrd9V8 (e.1.filter (· ≠ 1))) = true := by decide +kernel
private lemma c7_ord9 : (chunk7.all fun e => hasOrd9V8 (e.1.filter (· ≠ 1))) = true := by decide +kernel

private lemma all_256_without_s2_ord9 :
    ∀ e ∈ entries256,
      evalOrd8 (e.1.filter (· ≠ 1)) ^ 9 = 1 ∧ evalOrd8 (e.1.filter (· ≠ 1)) ^ 3 ≠ 1 := by
  have hall : (entries256.all fun e => hasOrd9V8 (e.1.filter (· ≠ 1))) = true := by
    have hcat : entries256 =
        chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 := rfl
    rw [hcat]
    simp only [List.all_append, c0_ord9, c1_ord9, c2_ord9, c3_ord9, c4_ord9, c5_ord9,
      c6_ord9, c7_ord9, Bool.and_self]
  intro e he
  have h1 := List.all_eq_true.mp hall e he
  simp only [hasOrd9V8, Bool.and_eq_true, Bool.not_eq_true'] at h1
  refine ⟨(pow_evalOrd8_eq_one_iff _ 9).mpr h1.1, ?_⟩
  intro h3
  have h3b := (pow_evalOrd8_eq_one_iff _ 3).mp h3
  rw [h3b] at h1
  exact absurd h1.2 (by decide)

private lemma rings_240_counts :
    canonReps.length = 28 ∧
    (canonReps.filter fun u => decide (iterApply ringOrd 3 u ≠ u)).length = 26 ∧
    (canonReps.filter fun u => decide (iterApply ringOrd 3 u = u)).length = 2 ∧
    (rlV8.filter fun u => decide (iterApply ringOrd 3 u ≠ u)).length = 234 ∧
    (rlV8.filter fun u => decide (iterApply ringOrd 3 u = u ∧ applyV8 ringOrd u ≠ u)).length = 6 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Main T1 theorem (`CRY-1506`, `CRY-1507`): `R9` has order `9`, `Wring = R9 * s_2` has order
    `30`, `R9` decomposes the `240` `E_8` roots into `26` rings of `9` (`234` roots) and `2` rings
    of `3` (`6` roots), and across all `256` Coxeter orders deleting `s_2` yields order `9`. -/
theorem ring_of_nine_times_flip :
    (R9 ^ 9 = 1 ∧ R9 ^ 3 ≠ 1) ∧
    (Wring ^ 30 = 1 ∧ Wring ^ 15 ≠ 1 ∧ Wring ^ 10 ≠ 1 ∧ Wring ^ 6 ≠ 1) ∧
    (canonReps.length = 28 ∧
     (canonReps.filter fun u => decide (iterApply ringOrd 3 u ≠ u)).length = 26 ∧
     (canonReps.filter fun u => decide (iterApply ringOrd 3 u = u)).length = 2 ∧
     (rl.filter fun v => decide (mulVec8 (R9 ^ 3) v ≠ v)).length = 234 ∧
     (rl.filter fun v => decide (mulVec8 (R9 ^ 3) v = v ∧ mulVec8 R9 v ≠ v)).length = 6) ∧
    (∀ e ∈ entries256,
      evalOrd8 (e.1.filter (· ≠ 1)) ^ 9 = 1 ∧ evalOrd8 (e.1.filter (· ≠ 1)) ^ 3 ≠ 1) := by
  have hR3 : ∀ v : Vec8, mulVec8 (R9 ^ 3) v = ofV8 (iterApply ringOrd 3 (toV8 v)) :=
    fun v => mulVec8_pow_evalOrd8 ringOrd 3 v
  refine ⟨R9_pow_9_eq_1, Wring_ord_30, ⟨rings_240_counts.1, rings_240_counts.2.1,
    rings_240_counts.2.2.1, ?_, ?_⟩, all_256_without_s2_ord9⟩
  · have h234 := rings_240_counts.2.2.2.1
    simp only [rlV8, List.filter_map, List.length_map] at h234
    have hfil : (rl.filter fun v => decide (mulVec8 (R9 ^ 3) v ≠ v)) =
        (rl.filter fun v => decide (iterApply ringOrd 3 (toV8 v) ≠ toV8 v)) :=
      List.filter_congr fun v _ => by
        rw [hR3 v]
        simp only [ne_eq, ofV8_eq_iff]
    rw [hfil]; exact h234
  · have h6 := rings_240_counts.2.2.2.2
    simp only [rlV8, List.filter_map, List.length_map] at h6
    have hfil : (rl.filter fun v => decide (mulVec8 (R9 ^ 3) v = v ∧ mulVec8 R9 v ≠ v)) =
        (rl.filter fun v => decide (iterApply ringOrd 3 (toV8 v) = toV8 v ∧
          applyV8 ringOrd (toV8 v) ≠ toV8 v)) :=
      List.filter_congr fun v _ => by
        rw [hR3 v, R9, mulVec8_evalOrd8]
        simp only [ne_eq, ofV8_eq_iff]
    rw [hfil]; exact h6

end Physics.Tick.RingOfNineTimesAFlip
