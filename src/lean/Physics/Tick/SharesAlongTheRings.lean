import Mathlib
import Physics.Tick.TheTickIsTheSquareTimesTheRest

/-!
# Shares Moved by s_2 Along the Rings of Nine (`SharesAlongTheRings`)

**Records:** CRY-1618
**Shows:**
- Proves the main results (gen9Mat_eight, toV8_ofV8, ofV8_toV8, stepV8_toV8, mulVec8_mulMat8, mulVec8_evalOrd8, sMat1_moved_iff, shares_along_the_rings) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.SharesAlongTheRings

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq sMat E8Tab)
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
      ext i; fin_cases i <;> simp [ofV8, stepV8, toV8, mulVec8, sThetaMat8, Fin.sum_univ_eight] <;> ring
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

private def isRing3 (u : V8) : Bool :=
  decide (applyV8 (ringOrd ++ ringOrd ++ ringOrd) u = u)

private def movedCount9 (u : V8) : ℕ :=
  ((iter9 u).filter fun w => decide (stepV8 1 w ≠ w)).length

private def movedCount3 (u : V8) : ℕ :=
  let u1 := applyV8 ringOrd u
  let u2 := applyV8 ringOrd u1
  ([u, u1, u2].filter fun w => decide (stepV8 1 w ≠ w)).length

private def rlV8 : List V8 := rl.map toV8
private def canonReps : List V8 := rlV8.filter isCanonRingRep
private def reps9 : List V8 := canonReps.filter fun u => !isRing3 u
private def reps3 : List V8 := canonReps.filter isRing3

lemma sMat1_moved_iff (v : Vec8) :
    mulVec8 (sMat 1) v ≠ v ↔ stepV8 1 (toV8 v) ≠ toV8 v := by
  have hs : mulVec8 (sMat 1) v = ofV8 (stepV8 1 (toV8 v)) := (stepV8_toV8 1 v).symm
  rw [hs]
  exact ⟨fun h hm => h (by rw [hm, ofV8_toV8]),
    fun h hm => h (by have := congrArg toV8 hm; rwa [toV8_ofV8] at this)⟩

/-- Main T3 theorem (`CRY-1506`, `CRY-1507`): along the `26` rings of `9` of `R9`, the numbers
    of `s_2`-moved roots per ring are `{2: 6, 4: 10, 6: 8, 7: 2}` (`0` rings for any other
    moved-count in `0..9`), and both rings of `3` have `0` moved roots. Also proves `s_2`
    moves `w` iff `2 * w.x1 - w.x3 ≠ 0`, linking `stepV8 1` to `sMat 1 *ᵥ v ≠ v`. -/
theorem shares_along_the_rings :
    reps9.length = 26 ∧ reps3.length = 2 ∧
    (reps9.filter fun u => movedCount9 u == 2).length = 6 ∧
    (reps9.filter fun u => movedCount9 u == 4).length = 10 ∧
    (reps9.filter fun u => movedCount9 u == 6).length = 8 ∧
    (reps9.filter fun u => movedCount9 u == 7).length = 2 ∧
    (reps9.all fun u => decide (movedCount9 u ∈ ([2, 4, 6, 7] : List ℕ))) = true ∧
    (reps3.all fun u => movedCount3 u == 0) = true ∧
    (∀ v : Vec8, mulVec8 (sMat 1) v ≠ v ↔ stepV8 1 (toV8 v) ≠ toV8 v) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, sMat1_moved_iff⟩

end Physics.Tick.SharesAlongTheRings
