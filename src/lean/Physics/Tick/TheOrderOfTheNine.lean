import Mathlib
import Physics.Tick.TheSquareOfTheCopies
import Physics.Tick.TheJoint
import Physics.Tick.WhichTurnOfFour
import Physics.Tick.TheTickIsTheSquareTimesTheRest

/-!
# The Order of the Nine (`TheOrderOfTheNine`)

**Records:** CRY-1526
**Shows:**
- §1 `all256_a3_projections`, `all256_a3_proj_counts`: across all `256` acyclic orientations in `entries256`, `(pair b_m (node 6), pair b_m (node 7), pair b_m (-theta))` takes only `4` values (`64` each): `(-1,-1,-1)`, `(3,-1,-1)`, `(-3,2,-1)`, `(1,2,-1)` (always `-1` on `-theta`).
- §2 `all256_fixedC4_gram_counts`: with fixed standard `C4` and varying `b_m`, the Gram rows across `entries256` split as `[30,24,22,24]` (`128`), `[30,21,28,21]` (`64`), and `[30,25,20,25]` (`64`).
- §3 `all256_ownC3_gram_circulant`: when each of the `256` orientations pairs `b_m` with its own induced factor `inducedC3 e.1` from S5, **all `256/256`** give `[30, 24, 22, 24]` (rank `4`).
**Does not show:**
- `C4`, `entries256`, `weylA3List`, and `inducedC3` from S1, S3, S5.
- Explicit conjugation matrices `w ∈ W(A3)` carrying each of the 4 projections to `(-1,-1,-1)` (computed in `sims/earlier stage/S6_TheOrderOfTheNine/run.py`).
**Rests on:** NineReflectionsOrder
-/

namespace Physics.Tick.TheOrderOfTheNine

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Tick.TickIsThreeClocks (theta)
open Physics.Tick.NoFamilySafeTickFrame
  (chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7 entries256)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulMat8 pair8 pair_eq_pair8)
open Physics.Tick.TheSquareOfTheCopies (C4)
open Physics.Tick.TheTickIsTheSquareTimesTheRest (inducedC3)

set_option maxHeartbeats 4000000

/-! ## §1 Only 4 `A3` projections of `b_m` across all `256` orientations -/

def a3Proj (v : Vec8) : ℤ × ℤ × ℤ :=
  (pair8 v (node 6), pair8 v (node 7), pair8 v (-theta))

def canonicalB (v : Vec8) : Vec8 :=
  if pair8 v (-theta) = 1 then -v else v

def gramRowOf (M : Mat8) (b0 : Vec8) : List ℤ :=
  let M2 := mulMat8 M M
  let M3 := mulMat8 M2 M
  [pair8 b0 b0, pair8 b0 (mulVec8 M3 b0), pair8 b0 (mulVec8 M2 b0), pair8 b0 (mulVec8 M b0)]

private def pA : ℤ × ℤ × ℤ := (-1, -1, -1)
private def pB : ℤ × ℤ × ℤ := (3, -1, -1)
private def pC : ℤ × ℤ × ℤ := (-3, 2, -1)
private def pD : ℤ × ℤ × ℤ := (1, 2, -1)

private def isProjIn4 (e : List ℕ × Vec8) : Bool :=
  let p := a3Proj (canonicalB e.2)
  decide (p = pA ∨ p = pB ∨ p = pC ∨ p = pD)

private def g24 : List ℤ := [30, 24, 22, 24]
private def g21 : List ℤ := [30, 21, 28, 21]
private def g25 : List ℤ := [30, 25, 20, 25]

private def entryOK (e : List ℕ × Vec8) : Bool :=
  isProjIn4 e &&
  decide (gramRowOf (inducedC3 e.1) e.2 = g24)

private lemma c0_ok : (chunk0.all entryOK) = true := by decide +kernel
private lemma c1_ok : (chunk1.all entryOK) = true := by decide +kernel
private lemma c2_ok : (chunk2.all entryOK) = true := by decide +kernel
private lemma c3_ok : (chunk3.all entryOK) = true := by decide +kernel
private lemma c4_ok : (chunk4.all entryOK) = true := by decide +kernel
private lemma c5_ok : (chunk5.all entryOK) = true := by decide +kernel
private lemma c6_ok : (chunk6.all entryOK) = true := by decide +kernel
private lemma c7_ok : (chunk7.all entryOK) = true := by decide +kernel

private def countChunks (p : List ℕ × Vec8 → Bool) : ℕ :=
  (chunk0.filter p).length + (chunk1.filter p).length +
  (chunk2.filter p).length + (chunk3.filter p).length +
  (chunk4.filter p).length + (chunk5.filter p).length +
  (chunk6.filter p).length + (chunk7.filter p).length

private lemma proj_counts_chunks :
    countChunks (fun e => decide (a3Proj (canonicalB e.2) = pA)) = 64 ∧
    countChunks (fun e => decide (a3Proj (canonicalB e.2) = pB)) = 64 ∧
    countChunks (fun e => decide (a3Proj (canonicalB e.2) = pC)) = 64 ∧
    countChunks (fun e => decide (a3Proj (canonicalB e.2) = pD)) = 64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma fixedC4_gram_chunks :
    countChunks (fun e => decide (gramRowOf C4 e.2 = g24)) = 128 ∧
    countChunks (fun e => decide (gramRowOf C4 e.2 = g21)) = 64 ∧
    countChunks (fun e => decide (gramRowOf C4 e.2 = g25)) = 64 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem all256_a3_projections (e : List ℕ × Vec8) (he : e ∈ entries256) :
    let p := a3Proj (canonicalB e.2)
    p = (-1, -1, -1) ∨ p = (3, -1, -1) ∨ p = (-3, 2, -1) ∨ p = (1, 2, -1) := by
  have hok : entryOK e = true := by
    simp only [entries256, List.mem_append] at he
    rcases he with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact List.all_eq_true.mp c0_ok e h0
    · exact List.all_eq_true.mp c1_ok e h1
    · exact List.all_eq_true.mp c2_ok e h2
    · exact List.all_eq_true.mp c3_ok e h3
    · exact List.all_eq_true.mp c4_ok e h4
    · exact List.all_eq_true.mp c5_ok e h5
    · exact List.all_eq_true.mp c6_ok e h6
    · exact List.all_eq_true.mp c7_ok e h7
  simp only [entryOK, isProjIn4, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1

theorem all256_a3_proj_counts :
    (entries256.filter fun e => decide (a3Proj (canonicalB e.2) = (-1, -1, -1))).length = 64 ∧
    (entries256.filter fun e => decide (a3Proj (canonicalB e.2) = (3, -1, -1))).length = 64 ∧
    (entries256.filter fun e => decide (a3Proj (canonicalB e.2) = (-3, 2, -1))).length = 64 ∧
    (entries256.filter fun e => decide (a3Proj (canonicalB e.2) = (1, 2, -1))).length = 64 := by
  simp only [entries256, List.filter_append, List.length_append]
  exact proj_counts_chunks

theorem all256_fixedC4_gram_counts :
    (entries256.filter fun e => decide (gramRowOf C4 e.2 = [30, 24, 22, 24])).length = 128 ∧
    (entries256.filter fun e => decide (gramRowOf C4 e.2 = [30, 21, 28, 21])).length = 64 ∧
    (entries256.filter fun e => decide (gramRowOf C4 e.2 = [30, 25, 20, 25])).length = 64 := by
  simp only [entries256, List.filter_append, List.length_append]
  exact fixedC4_gram_chunks

theorem all256_ownC3_gram_circulant (e : List ℕ × Vec8) (he : e ∈ entries256) :
    gramRowOf (inducedC3 e.1) e.2 = [30, 24, 22, 24] := by
  have hok : entryOK e = true := by
    simp only [entries256, List.mem_append] at he
    rcases he with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact List.all_eq_true.mp c0_ok e h0
    · exact List.all_eq_true.mp c1_ok e h1
    · exact List.all_eq_true.mp c2_ok e h2
    · exact List.all_eq_true.mp c3_ok e h3
    · exact List.all_eq_true.mp c4_ok e h4
    · exact List.all_eq_true.mp c5_ok e h5
    · exact List.all_eq_true.mp c6_ok e h6
    · exact List.all_eq_true.mp c7_ok e h7
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.2

end Physics.Tick.TheOrderOfTheNine
