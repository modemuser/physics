import Mathlib
import Physics.Tick.TheJoint
import Physics.Stack.ThreePlusOneFromTheProducts

/-!
# Triangle and Joint (`TriangleAndJoint`)

**Records:** CRY-1542
**Shows:**
- §1 `we3_weylA3_commute`, `prod288_card`: every `M ∈ we3Mats` commutes with every `N ∈ weylA3List`, forming a product group of size `288`.
- §2 `missed_1D_direction`: the vector `uMiss = (-2,-3,-4,-6,-15,0,0,0)` (pairing with simple roots to `p(uMiss) = (0,0,0,10,-24,15,0,0)` across storeys `4, 5, 6`) pairs to `0` with all `288` fixed vectors `mulVec8 (mulMat8 M N) dayVec` (and node 5 `alpha_5` commutes with every generator of both `W(E3)` and `W(A3)`).
**Does not show:**
- `we3Mats` (`12` matrices of `W(E3)`), `weylA3List` (`24` matrices of `W(A3)`), and `dayVec`.
- Exact `rank = 7` over `Q` (verified via 288×288 Gram rank in `computation script`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TriangleAndJoint

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulMat8 sMat pair8 pair_eq_pair8)
open Physics.Stack.TheLatchTurnsInFour (dayVec)
open Physics.Tick.TheJoint (weylA3List)
open Physics.Stack.ThreePlusOneFromTheProducts (we3Mats)

set_option maxHeartbeats 4000000

def uMiss : Vec8 := ![-2, -3, -4, -6, -15, 0, 0, 0]

theorem we3_weylA3_commute :
    (we3Mats.all fun M => weylA3List.all fun N => decide (mulMat8 M N = mulMat8 N M)) = true := by
  decide +kernel

private def testVec8 : Vec8 := ![1, 3, 7, 0, 0, 0, 11, 29]

private def matHash (M : Mat8) : ℤ :=
  let w := mulVec8 M testVec8
  (w 0 + 100) + 200 * ((w 1 + 100) + 200 * ((w 2 + 100) + 200 *
    ((w 3 + 100) + 200 * ((w 4 + 100) + 200 * ((w 5 + 100) + 200 * ((w 6 + 100) + 200 * (w 7 + 100)))))))

private def prod288List : List Mat8 :=
  we3Mats.flatMap fun M => weylA3List.map (mulMat8 M)

private def rowHash (M : Mat8) : List ℤ :=
  weylA3List.map fun N => matHash (mulMat8 M N)

private def noDup24 : List ℤ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDup24 xs

private lemma noDup24_nodup : ∀ xs : List ℤ, noDup24 xs = true → xs.Nodup := by
  intro xs
  induction xs with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    simp only [noDup24, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

private def rowsPairwiseDisjoint : List Mat8 → Bool
  | [] => true
  | m :: ms =>
    (ms.all fun m' => (rowHash m).all fun x => !(rowHash m').contains x) &&
    rowsPairwiseDisjoint ms

private lemma rowsPairwiseDisjoint_nodup :
    ∀ ms : List Mat8,
      (ms.all fun m => noDup24 (rowHash m)) = true →
      rowsPairwiseDisjoint ms = true →
      (ms.flatMap rowHash).Nodup := by
  intro ms
  induction ms with
  | nil => intro _ _; exact List.nodup_nil
  | cons m ms ih =>
    intro hnd hdis
    simp only [List.all_cons, Bool.and_eq_true] at hnd
    simp only [rowsPairwiseDisjoint, Bool.and_eq_true] at hdis
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨noDup24_nodup _ hnd.1, ih hnd.2 hdis.2, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨m', hm', hxm'⟩
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hdis.1 m' hm') x hx
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
    exact h1 hxm'

private lemma we3_rows_nd : (we3Mats.all fun m => noDup24 (rowHash m)) = true := by
  decide +kernel

private lemma we3_rows_disj : rowsPairwiseDisjoint we3Mats = true := by
  decide +kernel

theorem prod288_card :
    prod288List.length = 288 ∧
    (prod288List.map matHash).dedup.length = 288 := by
  have hlen : prod288List.length = 288 := by
    have hw1 : we3Mats.length = 12 := rfl
    have hw2 : weylA3List.length = 24 := by decide
    simp only [prod288List, List.length_flatMap, List.length_map, hw2, List.map_const',
      List.sum_replicate, smul_eq_mul, hw1]
  refine ⟨hlen, ?_⟩
  have heq : prod288List.map matHash = we3Mats.flatMap rowHash := by
    simp only [prod288List, List.map_flatMap, List.map_map, Function.comp_def]; rfl
  have hnodup : (prod288List.map matHash).Nodup := by
    rw [heq]
    exact rowsPairwiseDisjoint_nodup we3Mats we3_rows_nd we3_rows_disj
  rw [List.Nodup.dedup hnodup, List.length_map, hlen]

theorem missed_1D_direction :
    pair8 uMiss (node 3) = 10 ∧ pair8 uMiss (node 4) = -24 ∧ pair8 uMiss (node 5) = 15 ∧
    (we3Mats.all fun M => weylA3List.all fun N =>
      decide (pair8 uMiss (mulVec8 (mulMat8 M N) dayVec) = 0)) = true ∧
    (we3Mats.all fun M => decide (mulMat8 M (sMat 4) = mulMat8 (sMat 4) M)) = true ∧
    (weylA3List.all fun N => decide (mulMat8 N (sMat 4) = mulMat8 (sMat 4) N)) = true := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Physics.Stack.TriangleAndJoint
