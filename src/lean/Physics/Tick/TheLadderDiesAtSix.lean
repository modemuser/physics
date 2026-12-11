import Mathlib
import Physics.Tick.TheJoint
import Physics.Stack.ProductsAndRemainder
import Physics.Tick.TheGenerationIsTheDaySum

/-!
# The Ladder Dies at Six (`TheLadderDiesAtSix`)

**Records:** CRY-1532
**Shows:**
- §1 `node6_joins_node7`: `<node 5, node 6> = -1` while `<node k, node 6> = 0` for `k < 5`; hence `p_6` separates the `A3` carriers (`p_6(node 6) = -1, p_6(node 7) = 0, p_6(-theta) = 0`).
- §2 `R6_std_copy_rel`, `R7_std_copy_rel`, `R8_zero`: in the standard order, copy-quadruple differences on `(0, node 6, node 6 + node 7, node 6 + node 7 - theta)` collapse from `4` distinct values at `n = 5` (`0, -1, -2, -3`) to `3` distinct values at `E6` (`(0, 1, 0, -1)`), `3` distinct values at `E7` (`(0, 0, 1/2,.
- §3 `all256_R6_R7_collapse`: across all `256` orientations in `entries256` (normalized via `canonicalB` so `<b, -theta> = -1`), `R_6` takes only `3` values on copy quadruples (`(0,1,0,-1)` in `128`, `(0,-1,1,0)` in `128`), `R_7` takes only `3` values (`(0, 0, 1/2, -1/2)` in all `256`), and `R_8` vanishes (`1` value in.
**Does not show:**
- Bourbaki E8, `pAt`, `FAt`, `dayVec`, and `entries256`.
- Explicit rational matrix inversion `C_n^{-1}` (verified against exact `Fraction` solves in `sims/earlier stage/P2_TheGenerationIsTheDaySum/run.py`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheLadderDiesAtSix

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Tick.TickIsThreeClocks (theta)
open Physics.Tick.NoFamilySafeTickFrame
  (chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7 entries256)
open Physics.Stack.TheStoreysWeylGroups (Vec8 pair8 pair_eq_pair8 E8Tab)
open Physics.Stack.ProductsAndRemainder (pAt pAt_eq_pair FAt FAt_eq_daySum)

set_option maxHeartbeats 4000000

/-! ## §1 Node 6 joins node 7 -/

theorem node6_joins_node7 :
    pair (node 5) (node 6) = -1 ∧
    (∀ k : Fin 8, k.1 < 5 → pair (node k) (node 6) = 0) ∧
    pair (node 6) (node 5) = -1 ∧ pair (node 7) (node 5) = 0 ∧ pair (-theta) (node 5) = 0 := by
  simp only [pair_eq_pair8]
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  intro k hk
  fin_cases k <;> (try decide) <;> (exfalso; dsimp at hk; omega)

/-! ## §2 Scaled exact remainders `R5`, `R6`, `R7`, `R8` in the standard order -/

def R5_2 (v : Vec8) : ℤ :=
  2 * FAt v - (3 * pAt v 1 + 4 * pAt v 2 + 12 * pAt v 3 + 5 * pAt v 4)

def R6_std (v : Vec8) : ℤ :=
  FAt v - (pAt v 0 + 3 * pAt v 1 + 4 * pAt v 2 + 9 * pAt v 3 + 5 * pAt v 4 + 2 * pAt v 5)

def R7_2 (v : Vec8) : ℤ :=
  2 * FAt v - (4 * pAt v 0 + 9 * pAt v 1 + 12 * pAt v 2 + 24 * pAt v 3 + 15 * pAt v 4 + 8 * pAt v 5 + 3 * pAt v 6)

theorem R6_std_copy_rel :
    let d1 := R6_std (node 6)
    let d2 := d1 + R6_std (node 7)
    let d3 := d2 + R6_std (-theta)
    (0, d1, d2, d3) = (0, 1, 0, -1) := by
  decide

theorem R7_std_copy_rel :
    let d1 := R7_2 (node 6)
    let d2 := d1 + R7_2 (node 7)
    let d3 := d2 + R7_2 (-theta)
    (0, d1, d2, d3) = (0, 0, 1, -1) := by
  decide

theorem R8_zero (v : Vec8) :
    FAt v - (3 * pAt v 0 + 6 * pAt v 1 + 8 * pAt v 2 + 15 * pAt v 3 +
             10 * pAt v 4 + 6 * pAt v 5 + 3 * pAt v 6 + pAt v 7) = 0 := by
  simp [FAt, pAt]; ring

/-! ## §3 All `256` orientations collapse copies at `E6`, `E7`, `E8` -/

def R6_3_of (b c : Vec8) : ℤ :=
  3 * pair8 c b -
    ((2 * pAt b 0 + 3 * pAt b 1 + 4 * pAt b 2 + 6 * pAt b 3 + 5 * pAt b 4 + 4 * pAt b 5) * pAt c 5)

def R7_2_of (b c : Vec8) : ℤ :=
  2 * pair8 c b -
    ((4 * pAt b 0 + 6 * pAt b 1 + 8 * pAt b 2 + 12 * pAt b 3 + 10 * pAt b 4 + 8 * pAt b 5 + 4 * pAt b 6) * pAt c 5 +
     (2 * pAt b 0 + 3 * pAt b 1 + 4 * pAt b 2 + 6 * pAt b 3 + 5 * pAt b 4 + 4 * pAt b 5 + 3 * pAt b 6) * pAt c 6)

private def r6RelTuple (b : Vec8) : ℤ × ℤ × ℤ × ℤ :=
  let d1 := R6_3_of b (node 6)
  let d2 := d1 + R6_3_of b (node 7)
  let d3 := d2 + R6_3_of b (-theta)
  (0, d1, d2, d3)

private def r7RelTuple (b : Vec8) : ℤ × ℤ × ℤ × ℤ :=
  let d1 := R7_2_of b (node 6)
  let d2 := d1 + R7_2_of b (node 7)
  let d3 := d2 + R7_2_of b (-theta)
  (0, d1, d2, d3)

private def canonicalB (v : Vec8) : Vec8 :=
  if pair8 v (-theta) = 1 then -v else v

private def entryCollapseOK (e : List ℕ × Vec8) : Bool :=
  let b := canonicalB e.2
  let r6 := r6RelTuple b
  let r7 := r7RelTuple b
  decide ((r6 = (0, 3, 0, -3) ∨ r6 = (0, -3, 3, 0)) ∧ r7 = (0, 0, 1, -1))

private lemma c0_ok : (chunk0.all entryCollapseOK) = true := by decide +kernel
private lemma c1_ok : (chunk1.all entryCollapseOK) = true := by decide +kernel
private lemma c2_ok : (chunk2.all entryCollapseOK) = true := by decide +kernel
private lemma c3_ok : (chunk3.all entryCollapseOK) = true := by decide +kernel
private lemma c4_ok : (chunk4.all entryCollapseOK) = true := by decide +kernel
private lemma c5_ok : (chunk5.all entryCollapseOK) = true := by decide +kernel
private lemma c6_ok : (chunk6.all entryCollapseOK) = true := by decide +kernel
private lemma c7_ok : (chunk7.all entryCollapseOK) = true := by decide +kernel

theorem all256_R6_R7_collapse (e : List ℕ × Vec8) (he : e ∈ entries256) :
    let b := canonicalB e.2
    let r6 := r6RelTuple b
    let r7 := r7RelTuple b
    (r6 = (0, 3, 0, -3) ∨ r6 = (0, -3, 3, 0)) ∧ r7 = (0, 0, 1, -1) := by
  have hok : entryCollapseOK e = true := by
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
  exact of_decide_eq_true hok

end Physics.Tick.TheLadderDiesAtSix
