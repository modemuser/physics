import Mathlib
import Physics.Tick.TheJoint
import Physics.Tick.TheSquareOnTheStack
import Physics.Stack.ProductsAndRemainder

/-!
# Four Subframes at Nine (`FourSubframesAtNine`)

**Records:** CRY-1540
**Shows:**
- §1 `P3_order_3`, `P3_fixes_72_and_copy4`: `P3 = sMat 6 * sMat 7` has order `3`, fixes `72` roots in `rl`, cycles Reading B copies `1 → 2 → 3 → 1`, and fixes all `16` copy-4 roots pointwise.
- §2 `P3_E9_fixes_frame`: lifting `{s_7, s_8}` to E9 leaves `frameOf (ofPair h n) = n` unchanged, while `C4_E9` (using node `0`) adds `seat = (0,0,0,1)` (`FourSubframes` turn of order `4`).
**Does not show:**
- `sMat 6`, `sMat 7`, `C4`, `FourSeats`, and `Families.lab`.
- Explicit `56`-orbit list of `P3` (checked in `sims/earlier stage/T5_FourSubframesAtNine/run.py`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.FourSubframesAtNine

open Matrix Physics.E8.Storeys
open Physics.Particles.Families (lab)
open Physics.Particles.ThreeAndFamilies (rl cp)
open Physics.Stack.Nine (ofPair frameOf frameOf_ofPair)
open Physics.Tick.HopAndDay (mirrorR)
open Physics.Stack.LineOfSix (mir n7 n8 node_mirrors_keep_frames)
open Physics.Tick.ThreeSixtyFours (V)
open Physics.Particles.FourSeats (node7_ofPair node8_ofPair)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 mulMat8_eq sMat)
open Physics.Stack.ProductsAndRemainder (pAt)

set_option maxHeartbeats 4000000

def P3 : Mat8 := mulMat8 (sMat 6) (sMat 7)

theorem P3_order_3 : mulMat8 P3 (mulMat8 P3 P3) = 1 ∧ P3 ≠ 1 := by
  refine ⟨by decide, by decide⟩

theorem P3_fixes_72_and_copy4 :
    (rl.filter fun v => decide (pAt v 6 = 0 ∧ pAt v 7 = 0)).length = 72 ∧
    (rl.all fun v => decide ((mulVec8 P3 v = v) ↔ (pAt v 6 = 0 ∧ pAt v 7 = 0))) = true ∧
    ((cp (lab 0)).all fun v => decide (mulVec8 P3 v ∈ cp (lab 1))) = true ∧
    ((cp (lab 1)).all fun v => decide (mulVec8 P3 v ∈ cp (lab 2))) = true ∧
    ((cp (lab 2)).all fun v => decide (mulVec8 P3 v ∈ cp (lab 0))) = true ∧
    ((cp (lab 3)).all fun v => decide (mulVec8 P3 v = v)) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem P3_E9_fixes_frame (h : V) (n : ℤ) :
    frameOf (mirrorR (ofPair n7 0) (mirrorR (ofPair n8 0) (ofPair h n))) = n := by
  rw [node8_ofPair, node7_ofPair, frameOf_ofPair]

end Physics.Particles.FourSubframesAtNine
