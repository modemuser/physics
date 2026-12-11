import Mathlib
import Physics.Stack.ProductsAndRemainder

/-!
# One Plus One (`OnePlusOne`)

**Records:** CRY-1536
**Shows:**
- §1 `e1_gram_and_det`: `{dayVec, sMat 0 *ᵥ dayVec}` has Gram `[[30, 26], [26, 30]]` with `det = 224`.
- §2 `e1_counts`: across the `240` roots (`rl`), `p_1` takes `5` values (`126` fixed by `sMat 0`, `57` size-2 orbits), `R_1 = F + p_1` takes `13` values, and `(F(v), F(sMat 0 *ᵥ v))` takes `37` distinct frames.
**Does not show:**
- Bourbaki node 1 (`node 0`), `dayVec = (3,6,8,15,10,6,3,1)`, and `sMat 0`.
- Explicit `256`-order sweep (`|c_1| = 2` is already proved in `ProductsAndRemainder.all256_c1_c2_c3`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.OnePlusOne

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 mulVec8 mulVec8_eq sMat pair8 pair_eq_pair8)
open Physics.Stack.TheLatchTurnsInFour (dayVec)
open Physics.Stack.ProductsAndRemainder (pAt FAt pAt_eq_pair FAt_eq_daySum)

set_option maxHeartbeats 4000000

def e1GramExpected : Matrix (Fin 2) (Fin 2) ℤ := !![30, 26; 26, 30]

theorem e1_gram_and_det :
    let v0 := dayVec
    let v1 := mulVec8 (sMat 0) dayVec
    pair8 v0 v0 = 30 ∧ pair8 v0 v1 = 26 ∧ pair8 v1 v1 = 30 ∧
    e1GramExpected.det = 224 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [Matrix.det_fin_two]; decide

private def e1FrameKey (v : Vec8) : ℤ :=
  (FAt v + 32) + 64 * (FAt v + 2 * pAt v 0 + 32)

theorem e1_counts :
    (rl.map fun v => pAt v 0).dedup.length = 5 ∧
    (rl.filter fun v => decide (pAt v 0 = 0)).length = 126 ∧
    (rl.map fun v => FAt v + pAt v 0).dedup.length = 13 ∧
    (rl.map e1FrameKey).dedup.length = 37 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Physics.Stack.OnePlusOne
