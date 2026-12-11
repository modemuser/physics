import Mathlib
import Physics.Stack.TheLatchTurnsInFour
import Physics.Stack.ProductsAndRemainder

/-!
# Two Plus One (`TwoPlusOne`)

**Records:** CRY-1537
**Shows:**
- §1 `latch_reconciles_R2_p1_p2`: for every `v : Vec8`, the latch fixed-vector sum `F(v) + F(s_1 v) + F(s_1 s_2 v) + F(s_2 v)` equals `4 * F(v) + 4 * p_1(v) + 6 * p_2(v) = 4 * R_2(v)` (`2 * R_2` equals earlier stage `L2/L3` `tA`).
- §2 `e2_counts`: across `rl`, `(p_1, p_2)` takes `13` values, `2 * R_2` takes `23` values, and earlier stage's `distinct_Axy_count` gives `91` distinct frames (`rank 3`).
**Does not show:**
- Bourbaki `E2` (`{node 0, node 1}`), `dayVec`, and `TheLatchTurnsInFour`.
- Reading B / Reading A label interpretations of `(p_1, p_2, R_2)`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TwoPlusOne

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 sMat mulVec8_eq)
open Physics.Stack.TheLatchTurnsInFour (dayVec daySum daySum_eq_pair_dayVec distinct_Axy_count)
open Physics.Stack.ProductsAndRemainder (pAt pAt_eq_pair FAt FAt_eq_daySum daySum_sMat_eq)

set_option maxHeartbeats 4000000

theorem latch_reconciles_R2_p1_p2 (v : Vec8) :
    let f0 := FAt v
    let f1 := f0 + 2 * pAt v 0
    let f2 := f0 + 2 * pAt v 0 + 3 * pAt v 1
    let f3 := f0 + 3 * pAt v 1
    f0 + f1 + f2 + f3 = 2 * (2 * FAt v + 2 * pAt v 0 + 3 * pAt v 1) ∧
    (f1 - f0 = 2 * pAt v 0 ∧ f3 - f0 = 3 * pAt v 1) := by
  refine ⟨by ring, by ring, by ring⟩

private def p12Key (v : Vec8) : ℤ := (pAt v 0 + 4) + 10 * (pAt v 1 + 4)

theorem e2_counts :
    (rl.map p12Key).dedup.length = 13 ∧
    (rl.map fun v => 2 * FAt v + 2 * pAt v 0 + 3 * pAt v 1).dedup.length = 23 ∧
    (rl.map Physics.Stack.TheLatchTurnsInFour.keyAxy).eraseDup.length = 91 := by
  exact ⟨by decide +kernel, by decide +kernel, distinct_Axy_count⟩

end Physics.Stack.TwoPlusOne
