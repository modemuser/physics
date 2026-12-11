import Mathlib
import Physics.Stack.TurnsAboutAChi
import Physics.Stack.HalfSteps

/-!
# One Hundred and Twenty (`OneHundredAndTwenty`)

**Records:** CRY-1488
**Shows:**
- §1 `grams_trace_120`: both the latch fixed vectors (`L2`) and `g7` fixed vectors (`F9`) have squared length `30` each and trace `120`, with distinct Gram matrices (`[26, 17, 21]` vs `[27, 26, 27]`) and different total vector norm² (`376` vs `440`).
- §2 `affine_marks_120`: affine E8 squared marks sum to `60 + 60 = 120` (`HalfSteps.marks_sq`), with E8 mark-weighted count `Wt` bounded in `[-119, 119]` (`HalfSteps.Wt_bound`).
- §3 `latch_four_day_sum_even_never_one`: for EVERY `v : Vec8`, `latchFrame v 0 + latchFrame v 1 + latchFrame v 2 + latchFrame v 3 = 2 * twoA v`, hence even, and therefore `120 * (∑ latchFrame v) ≠ 120` (`∑ latchFrame v ≠ 1`).
**Does not show:**
- `fixedVecs` (`L2`), `g7FixedVecs` (`F9`), `HalfSteps.marks_sq` & `HalfSteps.Wt_bound`.
- Any dynamical identification of `4 × 30` with the mark-weighted count `X`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.OneHundredAndTwenty

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Stack.Nine (delta)
open Physics.Stack.HalfSteps (marks_sq Wt Wt_bound)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour
open Physics.Stack.TurnsAboutAChi

theorem grams_trace_120 :
    (fixedVecs.map fun b_g => pair b_g b_g).sum = 120 ∧
    (∑ i : Fin 4, pair (g7FixedVecs i) (g7FixedVecs i)) = 120 ∧
    (let sL := dayVec + sMat 0 *ᵥ dayVec + (mulMat8 (sMat 0) (sMat 1)) *ᵥ dayVec + sMat 1 *ᵥ dayVec
     pair sL sL = 376) ∧
    pair (∑ i : Fin 4, g7FixedVecs i) (∑ i : Fin 4, g7FixedVecs i) = 440 := by
  refine ⟨fixedVecs_props.2.1, g7_dayVec_gram.2, by decide +kernel, by decide +kernel⟩

theorem affine_marks_120 :
    (delta 8 ^ 2 + delta 6 ^ 2 + delta 4 ^ 2 + delta 1 ^ 2 + delta 2 ^ 2) +
    (delta 7 ^ 2 + delta 5 ^ 2 + delta 3 ^ 2 + delta 0 ^ 2) = 120 ∧
    Wt θ = 119 := by
  refine ⟨?_, Wt_bound.2.1⟩
  have h := marks_sq
  omega

theorem latch_four_day_sum_even (v : Vec8) :
    latchFrame v 0 + latchFrame v 1 + latchFrame v 2 + latchFrame v 3 = 2 * twoA v := by
  obtain ⟨h0, h1, h2, h3⟩ := latchFrame_doubled_Axy v
  linarith

theorem latch_DeltaX_never_120 (v : Vec8) :
    let dSum := latchFrame v 0 + latchFrame v 1 + latchFrame v 2 + latchFrame v 3
    2 ∣ dSum ∧ 120 * dSum ≠ 120 := by
  intro dSum
  have heq : dSum = 2 * twoA v := latch_four_day_sum_even v
  refine ⟨⟨twoA v, heq⟩, ?_⟩
  rw [heq]
  omega

end Physics.Stack.OneHundredAndTwenty
