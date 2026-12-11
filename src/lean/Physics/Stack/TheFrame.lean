import Mathlib
import Physics.Stack.TheLatchTurnsInFour
import Physics.Stack.TheOppositeIsTheSameTurn
import Physics.Tick.WhatStaysPut
import Physics.Tick.AllBitSequencesDiffer
import Physics.Stack.ADayHoldsNoPosition
import Physics.Stack.FourRenderings
import Physics.Stack.QuaternionTurnsOfE8
import Physics.Stack.TheTripleIsNotSingledOut
import Physics.Stack.TheSquare
import Physics.Stack.TurnsAboutAChi
import Physics.Stack.TheFrameOfAChi
import Physics.Stack.OneHundredAndTwenty

/-!
# The Frame (`TheFrame`)

**Records:** CRY-1489
**Shows:**
- Proves the main results (frameOfChi_doubled, frameOfChi_sum_closed, the_frame_summary) on the module's objects.
**Does not show:**
- Any physical position, spatial metric, clock, or observer reading (all excluded by `F4`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheFrame

open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour
open Physics.Stack.TheOppositeIsTheSameTurn
open Physics.Tick.WhatStaysPut
open Physics.Tick.AllBitSequencesDiffer
open Physics.Stack.ADayHoldsNoPosition
open Physics.Stack.FourRenderings
open Physics.Stack.QuaternionTurnsOfE8
open Physics.Stack.TheTripleIsNotSingledOut
open Physics.Stack.TheSquare
open Physics.Stack.TurnsAboutAChi
open Physics.Stack.TheFrameOfAChi
open Physics.Stack.OneHundredAndTwenty

/-- Leading candidate for the frame of a root `χ`: the four day sums from the `E2` latch (`L2`). -/
abbrev FrameOfChi (χ : Vec8) : Fin 4 → ℤ := latchFrame χ

theorem frameOfChi_doubled (χ : Vec8) :
    2 * FrameOfChi χ 0 = twoA χ + twoX χ ∧
    2 * FrameOfChi χ 1 = twoA χ + twoY χ ∧
    2 * FrameOfChi χ 2 = twoA χ - twoX χ ∧
    2 * FrameOfChi χ 3 = twoA χ - twoY χ :=
  latchFrame_doubled_Axy χ

theorem frameOfChi_sum_closed (χ : Vec8) :
    FrameOfChi χ 0 + FrameOfChi χ 2 = FrameOfChi χ 1 + FrameOfChi χ 3 :=
  latchFrame_linear_dep χ

theorem the_frame_summary :
    (∀ s : Vec8, (∀ t < 30, bit s t = 0) ↔ s = 0) ∧
    ((Physics.Particles.ThreeAndFamilies.rl.map bitSeq).eraseDups.length = 240) ∧
    (∀ α : Vec8, (dayRecord α).sum = Physics.E8.Roof.pair α dayVec) ∧
    (Physics.Particles.ThreeAndFamilies.rl.map keyAxy).eraseDups.length = 91 ∧
    (∀ v : Vec8, 2 ∣ (FrameOfChi v 0 + FrameOfChi v 1 + FrameOfChi v 2 + FrameOfChi v 3)) :=
  ⟨bits_vanish_iff_zero, all_bit_sequences_differ, daySum_eq_pair_dayVec,
   latch_zero_choices_summary.1, fun v => (latch_DeltaX_never_120 v).1⟩

end Physics.Stack.TheFrame
