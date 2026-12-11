import Mathlib
import Physics.Matter.AveragedFrame
import Physics.Tick.ClassesInTheTicksFrame

/-!
# The Thirty-Two Spacelike Matter Roots (`ThirtyTwo`)

**Records:** CRY-1614
**Shows:**
- Proves the main results (spacelike_timelike_counts, old_colored_on_32, tick_kind_on_32, charged_leptons_timelike_on_matter, thirty_two_spacelike_and_labels) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.ThirtyTwo

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Tick.TheSquareOfTheCopies (C4)
open Physics.Tick.TheLadderOfFour (isOddN6)
open Physics.Tick.TheArrangementRoundTheSquare (dayTuple4)
open Physics.Matter.AveragedFrame (tupleInterval tupleTime)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind)

set_option maxHeartbeats 4000000

def isSpacelikeMatter (v : Vec8) : Bool :=
  isOddN6 v && decide (0 < tupleInterval (dayTuple4 C4 v))

def isTimelikeMatter (v : Vec8) : Bool :=
  isOddN6 v && decide (tupleInterval (dayTuple4 C4 v) < 0)

def isOldColored (v : Vec8) : Bool :=
  decide (2 * v 0 - v 2 ≠ 0 ∨ -v 0 + 2 * v 2 - v 3 ≠ 0)

private def isChargedLeptonTick (k : TickKind) : Bool :=
  k == .L || k == .Lbar || k == .eC || k == .eBar

private lemma spacelike_timelike_counts :
    (rl.filter isSpacelikeMatter).length = 32 ∧
    (rl.filter isTimelikeMatter).length = 96 ∧
    (rl.all fun v =>
      !isSpacelikeMatter v ||
        (decide (tupleInterval (dayTuple4 C4 v) = 2) &&
         decide (tupleTime (dayTuple4 C4 v) = 2 ∨ tupleTime (dayTuple4 C4 v) = -2))) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma old_colored_on_32 :
    (rl.all fun v => !isSpacelikeMatter v || isOldColored v) = true := by
  decide +kernel

private lemma tick_kind_on_32 :
    (rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .Q)).length = 8 ∧
    (rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .Qbar)).length = 8 ∧
    (rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .dC)).length = 4 ∧
    (rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .dBar)).length = 4 ∧
    (rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .gluon)).length = 4 ∧
    (rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .nuCSinglet)).length = 4 ∧
    (rl.filter fun v => isSpacelikeMatter v && isChargedLeptonTick (tickKind v)).length = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma charged_leptons_timelike_on_matter :
    (rl.all fun v =>
      !(isOddN6 v && isChargedLeptonTick (tickKind v)) ||
        decide (tupleInterval (dayTuple4 C4 v) < 0)) = true ∧
    (rl.filter fun v => isOddN6 v && decide (tickKind v = .L)).length = 12 ∧
    (rl.filter fun v => isOddN6 v && decide (tickKind v = .Lbar)).length = 12 ∧
    (rl.filter fun v => isOddN6 v && decide (tickKind v = .eC)).length = 2 ∧
    (rl.filter fun v => isOddN6 v && decide (tickKind v = .eBar)).length = 2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Main F5 theorem: the `32` spacelike ladder roots have `T = ±2` and interval `2`; all `32`
    carry nonzero `SU(3)_c` weights in the old dictionary; in the tick's-frame dictionary they
    split as `8 Q + 8 Qbar + 4 d^c + 4 dbar + 4 gluon + 4 nu^c/singlet`, and every charged
    lepton (`12 L + 12 Lbar + 2 e^c + 2 ebar`) in the `128` ladder roots is strictly timelike. -/
theorem thirty_two_spacelike_and_labels :
    (rl.filter isSpacelikeMatter).length = 32 ∧
    (rl.filter isTimelikeMatter).length = 96 ∧
    (∀ v ∈ rl, isSpacelikeMatter v = true →
      tupleInterval (dayTuple4 C4 v) = 2 ∧
      (tupleTime (dayTuple4 C4 v) = 2 ∨ tupleTime (dayTuple4 C4 v) = -2) ∧
      isOldColored v = true) ∧
    ((rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .Q)).length = 8 ∧
     (rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .Qbar)).length = 8 ∧
     (rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .dC)).length = 4 ∧
     (rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .dBar)).length = 4 ∧
     (rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .gluon)).length = 4 ∧
     (rl.filter fun v => isSpacelikeMatter v && decide (tickKind v = .nuCSinglet)).length = 4) ∧
    (∀ v ∈ rl, isOddN6 v = true →
      (tickKind v = .L ∨ tickKind v = .Lbar ∨ tickKind v = .eC ∨ tickKind v = .eBar) →
      tupleInterval (dayTuple4 C4 v) < 0) := by
  refine ⟨spacelike_timelike_counts.1, spacelike_timelike_counts.2.1, ?_, ?_, ?_⟩
  · intro v hv hsp
    have h1 := List.all_eq_true.mp spacelike_timelike_counts.2.2 v hv
    have h2 := List.all_eq_true.mp old_colored_on_32 v hv
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq, hsp,
      Bool.true_eq_false, false_or] at h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  · exact ⟨tick_kind_on_32.1, tick_kind_on_32.2.1, tick_kind_on_32.2.2.1,
      tick_kind_on_32.2.2.2.1, tick_kind_on_32.2.2.2.2.1, tick_kind_on_32.2.2.2.2.2.1⟩
  · intro v hv hodd hlep
    have h1 := List.all_eq_true.mp charged_leptons_timelike_on_matter.1 v hv
    have hcl : isChargedLeptonTick (tickKind v) = true := by
      rcases hlep with h | h | h | h <;> simp [isChargedLeptonTick, h]
    simp only [hodd, hcl, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    exact h1

end Physics.Matter.ThirtyTwo
