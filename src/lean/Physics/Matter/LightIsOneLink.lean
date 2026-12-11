import Mathlib
import Physics.Tick.TheLadderOfFour
import Physics.Tick.CountsOfARoot
import Physics.Tick.TheArrangementRoundTheSquare
import Physics.Matter.AveragedFrame

/-!
# Light Is One Rendering on One Link (`LightIsOneLink`)

**Records:** CRY-1613
**Shows:**
- Proves the main results (light_counts_240, light_daySum_counts_240) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.LightIsOneLink

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 pair8)
open Physics.Stack.TheLatchTurnsInFour (dayVec daySum daySum_eq_pair_dayVec)
open Physics.Tick.TheSquareOfTheCopies (C4)
open Physics.Tick.TheArrangementRoundTheSquare (dayTuple4)

def isOneLinkTuple (t : ℤ × ℤ × ℤ × ℤ) : Bool :=
  (decide (t.1 ≠ 0 ∧ t.2.1 = 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 0)) ||
  (decide (t.1 = 0 ∧ t.2.1 ≠ 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 0)) ||
  (decide (t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2.1 ≠ 0 ∧ t.2.2.2 = 0)) ||
  (decide (t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 ≠ 0))

theorem light_counts_240 :
    (rl.filter fun v => decide (pair8 v dayVec ≠ 0)).length = 212 ∧
    (rl.filter fun v => decide (pair8 v dayVec = 0)).length = 28 ∧
    (rl.filter fun v => isOneLinkTuple (dayTuple4 C4 v)).length = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem light_daySum_counts_240 :
    (∀ v ∈ rl, daySum v = pair8 v dayVec) ∧
    (rl.filter fun v => decide (daySum v ≠ 0)).length = 212 ∧
    (rl.filter fun v => decide (daySum v = 0)).length = 28 := by
  have hds : ∀ v : Vec8, daySum v = pair8 v dayVec := fun v => by
    rw [daySum_eq_pair_dayVec, Physics.Stack.TheStoreysWeylGroups.pair_eq_pair8]
  refine ⟨fun v _ => hds v, ?_, ?_⟩
  · simpa [hds] using light_counts_240.1
  · simpa [hds] using light_counts_240.2.1

end Physics.Matter.LightIsOneLink
