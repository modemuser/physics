import Mathlib
import Physics.Matter.TheFrameUnderTheCharges
import Physics.Tick.TheLadderOfFour
import Physics.Matter.ABodyGivesOffAFrame

/-!
# The ladder has five steps, and the 22 values of m² (`TheLadderHasFiveSteps`)

**Records:** CRY-1839
**Shows:**
- `ladder_five_steps`:
- `ladderRoots.length = 128`,
- on every `v ∈ ladderRoots`, `4 * massSq (frame4 v) = 3 * (ownTime (frame4 v))^2 - 20`,
- the absolute own times `[2, 6, 10, 14, 18]` occur `[32, 32, 32, 16, 16]` times (`m² = -2, 22, 70, 142, 238`),
- the signed own times `[-18, -14, -10, -6, -2, 2, 6, 10, 14, 18]` occur `[8, 8, 16, 16, 16, 16, 16, 16, 8, 8]` times,
**Does not show:**
- The older-label identification of the 128 ladder roots as the matter roots or which colours hit `|T| = 2` (see `TheFrameUnderTheCharges.one_colour_is_space_like` and `F3`);
- Other orders of the nine reflections (`256` orders).
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.TheLadderHasFiveSteps

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Tick.TheLadderOfFour (isOddN6)
open Physics.SpaceTime.TurningGenerationsTurnsLinks (frame4)
open Physics.Matter.ABodyGivesOffAFrame (ownTime massSq)
open Physics.Matter.TheFrameUnderTheCharges
  (tOf msqOf frame4_eq ownTime_shifted massSq_shifted)

set_option maxHeartbeats 8000000

lemma ownTime_frame4_eq_tOf (v : Vec8) : ownTime (frame4 v) = tOf v := by
  rw [frame4_eq, ownTime_shifted]; ring

lemma massSq_frame4_eq_msqOf (v : Vec8) : massSq (frame4 v) = msqOf v 0 := by
  rw [frame4_eq, massSq_shifted]

def ladderRoots : List Vec8 := rl.filter isOddN6

def m2Vals22 : List ℤ :=
  [-16, -12, -8, -4, -2, 0, 4, 8, 12, 22, 40, 44, 48, 70, 108, 142, 184, 188, 192, 238, 300, 432]

def m2Mult22 : List ℕ :=
  [4, 8, 8, 4, 32, 2, 8, 4, 8, 32, 16, 8, 12, 32, 6, 16, 8, 4, 6, 16, 2, 4]

private lemma ladder_checks_fast :
    ladderRoots.length = 128 ∧
    (ladderRoots.all fun v => decide (4 * msqOf v 0 = 3 * (tOf v) ^ 2 - 20)) = true ∧
    ([2, 6, 10, 14, 18].map fun k : ℤ =>
      (ladderRoots.filter fun v => decide (tOf v = k ∨ tOf v = -k)).length) = [32, 32, 32, 16, 16] ∧
    ([-18, -14, -10, -6, -2, 2, 6, 10, 14, 18].map fun k : ℤ =>
      (ladderRoots.filter fun v => decide (tOf v = k)).length) = [8, 8, 16, 16, 16, 16, 16, 16, 8, 8] ∧
    ([-2, 22, 70, 142, 238].map fun m : ℤ =>
      (ladderRoots.filter fun v => decide (msqOf v 0 = m)).length) = [32, 32, 32, 16, 16] ∧
    (ladderRoots.all fun v =>
      decide (msqOf v 0 ∈ ([-2, 22, 70, 142, 238] : List ℤ))) = true := by
  decide +kernel

private lemma all_240_checks_fast :
    m2Vals22.length = 22 ∧
    m2Vals22.Nodup ∧
    (m2Vals22.map fun m : ℤ => (rl.filter fun v => decide (msqOf v 0 = m)).length) = m2Mult22 ∧
    (rl.all fun v => decide (msqOf v 0 ∈ m2Vals22)) = true ∧
    (rl.countP fun v => decide (0 < msqOf v 0)) = 182 ∧
    (rl.countP fun v => decide (msqOf v 0 < 0)) = 56 ∧
    (rl.countP fun v => decide (msqOf v 0 = 0)) = 2 := by
  decide +kernel

theorem ladder_five_steps :
    ladderRoots.length = 128 ∧
    (∀ v ∈ rl, isOddN6 v = true →
      4 * massSq (frame4 v) = 3 * (ownTime (frame4 v)) ^ 2 - 20 ∧
      massSq (frame4 v) ∈ ([-2, 22, 70, 142, 238] : List ℤ)) ∧
    ([2, 6, 10, 14, 18].map fun k : ℤ =>
      (ladderRoots.filter fun v => decide (ownTime (frame4 v) = k ∨ ownTime (frame4 v) = -k)).length) =
      [32, 32, 32, 16, 16] ∧
    ([-18, -14, -10, -6, -2, 2, 6, 10, 14, 18].map fun k : ℤ =>
      (ladderRoots.filter fun v => decide (ownTime (frame4 v) = k)).length) =
      [8, 8, 16, 16, 16, 16, 16, 16, 8, 8] ∧
    ([-2, 22, 70, 142, 238].map fun m : ℤ =>
      (ladderRoots.filter fun v => decide (massSq (frame4 v) = m)).length) =
      [32, 32, 32, 16, 16] := by
  have htf : ∀ v : Vec8, ownTime (frame4 v) = tOf v := ownTime_frame4_eq_tOf
  have hmf : ∀ v : Vec8, massSq (frame4 v) = msqOf v 0 := massSq_frame4_eq_msqOf
  refine ⟨ladder_checks_fast.1, fun v hv hodd => ?_, ?_, ?_, ?_⟩
  · have hmem : v ∈ ladderRoots := List.mem_filter.2 ⟨hv, hodd⟩
    have h1 := of_decide_eq_true (List.all_eq_true.1 ladder_checks_fast.2.1 v hmem)
    have h2 := of_decide_eq_true (List.all_eq_true.1 ladder_checks_fast.2.2.2.2.2 v hmem)
    rw [ownTime_frame4_eq_tOf, massSq_frame4_eq_msqOf]
    exact ⟨h1, h2⟩
  · simp_rw [htf]; exact ladder_checks_fast.2.2.1
  · simp_rw [htf]; exact ladder_checks_fast.2.2.2.1
  · simp_rw [hmf]; exact ladder_checks_fast.2.2.2.2.1

theorem all_roots_22_mass_values :
    m2Vals22.length = 22 ∧
    m2Vals22.Nodup ∧
    (m2Vals22.map fun m : ℤ => (rl.filter fun v => decide (massSq (frame4 v) = m)).length) =
      m2Mult22 ∧
    (∀ v ∈ rl, massSq (frame4 v) ∈ m2Vals22) ∧
    (rl.countP fun v => decide (0 < massSq (frame4 v))) = 182 ∧
    (rl.countP fun v => decide (massSq (frame4 v) < 0)) = 56 ∧
    (rl.countP fun v => decide (massSq (frame4 v) = 0)) = 2 := by
  have hmf : ∀ v : Vec8, massSq (frame4 v) = msqOf v 0 := massSq_frame4_eq_msqOf
  refine ⟨all_240_checks_fast.1, all_240_checks_fast.2.1, ?_, fun v hv => ?_, ?_, ?_, ?_⟩
  · simp_rw [hmf]; exact all_240_checks_fast.2.2.1
  · rw [hmf]
    exact of_decide_eq_true (List.all_eq_true.1 all_240_checks_fast.2.2.2.1 v hv)
  · simp_rw [hmf]; exact all_240_checks_fast.2.2.2.2.1
  · simp_rw [hmf]; exact all_240_checks_fast.2.2.2.2.2.1
  · simp_rw [hmf]; exact all_240_checks_fast.2.2.2.2.2.2

theorem witness_ladder_five_steps :
    ∀ t ∈ ([2, 6, 10, 14, 18] : List ℤ),
      ∃ v ∈ ladderRoots, (ownTime (frame4 v) = t ∨ ownTime (frame4 v) = -t) ∧
        4 * massSq (frame4 v) = 3 * t ^ 2 - 20 := by
  have hany : (([2, 6, 10, 14, 18] : List ℤ).all fun t =>
      ladderRoots.any fun v => decide (tOf v = t ∨ tOf v = -t)) = true := by
    decide +kernel
  intro t ht
  have hv := List.all_eq_true.1 hany t ht
  rw [List.any_eq_true] at hv
  obtain ⟨v, hvMem, hvt⟩ := hv
  rw [decide_eq_true_eq] at hvt
  have hvrl : v ∈ rl := (List.mem_filter.1 hvMem).1
  have hvodd : isOddN6 v = true := (List.mem_filter.1 hvMem).2
  have hrel := (ladder_five_steps.2.1 v hvrl hvodd).1
  rw [ownTime_frame4_eq_tOf] at hrel
  refine ⟨v, hvMem, ?_, ?_⟩
  · rw [ownTime_frame4_eq_tOf]; exact hvt
  · rcases hvt with h | h <;> rw [h] at hrel <;> linarith

end Physics.Matter.TheLadderHasFiveSteps

#print axioms Physics.Matter.TheLadderHasFiveSteps.ladder_five_steps
#print axioms Physics.Matter.TheLadderHasFiveSteps.all_roots_22_mass_values
#print axioms Physics.Matter.TheLadderHasFiveSteps.witness_ladder_five_steps
