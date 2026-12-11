import Mathlib
import Physics.Particles.FourSeats
import Physics.Tick.DayOutFromHub
import Physics.Tick.TheSquareOfTheCopies
import Physics.Tick.TheGenerationIsTheDaySum
import Physics.Tick.TheSquareOnTheStack

/-!
# The Remainder as Time (`TheRemainderAsTime`)

**Records:** CRY-1535
**Shows:**
- §1 `betaC_eq_neg_dayVec`, `Mc9_30_ofPair`: for EVERY `h : V` and `n : ℤ`, `Mc9 ^ 30 *ᵥ ofPair h n = ofPair h (n - daySum h)`.
- §2 `one_day_copy_offsets`: for every Reading B copy-1 member `h ∈ cp (lab 0)`, its four `W(A3)` copy representatives `(h, C4inv *ᵥ h, C4_2 *ᵥ h, C4 *ᵥ h)` (copies `1, 2, 3, 4`) arrive after one 30-tick day at stack frames `m0, m0 + 1, m0 + 2, m0 + 3` (`(0, 1, 2, 3)`).
**Does not show:**
- `DayOutFromHub.Mc9`, `betaC`, `ofPair`, `C4`, `C4_E9`, and `Families.lab`.
- Any physical clock or time interpretation of `n` outside the E9 stack algebra.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheRemainderAsTime

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.Families (lab)
open Physics.Particles.ThreeAndFamilies (cp)
open Physics.Stack.Nine (ofPair)
open Physics.Tick.DayOutFromHub (Mc9 betaC iter_turn9c thirty_ofPair_out)
open Physics.Tick.ThreeSixtyFours (V)
open Physics.Stack.TheStoreysWeylGroups (Vec8 mulVec8 mulVec8_eq pair8 pair_eq_pair8)
open Physics.Stack.TheLatchTurnsInFour (dayVec daySum daySum_eq_pair_dayVec)
open Physics.Tick.TheSquareOfTheCopies
  (C4 C4_2 C4inv b0Vec f08 f18 f28 f38 pair8_b0_eq pair8_b1_eq pair8_b2_eq pair8_b3_eq)

set_option maxHeartbeats 400000

theorem betaC_eq_neg_dayVec : betaC = -dayVec := by decide

theorem Mc9_30_ofPair (h : V) (n : ℤ) :
    (Mc9 ^ 30) *ᵥ ofPair h n = ofPair h (n - daySum h) := by
  rw [← iter_turn9c 30 (ofPair h n), thirty_ofPair_out h n, betaC_eq_neg_dayVec]
  have hneg : pair h (-dayVec) = -daySum h := by
    rw [daySum_eq_pair_dayVec, pair_eq_pair8, pair_eq_pair8]
    simp only [pair8, Pi.neg_apply, mul_neg]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hneg]
  rfl

private lemma copy1_ladder_step :
    (cp (lab 0)).all (fun h =>
      decide (f38 h = f08 h - 1 ∧ f28 h = f08 h - 2 ∧ f18 h = f08 h - 3)) = true := by
  decide +kernel

theorem one_day_copy_offsets (h : Vec8) (hh : h ∈ cp (lab 0)) :
    daySum (C4inv *ᵥ h) = daySum h - 1 ∧
    daySum (C4_2 *ᵥ h) = daySum h - 2 ∧
    daySum (C4 *ᵥ h) = daySum h - 3 := by
  have hok := of_decide_eq_true (List.all_eq_true.mp copy1_ladder_step h hh)
  have hb0_vec : dayVec = b0Vec := by decide
  have hb0 : daySum h = f08 h := by
    rw [daySum_eq_pair_dayVec, pair_eq_pair8, hb0_vec, pair8_b0_eq]
  have hp := Physics.Tick.TheSquareOfTheCopies.c4Frame_eq_C4_pow_daySum h
  have hf : Physics.Tick.TheSquareOfTheCopies.c4Frame h = [f08 h, f18 h, f28 h, f38 h] := by
    simp only [Physics.Tick.TheSquareOfTheCopies.c4Frame,
          Physics.Tick.TheSquareOfTheCopies.c4FixedVecs, pair_eq_pair8,
          pair8_b0_eq, pair8_b1_eq, pair8_b2_eq, pair8_b3_eq]
  rw [hf] at hp
  rcases List.cons.inj hp with ⟨-, hp1⟩
  rcases List.cons.inj hp1 with ⟨hC4, hp2⟩
  rcases List.cons.inj hp2 with ⟨hC4_2, hp3⟩
  rcases List.cons.inj hp3 with ⟨hC4inv, -⟩
  rw [← Physics.Tick.TheSquareOfTheCopies.C4_2_eq_sq] at hC4_2
  rw [← Physics.Tick.TheSquareOfTheCopies.C4inv_eq_cube] at hC4inv
  rw [hb0, ← hC4inv, ← hC4_2, ← hC4]
  exact hok

end Physics.Tick.TheRemainderAsTime
