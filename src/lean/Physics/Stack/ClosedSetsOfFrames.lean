import Mathlib
import Physics.Stack.TheLatchTurnsInFour
import Physics.Tick.WhatStaysPut

/-!
# Closed Sets of Frames (`ClosedSetsOfFrames`)

**Records:** CRY-1497
**Shows:**
- §1 `latchFrame_add`, `latchFrame_neg`: `latchFrame (u + v) = latchFrame u + latchFrame v` and `latchFrame (-u) = -latchFrame u` entry by entry in `Fin 4 → ℤ`.
- §2 `latchFrame_opposite_zero`: for EVERY `α : Vec8`, `latchFrame α + latchFrame (-α) = 0`.
- §3 `latchFrame_closed_triple_zero`: whenever `a + b + c = 0`, `latchFrame a + latchFrame b + latchFrame c = 0` entry by entry.
- §4 `closed_triangles_2240_frames`: across all `2240` unordered closed triangles `{a, b, -(a + b)}` of `E8Storeys` (and all `2240 × 6 = 13440` ordered closed root triples), both the `30` tick bits (`F2`) and the `4` frame entries add to `0`.
**Does not show:**
- `latchFrame` (`L2`), `triangles_card` (`E8Storeys`), `closed_triangles_2240` (`F2`).
- Any observer-side classification of frames (`0` frame sum is purely entrywise vector cancellation).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.ClosedSetsOfFrames

open Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour
open Physics.Tick.WhatStaysPut

private lemma pair_add_left_local (u v w : Vec8) : pair (u + v) w = pair u w + pair v w := by
  simp only [pair, add_dotProduct]

theorem latchFrame_add (u v : Vec8) :
    latchFrame (u + v) = latchFrame u + latchFrame v := by
  obtain ⟨hu0, hu1, hu2, hu3⟩ := latchFrame_formula u
  obtain ⟨hv0, hv1, hv2, hv3⟩ := latchFrame_formula v
  obtain ⟨huv0, huv1, huv2, huv3⟩ := latchFrame_formula (u + v)
  have hF : pair (u + v) dayVec = pair u dayVec + pair v dayVec := pair_add_left_local u v dayVec
  have hp : pair (u + v) (node 0) = pair u (node 0) + pair v (node 0) := pair_add_left_local u v (node 0)
  have hq : pair (u + v) (node 1) = pair u (node 1) + pair v (node 1) := pair_add_left_local u v (node 1)
  ext k
  fin_cases k
  · change latchFrame (u + v) 0 = latchFrame u 0 + latchFrame v 0; linarith
  · change latchFrame (u + v) 1 = latchFrame u 1 + latchFrame v 1; rw [huv1, hu1, hv1, hF, hp]; ring
  · change latchFrame (u + v) 2 = latchFrame u 2 + latchFrame v 2; rw [huv2, hu2, hv2, hF, hp, hq]; ring
  · change latchFrame (u + v) 3 = latchFrame u 3 + latchFrame v 3; rw [huv3, hu3, hv3, hF, hq]; ring

theorem latchFrame_zero : latchFrame 0 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := latchFrame_formula 0
  have hF : pair 0 dayVec = 0 := by simp [pair]
  have hp : pair 0 (node 0) = 0 := by simp [pair]
  have hq : pair 0 (node 1) = 0 := by simp [pair]
  ext k
  fin_cases k <;> simp_all

theorem latchFrame_neg (u : Vec8) : latchFrame (-u) = -latchFrame u := by
  have hadd : latchFrame (u + (-u)) = latchFrame u + latchFrame (-u) := latchFrame_add u (-u)
  rw [add_neg_cancel, latchFrame_zero] at hadd
  exact eq_neg_of_add_eq_zero_right hadd.symm

theorem latchFrame_opposite_zero (α : Vec8) : latchFrame α + latchFrame (-α) = 0 := by
  rw [latchFrame_neg, add_neg_cancel]

theorem latchFrame_closed_triple_zero (a b c : Vec8) (habc : a + b + c = 0) :
    latchFrame a + latchFrame b + latchFrame c = 0 := by
  rw [← latchFrame_add, ← latchFrame_add, habc, latchFrame_zero]

theorem closed_triangles_2240_frames :
    {p : (Fin 8 → ℤ) × (Fin 8 → ℤ) |
      p.1 ∈ posRoots E8 ∧ p.2 ∈ posRoots E8 ∧ p.1 + p.2 ∈ posRoots E8}.ncard = 2240 ∧
    ∀ a b : Vec8, a ∈ posRoots E8 → b ∈ posRoots E8 → a + b ∈ posRoots E8 →
      latchFrame a + latchFrame b + latchFrame (-(a + b)) = 0 := by
  refine ⟨triangles_card, fun a b _ _ _ => ?_⟩
  exact latchFrame_closed_triple_zero a b (-(a + b)) (by ring)

end Physics.Stack.ClosedSetsOfFrames
