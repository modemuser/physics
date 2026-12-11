import Mathlib
import Physics.Tick.AllBitSequencesDiffer

/-!
# A Day Holds No Position (`ADayHoldsNoPosition`)

**Records:** CRY-1481
**Shows:**
- §1 `dayRecord α := (bitSeq α, daySum α)` is a deterministic function of `α : Vec8` alone (with fixed model `W, theta`).
- §2 `dayRecord_add`, `dayRecord_smul`, `daySum_eq_pair_dayVec`: both the bit sequence and the day sum `daySum α = pair α dayVec` are linear in `α` with no further argument.
**Does not show:**
- `W`, `theta`, `dayVec`.
- Any position, spatial coordinate, or observer clock.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.ADayHoldsNoPosition

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour
open Physics.Stack.TheOppositeIsTheSameTurn
open Physics.Tick.WhatStaysPut
open Physics.Tick.AllBitSequencesDiffer

structure DayRecord where
  bits : List ℤ
  sum : ℤ
  deriving DecidableEq

def dayRecord (α : Vec8) : DayRecord := ⟨bitSeq α, daySum α⟩

private lemma list_range_sum_eq_finset (k : ℕ) (f : ℕ → ℤ) :
    ((List.range k).map f).sum = ∑ t ∈ Finset.range k, f t := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

theorem dayRecord_eq_function_of_root (α : Vec8) :
    (dayRecord α).bits = bitSeq α ∧
    (dayRecord α).sum = pair α dayVec ∧
    (dayRecord α).bits.sum = (dayRecord α).sum := by
  refine ⟨rfl, daySum_eq_pair_dayVec α, ?_⟩
  simp only [dayRecord, bitSeq, daySum]
  exact list_range_sum_eq_finset 30 (fun t => bit α t)

theorem daySum_add (u v : Vec8) : daySum (u + v) = daySum u + daySum v := by
  rw [daySum_eq_pair_dayVec, daySum_eq_pair_dayVec, daySum_eq_pair_dayVec]
  simp only [pair, add_dotProduct]

theorem daySum_smul (c : ℤ) (u : Vec8) : daySum (c • u) = c * daySum u := by
  rw [daySum_eq_pair_dayVec, daySum_eq_pair_dayVec]
  simp only [pair, smul_dotProduct, smul_eq_mul]

theorem bitSeq_add (u v : Vec8) :
    (dayRecord (u + v)).bits = List.zipWith (· + ·) (dayRecord u).bits (dayRecord v).bits := by
  simp only [dayRecord, bitSeq]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp [bit_add]

theorem bitSeq_smul (c : ℤ) (u : Vec8) :
    (dayRecord (c • u)).bits = (dayRecord u).bits.map (c * ·) := by
  simp only [dayRecord, bitSeq, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  exact bit_smul c u t

end Physics.Stack.ADayHoldsNoPosition
