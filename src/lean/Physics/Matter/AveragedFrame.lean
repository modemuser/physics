import Mathlib
import Physics.Tick.TheLadderOfFour
import Physics.Tick.TheArrangementRoundTheSquare
import Physics.Tick.LadderInEveryTurn

/-!
# The Alignment-Averaged Frame Formula (`AveragedFrame`)

**Records:** CRY-1611
**Shows:**
- Proves the main results (ladder_interval_algebraic_int, all_128_interval_check, all_128_matter_averaged_frame, m_roots_averaged_formula) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.AveragedFrame

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 pair8)
open Physics.Tick.TheSquareOfTheCopies (C4)
open Physics.Tick.TheLadderOfFour (isOddN6 frameSum4 frameE2)
open Physics.Tick.TheArrangementRoundTheSquare (dayTuple4 min4 sort4 ord4A3_same_multiset_on_matter)

def tupleInterval (t : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  -(2 : ℤ) * frameE2 t.1 t.2.1 t.2.2.1 t.2.2.2

def tupleTime (t : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  frameSum4 t.1 t.2.1 t.2.2.1 t.2.2.2

/-- Integer and rational form of `⟨v, v⟩ = -(3/4) T² + 5` for any `[F, F+1, F+2, F+3]` ladder. -/
theorem ladder_interval_algebraic_int (F : ℤ) :
    let T : ℤ := 4 * F + 6
    let e2 : ℤ := frameE2 F (F + 1) (F + 2) (F + 3)
    T = frameSum4 F (F + 1) (F + 2) (F + 3) ∧
    4 * (-2 * e2) = -3 * T ^ 2 + 20 ∧
    (((F : ℚ) - (T : ℚ) / 4) ^ 2 + ((F + 1 : ℚ) - (T : ℚ) / 4) ^ 2 +
      ((F + 2 : ℚ) - (T : ℚ) / 4) ^ 2 + ((F + 3 : ℚ) - (T : ℚ) / 4) ^ 2 = 5) ∧
    (-2 * (e2 : ℚ) = -(3 / 4 : ℚ) * (T : ℚ) ^ 2 + 5) := by
  intro T e2
  refine ⟨by dsimp [T, frameSum4]; ring, by dsimp [T, e2, frameE2]; ring,
    by dsimp [T]; push_cast; ring, by dsimp [T, e2, frameE2]; push_cast; ring⟩

private lemma all_128_interval_check :
    (rl.all fun v =>
      if isOddN6 v then
        let t := dayTuple4 C4 v
        let T := tupleTime t
        let f := min4 t
        decide (T = 4 * f + 6 ∧ 4 * tupleInterval t = -3 * T ^ 2 + 20)
      else true) = true := by
  decide +kernel

/-- Verified across all `128` matter (`isOddN6`) roots in `rl`: `T = 4F + 6` and
    `⟨v, v⟩ = -(3/4) T² + 5` (and same spread `5`). -/
theorem all_128_matter_averaged_frame :
    ∀ v ∈ rl, isOddN6 v = true →
      let t := dayTuple4 C4 v
      let T := tupleTime t
      T = 4 * min4 t + 6 ∧
      (tupleInterval t : ℚ) = -(3 / 4 : ℚ) * (T : ℚ) ^ 2 + 5 := by
  intro v hv hodd t T
  have hc := of_decide_eq_true (by
    simpa [hodd] using List.all_eq_true.mp all_128_interval_check v hv)
  refine ⟨hc.1, ?_⟩
  have h4Z : (4 : ℤ) * tupleInterval t = -(3 : ℤ) * T ^ 2 + 20 := by
    linarith [hc.2]
  have h4 : (4 : ℚ) * (tupleInterval t : ℚ) = -(3 : ℚ) * (T : ℚ) ^ 2 + 20 := by
    exact_mod_cast h4Z
  linarith

/-- For `m` matter roots whose alignment-averaged frame decomposes orthogonally into total own
    time `T` along `(1/4) w` (`⟨w, w⟩ = -12`) plus `m` traceless variance terms of norm² `5`:
    the averaged interval equals `-(3/4) T² + 5 m`. -/
theorem m_roots_averaged_formula (m : ℕ) (T : ℚ) (spreadSum : ℚ)
    (hspread : spreadSum = 5 * (m : ℚ)) :
    (-(12 : ℚ) * (T / 4) ^ 2 + spreadSum) = -(3 / 4 : ℚ) * T ^ 2 + 5 * (m : ℚ) := by
  rw [hspread]
  ring

end Physics.Matter.AveragedFrame
