import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Particles.TheFiveChi
import Physics.Particles.AKindIsHowManyItMeets

/-!
# A Doublet Has an Odd Day Sum (`ADoubletHasAnOddDaySum`)

**Records:** CRY-1715
**Shows:**
- Proves the main results (isWeakDoublet_iff_bool, doublet_odd_check, countMeetUnitFive_eq_list_countP, doublet_iff_odd_daySum_iff_odd_meet, witness_doublet_in_rl) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ADoubletHasAnOddDaySum

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot (Vec8 toV8 dotV8 daySum bDualV8 bDualV8_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind)
open Physics.Particles.TheFiveChi (chiFive chiFiveDualV8 pair_chiFive_eq_dotV8)

def isWeakDoublet (r : Vec8) : Prop :=
  tickKind r = .Q ∨ tickKind r = .Qbar ∨ tickKind r = .L ∨ tickKind r = .Lbar ∨ tickKind r = .X

instance (r : Vec8) : Decidable (isWeakDoublet r) :=
  inferInstanceAs (Decidable (tickKind r = .Q ∨ tickKind r = .Qbar ∨ tickKind r = .L ∨ tickKind r = .Lbar ∨ tickKind r = .X))

/-- Number of the five `chiFive` that `r` meets with `|⟨r, χ_k⟩| = 1` (the five themselves
    meet four others at `±1`, counting as even). -/
def countMeetUnitFive (r : Vec8) : ℕ :=
  (Finset.univ.filter fun k : Fin 5 => (pair r (chiFive k)).natAbs = 1).card

private def isWeakDoubletBool (k : TickKind) : Bool :=
  match k with
  | .Q | .Qbar | .L | .Lbar | .X => true
  | _ => false

private lemma isWeakDoublet_iff_bool (r : Vec8) :
    isWeakDoublet r ↔ isWeakDoubletBool (tickKind r) = true := by
  unfold isWeakDoublet isWeakDoubletBool
  cases tickKind r <;> simp

private lemma doublet_odd_check :
    (rl.all fun r =>
      let u := toV8 r
      let b1 := isWeakDoubletBool (tickKind r)
      let b2 := decide ((dotV8 u bDualV8).natAbs % 2 = 1)
      let cnt := (List.finRange 5).countP fun k => decide ((dotV8 u (chiFiveDualV8 k)).natAbs = 1)
      let b3 := decide (cnt % 2 = 1)
      (b1 == b2) && (b2 == b3)) = true := by
  decide +kernel

private lemma countMeetUnitFive_eq_list_countP (r : Vec8) :
    countMeetUnitFive r =
      (List.finRange 5).countP fun k => decide ((dotV8 (toV8 r) (chiFiveDualV8 k)).natAbs = 1) := by
  unfold countMeetUnitFive
  have h1 : (Finset.univ.filter fun k : Fin 5 => (pair r (chiFive k)).natAbs = 1).card =
      (List.finRange 5).countP fun k => decide ((pair r (chiFive k)).natAbs = 1) := by
    rw [Finset.card_filter]
    have hl : ∀ f : Fin 5 → ℕ, (∑ x : Fin 5, f x) = ((List.finRange 5).map f).sum := fun f => by
      simp [Fin.sum_univ_five, List.finRange, Nat.add_assoc]
    rw [hl]
    clear hl
    induction (List.finRange 5) with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      split_ifs with h <;> simp_all <;> omega
  rw [h1]
  congr 1; funext k; rw [pair_chiFive_eq_dotV8]

/-- **Main theorem (`E10`):** on all `240` roots in `rl` (tick's labels),
    a root is a weak doublet member (`Q, Qbar, L, Lbar, X`)
    iff its `daySum` is odd iff the number of `chiFive` it meets at `±1` is odd. -/
theorem doublet_iff_odd_daySum_iff_odd_meet (r : Vec8) (hr : r ∈ rl) :
    (isWeakDoublet r ↔ (daySum r).natAbs % 2 = 1) ∧
    ((daySum r).natAbs % 2 = 1 ↔ countMeetUnitFive r % 2 = 1) := by
  have hchk := List.all_eq_true.mp doublet_odd_check r hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have h12 : isWeakDoubletBool (tickKind r) = decide ((dotV8 (toV8 r) bDualV8).natAbs % 2 = 1) := hchk.1
  have h23 : decide ((dotV8 (toV8 r) bDualV8).natAbs % 2 = 1) =
      decide (((List.finRange 5).countP fun k => decide ((dotV8 (toV8 r) (chiFiveDualV8 k)).natAbs = 1)) % 2 = 1) := hchk.2
  rw [bDualV8_eq] at h12 h23
  rw [← countMeetUnitFive_eq_list_countP] at h23
  constructor
  · rw [isWeakDoublet_iff_bool]
    constructor <;> intro h
    · exact decide_eq_true_eq.mp (h12 ▸ h)
    · exact h12 ▸ decide_eq_true_eq.mpr h
  · constructor <;> intro h
    · exact decide_eq_true_eq.mp (h23 ▸ decide_eq_true_eq.mpr h)
    · exact decide_eq_true_eq.mp (h23.symm ▸ decide_eq_true_eq.mpr h)

/-- Explicit witness of a weak doublet in `rl` (`daySum = -1`, meets `1` of the five). -/
theorem witness_doublet_in_rl :
    ∃ r ∈ rl, isWeakDoublet r ∧ (daySum r).natAbs % 2 = 1 ∧ countMeetUnitFive r % 2 = 1 := by
  refine ⟨![-2, -3, -4, -6, -5, -4, -3, -2], by decide +kernel, ?_, by decide, by decide⟩
  unfold isWeakDoublet
  decide +kernel

end Physics.Particles.ADoubletHasAnOddDaySum
