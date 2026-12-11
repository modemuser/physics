import Mathlib
import Physics.Tick.WhichTurnOfFour
import Physics.Tick.TheOrderOfTheNine
import Physics.Tick.TheLadderOfFour
import Physics.Tick.TheJoint

/-!
# The Arrangement Round the Square (`TheArrangementRoundTheSquare`)

**Records:** CRY-1581
**Shows:**
- §1 `ord4A3_same_multiset_on_matter`: for every `M ∈ ord4A3`, on all `128` `isOddN6` roots in `rl`, the sorted tuple of `[daySum v, daySum (M *ᵥ v), daySum (M^2 *ᵥ v), daySum (M^3 *ᵥ v)]` is `[F, F+1, F+2, F+3]` and equals `C4`'s sorted tuple; on all `40` `A3`-fixed roots all `6` give the same constant tuple; and `72`.
- §2 `ord4A3_consecutive_iff`: for `M ∈ ord4A3`, all `128` `isOddN6` roots satisfy `isFwdStepTuple` or `isRevStepTuple` under `M` iff `M = C4 ∨ M = C4inv`.
- §3 `rank4_is_pair_property`: bundles `all256_ownC3_gram_circulant` (`256/256` give `[30,24,22,24]`, `det = 25600 > 0`) with `all256_fixedC4_gram_counts` (`128` give `[30,24,22,24]`, `64` give `[30,21,28,21]`, and `64` give `[30,25,20,25]` with `circDet 30 25 20 = 0`, rank `3`).
**Does not show:**
- `ord4A3`, `C4`, `C4inv`, `BipPlus`, `BipMinus`, `NonCox1`, `NonCox2`, `dayVec`, `entries256`, and `inducedC3` from earlier stage.
- Exhaustive scan of all `18,240` order-`4` elements in `C_{W(E8)}(<s_1, s_2>) = <s_1, s_2> × W(D6)` (`6` multiset hits, `2` consecutive-step hits `C4, C4inv`), computed in `sims/earlier stage/R2/run.py`.
**Rests on:** TurnOfFourChoice
-/

namespace Physics.Tick.TheArrangementRoundTheSquare

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.NoFamilySafeTickFrame (entries256)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulVec8_eq mulMat8 pair8 pair_eq_pair8)
open Physics.Stack.TheLatchTurnsInFour (dayVec daySum daySum_eq_pair_dayVec)
open Physics.Tick.TheSquareOfTheCopies (C4 C4inv)
open Physics.Tick.TheJoint (a3RootsList)
open Physics.Tick.WhichTurnOfFour
  (ord4A3 BipPlus BipMinus NonCox1 NonCox2 circDet ord4A3_card_6 ord4A3_grams_and_dets)
open Physics.Tick.TheLadderOfFour
  (isOddN6 isFwdStepTuple isRevStepTuple)
open Physics.Tick.TheOrderOfTheNine
  (gramRowOf all256_ownC3_gram_circulant all256_fixedC4_gram_counts)
open Physics.Tick.TheTickIsTheSquareTimesTheRest (inducedC3)

set_option maxHeartbeats 4000000

def dayTuple4 (M : Mat8) (v : Vec8) : ℤ × ℤ × ℤ × ℤ :=
  let M2 := mulMat8 M M
  let M3 := mulMat8 M2 M
  (pair8 v dayVec, pair8 (mulVec8 M v) dayVec, pair8 (mulVec8 M2 v) dayVec, pair8 (mulVec8 M3 v) dayVec)

def min4 (t : ℤ × ℤ × ℤ × ℤ) : ℤ := min (min t.1 t.2.1) (min t.2.2.1 t.2.2.2)

private def insSort (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insSort x ys

def sort4 (t : ℤ × ℤ × ℤ × ℤ) : List ℤ :=
  insSort t.1 (insSort t.2.1 (insSort t.2.2.1 [t.2.2.2]))

def isConsec4 (t : ℤ × ℤ × ℤ × ℤ) : Bool :=
  isFwdStepTuple t.1 t.2.1 t.2.2.1 t.2.2.2 || isRevStepTuple t.1 t.2.1 t.2.2.1 t.2.2.2

private def fixed40 (v : Vec8) : Bool :=
  decide (mulVec8 C4 v = v)

private lemma multiset_check_all :
    (ord4A3.all fun M =>
      rl.all fun v =>
        let t := dayTuple4 M v
        if isOddN6 v then
          let f := min4 t
          decide (sort4 t = [f, f + 1, f + 2, f + 3])
        else if fixed40 v then
          let f0 := pair8 v dayVec
          decide (t = (f0, f0, f0, f0))
        else true) = true := by
  decide +kernel

private lemma change_72_check :
    (rl.filter fun v =>
      !(ord4A3.all fun M => decide (sort4 (dayTuple4 M v) = sort4 (dayTuple4 C4 v)))).length = 72 := by
  decide +kernel

theorem ord4A3_same_multiset_on_matter :
    (∀ M ∈ ord4A3, ∀ v ∈ rl, isOddN6 v = true →
      let t := dayTuple4 M v
      let f := min4 t
      sort4 t = [f, f + 1, f + 2, f + 3]) ∧
    (∀ M ∈ ord4A3, ∀ v ∈ rl, fixed40 v = true →
      dayTuple4 M v = (daySum v, daySum v, daySum v, daySum v)) ∧
    (rl.filter fun v =>
      !(ord4A3.all fun M => decide (sort4 (dayTuple4 M v) = sort4 (dayTuple4 C4 v)))).length = 72 := by
  refine ⟨?_, ?_, change_72_check⟩
  · intro M hM v hv hodd
    have h := of_decide_eq_true (by
      have hm := List.all_eq_true.mp (List.all_eq_true.mp multiset_check_all M hM) v hv
      simpa [hodd] using hm)
    exact h
  · intro M hM v hv hfix
    have hnodd : isOddN6 v = false := by
      have h0 : (rl.all fun u => !(isOddN6 u && fixed40 u)) = true := by decide +kernel
      have hu := List.all_eq_true.mp h0 v hv
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_true] at hu
      rcases hu with h | h
      · exact h
      · simp [hfix] at h
    have h := of_decide_eq_true (by
      have hm := List.all_eq_true.mp (List.all_eq_true.mp multiset_check_all M hM) v hv
      simpa [hnodd, hfix] using hm)
    have hds : daySum v = pair8 v dayVec := by rw [daySum_eq_pair_dayVec, pair_eq_pair8]
    simpa [hds] using h

private lemma consec_check_all :
    (ord4A3.all fun M =>
      decide ((rl.all fun v => if isOddN6 v then isConsec4 (dayTuple4 M v) else true) ↔
        (M = C4 ∨ M = C4inv))) = true := by
  decide +kernel

theorem ord4A3_consecutive_iff (M : Mat8) (hM : M ∈ ord4A3) :
    (∀ v ∈ rl, isOddN6 v = true → isConsec4 (dayTuple4 M v) = true) ↔
    (M = C4 ∨ M = C4inv) := by
  have hc := of_decide_eq_true (List.all_eq_true.mp consec_check_all M hM)
  constructor
  · intro h
    apply hc.mp
    apply List.all_eq_true.mpr
    intro v hv
    by_cases hodd : isOddN6 v = true
    · simp [hodd, h v hv hodd]
    · have hf : isOddN6 v = false := Bool.eq_false_iff.mpr hodd
      simp [hf]
  · intro h v hv hodd
    have hall := hc.mpr h
    have hv' := List.all_eq_true.mp hall v hv
    simpa [hodd] using hv'

theorem rank4_is_pair_property :
    (∀ e ∈ entries256, gramRowOf (inducedC3 e.1) e.2 = [30, 24, 22, 24]) ∧
    circDet 30 24 22 = 25600 ∧
    (entries256.filter fun e => decide (gramRowOf C4 e.2 = [30, 24, 22, 24])).length = 128 ∧
    (entries256.filter fun e => decide (gramRowOf C4 e.2 = [30, 21, 28, 21])).length = 64 ∧
    (entries256.filter fun e => decide (gramRowOf C4 e.2 = [30, 25, 20, 25])).length = 64 ∧
    circDet 30 25 20 = 0 := by
  refine ⟨all256_ownC3_gram_circulant, by decide,
    all256_fixedC4_gram_counts.1, all256_fixedC4_gram_counts.2.1, all256_fixedC4_gram_counts.2.2,
    by decide⟩

end Physics.Tick.TheArrangementRoundTheSquare
