import Mathlib
import Physics.Tick.WhichTurnOfFour
import Physics.Tick.TheLadderOfFour
import Physics.Tick.TheArrangementRoundTheSquare

/-!
# Ladder of Four in Every Cyclic Turn (`LadderInEveryTurn`)

**Records:** CRY-1610
**Shows:**
- Proves the main results (coxeterProds6_mem_ord4A3, ladder_set_invariant_check, ladder_in_every_turn) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.LadderInEveryTurn

open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8)
open Physics.Tick.TheSquareOfTheCopies (C4)
open Physics.Tick.WhichTurnOfFour (isOrd4 ord4A3 coxeterProds6 coxeterProds_card_4 ord4A3_card_6)
open Physics.Tick.TheLadderOfFour (isOddN6)
open Physics.Tick.TheArrangementRoundTheSquare
  (dayTuple4 min4 sort4 ord4A3_same_multiset_on_matter)

set_option maxHeartbeats 4000000

def isLadderFor (M : Mat8) (v : Vec8) : Bool :=
  let t := dayTuple4 M v
  let f := min4 t
  decide (sort4 t = [f, f + 1, f + 2, f + 3])

private lemma coxeterProds6_mem_ord4A3 :
    ∀ M ∈ coxeterProds6, isOrd4 M = true ∧ M ∈ ord4A3 := by
  have h1 : (coxeterProds6.all isOrd4) = true := by decide +kernel
  have h2 : (coxeterProds6.all fun M => decide (M ∈ ord4A3)) = true := by decide +kernel
  intro M hM
  exact ⟨List.all_eq_true.mp h1 M hM, of_decide_eq_true (List.all_eq_true.mp h2 M hM)⟩

private lemma ladder_set_invariant_check :
    (coxeterProds6.all fun M =>
      decide ((rl.filter (isLadderFor M)) = rl.filter isOddN6)) = true := by
  decide +kernel

/-- **Ladder in every cyclic turn of four (`CRY-1515`)**:
    (1) All six permutations `coxeterProds6` of `(s_7, s_8, s_0)` have order `4` (and form `4`
        distinct elements of `ord4A3`).
    (2) Every `M ∈ coxeterProds6` singles out the identical `128` ladder roots (`rl.filter isOddN6`),
        each yielding `[f, f + 1, f + 2, f + 3]` matching `C4`'s sorted frame. -/
theorem ladder_in_every_turn :
    coxeterProds6.length = 6 ∧
    coxeterProds6.eraseDup.length = 4 ∧
    (∀ M ∈ coxeterProds6, isOrd4 M = true) ∧
    (∀ M ∈ coxeterProds6, rl.filter (isLadderFor M) = rl.filter isOddN6 ∧
      (rl.filter (isLadderFor M)).length = 128) ∧
    (∀ M ∈ coxeterProds6, ∀ v ∈ rl, isOddN6 v = true →
      sort4 (dayTuple4 M v) = sort4 (dayTuple4 C4 v)) := by
  have hcard : (rl.filter isOddN6).length = 128 := by decide +kernel
  have hC4mem : C4 ∈ ord4A3 := by decide +kernel
  refine ⟨by decide, coxeterProds_card_4.1, fun M hM => (coxeterProds6_mem_ord4A3 M hM).1, ?_, ?_⟩
  · intro M hM
    have heq := of_decide_eq_true (List.all_eq_true.mp ladder_set_invariant_check M hM)
    exact ⟨heq, by rw [heq]; exact hcard⟩
  · intro M hM v hv hodd
    have hMmem := (coxeterProds6_mem_ord4A3 M hM).2
    have h1 := ord4A3_same_multiset_on_matter.1 M hMmem v hv hodd
    have h2 := ord4A3_same_multiset_on_matter.1 C4 hC4mem v hv hodd
    have hmin : (coxeterProds6.all fun X =>
        rl.all fun u => if isOddN6 u then decide (min4 (dayTuple4 X u) = min4 (dayTuple4 C4 u)) else true) = true := by
      decide +kernel
    have hmeq := of_decide_eq_true (by
      simpa [hodd] using List.all_eq_true.mp (List.all_eq_true.mp hmin M hM) v hv)
    rw [h1, h2, hmeq]

end Physics.Tick.LadderInEveryTurn
