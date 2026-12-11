import TopDown.Matter.MatterNumbers

/-!
# The carriers as moves between the χ of a cell (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-054, MAT-057
**Shows:**
- Formalises top-down statements including move_keeps_count, move_keeps_even, move_charge, within_three, within_two, three_and_two.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Matter.Carriers

open Finset TopDown.Matter.HubCount

/-- A move from `b` to `a`: a kind that has `b` and not `a` becomes the kind with `a` and not
`b`. -/
def moveKind (a b : Fin 5) (s : Finset (Fin 5)) : Finset (Fin 5) :=
  if b ∈ s ∧ a ∉ s then insert a (s.erase b) else s

/-- **A move keeps the count.** -/
theorem move_keeps_count (a b : Fin 5) (s : Finset (Fin 5)) : (moveKind a b s).card = s.card := by
  unfold moveKind
  split_ifs with h
  · obtain ⟨hb, ha⟩ := h
    have ha' : a ∉ s.erase b := fun h' => ha (mem_of_mem_erase h')
    rw [card_insert_of_notMem ha', card_erase_of_mem hb]
    have : 0 < s.card := card_pos.mpr ⟨b, hb⟩
    omega
  · rfl

/-- **An even choice stays even.** -/
theorem move_keeps_even (a b : Fin 5) (s : Finset (Fin 5)) (h : s.card % 2 = 0) :
    (moveKind a b s).card % 2 = 0 := by rw [move_keeps_count]; exact h

/-- **A move changes a charge by `w a − w b`.** -/
theorem move_charge (w : Fin 5 → ℤ) (a b : Fin 5) (s : Finset (Fin 5)) (hb : b ∈ s)
    (ha : a ∉ s) : ∑ c ∈ moveKind a b s, w c = ∑ c ∈ s, w c + w a - w b := by
  unfold moveKind
  rw [if_pos (And.intro hb ha)]
  have ha' : a ∉ s.erase b := fun h' => ha (mem_of_mem_erase h')
  rw [sum_insert ha', ← add_sum_erase s w hb]
  ring

/-- **Among the three alike: no charge.** (In thirds of a unit.) -/
theorem within_three : w5 0 - w5 1 = 0 ∧ w5 0 - w5 2 = 0 ∧ w5 1 - w5 2 = 0 := by decide

/-- **Between the fourth and the fifth: one unit.** -/
theorem within_two : w5 3 - w5 4 = 3 := by decide

/-- **Between the three and the two: four thirds, and one third.** -/
theorem three_and_two : w5 3 - w5 0 = 4 ∧ w5 4 - w5 0 = 1 := by decide

/-- **The W turns down into up**: (a colour, the fifth), charge −⅓, to (that colour, the fourth),
charge ⅔. -/
theorem w_turns_down_into_up :
    moveKind 3 4 {0, 4} = {0, 3} ∧ ∑ c ∈ ({0, 4} : Finset (Fin 5)), w5 c = -1 ∧
      ∑ c ∈ ({0, 3} : Finset (Fin 5)), w5 c = 2 := by decide

/-- **The W turns the neutrino into the electron**: all but the fifth, charge 0, to all but the
fourth, charge −1, by the move from the fourth to the fifth. -/
theorem w_turns_neutrino_into_electron :
    moveKind 4 3 {0, 1, 2, 3} = {0, 1, 2, 4} ∧
      ∑ c ∈ ({0, 1, 2, 3} : Finset (Fin 5)), w5 c = 0 ∧
      ∑ c ∈ ({0, 1, 2, 4} : Finset (Fin 5)), w5 c = -3 := by decide

/-- **The gluon turns one colour into another** and nothing else. -/
theorem gluon_turns_colour :
    moveKind 1 0 {0, 3} = {1, 3} ∧ ∑ c ∈ ({0, 3} : Finset (Fin 5)), w5 c =
      ∑ c ∈ ({1, 3} : Finset (Fin 5)), w5 c := by decide

end TopDown.Matter.Carriers
