import TopDown.Matter.MatterNumbers

/-!
# The complement of a kind, and the table of the sixteen kinds (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-076, MAT-087
**Shows:**
- `w5_sum`: the five weights add to nothing.
- `charge_compl`: the choice left out by a kind carries minus its charge (any subset).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- The table of the sixteen even choices with their charges is proven (ComplementCharge.table_even). Open: the list of bodies beyond the charges (hands, generations, masses), and marking what each entry rests on.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Matter.ComplementCharge

open Finset TopDown.Matter.HubCount

/-- The charge, in thirds, of a choice among the five: the sum of its weights. -/
def charge (s : Finset (Fin 5)) : ℤ := ∑ a ∈ s, w5 a

/-- **The five weights add to nothing.** -/
theorem w5_sum : ∑ a, w5 a = 0 := by decide

/-- **The complement of a choice carries minus its charge**, forced by the five adding to
nothing. -/
theorem charge_compl (s : Finset (Fin 5)) : charge sᶜ = - charge s := by
  have h : ∑ a ∈ sᶜ, w5 a + ∑ a ∈ s, w5 a = ∑ a, w5 a :=
    Finset.sum_compl_add_sum s w5
  unfold charge
  rw [w5_sum] at h
  linarith

/-- The same, in the rational charge `Q` of `MatterNumbers`. -/
theorem charge_compl_Q (s : Finset (Fin 5)) :
    ∑ a ∈ sᶜ, TopDown.Matter.MatterNumbers.Q a = - ∑ a ∈ s, TopDown.Matter.MatterNumbers.Q a := by
  have h : ∑ a ∈ sᶜ, TopDown.Matter.MatterNumbers.Q a + ∑ a ∈ s, TopDown.Matter.MatterNumbers.Q a
      = ∑ a, TopDown.Matter.MatterNumbers.Q a := Finset.sum_compl_add_sum s _
  have h0 : ∑ a, TopDown.Matter.MatterNumbers.Q a = 0 := by
    simp [Fin.sum_univ_five, TopDown.Matter.MatterNumbers.Q]; norm_num
  rw [h0] at h
  linarith

/-- The complement has `5 − card` members. -/
theorem card_compl (s : Finset (Fin 5)) : sᶜ.card = 5 - s.card := by
  have := Finset.card_compl s
  simpa using this

/-- **The complement of an even choice among five is odd.** -/
theorem compl_even_odd (s : Finset (Fin 5)) (h : s.card % 2 = 0) : sᶜ.card % 2 = 1 := by
  have h1 := card_compl s
  have h2 : s.card ≤ 5 := by simpa using Finset.card_le_univ s
  omega

/-- **The complement of an odd choice is even.** -/
theorem compl_odd_even (s : Finset (Fin 5)) (h : s.card % 2 = 1) : sᶜ.card % 2 = 0 := by
  have h1 := card_compl s
  have h2 : s.card ≤ 5 := by simpa using Finset.card_le_univ s
  omega

/-- The even choices among five. -/
def evens : Finset (Finset (Fin 5)) :=
  (univ : Finset (Fin 5)).powerset.filter (fun s => s.card % 2 = 0)

/-- The odd choices among five. -/
def odds : Finset (Finset (Fin 5)) :=
  (univ : Finset (Fin 5)).powerset.filter (fun s => s.card % 2 = 1)

/-- There are sixteen odd choices, as many as even ones. -/
theorem odd_card : odds.card = 16 := by decide

/-- **Complement is a bijection from the even choices onto the odd ones.** -/
theorem compl_bijOn : Set.BijOn (fun s : Finset (Fin 5) => sᶜ) (↑evens) (↑odds) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [evens, odds, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset] at hs ⊢
    exact ⟨Finset.subset_univ _, compl_even_odd s hs.2⟩
  · intro s _ t _ h
    simpa using h
  · intro t ht
    simp only [odds, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset] at ht
    refine ⟨tᶜ, ?_, compl_compl t⟩
    simp only [evens, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _, compl_odd_even t ht.2⟩

/-- **The sixteen odd choices carry exactly the negatives of the charges of the sixteen even
ones** (as multisets of charges, so with multiplicity). -/
theorem odd_charges_are_negatives :
    odds.val.map charge = (evens.val.map charge).map (fun c => -c) := by
  decide

/-- The same, by counts: as many odd choices of charge `-k` as even ones of charge `k`. -/
theorem odd_count_neg (k : ℤ) :
    (odds.filter (fun s => charge s = -k)).card = (evens.filter (fun s => charge s = k)).card := by
  apply Finset.card_bij (fun s _ => sᶜ)
  · intro s hs
    simp only [odds, evens, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
    refine ⟨⟨Finset.subset_univ _, compl_odd_even s hs.1.2⟩, ?_⟩
    rw [charge_compl, hs.2]; ring
  · intro s _ t _ h
    simpa using h
  · intro t ht
    simp only [evens, Finset.mem_filter, Finset.mem_powerset] at ht
    refine ⟨tᶜ, ?_, compl_compl t⟩
    simp only [odds, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨Finset.subset_univ _, compl_even_odd t ht.1.2⟩, ?_⟩
    rw [charge_compl, ht.2]

/-- **The table of the sixteen kinds**, each choice with its charge in thirds of a charge.
Slots 0, 1, 2 are the three alike (weight −1 each), slot 3 weight 3, slot 4 weight 0. -/
def table : List (Finset (Fin 5) × ℤ) :=
  [ (∅, 0),
    ({0, 1}, -2), ({0, 2}, -2), ({1, 2}, -2),
    ({0, 3}, 2), ({1, 3}, 2), ({2, 3}, 2),
    ({0, 4}, -1), ({1, 4}, -1), ({2, 4}, -1),
    ({3, 4}, 3),
    ({0, 1, 2, 3}, 0), ({0, 1, 2, 4}, -3),
    ({0, 1, 3, 4}, 1), ({0, 2, 3, 4}, 1), ({1, 2, 3, 4}, 1) ]

/-- **The sixteen even choices with their charges**: the table is exactly the set of all even
choices among five, each paired with the sum of its weights. By a finite check. -/
theorem table_even : table.toFinset = evens.image (fun s => (s, charge s)) := by
  decide

/-- The table has sixteen entries, none repeated. -/
theorem table_nodup : table.length = 16 ∧ table.Nodup := by decide

/-- Each entry of the table has the sum of its weights as its charge. -/
theorem table_ok : ∀ e ∈ table, e.2 = charge e.1 := by decide

/-- The table's charges, in thirds: `−3` once, `−2` three times, `−1` three times, `0` twice,
`1` three times, `2` three times, `3` once (agrees with `HubCount.generation_charges`). -/
theorem table_counts :
    (table.filter (fun e => e.2 = -3)).length = 1 ∧ (table.filter (fun e => e.2 = -2)).length = 3 ∧
    (table.filter (fun e => e.2 = -1)).length = 3 ∧ (table.filter (fun e => e.2 = 0)).length = 2 ∧
    (table.filter (fun e => e.2 = 1)).length = 3 ∧ (table.filter (fun e => e.2 = 2)).length = 3 ∧
    (table.filter (fun e => e.2 = 3)).length = 1 := by decide

end TopDown.Matter.ComplementCharge
