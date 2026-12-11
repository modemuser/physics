import TopDown.Chi.ChiOnLinks

/-!
# The hub of the E8 construction against the χ of a cell: what can be checked (counts and one identity) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-230, MAT-048, MAT-051
**Shows:**
- Formalises top-down statements including eight_is_four_lines, chords, sixteen_from_four, scatter_any_swap, even_of_five, pairs_three_two.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Tried (run 1274, second read): the box's output weights, overlaps and slot-permutation orbits on the 16 keys; with the latch (put in) the box marks the latch's key and, by the phase bit, the key at a quarter turn, so the keys split 1 + 1 +.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Matter.HubCount

open Finset

/-- Eight links are four lines of two. -/
theorem eight_is_four_lines : 8 = 4 * 2 := by decide

/-- Eight keys have 256 chords. -/
theorem chords : 2 ^ 8 = 256 := by decide

/-- Four slots have sixteen. -/
theorem sixteen_from_four : 2 ^ 4 = 16 := by decide

/-- **The scattering is alike under any swap of the links.** -/
theorem scatter_any_swap {ι : Type*} [Fintype ι] (f : ι → ℝ) (σ : Equiv.Perm ι) (i : ι) :
    TopDown.Chi.ChiOnLinks.out (f ∘ σ) i = TopDown.Chi.ChiOnLinks.out f (σ i) := by
  unfold TopDown.Chi.ChiOnLinks.out
  have h : ∑ j, (f ∘ σ) j = ∑ j, f j := Equiv.sum_comp σ f
  rw [h]
  rfl

/-- The even choices among five are sixteen. -/
theorem even_of_five :
    ((univ : Finset (Fin 5)).powerset.filter (fun s => s.card % 2 = 0)).card = 16 := by decide

/-- Ten pairs, as three and two. -/
theorem pairs_three_two : Nat.choose 5 2 = Nat.choose 3 2 + 3 * 2 + Nat.choose 2 2 := by decide

/-- Ten pairs, as four and one. -/
theorem pairs_four_one : Nat.choose 5 2 = Nat.choose 4 2 + 4 * 1 := by decide

/-- Five tables have four charges. -/
theorem four_charges : 5 - 1 = 4 := by decide

/-- Three times the charge of each of the five things. -/
def w5 : Fin 5 → ℤ := ![-1, -1, -1, 3, 0]

/-- How many even choices among the five have three times the charge `k`. -/
def kinds (k : ℤ) : ℕ :=
  ((univ : Finset (Fin 5)).powerset.filter
    (fun s => s.card % 2 = 0 ∧ ∑ a ∈ s, w5 a = k)).card

/-- **TEXTBOOK. The sixteen kinds carry the charges of one generation.** -/
theorem generation_charges :
    kinds (-3) = 1 ∧ kinds (-2) = 3 ∧ kinds (-1) = 3 ∧ kinds 0 = 2 ∧ kinds 1 = 3 ∧
      kinds 2 = 3 ∧ kinds 3 = 1 := by
  decide

end TopDown.Matter.HubCount
