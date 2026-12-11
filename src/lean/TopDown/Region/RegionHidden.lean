import Mathlib

/-!
# What a box can hide (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-022
**Shows:**
- Formalises top-down statements including hidden_kept, inner_split.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Region.RegionHidden

variable {ι : Type*} [Fintype ι]

/-- One step: what arrives at `y` from `x`. -/
noncomputable def step (q : ℝ) (a : ι → ι → ℝ) (y x : ι) : ℝ := 2 / q * ∑ z, a x z - a x y

/-- **A filling that adds up to nothing both ways stays, and shows nothing.** -/
theorem hidden_kept (q : ℝ) (a : ι → ι → ℝ) (hr : ∀ x, ∑ y, a x y = 0)
    (hs : ∀ y, ∑ x, a x y = 0) :
    (∀ y x, step q a y x = -a x y) ∧ (∀ y, ∑ x, step q a y x = 0) ∧
      (∀ x, ∑ y, step q a y x = 0) := by
  have h1 : ∀ y x, step q a y x = -a x y := by
    intro y x; unfold step; rw [hr x]; ring
  refine ⟨h1, ?_, ?_⟩
  · intro y
    simp only [h1, Finset.sum_neg_distrib, hs y, neg_zero]
  · intro x
    simp only [h1, Finset.sum_neg_distrib, hr x, neg_zero]

/-- **The inner amounts split** into twice the loops and twice the places less one. -/
theorem inner_split (nI n : ℝ) : 2 * nI = 2 * (nI - n + 1) + 2 * (n - 1) := by ring

end TopDown.Region.RegionHidden
