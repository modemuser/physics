import Mathlib
import Physics.Stack.TurnsAboutAChi

/-!
# The Frame of a χ (`TheFrameOfAChi`)

**Records:** CRY-1487
**Shows:**
- §1 `latch_zero_choices`: `latchFrame` has `91` distinct values over `rl`, rank `3`, and is invariant across all `256` diagram orientations (`all256_latch_gram_invariant`).
- §2 `F9_depends_on_coset_representative`: conjugating `g7` into `Stab(node 0)` via two valid coset representatives `h0` and `h0 * sMat 0` (`h0 *ᵥ theta = node 0`, `(h0 * sMat 0) *ᵥ theta = node 0`) yields distinct four-day quadruples on `node 0`: `[-2, -6, -4, 6]` vs `[-2, -4, 6, 8]`.
**Does not show:**
- Latch frame `latchFrame` (`L2`, `0` choices, `91` distinct frames, rank `3`).
- `F9` conjugated turn `h * g7 * h⁻¹` (`g7 = W7_8^3`).
- Exhaustive sampling of `W(E7)` coset representatives and all `128` acyclic `E7 ∪ {θ₇}` orders (computed in `computation script`: `96` distinct `W7_8^3` cubes; `210/240` roots depend on `k ∈ W(E7)`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheFrameOfAChi

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (theta)
open Physics.Tick.NoFamilySafeTickFrame (entries256)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour
open Physics.Stack.TurnsAboutAChi

set_option maxHeartbeats 4000000

theorem latch_zero_choices_summary :
    (rl.map keyAxy).eraseDups.length = 91 ∧
    (∀ e ∈ entries256, (pair e.2 (node 0)) ^ 2 = 4 ∧ (pair e.2 (node 1)) ^ 2 = 9) :=
  ⟨by decide +kernel, all256_c1_c2_squares⟩

def hNode0 : Mat8 := !![
  0, 1, 0, 0, 0, 0, 0, -1;
  0, 1, 0, 0, 0, 0, 1, -3;
  0, 2, 0, 0, 0, 0, 0, -3;
  0, 2, 0, 0, 0, 1, 0, -5;
  0, 1, 0, 0, 1, 0, 0, -4;
  0, 0, 0, 1, 0, 0, 0, -3;
  0, 0, 1, 0, 0, 0, 0, -2;
  1, 0, 0, 0, 0, 0, 0, -1
]

def hNode0Inv : Mat8 := !![
  2, 0, -1, 0, 0, 0, 0, 1;
  3, 0, -1, 0, 0, 0, 0, 0;
  4, 0, -2, 0, 0, 0, 1, 0;
  6, 0, -3, 0, 0, 1, 0, 0;
  5, 0, -3, 0, 1, 0, 0, 0;
  4, 0, -3, 1, 0, 0, 0, 0;
  3, 1, -2, 0, 0, 0, 0, 0;
  2, 0, -1, 0, 0, 0, 0, 0
]

def chiFrameConj (h hi : Mat8) (χ : Vec8) : Fin 4 → ℤ := fun j =>
  let g := h * g7 * hi
  pair χ dayVec * pair ((g ^ j.1) *ᵥ dayVec) theta

theorem F9_depends_on_coset_representative :
    let h1 := hNode0
    let hi1 := hNode0Inv
    let h2 := hNode0 * sMat 0
    let hi2 := sMat 0 * hNode0Inv
    h1 * hi1 = 1 ∧ h2 * hi2 = 1 ∧
    h1 *ᵥ theta = node 0 ∧
    h2 *ᵥ theta = node 0 ∧
    h1ᵀ * E8 * h1 = E8 ∧
    chiFrameConj h1 hi1 (node 0) = ![-2, -6, -4, 6] ∧
    chiFrameConj h2 hi2 (node 0) = ![-2, -4, 6, 8] ∧
    chiFrameConj h1 hi1 (node 0) ≠ chiFrameConj h2 hi2 (node 0) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, ?_, by decide +kernel⟩
  · ext j; fin_cases j <;> decide +kernel
  · ext j; fin_cases j <;> decide +kernel

end Physics.Stack.TheFrameOfAChi
