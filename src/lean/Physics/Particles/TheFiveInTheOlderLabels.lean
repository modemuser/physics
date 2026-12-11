import Mathlib
import Physics.Particles.TheFiveChi
import Physics.Particles.LabelsCarried

/-!
# The Five in the Older Labels (`TheFiveInTheOlderLabels`)

**Records:** CRY-1682
**Shows:**
- Proves the main results (the_five_in_the_older_labels) on the module's objects.
**Does not show:**
- Does not re-prove old-label generation names (`old_label` is in Python `core/labels.py`). No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TheFiveInTheOlderLabels

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (theta)
open Physics.Tick.CountsOfARoot (Vec8)
open Physics.Particles.LabelsCarried (gNMat)
open Physics.Particles.TheFiveChi (chiFive bDay the_five_chi)

/-- Bourbaki simple root `α_k` (`k : Fin 8`, i.e., Bourbaki node `k + 1`). -/
def alphaRoot (k : Fin 8) : Vec8 := fun i => if i = k then 1 else 0

/-- The five partial sums along Bourbaki node `5` (`k=4`), `6` (`k=0`), `7` (`k=1`), `8` (`k=2`),
    and the affine node `-θ` (`k=3`), indexed to match `gNMat *ᵥ chiFive k`. -/
def oldFive : Fin 5 → Vec8
  | 0 => alphaRoot 4 + alphaRoot 5
  | 1 => alphaRoot 4 + alphaRoot 5 + alphaRoot 6
  | 2 => alphaRoot 4 + alphaRoot 5 + alphaRoot 6 + alphaRoot 7
  | 3 => alphaRoot 4 + alphaRoot 5 + alphaRoot 6 + alphaRoot 7 - theta
  | 4 => alphaRoot 4

/-- **Main theorem (`F7`, `CRY-1625` L7):**
    1. `gNMat *ᵥ chiFive k = oldFive k` for every `k : Fin 5` (explicit partial-sum expressions
       along Bourbaki nodes `5, 6, 7, 8` and the affine node `-θ`).
    2. Each `oldFive k ∈ rl`, `pair (oldFive j) (oldFive k) = if j = k then 2 else 1`, and
       `∑ k : Fin 5, oldFive k = gNMat *ᵥ (-bDay)`. -/
theorem the_five_in_the_older_labels :
    (∀ k : Fin 5, gNMat *ᵥ chiFive k = oldFive k) ∧
    (gNMat *ᵥ chiFive 4 = alphaRoot 4) ∧
    (gNMat *ᵥ chiFive 0 = alphaRoot 4 + alphaRoot 5) ∧
    (gNMat *ᵥ chiFive 1 = alphaRoot 4 + alphaRoot 5 + alphaRoot 6) ∧
    (gNMat *ᵥ chiFive 2 = alphaRoot 4 + alphaRoot 5 + alphaRoot 6 + alphaRoot 7) ∧
    (gNMat *ᵥ chiFive 3 = alphaRoot 4 + alphaRoot 5 + alphaRoot 6 + alphaRoot 7 - theta) ∧
    (∀ k : Fin 5, oldFive k ∈ rl) ∧
    (∀ j k : Fin 5, pair (oldFive j) (oldFive k) = if j = k then 2 else 1) ∧
    (∑ k : Fin 5, oldFive k = gNMat *ᵥ (-bDay)) := by
  have hmap : ∀ k : Fin 5, gNMat *ᵥ chiFive k = oldFive k := by
    intro k
    fin_cases k <;> decide +kernel
  refine ⟨hmap, hmap 4, hmap 0, hmap 1, hmap 2, hmap 3, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> decide +kernel
  · intro j k; fin_cases j <;> fin_cases k <;> decide +kernel
  · have hb : ∑ k : Fin 5, chiFive k = -bDay := by
      rw [the_five_chi.2.2.2.2.2.1]; simp
    calc ∑ k : Fin 5, oldFive k
        = ∑ k : Fin 5, gNMat *ᵥ chiFive k := Finset.sum_congr rfl fun k _ => (hmap k).symm
      _ = gNMat *ᵥ (∑ k : Fin 5, chiFive k) := by rw [← Matrix.mulVec_sum]
      _ = gNMat *ᵥ (-bDay) := by rw [hb]

end Physics.Particles.TheFiveInTheOlderLabels
