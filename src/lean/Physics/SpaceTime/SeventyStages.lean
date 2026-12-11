import Mathlib
import Physics.SpaceTime.SeventySubStages

/-!
# Seventy Four-Link Sub-Stages inside `E_{16}` (`SeventyStages`)

**Records:** CRY-1609
**Shows:**
- Proves the main results (seventy_stages_collected) on the module's objects.
**Does not show:**
- Integer saturation `E_8^⊥ = span_ℤ(e16Links)` for `n = 16` (`K4` works on `e16Links`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.SeventyStages

open Physics.SpaceTime.SeventySubStages

/-- **Seventy sub-stages of our kind in `E_{16}` (`CRY-899`, `CRY-901`, `CRY-1518`)**:
    `8` null links with Gram `1 - J_8` (`det = -7`); `70` four-link subsets each with Gram `1 - J_4`
    (`det = -3`); overlap distribution `1, 16, 36, 16, 1` with signatures `(2,1)`, `(1,1)`, null, point. -/
theorem seventy_stages_collected :
    ((Physics.SpaceTime.SpaceTimeNullLinks.linkGramD 7 = Physics.SpaceTime.NullLinksAllStoreys.N ℤ) ∧
      (Physics.SpaceTime.SpaceTimeNullLinks.linkGramD 7).det = -7) ∧
    (allKinds.card = 70 ∧
      ∀ S ∈ allKinds, subsetGram S = (Physics.SpaceTime.NullLinksAllStoreys.N ℤ) ∧
        (subsetGram S).det = -3) ∧
    ((allKinds.filter fun S => decide ((ours ∩ S).card = 4)).card = 1 ∧
      (allKinds.filter fun S => decide ((ours ∩ S).card = 3)).card = 16 ∧
      (allKinds.filter fun S => decide ((ours ∩ S).card = 2)).card = 36 ∧
      (allKinds.filter fun S => decide ((ours ∩ S).card = 1)).card = 16 ∧
      (allKinds.filter fun S => decide ((ours ∩ S).card = 0)).card = 1) := by
  refine ⟨⟨e16Links_gram, e16Links_det⟩, ⟨allKinds_card_70, ?_⟩, ?_⟩
  · intro S hS
    exact ⟨subsetGram_eq_N S, det_four_link_substage S hS⟩
  · exact ⟨overlap_counts.1, overlap_counts.2.1, overlap_counts.2.2.1,
      overlap_counts.2.2.2.1, overlap_counts.2.2.2.2⟩

end Physics.SpaceTime.SeventyStages
