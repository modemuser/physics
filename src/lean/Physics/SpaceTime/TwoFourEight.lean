import Mathlib
import Physics.SpaceTime.SpinNeedsADivisionAlgebra
import Physics.SpaceTime.RadonHurwitzWalks
import Physics.SpaceTime.OddHasNoTurn
import Physics.SpaceTime.SixHasOne

/-!
# The Stages `k = 1, 2, 4, 8`

**Records:** CRY-1608
**Shows:**
- Proves the main results (turns_le_eight_iff, two_four_eight_and_walks) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TwoFourEight

open Physics.SpaceTime.SpinNeedsADivisionAlgebra
  (HasAnticommutingComplexStructures complexLInt quatLInt octLInt
   hasAnticommuting_one hasAnticommuting_two hasAnticommuting_four hasAnticommuting_eight
   radon_hurwitz_step)
open Physics.SpaceTime.RadonHurwitzWalks (e10_link_simplex e16_link_simplex)
open Physics.SpaceTime.OddHasNoTurn (odd_dim_no_mul_neg_one)
open Physics.SpaceTime.SixHasOne (six_has_no_two_anticommuting_turns)

/-- Explicit classification on `1 ≤ k ≤ 8` joining `K1`, `K2`, and `SpinNeedsADivisionAlgebra`:
    `k - 1` anticommuting turns of square `-1` exist iff `k ∈ {1, 2, 4, 8}`. -/
theorem turns_le_eight_iff (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    HasAnticommutingComplexStructures k ↔ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 := by
  constructor
  · intro ⟨L, hsq, hanti⟩
    have hcase : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd (hsq 0) (odd_dim_no_mul_neg_one 3 (by decide) (L 0))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (hsq 0) (odd_dim_no_mul_neg_one 5 (by decide) (L 0))
    · exact absurd (hanti ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide))
        (fun h => six_has_no_two_anticommuting_turns (L 0) (L 1) (hsq 0) (hsq 1) h)
    · exact absurd (hsq 0) (odd_dim_no_mul_neg_one 7 (by decide) (L 0))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact hasAnticommuting_one
    · exact hasAnticommuting_two
    · exact hasAnticommuting_four
    · exact hasAnticommuting_eight

/-- Full join with `RadonHurwitzWalks` (`E_{10}`, `E_{16}`) and all `k ≥ 1` (`radon_hurwitz_step`). -/
theorem two_four_eight_and_walks :
    (∀ k : ℕ, 1 ≤ k → (HasAnticommutingComplexStructures k ↔ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)) ∧
    ((Physics.SpaceTime.SpaceTimeNullLinks.linkGramD 1).det = -1) ∧
    (Physics.SpaceTime.SpaceTimeNullLinks.linkGramD 7).det = -7 := by
  refine ⟨radon_hurwitz_step, e10_link_simplex.2.1, e16_link_simplex.2.1⟩

end Physics.SpaceTime.TwoFourEight
