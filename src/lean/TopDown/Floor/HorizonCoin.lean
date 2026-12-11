import Mathlib

/-!
# The coin of a wall bit (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including measurable_boolCoin.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.HorizonCoin

/-- A coin as a real number: `1` for heat (`true`), `0` for a tick. -/
def boolCoin (b : Bool) : ℝ := if b then 1 else 0

lemma measurable_boolCoin : Measurable boolCoin := measurable_of_countable _

end TopDown.Floor.HorizonCoin
