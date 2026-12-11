import TopDown.Statics.Bodies.ExtendedMatter

/-!
# The potential on a matter site (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-052
**Shows:**
- Formalises top-down statements including potential_on_matter.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.PotentialOnMatter

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential
open Finset

noncomputable section

/-- **On a matter site** the potential is `2 − Q·(1 − k)/k`, with `Q` the source strength of the
site: the gap to the horizon value `2` is zero exactly when the site makes no heat. For matter on
sites of either parity (`PotentialOnMatterFormula.lean` has it for the even sites). -/
theorem potential_on_matter {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ} (hs : BCCSteady k lam τ η)
    (hlam : lam ≠ 0) {s : Z3} (hks : k s ≠ 0) :
    potential lam τ η s = 2 - ExtendedMatter.srcAt k lam τ s * (1 - k s) / k s := by
  have ht := hs.ticks s
  have hη : η s = 2 * lam - τ s := by linarith [bcc_total hs s]
  show (η s - τ s) / lam = 2 - 2 * k s * avg τ s / lam * (1 - k s) / k s
  rw [hη, ht]
  field_simp
  ring

end

end TopDown.Statics.Bodies.PotentialOnMatter
