import Mathlib
import TopDown.Statics.Bodies.NewtonPotential
import TopDown.Statics.Bodies.ExtendedMatter

/-!
# The laws of heat, read off the steady counts (a reading, not adopted) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-009, WAL-012, WAL-065
**Shows:**
- Formalises top-down statements including first_law, one_for_one, heat_made_nonneg, second_law, heat_is_source, free_never_spent.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.HeatLaws

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Bodies.ExtendedMatter

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}

/-- The heat made in a cell in one tick: the chance to mark times the ticks that arrive. -/
noncomputable def heatMade (k τ : Z3 → ℝ) (x : Z3) : ℝ := k x * avg τ x

/-- **First law.** What is free and what is heat add to the same in every cell. -/
theorem first_law (hs : BCCSteady k lam τ η) (x : Z3) : τ x + η x = 2 * lam := bcc_total hs x

/-- **One for one.** The ticks a cell is short of its neighbours' mean are the bits it is over. -/
theorem one_for_one (hs : BCCSteady k lam τ η) (x : Z3) :
    avg τ x - τ x = heatMade k τ x ∧ η x - avg η x = heatMade k τ x := by
  unfold heatMade
  constructor
  · rw [hs.ticks x]; ring
  · rw [hs.heat x]; ring

/-- The heat made is never negative. -/
theorem heat_made_nonneg (hs : BCCSteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x < 1) (x : Z3) : 0 ≤ heatMade k τ x := by
  have hτ := ticks_pos hs hlam hk0 hk1 x
  have h1 : 0 < 1 - k x := by linarith [hk1 x]
  have ht := hs.ticks x
  have havg : 0 < avg τ x := by
    by_contra hc
    push Not at hc
    have : (1 - k x) * avg τ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le hc
    linarith
  exact mul_nonneg (hk0 x) havg.le

/-- **Second law.** A cell never holds less heat than the mean of its neighbours. -/
theorem second_law (hs : BCCSteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x < 1) (x : Z3) : avg η x ≤ η x := by
  have h := (one_for_one hs x).2
  have h0 := heat_made_nonneg hs hlam hk0 hk1 x
  linarith

/-- **Mass is the rate of making heat.** The heat a cell makes in a tick is `λ/2` times its source. -/
theorem heat_is_source (hlam : lam ≠ 0) (x : Z3) :
    heatMade k τ x = lam * srcAt k lam τ x / 2 := by
  unfold heatMade srcAt
  field_simp

/-- With `k < 1` everywhere the free share is never spent. -/
theorem free_never_spent (hs : BCCSteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x < 1) (x : Z3) : 0 < τ x := ticks_pos hs hlam hk0 hk1 x

/-- **A closed world swells alike everywhere.** If the budget is the same in every cell before and
after, and the ticks of every cell fall by one factor `μ` (the state a closed world settles into),
then the bits gained per tick present are `1 − μ` in every cell: the rate of swelling `ω̇/α` is the
same everywhere. -/
theorem mode_swells_alike {ι : Type*} (τ η τ' η' : ι → ℝ) (B μ : ℝ)
    (hb : ∀ x, τ x + η x = B) (hb' : ∀ x, τ' x + η' x = B) (hμ : ∀ x, τ' x = μ * τ x)
    (x : ι) (hx : τ x ≠ 0) : (η' x - η x) / τ x = 1 - μ := by
  have h1 := hb x
  have h2 := hb' x
  have h3 := hμ x
  field_simp
  linarith

end TopDown.Horizon.HeatLaws
