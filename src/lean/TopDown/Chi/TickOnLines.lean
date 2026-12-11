import TopDown.Chi.ChiAsLines

/-!
# What a tick does to the lines of a cell; is it the move of strength? (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-074, MAT-038, MAT-039
**Shows:**
- Formalises top-down statements including tick_keeps_mean, tick_flips_excess, tick_twice, tick_swaps_two, tick_not_one_move, meeting_change.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.TickOnLines

open Finset

variable {ι : Type*} [Fintype ι]

/-- The mean ticking of the cell's lines. -/
noncomputable def mean (t : ι → ℝ) : ℝ := (∑ k, t k) / (Fintype.card ι : ℝ)

/-- A line's excess over the mean. -/
noncomputable def excess (t : ι → ℝ) (k : ι) : ℝ := t k - mean t

/-- The tickings after a tick. -/
noncomputable def tick (t : ι → ℝ) : ι → ℝ := fun k => 2 * mean t - t k

/-- **The mean is kept.** -/
theorem tick_keeps_mean (t : ι → ℝ) (hn : (Fintype.card ι : ℝ) ≠ 0) : mean (tick t) = mean t := by
  unfold mean tick
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  unfold mean
  field_simp
  ring

/-- **Every line's excess changes sign.** -/
theorem tick_flips_excess (t : ι → ℝ) (hn : (Fintype.card ι : ℝ) ≠ 0) (k : ι) :
    excess (tick t) k = -excess t k := by
  unfold excess
  rw [tick_keeps_mean t hn]
  unfold tick
  ring

/-- **Two ticks undo each other.** -/
theorem tick_twice (t : ι → ℝ) (hn : (Fintype.card ι : ℝ) ≠ 0) : tick (tick t) = t := by
  funext k
  show 2 * mean (tick t) - tick t k = t k
  rw [tick_keeps_mean t hn]
  unfold tick
  ring

/-- **Two lines with opposite excesses, the rest at the mean: the tick swaps the two.** -/
theorem tick_swaps_two (t : ι → ℝ) (a b : ι) (h : excess t a = -excess t b) :
    tick t a = t b ∧ tick t b = t a := by
  unfold excess at h
  unfold tick
  constructor <;> linarith

/-- **Not one move.** If a third line has an excess, the tick changes it too. -/
theorem tick_not_one_move (t : ι → ℝ) (c : ι) (hc : excess t c ≠ 0) : tick t c ≠ t c := by
  unfold excess at hc
  unfold tick
  intro h
  apply hc
  linarith

/-- **How the product of two tickings changes in a tick.** -/
theorem meeting_change (t : ι → ℝ) (k l : ι) :
    tick t k * tick t l - t k * t l = -(2 * mean t * (excess t k + excess t l)) := by
  unfold tick excess; ring

/-- **Its mean over a pair of ticks**: the mean squared plus the product of the two excesses. -/
theorem two_tick_mean (t : ι → ℝ) (k l : ι) :
    (tick t k * tick t l + t k * t l) / 2 = mean t ^ 2 + excess t k * excess t l := by
  unfold tick excess; ring

end TopDown.Chi.TickOnLines
