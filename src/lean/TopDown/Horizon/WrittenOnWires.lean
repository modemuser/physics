import TopDown.Horizon.MarkFromReading
import TopDown.Rule.FourLinks

/-!
# What a body writes at a place, on the wires (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-085, WAL-093
**Shows:**
- Formalises top-down statements including more_turn_is_time_back_space_forward, written_in_the_amounts, written_on_a_line, written_on_a_line_turning, takes_back_iff_more_than_a_quarter_apart, at_rest_never_below_nothing.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Seen in one run on a line; not proven. Run 1285 (second read): the total written over squares passes through zero near the crossing only because the meeting is positive outside and negative inside, and the other label of the same body.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.WrittenOnWires

open TopDown.Rule.FourLinks

/-- **A little more turn: the time wire back, the space wires forward.** -/
theorem more_turn_is_time_back_space_forward (θ ε : ℂ) :
    Complex.exp (-(θ + ε) * Complex.I) = Complex.exp (-θ * Complex.I) * Complex.exp (-ε * Complex.I) ∧
      -Complex.exp ((θ + ε) * Complex.I) =
        -Complex.exp (θ * Complex.I) * Complex.exp (ε * Complex.I) := by
  constructor
  · rw [← Complex.exp_add]; congr 1; ring
  · rw [neg_mul, ← Complex.exp_add]; congr 2; ring

/-- **In the amounts**: time wire squared less the three space wires squared is
`2·(sum)² − 4·(sum of squares)`. -/
theorem written_in_the_amounts (x : Four ℝ) :
    (round2 (round1 x)).1 ^ 2 - ((round2 (round1 x)).2.1 ^ 2 + (round2 (round1 x)).2.2.1 ^ 2 +
        (round2 (round1 x)).2.2.2 ^ 2) =
      2 * total x ^ 2 - 4 * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2) := by
  simp only [round1, round2, meet, total]
  ring

/-- **On a line it is the meeting of forward and back.** -/
theorem written_on_a_line (f b : ℝ) : (f + b) ^ 2 - (f - b) ^ 2 = 4 * (f * b) := by
  ring

/-- The same for turning amounts: four times the part of `f̄·b` on the line of plain numbers. -/
theorem written_on_a_line_turning (f b : ℂ) :
    Complex.normSq (f + b) - Complex.normSq (f - b) = 4 * (f.re * b.re + f.im * b.im) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- It is below nothing exactly when forward and back point more than a quarter turn apart
(their meeting on the line of plain numbers is below nothing). -/
theorem takes_back_iff_more_than_a_quarter_apart (f b : ℂ) :
    Complex.normSq (f + b) - Complex.normSq (f - b) < 0 ↔ f.re * b.re + f.im * b.im < 0 := by
  rw [written_on_a_line_turning]
  constructor <;> intro h <;> linarith

/-- **At rest it is never below nothing.** -/
theorem at_rest_never_below_nothing (x : ℝ) :
    2 * total ((x, x, x, x) : Four ℝ) ^ 2 - 4 * (x ^ 2 + x ^ 2 + x ^ 2 + x ^ 2) = 16 * x ^ 2 ∧
      0 ≤ 16 * x ^ 2 := by
  constructor
  · simp only [total]; ring
  · positivity

/-- **A turn does not change it.** A turn of size one leaves a wire's square as it was. -/
theorem a_turn_does_not_change_it (a w : ℂ) (ha : Complex.normSq a = 1) :
    Complex.normSq (a * w) = Complex.normSq w := by
  rw [Complex.normSq_mul, ha, one_mul]

end TopDown.Horizon.WrittenOnWires
