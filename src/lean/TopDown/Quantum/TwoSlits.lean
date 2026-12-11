import Mathlib
import TopDown.Rule.FourLinks

/-!
# Two ways to one place (QUA-119; ticks QUA-125): the diamond of events of two, Sorkin's quantity, a marker (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-124, QUA-125
**Shows:**
- `diamond`: a source amount 1 meets 0 in one event of two (`FourLinks.meet`), the two outputs are the two paths, a path can be closed (times 0) or open (times 1), and the two paths meet in a second event of two.
- With the two events' root-a-half factors a share is the square over 4 (`share`): both paths open give the share 1 at the first output and 0 at the second; one path open gives 1/4 and 1/4 at each output.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Put in: the reading by squares (QUA-074), the absorbing wall and screen (WAL-133), the packet and geometry; Lean's TopDown/Quantum/TwoSlits.sorkin_squares is only the baseline (squares of amounts that add give 0), not this computation; the.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.TwoSlits

open TopDown.Rule.FourLinks

section ring
variable {A : Type*} [CommRing A]

/-- Two paths from one source to one place: an event of two splits the source (1, 0), each path is
open (times 1) or closed (times 0), a second event of two joins them. -/
def diamond (o1 o2 : A) : A × A :=
  meet (o1 * (meet ((1 : A), (0 : A))).1, o2 * (meet ((1 : A), (0 : A))).2)

theorem diamond_both : diamond (1 : A) 1 = (2, 0) := by
  simp only [diamond, meet, Prod.mk.injEq]; constructor <;> ring

theorem diamond_first : diamond (1 : A) 0 = (1, 1) := by
  simp only [diamond, meet, Prod.mk.injEq]; constructor <;> ring

theorem diamond_second : diamond (0 : A) 1 = (1, -1) := by
  simp only [diamond, meet, Prod.mk.injEq]; constructor <;> ring

theorem diamond_none : diamond (0 : A) 0 = (0, 0) := by
  simp only [diamond, meet, Prod.mk.injEq]; constructor <;> ring

/-- Amounts u, v on the two paths meeting in one event of two: the outputs. -/
theorem join_outputs (u v : A) : meet (u, v) = (u + v, u - v) := rfl

end ring

/-- A share: the square of an output of the two events without their root-a-half factors, over 4. -/
def share (x : ℚ) : ℚ := x ^ 2 / 4

theorem share_both : share (diamond (1 : ℚ) 1).1 = 1 ∧ share (diamond (1 : ℚ) 1).2 = 0 := by
  rw [diamond_both]; norm_num [share]

theorem share_first : share (diamond (1 : ℚ) 0).1 = 1 / 4 ∧ share (diamond (1 : ℚ) 0).2 = 1 / 4 := by
  rw [diamond_first]; norm_num [share]

theorem share_second :
    share (diamond (0 : ℚ) 1).1 = 1 / 4 ∧ share (diamond (0 : ℚ) 1).2 = 1 / 4 := by
  rw [diamond_second]; norm_num [share]

/-- At the first output: 1 with both paths open, against 1/4 + 1/4 with one open at a time. -/
theorem both_not_additive_first :
    share (diamond (1 : ℚ) 1).1 = 1 ∧
      share (diamond (1 : ℚ) 0).1 + share (diamond (0 : ℚ) 1).1 = 1 / 2 ∧
      share (diamond (1 : ℚ) 1).1 ≠ share (diamond (1 : ℚ) 0).1 + share (diamond (0 : ℚ) 1).1 := by
  rw [diamond_both, diamond_first, diamond_second]; norm_num [share]

/-- At the second output: 0 with both open, against 1/4 + 1/4. -/
theorem both_not_additive_second :
    share (diamond (1 : ℚ) 1).2 = 0 ∧
      share (diamond (1 : ℚ) 0).2 + share (diamond (0 : ℚ) 1).2 = 1 / 2 ∧
      share (diamond (1 : ℚ) 1).2 ≠ share (diamond (1 : ℚ) 0).2 + share (diamond (0 : ℚ) 1).2 := by
  rw [diamond_both, diamond_first, diamond_second]; norm_num [share]

/-- For any amounts u, v on the two paths: the square of an output with both open exceeds the sum of
the squares with one open by exactly 2uv at the first output and falls short by 2uv at the second. -/
theorem cross_term (u v : ℝ) :
    (u + v) ^ 2 - (u ^ 2 + v ^ 2) = 2 * u * v ∧ (u - v) ^ 2 - (u ^ 2 + v ^ 2) = -(2 * u * v) ∧
      ((u + v) ^ 2 - (u ^ 2 + v ^ 2)) + ((u - v) ^ 2 - (u ^ 2 + v ^ 2)) = 0 := by
  refine ⟨by ring, by ring, by ring⟩

/-- **Sorkin's quantity vanishes exactly for squares**, for any three complex amounts. -/
theorem sorkin_squares (a b c : ℂ) :
    Complex.normSq (a + b + c) - Complex.normSq (a + b) - Complex.normSq (a + c)
      - Complex.normSq (b + c) + Complex.normSq a + Complex.normSq b + Complex.normSq c = 0 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

/-- The check can fail: for a fourth-power reading of three equal amounts the quantity is 36. -/
theorem sorkin_fourth_power_fails :
    (3 : ℝ) ^ 4 - 2 ^ 4 - 2 ^ 4 - 2 ^ 4 + 1 ^ 4 + 1 ^ 4 + 1 ^ 4 = 36 := by norm_num

/-- A one-bit marker: one way puts it to (cos φ, sin φ), the other leaves (1, 0). The intensity
summed over the marker's two states: the fringe term 2ab is scaled by cos φ. -/
theorem marker_cross_term (a b φ : ℝ) :
    (a * Real.cos φ + b) ^ 2 + (a * Real.sin φ) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * Real.cos φ := by
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq φ

theorem marker_orthogonal (a b : ℝ) :
    (a * Real.cos (Real.pi / 2) + b) ^ 2 + (a * Real.sin (Real.pi / 2)) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [marker_cross_term]; simp

end TopDown.Quantum.TwoSlits
