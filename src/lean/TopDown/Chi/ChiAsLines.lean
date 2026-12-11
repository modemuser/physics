import TopDown.Chi.ChiOnLinks

/-!
# The χ of a cell are its lines (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-078
**Shows:**
- Formalises top-down statements including meeting_of_lines, link_blind_to_even_share, meeting_sees_even_share, amounts_equal_meetings_iff.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.ChiAsLines

open TopDown.Chi.ManyChi

/-- The ticking of a line's χ. -/
def lineT (f b : ℝ) : ℝ := f + b
/-- Its direction part. -/
def lineX (f b : ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (f - b) * m i

/-- **How two lines meet.** -/
theorem meeting_of_lines (fa ba fb bb : ℝ) (ma mb : Fin 3 → ℝ) :
    mink (lineT fa ba) (lineX fa ba ma) (lineT fb bb) (lineX fb bb mb) =
      (1 - dot ma mb) * (fa * fb + ba * bb) + (1 + dot ma mb) * (fa * bb + ba * fb) := by
  unfold mink lineT lineX dot; ring

/-- **A link is blind to an even share added to every amount.** -/
theorem link_blind_to_even_share (fa ba fb bb c : ℝ) (ma mb : Fin 3 → ℝ) :
    link (lineT (fa + c) (ba + c)) (lineX (fa + c) (ba + c) ma) (lineT (fb + c) (bb + c))
        (lineX (fb + c) (bb + c) mb) =
      link (lineT fa ba) (lineX fa ba ma) (lineT fb bb) (lineX fb bb mb) := by
  unfold link det4 lineT lineX dot; ring

/-- **A meeting sees it.** -/
theorem meeting_sees_even_share (fa ba fb bb c : ℝ) (ma mb : Fin 3 → ℝ) :
    mink (lineT (fa + c) (ba + c)) (lineX (fa + c) (ba + c) ma) (lineT (fb + c) (bb + c))
        (lineX (fb + c) (bb + c) mb) =
      mink (lineT fa ba) (lineX fa ba ma) (lineT fb bb) (lineX fb bb mb) +
        2 * c * (fa + ba + fb + bb) + 4 * c ^ 2 := by
  unfold mink lineT lineX dot; ring

/-- **Ten amounts, ten meetings: only at five lines.** -/
theorem amounts_equal_meetings_iff (n : ℕ) : n * (n - 1) = 2 * (2 * n) ↔ n = 0 ∨ n = 5 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact Or.inl h0
    · right
      have h1 : n - 1 = 4 := by
        have : n * (n - 1) = n * 4 := by rw [h]; ring
        exact Nat.eq_of_mul_eq_mul_left hpos this
      omega
  · rintro (h | h) <;> subst h <;> decide

end TopDown.Chi.ChiAsLines
