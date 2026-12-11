import Mathlib
import TopDown.Rule.FourLinks

/-!
# The eighth turn is the event of two, and its sign is a comparison (BOT-263) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-279
**Shows:**
- `eighth_eq_swap_event`: the eighth turn `(T, B) ↦ ((T - B)/√2, (T + B)/√2)` is the event of two with the two OUTPUTS SWAPPED: first output of the turn = second output of the event (the difference), second = first (the sum).
- `sign_first`: `sign ((T - B)/√2) = sign (T - B)`; and `first_pos_iff`, `first_zero_iff`, `first_neg_iff`: it is positive, zero or negative exactly when `B < T`, `B = T`, `T < B`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.EighthTurn

open TopDown.Rule.FourLinks

/-- The event of two, normalised to keep squares: `meet` over `√2`. -/
noncomputable def eventTwo (p : ℝ × ℝ) : ℝ × ℝ :=
  ((meet p).1 / Real.sqrt 2, (meet p).2 / Real.sqrt 2)

/-- The eighth turn of the plane `(T, B)`. -/
noncomputable def eighth (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - p.2) / Real.sqrt 2, (p.1 + p.2) / Real.sqrt 2)

/-- **The eighth turn is the event of two with the outputs swapped.** -/
theorem eighth_eq_swap_event (p : ℝ × ℝ) :
    eighth p = ((eventTwo p).2, (eventTwo p).1) := by
  simp [eighth, eventTwo, meet]

theorem eighth_keeps_squares (T B : ℝ) :
    ((eighth (T, B)).1) ^ 2 + ((eighth (T, B)).2) ^ 2 = T ^ 2 + B ^ 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [eighth, div_pow, h]
  ring

private lemma sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

theorem first_pos_iff (T B : ℝ) : 0 < (eighth (T, B)).1 ↔ B < T := by
  simp only [eighth]; rw [div_pos_iff_of_pos_right sqrt2_pos]; constructor <;> intro h <;> linarith

theorem first_neg_iff (T B : ℝ) : (eighth (T, B)).1 < 0 ↔ T < B := by
  simp only [eighth]; rw [div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd h2 (not_lt.mpr sqrt2_pos.le)
    · linarith
  · intro h; right; exact ⟨by linarith, sqrt2_pos⟩

theorem first_zero_iff (T B : ℝ) : (eighth (T, B)).1 = 0 ↔ T = B := by
  simp only [eighth]
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h sqrt2_pos.ne'
  · intro h; left; linarith

/-- **The sign of the first output is the comparison of `T` and `B`, nothing more.** -/
theorem sign_first (T B : ℝ) : SignType.sign (eighth (T, B)).1 = SignType.sign (T - B) := by
  rcases lt_trichotomy T B with h | h | h
  · rw [sign_neg ((first_neg_iff T B).mpr h), sign_neg (by linarith)]
  · rw [(first_zero_iff T B).mpr h, h]; simp
  · rw [sign_pos ((first_pos_iff T B).mpr h), sign_pos (by linarith)]

/-- For whole numbers: the sign is that of the integer `T - B` (as a sign in `ℤ`); no `√2`,
no division. -/
theorem sign_whole (T B : ℤ) :
    SignType.sign (eighth ((T : ℝ), (B : ℝ))).1 = SignType.sign (T - B) := by
  rcases lt_trichotomy T B with h | h | h
  · have hr : (T : ℝ) < B := by exact_mod_cast h
    rw [sign_neg ((first_neg_iff _ _).mpr hr), sign_neg (by omega)]
  · subst h; rw [(first_zero_iff _ _).mpr rfl]; simp
  · have hr : (B : ℝ) < T := by exact_mod_cast h
    rw [sign_pos ((first_pos_iff _ _).mpr hr), sign_pos (by omega)]

/-- For `T > 0`: the ratio `B / T` is above one exactly when the first output is negative. -/
theorem ratio_above_one_iff (T B : ℝ) (hT : 0 < T) : 1 < B / T ↔ (eighth (T, B)).1 < 0 := by
  rw [first_neg_iff, one_lt_div hT]

theorem ratio_one_iff (T B : ℝ) (hT : 0 < T) : B / T = 1 ↔ (eighth (T, B)).1 = 0 := by
  rw [first_zero_iff, div_eq_one_iff_eq hT.ne']; exact eq_comm

theorem ratio_below_one_iff (T B : ℝ) (hT : 0 < T) : B / T < 1 ↔ 0 < (eighth (T, B)).1 := by
  rw [first_pos_iff, div_lt_one hT]

end TopDown.Floor.EighthTurn
