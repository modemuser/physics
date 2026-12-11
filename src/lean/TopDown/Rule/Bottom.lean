import TopDown.Rule.FourLinks

/-!
# The bottom: one wire can only turn, two must meet as sum and difference (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-007, BOT-010, BOT-051, BOT-086, BOT-092
**Shows:**
- Formalises top-down statements including one_wire_only_flips, event_of_two_forced, sum_and_difference_is_one, unlike_is_not_forced, corners_are_two_fours, two_fours_are_corners.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.Bottom

open TopDown.Rule.FourLinks

/-- **One wire can only flip.** -/
theorem one_wire_only_flips (a : ℝ) (h : ∀ x : ℝ, (a * x) ^ 2 = x ^ 2) : a = 1 ∨ a = -1 := by
  have h1 := h 1
  have e : (a - 1) * (a + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp e with h2 | h2
  · left; linarith
  · right; linarith

/-- **The event of two is forced**: adds, keeps the squares, treats the two alike. -/
theorem event_of_two_forced (a b c d : ℝ)
    (keeps : ∀ x y : ℝ, (a * x + b * y) ^ 2 + (c * x + d * y) ^ 2 = x ^ 2 + y ^ 2)
    (alike1 : a ^ 2 = b ^ 2) (alike2 : c ^ 2 = d ^ 2) :
    a ^ 2 = 1 / 2 ∧ c ^ 2 = 1 / 2 ∧ ((a = b ∧ c = -d) ∨ (a = -b ∧ c = d)) := by
  have h10 := keeps 1 0
  have h01 := keeps 0 1
  have h11 := keeps 1 1
  have hcross : a * b + c * d = 0 := by nlinarith
  have hac : a ^ 2 + c ^ 2 = 1 := by nlinarith
  have hsq : (a * b) ^ 2 = (c * d) ^ 2 := by
    have : a * b = -(c * d) := by linarith
    rw [this]; ring
  have h4 : (a ^ 2 - c ^ 2) * (a ^ 2 + c ^ 2) = 0 := by
    have e1 : (a * b) ^ 2 = a ^ 2 * a ^ 2 := by rw [mul_pow, ← alike1]
    have e2 : (c * d) ^ 2 = c ^ 2 * c ^ 2 := by rw [mul_pow, ← alike2]
    nlinarith
  have heq : a ^ 2 = c ^ 2 := by
    rw [hac, mul_one] at h4; linarith
  have ha : a ^ 2 = 1 / 2 := by linarith
  have hc : c ^ 2 = 1 / 2 := by linarith
  refine ⟨ha, hc, ?_⟩
  have hab : a = b ∨ a = -b := sq_eq_sq_iff_eq_or_eq_neg.mp alike1
  have hcd : c = d ∨ c = -d := sq_eq_sq_iff_eq_or_eq_neg.mp alike2
  rcases hab with hab | hab <;> rcases hcd with hcd | hcd
  · exfalso; rw [← hab, ← hcd] at hcross; nlinarith
  · left; exact ⟨hab, hcd⟩
  · right; exact ⟨hab, hcd⟩
  · exfalso
    have hb : b = -a := by linarith
    have hd : d = -c := by linarith
    rw [hb, hd] at hcross; nlinarith

/-- **Sum and difference over `√2` is one**: it adds, keeps the squares, treats the two alike. -/
theorem sum_and_difference_is_one (r : ℝ) (hr : r ^ 2 = 1 / 2) (x y : ℝ) :
    (r * x + r * y) ^ 2 + (r * x + -r * y) ^ 2 = x ^ 2 + y ^ 2 := by
  have : (r * x + r * y) ^ 2 + (r * x + -r * y) ^ 2 = 2 * r ^ 2 * (x ^ 2 + y ^ 2) := by ring
  rw [this, hr]; ring

/-- **Without "alike" nothing is forced**: every angle gives a step that adds and keeps the
squares. -/
theorem unlike_is_not_forced (θ x y : ℝ) :
    (Real.cos θ * x + Real.sin θ * y) ^ 2 + (-Real.sin θ * x + Real.cos θ * y) ^ 2 =
      x ^ 2 + y ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith [h]

/-! ## Eight links are two fours -/

/-- The four lines of a place. -/
def m : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- A link of the eight of a body-centred place: one step along each axis, forward or backward
(`false` forward). -/
def corner (s : Bool × Bool × Bool) : Fin 3 → ℤ :=
  ![if s.1 then -1 else 1, if s.2.1 then -1 else 1, if s.2.2 then -1 else 1]

/-- A line taken forward (`false`) or backward (`true`). -/
def line (p : Bool × Fin 4) : Fin 3 → ℤ := fun i => (if p.1 then -1 else 1) * m p.2 i

/-- **Each of the eight links is exactly one of the four lines, forward or backward.** -/
theorem corners_are_two_fours : ∀ s : Bool × Bool × Bool,
    ∃ p : Bool × Fin 4, corner s = line p ∧ ∀ q : Bool × Fin 4, corner s = line q → q = p := by
  decide

/-- **And every line, forward or backward, is one of the eight.** -/
theorem two_fours_are_corners : ∀ p : Bool × Fin 4, ∃ s : Bool × Bool × Bool, corner s = line p := by
  decide

/-- **The rule for eight links from two fours**, for the field: `FourLinks.tick8` with the sum
kept and the differences flipped is eight times `(2/8)·(sum of the eight) − (own)`. -/
theorem eight_from_two_fours (x y : Four ℝ) :
    (tick8 1 (-1) x y).1.1 = 2 * (total x + total y) - 8 * x.1 ∧
      (tick8 1 (-1) x y).2.1 = 2 * (total x + total y) - 8 * y.1 := by
  rw [tick8_is_rule]
  constructor <;> ring

end TopDown.Rule.Bottom
