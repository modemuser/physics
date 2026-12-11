import TopDown.Chi.ManyChi
import TopDown.Einstein.MeetingsDictionary
import TopDown.Einstein.LikeThingsDoNotMeet
import TopDown.Chi.ThreeChi

/-!
# The ladder in one cell: one to five χ with a direction (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-003, BOT-076, BOT-080
**Shows:**
- Formalises top-down statements including pairs_none, pairs_one, pairs_two, pairs_three, pairs_six, one_own_values.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- A candidate ruler exists, not adopted. 25 Nov: since BOT-103 the word χ is kept for a quaternion, one half of a pair.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.Rungs

open TopDown.Chi.ManyChi

/-- A χ with a direction: its ticking and its remembered direction. -/
structure Chi where
  t : ℝ
  x : Fin 3 → ℝ

/-- The length of the direction. -/
noncomputable def Chi.len (c : Chi) : ℝ := Real.sqrt (dot c.x c.x)

/-- The lower own value (the share of ticks, at budget one). -/
noncomputable def Chi.α (c : Chi) : ℝ := c.t - c.len

/-- The upper own value (the share of bits, at budget one). -/
noncomputable def Chi.ω (c : Chi) : ℝ := c.t + c.len

/-- The meeting of two χ. -/
def Chi.meet (a b : Chi) : ℝ := mink a.t a.x b.t b.x

/-- The link between two χ. -/
def Chi.link (a b : Chi) : ℝ := ManyChi.link a.t a.x b.t b.x

/-- The number of pairs among `n` χ. -/
def pairs (n : ℕ) : ℕ := Nat.choose n 2

theorem pairs_none : pairs 0 = 0 := by decide
theorem pairs_one : pairs 1 = 0 := by decide
theorem pairs_two : pairs 2 = 1 := by decide
theorem pairs_three : pairs 3 = 3 := by decide
theorem pairs_six : pairs 6 = 15 := by decide

/-- **One χ: two own values**, adding to the budget, with product the determinant. -/
theorem one_own_values (c : Chi) : c.α + c.ω = 2 * c.t ∧ c.α * c.ω = det4 c.t c.x := by
  have h : c.len ^ 2 = dot c.x c.x := by
    unfold Chi.len
    exact Real.sq_sqrt (by
      unfold dot
      nlinarith [mul_self_nonneg (c.x 0), mul_self_nonneg (c.x 1), mul_self_nonneg (c.x 2)])
  unfold Chi.α Chi.ω det4
  constructor
  · ring
  · linear_combination -h

/-- **One χ: a clock**, the ratio of its own values; with the field `u = ω − α` at budget one it
is `(1 − u)/(1 + u)`. -/
theorem one_clock (c : Chi) (hb : 2 * c.t = 1) (hω : c.ω ≠ 0) :
    c.α / c.ω = (1 - (c.ω - c.α)) / (1 + (c.ω - c.α)) := by
  have h1 : c.α + c.ω = 1 := by rw [(one_own_values c).1, hb]
  have e1 : 1 - (c.ω - c.α) = 2 * c.α := by linarith
  have e2 : 1 + (c.ω - c.α) = 2 * c.ω := by linarith
  rw [e1, e2]
  field_simp

/-- Two χ of budget one pointing along `n` with fields `ua`, `ub`. -/
noncomputable def along (u : ℝ) (n : Fin 3 → ℝ) : Chi := ⟨1 / 2, fun i => u / 2 * n i⟩

/-- **Two χ pointing the same way: the meeting is clock times ruler.** -/
theorem two_same_direction (ua ub : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) :
    4 * (along ua n).meet (along ub n) = 1 - ua * ub :=
  same_direction_tick_bit ua ub n hn

/-- **Two χ pointing the same way: the link is the potential's square.** -/
theorem two_link_is_potential (ua ub : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) :
    (along ua n).link (along ub n) = -((ua - ub) ^ 2 / 4) := by
  unfold Chi.link along ManyChi.link det4 dot at *
  simp only
  linear_combination (-(ua - ub) ^ 2 / 4) * hn

/-- A candidate for the ruler of two χ of budget one in any directions (NOT adopted):
`2 − 4·meeting + √(4 − 16·meeting − 4·link)`. -/
noncomputable def rulerCandidate (a b : Chi) : ℝ :=
  2 - 4 * a.meet b + Real.sqrt (4 - 4 * (4 * a.meet b) - 4 * a.link b)

/-- For the same direction and fields that are not negative it is the two tables' ruler. -/
theorem ruler_candidate_same (ua ub : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) (h : 0 ≤ ua + ub) :
    rulerCandidate (along ua n) (along ub n) = (1 + ua) * (1 + ub) := by
  unfold rulerCandidate
  rw [two_same_direction ua ub n hn, two_link_is_potential ua ub n hn]
  have e : 4 - 4 * (1 - ua * ub) - 4 * -((ua - ub) ^ 2 / 4) = (ua + ub) ^ 2 := by ring
  rw [e, Real.sqrt_sq h]
  ring

end TopDown.Chi.Rungs
