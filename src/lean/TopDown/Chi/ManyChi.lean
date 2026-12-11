import Mathlib

/-!
# Four and five χ in a cell: links, the ruler by direction, and motion (an exploration) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-077, BOT-087, MAT-035
**Shows:**
- Formalises top-down statements including meeting_is_mixed_det, link_cosines, same_direction_tick_bit, any_directions, equal_budget_spacelike, pairs_four.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- 25 Nov: since BOT-103 the word χ is kept for a quaternion, one half of a pair. The χ of this record is the older one, the static four numbers (t; x); it is not the square of one χ (always light-like), and how it comes from a pair of χ is.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.ManyChi

/-- The product of two directions. -/
def dot (x y : Fin 3 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- The determinant of a χ: `t² − x⃗·x⃗`. -/
def det4 (t : ℝ) (x : Fin 3 → ℝ) : ℝ := t ^ 2 - dot x x

/-- The meeting of two χ. -/
def mink (ta : ℝ) (xa : Fin 3 → ℝ) (tb : ℝ) (xb : Fin 3 → ℝ) : ℝ := ta * tb - dot xa xb

/-- The link between two χ: the determinant of their difference. -/
def link (ta : ℝ) (xa : Fin 3 → ℝ) (tb : ℝ) (xb : Fin 3 → ℝ) : ℝ :=
  det4 (ta - tb) (fun i => xa i - xb i)

/-- **The meeting is the mixed part of the determinant.** -/
theorem meeting_is_mixed_det (ta tb : ℝ) (xa xb : Fin 3 → ℝ) :
    det4 (ta + tb) (fun i => xa i + xb i) - det4 ta xa - det4 tb xb = 2 * mink ta xa tb xb := by
  unfold det4 mink dot; ring

/-- **The link by the cosines.** -/
theorem link_cosines (ta tb : ℝ) (xa xb : Fin 3 → ℝ) :
    link ta xa tb xb = det4 ta xa + det4 tb xb - 2 * mink ta xa tb xb := by
  unfold link det4 mink dot; ring

/-- **Same direction: the tick–bit meeting of two tables.** -/
theorem same_direction_tick_bit (ua ub : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) :
    4 * mink (1 / 2) (fun i => ua / 2 * n i) (1 / 2) (fun i => ub / 2 * n i) = 1 - ua * ub := by
  unfold mink dot at *
  linear_combination (-ua * ub) * hn

/-- **Any two directions.** -/
theorem any_directions (ua ub : ℝ) (na nb : Fin 3 → ℝ) :
    4 * mink (1 / 2) (fun i => ua / 2 * na i) (1 / 2) (fun i => ub / 2 * nb i) =
      1 - ua * ub * dot na nb := by
  unfold mink dot; ring

/-- **One budget for all: a link is minus a squared distance in space.** -/
theorem equal_budget_spacelike (t : ℝ) (xa xb : Fin 3 → ℝ) :
    link t xa t xb = -dot (fun i => xa i - xb i) (fun i => xa i - xb i) := by
  unfold link det4; ring

/-- Four χ have six links. -/
theorem pairs_four : Nat.choose 4 2 = 6 := by decide

/-- Five χ have ten links. -/
theorem pairs_five : Nat.choose 5 2 = 10 := by decide

/-- **The fifth, a tick later: the clock slowed by the motion.** -/
theorem later_link (t τ : ℝ) (x v : Fin 3 → ℝ) :
    link (t + τ) (fun i => x i + τ * v i) t x = τ ^ 2 * (1 - dot v v) := by
  unfold link det4 dot; ring

/-- **The flow**: the fifth's link to another χ of the first's budget. -/
theorem flow_links (t τ : ℝ) (x v xj : Fin 3 → ℝ) :
    link (t + τ) (fun i => x i + τ * v i) t xj =
      link t x t xj + τ ^ 2 * (1 - dot v v) - 2 * τ * dot v (fun i => x i - xj i) := by
  unfold link det4 dot; ring

/-- **Any number of tables as plain numbers**: the square of the charge of one body. -/
theorem n_tables_charge (n e1 q : ℝ) (hn : n ≠ 0) (hn1 : n - 1 ≠ 0) :
    (2 / n * e1) ^ 2 - 4 * ((e1 ^ 2 - q) / (n * (n - 1))) =
      4 * (n * q - e1 ^ 2) / (n ^ 2 * (n - 1)) := by
  field_simp
  ring

/-- For three strengths `n·q − e₁²` is the sum of the squared differences. -/
theorem squared_differences (s1 s2 s3 : ℝ) :
    3 * (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) - (s1 + s2 + s3) ^ 2 =
      (s1 - s2) ^ 2 + (s1 - s3) ^ 2 + (s2 - s3) ^ 2 := by ring

end TopDown.Chi.ManyChi
