import Mathlib

/-!
# What an observer on a line meets in two node-made streams (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-121
**Shows:**
- Formalises top-down statements including meetR_eq, meetL_eq, sum_kept, prod_value, prod_kept_iff, shares_identity.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- (unchanged; run 1316 does not touch it) Redone 27 Nov (run 1316); verdict: no change; hostile second read (.json).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.StreamsFromGates

/-- right-mover meetings a tick: `2 l` slots of `q` ticks, one one in `n` -/
noncomputable def meetR (n l r : ℝ) : ℝ := 2 * l / (n * (l + r))
/-- left-mover meetings a tick -/
noncomputable def meetL (n l r : ℝ) : ℝ := 2 * r / (n * (l + r))
/-- drift of the observer -/
noncomputable def drift (l r : ℝ) : ℝ := (r - l) / (r + l)

variable (n l r : ℝ)

theorem meetR_eq (hn : 0 < n) (hs : 0 < l + r) :
    meetR n l r = (1 / n) * (1 - drift l r) := by
  unfold meetR drift
  have : r + l ≠ 0 := by linarith
  have h2 : l + r ≠ 0 := hs.ne'
  field_simp
  ring

theorem meetL_eq (hn : 0 < n) (hs : 0 < l + r) :
    meetL n l r = (1 / n) * (1 + drift l r) := by
  unfold meetL drift
  have : r + l ≠ 0 := by linarith
  have h2 : l + r ≠ 0 := hs.ne'
  field_simp
  ring

theorem sum_kept (hn : 0 < n) (hs : 0 < l + r) :
    meetR n l r + meetL n l r = 2 * (1 / n) := by
  unfold meetR meetL
  have h2 : l + r ≠ 0 := hs.ne'
  field_simp

theorem prod_value (hn : 0 < n) (hs : 0 < l + r) :
    meetR n l r * meetL n l r = (1 / n) ^ 2 * (1 - drift l r ^ 2) := by
  rw [meetR_eq n l r hn hs, meetL_eq n l r hn hs]
  ring

/-- the product is the rest value `ρ²` exactly when `v = 0`. -/
theorem prod_kept_iff (hn : 0 < n) (hs : 0 < l + r) :
    meetR n l r * meetL n l r = (1 / n) ^ 2 ↔ drift l r = 0 := by
  rw [prod_value n l r hn hs]
  have hp : 0 < (1 / n) ^ 2 := by positivity
  constructor
  · intro h
    have : (1 / n) ^ 2 * (drift l r ^ 2) = 0 := by linarith
    have h3 : drift l r ^ 2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hp.ne'
      · exact h
    exact pow_eq_zero_iff (by norm_num) |>.mp h3
  · intro h; rw [h]; ring

/-- shares of the observer's meetings: `4 α ω = 1 - v²`. -/
theorem shares_identity (hn : 0 < n) (hs : 0 < l + r) :
    4 * (meetR n l r / (meetR n l r + meetL n l r)) * (meetL n l r / (meetR n l r + meetL n l r))
      = 1 - drift l r ^ 2 := by
  rw [sum_kept n l r hn hs, meetR_eq n l r hn hs, meetL_eq n l r hn hs]
  have : (1 / n) ≠ 0 := by positivity
  field_simp
  ring

/-- harmonic mean of the two rates, `2ab/(a+b)`: the walker's clock of run 1298 -/
noncomputable def harm (n l r : ℝ) : ℝ :=
  2 * (meetR n l r * meetL n l r) / (meetR n l r + meetL n l r)

theorem harm_value (hn : 0 < n) (hs : 0 < l + r) :
    harm n l r = (1 / n) * (1 - drift l r ^ 2) := by
  unfold harm
  rw [sum_kept n l r hn hs, prod_value n l r hn hs]
  have : (1 / n) ≠ 0 := by positivity
  field_simp

/-- arithmetic mean times harmonic mean is the geometric mean squared (`a b`). -/
theorem arith_mul_harm (hn : 0 < n) (hs : 0 < l + r) :
    ((meetR n l r + meetL n l r) / 2) * harm n l r = meetR n l r * meetL n l r := by
  unfold harm
  have : (1 / n) ≠ 0 := by positivity
  rw [sum_kept n l r hn hs]
  field_simp

/-- harmonic squared is `1 - v²` times geometric squared: the harmonic over the geometric mean is
the root of `1 - v²`. -/
theorem harm_sq (hn : 0 < n) (hs : 0 < l + r) :
    harm n l r ^ 2 = (1 - drift l r ^ 2) * (meetR n l r * meetL n l r) := by
  rw [harm_value n l r hn hs, prod_value n l r hn hs]
  ring

end TopDown.Einstein.StreamsFromGates
