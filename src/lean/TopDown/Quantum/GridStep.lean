import TopDown.Dynamics.Coupling.WalkMomentum
import TopDown.Quantum.GridInTime

/-!
# The count as a step: counted in the field, tick by tick (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-052, QUA-054
**Shows:**
- Formalises top-down statements including tick_piece, count_in_steps, whole_tick_piece, count_in_whole_ticks, end_piece_is_half_step.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.GridStep

open TopDown.Dynamics.Coupling.WalkMomentum Finset

variable {A V : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]

/-- **One tick's piece of the count, on the rule.** -/
theorem tick_piece (S : Setting A V) (g : ℝ) (hg : g ≠ 0) {U₀ U₁ U₂ src : A}
    (h : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • src) :
    S.I (src * U₁) + (1 / (2 * g)) * (S.I (U₁ * S.avg U₁) - S.I (U₁ * U₂)) =
      (1 / 2) * S.I (src * U₁) + (1 / (4 * g)) * (S.I (U₀ * U₁) - S.I (U₁ * U₂)) := by
  have e : S.I (U₁ * U₂) + S.I (U₀ * U₁) =
      2 * S.I (U₁ * S.avg U₁) + 2 * g * S.I (src * U₁) := by
    have := congrArg (fun x => S.I (U₁ * x)) h
    simp only [mul_add, map_add, mul_smul_comm, map_smul, smul_eq_mul] at this
    rw [mul_comm U₀ U₁, mul_comm src U₁]
    linarith
  rw [show S.I (U₁ * S.avg U₁) = (S.I (U₁ * U₂) + S.I (U₀ * U₁)) / 2 - g * S.I (src * U₁) by
    linarith]
  field_simp
  ring

/-- **The count taken in the field over `T` ticks** is half of what the bodies read, plus one
end piece. -/
theorem count_in_steps (S : Setting A V) (g : ℝ) (hg : g ≠ 0) (U s : ℕ → A)
    (h : ∀ t, U (t + 2) + U t = S.avg (U (t + 1)) + S.avg (U (t + 1)) + (2 * g) • s (t + 1))
    (T : ℕ) :
    ∑ t ∈ range T, (S.I (s (t + 1) * U (t + 1)) +
        (1 / (2 * g)) * (S.I (U (t + 1) * S.avg (U (t + 1))) - S.I (U (t + 1) * U (t + 2)))) =
      (1 / 2) * ∑ t ∈ range T, S.I (s (t + 1) * U (t + 1)) +
        (1 / (4 * g)) * (S.I (U 0 * U 1) - S.I (U T * U (T + 1))) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, tick_piece S g hg (h n)]
    ring

/-! ## What the end piece is: a step counted before it is finished

The field's own part has one term for each step between two ticks, `−(1/2g)·I(U(t)·U(t+1))`.
Above, each was given wholly to its earlier tick. Shared half and half between its two ticks,
every tick's piece is that tick's own. -/

/-- **A whole tick's piece is half of what the bodies read at that tick**, with nothing left
over. -/
theorem whole_tick_piece (S : Setting A V) (g : ℝ) (hg : g ≠ 0) {U₀ U₁ U₂ src : A}
    (h : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • src) :
    S.I (src * U₁) + (1 / (2 * g)) *
        (S.I (U₁ * S.avg U₁) - (1 / 2) * S.I (U₁ * U₂) - (1 / 2) * S.I (U₀ * U₁)) =
      (1 / 2) * S.I (src * U₁) := by
  have e := tick_piece S g hg h
  have e2 : S.I (src * U₁) + (1 / (2 * g)) *
        (S.I (U₁ * S.avg U₁) - (1 / 2) * S.I (U₁ * U₂) - (1 / 2) * S.I (U₀ * U₁)) =
      S.I (src * U₁) + (1 / (2 * g)) * (S.I (U₁ * S.avg U₁) - S.I (U₁ * U₂)) -
        (1 / (4 * g)) * (S.I (U₀ * U₁) - S.I (U₁ * U₂)) := by
    field_simp
    ring
  rw [e2, e]
  ring

/-- **Counted in whole ticks there is no end piece**: over any number of ticks the count is
half of what the bodies read. -/
theorem count_in_whole_ticks (S : Setting A V) (g : ℝ) (hg : g ≠ 0) (U s : ℕ → A)
    (h : ∀ t, U (t + 2) + U t = S.avg (U (t + 1)) + S.avg (U (t + 1)) + (2 * g) • s (t + 1))
    (T : ℕ) :
    ∑ t ∈ range T, (S.I (s (t + 1) * U (t + 1)) + (1 / (2 * g)) *
        (S.I (U (t + 1) * S.avg (U (t + 1))) - (1 / 2) * S.I (U (t + 1) * U (t + 2)) -
          (1 / 2) * S.I (U t * U (t + 1)))) =
      (1 / 2) * ∑ t ∈ range T, S.I (s (t + 1) * U (t + 1)) := by
  rw [mul_sum]
  exact sum_congr rfl fun t _ => whole_tick_piece S g hg (h t)

/-- **The end piece is half of the one step that sticks out past the reading** (for a field
that starts from nothing): the step from tick `T` to tick `T + 1` has the term
`−(1/2g)·I(U(T)·U(T+1))`, and the end piece of `count_in_steps` is half of it. -/
theorem end_piece_is_half_step (S : Setting A V) (g : ℝ) (U : ℕ → A) (T : ℕ) (h0 : U 0 = 0) :
    (1 / (4 * g)) * (S.I (U 0 * U 1) - S.I (U T * U (T + 1))) =
      (1 / 2) * (-(1 / (2 * g)) * S.I (U T * U (T + 1))) := by
  rw [h0, zero_mul, map_zero]
  ring

end TopDown.Quantum.GridStep
