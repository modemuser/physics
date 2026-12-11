import Mathlib
import TopDown.Chi.LinesFrame

/-!
# The hand angle, said without the lattice (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-048, BOD-049
**Shows:**
- Formalises top-down statements including shift_is_no_hand, four_lines_one_hand, hand_is_loop_phase, mirror_flips_hand, three_axes_no_hand, both_follow_clock.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Fall in three dimensions with the handed term at work (run lets fall along an axis, where sss is nothing).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.Handedness

/-- **A phase `a·d` along every link only shifts the wave number.** -/
theorem shift_is_no_hand (k a d : Fin 3 → ℝ) :
    TopDown.Chi.LinesFrame.dot k d - TopDown.Chi.LinesFrame.dot a d = TopDown.Chi.LinesFrame.dot (fun i => k i - a i) d := by
  unfold TopDown.Chi.LinesFrame.dot; ring

/-- **Four lines: one hand angle**, the mean of the four phases; the rest is a shift. The four
lines are `(1,1,1)`, `(1,−1,−1)`, `(−1,1,−1)`, `(−1,−1,1)`. -/
theorem four_lines_one_hand (φ1 φ2 φ3 φ4 : ℝ) :
    ∃ β ax ay az : ℝ, β = (φ1 + φ2 + φ3 + φ4) / 4 ∧ φ1 = β + ax + ay + az ∧
      φ2 = β + ax - ay - az ∧ φ3 = β - ax + ay - az ∧ φ4 = β - ax - ay + az :=
  ⟨(φ1 + φ2 + φ3 + φ4) / 4, (φ1 + φ2 - φ3 - φ4) / 4, (φ1 - φ2 + φ3 - φ4) / 4,
    (φ1 - φ2 - φ3 + φ4) / 4, rfl, by ring, by ring, by ring, by ring⟩

/-- **The hand angle is a quarter of the phase round the skew loop.** -/
theorem hand_is_loop_phase (β ax ay az : ℝ) :
    (β + ax + ay + az) + (β + ax - ay - az) + (β - ax + ay - az) + (β - ax - ay + az) = 4 * β := by
  ring

/-- **The mirror image has the other hand.** Going back along a link the phase has the other
sign; read along the opposite four directions the phases are `−β` plus a shift. -/
theorem mirror_flips_hand (β ax ay az : ℝ) :
    -(β + ax + ay + az) = -β + (-ax) + (-ay) + (-az) ∧
    -(β + ax - ay - az) = -β + (-ax) - (-ay) - (-az) := by
  constructor <;> ring

/-- **Three lines along three axes: every phase is a shift.** -/
theorem three_axes_no_hand (φx φy φz : ℝ) :
    ∃ a : Fin 3 → ℝ, φx = TopDown.Chi.LinesFrame.dot a ![1, 0, 0] ∧ φy = TopDown.Chi.LinesFrame.dot a ![0, 1, 0] ∧
      φz = TopDown.Chi.LinesFrame.dot a ![0, 0, 1] :=
  ⟨![φx, φy, φz], by simp [TopDown.Chi.LinesFrame.dot], by simp [TopDown.Chi.LinesFrame.dot], by simp [TopDown.Chi.LinesFrame.dot]⟩

/-- **Both angles following the clock are one mass following the clock.** -/
theorem both_follow_clock (θ0 β0 N : ℝ) :
    (θ0 * N) ^ 2 + (β0 * N) ^ 2 = (θ0 ^ 2 + β0 ^ 2) * N ^ 2 := by ring

end TopDown.Body.Handedness
