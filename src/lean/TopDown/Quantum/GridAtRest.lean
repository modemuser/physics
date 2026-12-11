import TopDown.Quantum.EntanglementYardstick

/-!
# The rule for a grid of two bodies at rest (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-040, QUA-041, QUA-042
**Shows:**
- Formalises top-down statements including far_mass_is_own_turn_and_clock, side_sees_present_rule, halves_are_the_far_mass, both_in_full_counts_twice, pull_once, pull_twice.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.GridAtRest

open Complex

/-- The far mass of two bodies at rest, a distance `d` apart. -/
noncomputable def farMass (ma mb d : ℝ) : ℝ := ma + mb - ma * mb / d

/-- The clock at a distance `d` from a body of mass `m`, to first order. -/
noncomputable def clock (m d : ℝ) : ℝ := 1 - m / d

/-- **The far mass is one body's own mass plus the other's mass times its local clock**, either
way round. -/
theorem far_mass_is_own_turn_and_clock (ma mb d : ℝ) :
    farMass ma mb d = mb + ma * clock mb d ∧ farMass ma mb d = ma + mb * clock ma d := by
  constructor <;> simp only [farMass, clock] <;> ring

/-- **Each side sees the present rule.** The turn of a possibility is B's own turn, the same
for every place of A, times A's turn by its mass times the clock where it is. -/
theorem side_sees_present_rule (ma mb d t : ℝ) :
    exp (-((farMass ma mb d * t : ℝ) : ℂ) * I) =
      exp (-((mb * t : ℝ) : ℂ) * I) * exp (-((ma * clock mb d * t : ℝ) : ℂ) * I) := by
  rw [← exp_add]
  congr 1
  simp only [farMass, clock]
  push_cast
  ring

/-- **The two halves of the binding energy** add up to the far mass. -/
theorem halves_are_the_far_mass (ma mb d : ℝ) :
    (ma - ma * mb / (2 * d)) + (mb - ma * mb / (2 * d)) = farMass ma mb d := by
  simp only [farMass]
  ring

/-- Each body turning by its mass times the other's clock, in full. -/
noncomputable def bothInFull (ma mb d : ℝ) : ℝ := ma * clock mb d + mb * clock ma d

/-- **Both in full counts the pair twice.** -/
theorem both_in_full_counts_twice (ma mb d : ℝ) :
    bothInFull ma mb d = farMass ma mb d - ma * mb / d := by
  simp only [bothInFull, farMass, clock]
  ring

/-- **The pull, counted once, is Newton's**: the slope of the far mass with the distance is
`ma·mb/x²`. -/
theorem pull_once (ma mb : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => farMass ma mb y) (ma * mb / x ^ 2) x := by
  have h := ((hasDerivAt_inv hx).const_mul (ma * mb)).const_sub (ma + mb)
  have hf : (fun y : ℝ => farMass ma mb y) = fun y => ma + mb - ma * mb * y⁻¹ := by
    funext y
    simp only [farMass]
    ring
  rw [hf]
  exact h.congr_deriv (by ring)

/-- **Counted twice, the pull is twice Newton's.** -/
theorem pull_twice (ma mb : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => bothInFull ma mb y) (2 * (ma * mb / x ^ 2)) x := by
  have h := ((hasDerivAt_inv hx).const_mul (2 * (ma * mb))).const_sub (ma + mb)
  have hf : (fun y : ℝ => bothInFull ma mb y) = fun y => ma + mb - 2 * (ma * mb) * y⁻¹ := by
    funext y
    simp only [bothInFull, clock]
    ring
  rw [hf]
  exact h.congr_deriv (by ring)

/-- **Own parts drop out of the yardstick.** If a possibility's turn is a part of A's place, a
part of B's place and a part of the pair, only the pair's parts are left. -/
theorem own_parts_drop_out (a0 a1 b0 b1 w00 w01 w10 w11 : ℝ) :
    (a0 + b0 + w00) + (a1 + b1 + w11) - (a0 + b1 + w01) - (a1 + b0 + w10) =
      w00 + w11 - w01 - w10 := by
  ring

/-- **The yardstick's difference for the grid at rest.** -/
theorem grid_delta (ma mb t d00 d01 d10 d11 : ℝ) :
    farMass ma mb d00 * t + farMass ma mb d11 * t - farMass ma mb d01 * t - farMass ma mb d10 * t =
      -(ma * mb * t * (1 / d00 + 1 / d11 - 1 / d01 - 1 / d10)) := by
  simp only [farMass]
  ring

/-- **Gravity entangles two bodies at rest.** Each possibility turning by its far mass, the
measure of entanglement of `EntanglementYardstick.size_of_entanglement` is `2·|sin|` of half of
`ma·mb·t·(1/d₀₀ + 1/d₁₁ − 1/d₀₁ − 1/d₁₀)`. -/
theorem grid_entangles (ma mb t d00 d01 d10 d11 : ℝ) :
    ‖exp ((-(farMass ma mb d00 * t) : ℝ) * I) * exp ((-(farMass ma mb d11 * t) : ℝ) * I) -
        exp ((-(farMass ma mb d01 * t) : ℝ) * I) * exp ((-(farMass ma mb d10 * t) : ℝ) * I)‖ =
      2 * |Real.sin (ma * mb * t * (1 / d00 + 1 / d11 - 1 / d01 - 1 / d10) / 2)| := by
  have e : (-(farMass ma mb d00 * t) + -(farMass ma mb d11 * t) - -(farMass ma mb d01 * t) -
      -(farMass ma mb d10 * t)) / 2 =
      ma * mb * t * (1 / d00 + 1 / d11 - 1 / d01 - 1 / d10) / 2 := by
    simp only [farMass]
    ring
  rw [EntanglementYardstick.size_of_entanglement, e]

end TopDown.Quantum.GridAtRest
