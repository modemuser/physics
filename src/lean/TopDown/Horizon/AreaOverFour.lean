import Mathlib
import TopDown.Horizon.WaysBalance

/-!
# The area over four, from the pull on a line (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-049, WAL-051
**Shows:**
- Formalises top-down statements including far_pitch_over_gain, clock_slope, far_pull_eq, far_pull_at_wall, far_pull_greatest_at_wall, gain_near_wall.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.AreaOverFour

open Real

/-- **The clock cancels**: far pitch over the clock, against the gain `N'/N`. -/
theorem far_pitch_over_gain (Ω N dN : ℝ) (hN : N ≠ 0) (hdN : dN ≠ 0) :
    (Ω / N) / (dN / N) = Ω / dN := by
  field_simp

/-- **The slope of one body's clock** `(2r − M)/(2r + M)` in `r`. -/
theorem clock_slope (M r : ℝ) (h : 2 * r + M ≠ 0) :
    HasDerivAt (fun x : ℝ => (2 * x - M) / (2 * x + M)) (4 * M / (2 * r + M) ^ 2) r := by
  have hn : HasDerivAt (fun x : ℝ => 2 * x - M) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).sub_const M
  have hd : HasDerivAt (fun x : ℝ => 2 * x + M) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).add_const M
  have := hn.div hd h
  convert this using 1
  field_simp; ring

/-- The pull seen from far at the level `r`: the clock's slope per ruler length. -/
noncomputable def farPull (M r : ℝ) : ℝ := 16 * M * r ^ 2 / (2 * r + M) ^ 4

/-- The slope in `r` over the ruler `(1 + M/(2r))²` is `farPull`. -/
theorem far_pull_eq (M r : ℝ) (hr : r ≠ 0) (h : 2 * r + M ≠ 0) :
    4 * M / (2 * r + M) ^ 2 / (1 + M / (2 * r)) ^ 2 = farPull M r := by
  unfold farPull
  have h1 : 1 + M / (2 * r) = (2 * r + M) / (2 * r) := by field_simp
  rw [h1]; field_simp; ring

/-- **At the wall the pull seen from far is `1/(4M)`.** -/
theorem far_pull_at_wall (M : ℝ) (hM : M ≠ 0) : farPull M (M / 2) = 1 / (4 * M) := by
  unfold farPull; field_simp; ring

/-- **It is greatest at the wall, and only there.** -/
theorem far_pull_greatest_at_wall (M r : ℝ) (hM : 0 < M) (hr : 0 < r) :
    farPull M r ≤ 1 / (4 * M) ∧ (farPull M r = 1 / (4 * M) ↔ r = M / 2) := by
  have hpos : 0 < (2 * r + M) ^ 4 := by positivity
  have hid : (2 * r + M) ^ 4 - 64 * M ^ 2 * r ^ 2 =
      (2 * r - M) ^ 2 * ((2 * r + M) ^ 2 + 8 * M * r) := by ring
  have hfac : 0 < (2 * r + M) ^ 2 + 8 * M * r := by positivity
  have hdiff : 1 / (4 * M) - farPull M r =
      (2 * r - M) ^ 2 * ((2 * r + M) ^ 2 + 8 * M * r) / (4 * M * (2 * r + M) ^ 4) := by
    unfold farPull; rw [← hid]; field_simp; ring
  have hden : 0 < 4 * M * (2 * r + M) ^ 4 := by positivity
  constructor
  · have : 0 ≤ 1 / (4 * M) - farPull M r := by rw [hdiff]; positivity
    linarith
  · constructor
    · intro h
      have h0 : (2 * r - M) ^ 2 * ((2 * r + M) ^ 2 + 8 * M * r) / (4 * M * (2 * r + M) ^ 4) = 0 := by
        rw [← hdiff, h]; ring
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · rcases mul_eq_zero.mp h0 with h1 | h1
        · have : 2 * r - M = 0 := by simpa using h1
          linarith
        · exact absurd h1 hfac.ne'
      · exact absurd h0 hden.ne'
    · intro h; rw [h]; exact far_pull_at_wall M hM.ne'

/-! ## Other levels -/

/-- **Next to a wall the gain is one over the length to it.** -/
theorem gain_near_wall (κ ℓ : ℝ) (hκ : κ ≠ 0) (hℓ : ℓ ≠ 0) : κ / (κ * ℓ) = 1 / ℓ := by
  field_simp

/-- The share of the wall's pull that a reader held at the level `r` gets. -/
noncomputable def gainShare (M r : ℝ) : ℝ := farPull M r * (4 * M)

theorem gain_share_eq (M r : ℝ) : gainShare M r = 64 * M ^ 2 * r ^ 2 / (2 * r + M) ^ 4 := by
  unfold gainShare farPull; ring

theorem gain_share_le_one (M r : ℝ) (hM : 0 < M) (hr : 0 < r) : gainShare M r ≤ 1 := by
  have h := (far_pull_greatest_at_wall M r hM hr).1
  unfold gainShare
  calc farPull M r * (4 * M) ≤ 1 / (4 * M) * (4 * M) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = 1 := by field_simp

theorem gain_share_eq_one_iff (M r : ℝ) (hM : 0 < M) (hr : 0 < r) :
    gainShare M r = 1 ↔ r = M / 2 := by
  rw [← (far_pull_greatest_at_wall M r hM hr).2]
  unfold gainShare
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp

/-! ## The area over four with the ratio of ways -/

/-- **The area over four from the pull, with the ratio of ways.** -/
theorem area_over_four_from_pull_ways (S : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (hW : ∀ M Ω, w M Ω = Real.exp (S (M - Ω) - S M))
    (hR : ∀ M, 0 < M → deriv (fun Ω => Real.log (w M Ω)) 0 =
      deriv (fun Ω : ℝ => -(2 * Real.pi * Ω / farPull M (M / 2))) 0)
    (h0 : S 0 = 0) (hdiff : ∀ M, 0 < M → DifferentiableAt ℝ S M)
    (hcont : ContinuousWithinAt S (Set.Ici 0) 0) :
    (∀ M, 0 ≤ M → S M = 16 * Real.pi * M ^ 2 / 4) ∧
      (∀ M, 0 < M → 1 / deriv S M = farPull M (M / 2) / (2 * Real.pi)) := by
  have hp : ∀ M : ℝ, 0 < M → farPull M (M / 2) = HorizonWays.pull M := fun M hM => by
    rw [far_pull_at_wall M hM.ne']; rfl
  have h := HorizonWays.wall_quarter_from_ways S w hW
    (fun M hM => by rw [hR M hM, hp M hM]) h0 hdiff hcont
  exact ⟨h.1, fun M hM => by rw [hp M hM]; exact h.2 M hM⟩

/-! ## Piece by piece -/


/-- **The pieces' exponents add up to the change of the area over four.** -/
theorem pieces_sum (M Ω : ℝ) :
    ∫ x in (M - Ω)..M, 2 * π / (1 / (4 * x)) = 4 * π * M ^ 2 - 4 * π * (M - Ω) ^ 2 := by
  have h : ∀ x : ℝ, 2 * π / (1 / (4 * x)) = 8 * π * x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · field_simp; ring
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **So the weight of the whole signal is the ratio of ways.** -/
theorem pieces_give_ways (M Ω : ℝ) :
    exp (-(∫ x in (M - Ω)..M, 2 * π / (1 / (4 * x)))) =
      exp (4 * π * (M - Ω) ^ 2 - 4 * π * M ^ 2) := by
  rw [pieces_sum]; congr 1; ring

end TopDown.Horizon.AreaOverFour
