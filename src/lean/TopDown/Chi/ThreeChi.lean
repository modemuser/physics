import Mathlib

/-!
# Three χ in a cell: what comes out (an exploration, not adopted) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-034
**Shows:**
- Formalises top-down statements including three_no_like, three_unique, ruler_mean_of_pairs, clock_ruler_mean_of_pairs, odd_meetings_sum, three_as_two.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.ThreeChi

/-- A reading of three tables counting meetings of at most two things, alike in all three. -/
def read3 (a0 b c e u1 u2 u3 : ℝ) : ℝ :=
  a0 + b * (u1 + u2 + u3) + c * (u1 * u2 + u1 * u3 + u2 * u3) + e * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2)

/-- **No meetings within a table**, if a table alone is affine. -/
theorem three_no_like (a0 b c e α β : ℝ) (halone : ∀ x, read3 a0 b c e x 0 0 = α + β * x) :
    e = 0 := by
  have h0 := halone 0
  have h1 := halone 1
  have h2 := halone (-1)
  unfold read3 at h0 h1 h2
  nlinarith

/-- **The reading is fixed by the one-table reading.** -/
theorem three_unique (a0 b c p0 p1 p2 : ℝ)
    (hdiag : ∀ u, read3 a0 b c 0 u u u = p0 + p1 * u + p2 * u ^ 2) :
    a0 = p0 ∧ b = p1 / 3 ∧ c = p2 / 3 := by
  have h0 := hdiag 0
  have h1 := hdiag 1
  have h2 := hdiag (-1)
  unfold read3 at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **The ruler is the mean over the three pairs.** -/
theorem ruler_mean_of_pairs (u1 u2 u3 : ℝ) :
    read3 1 (2 / 3) (1 / 3) 0 u1 u2 u3 =
      ((1 + u1) * (1 + u2) + (1 + u1) * (1 + u3) + (1 + u2) * (1 + u3)) / 3 := by
  unfold read3; ring

/-- **Clock times ruler is the mean over the three pairs.** -/
theorem clock_ruler_mean_of_pairs (u1 u2 u3 : ℝ) :
    read3 1 0 (-(1 / 3)) 0 u1 u2 u3 =
      ((1 - u1 * u2) + (1 - u1 * u3) + (1 - u2 * u3)) / 3 := by
  unfold read3; ring

/-- **Two charges**: the three odd meetings add to nothing. -/
theorem odd_meetings_sum (u1 u2 u3 : ℝ) : (u1 - u2) + (u2 - u3) + (u3 - u1) = 0 := by ring

/-- **One body with three tables reads as one charged body with two.** -/
theorem three_as_two (s1 s2 s3 g a b : ℝ) (hsum : a + b = 2 / 3 * (s1 + s2 + s3))
    (hprod : a * b = 1 / 3 * (s1 * s2 + s1 * s3 + s2 * s3)) :
    read3 1 (2 / 3) (1 / 3) 0 (s1 * g) (s2 * g) (s3 * g) = (1 + a * g) * (1 + b * g) ∧
      read3 1 0 (-(1 / 3)) 0 (s1 * g) (s2 * g) (s3 * g) = 1 - a * b * g ^ 2 := by
  unfold read3
  constructor
  · linear_combination (-g) * hsum - g ^ 2 * hprod
  · linear_combination g ^ 2 * hprod

/-- **Such two exist**: the square of their difference is the square of the charge. -/
theorem such_two_exist (s1 s2 s3 : ℝ) :
    ∃ a b : ℝ, a + b = 2 / 3 * (s1 + s2 + s3) ∧
      a * b = 1 / 3 * (s1 * s2 + s1 * s3 + s2 * s3) ∧
      (a - b) ^ 2 = 2 / 9 * ((s1 - s2) ^ 2 + (s1 - s3) ^ 2 + (s2 - s3) ^ 2) := by
  set Q2 : ℝ := 2 / 9 * ((s1 - s2) ^ 2 + (s1 - s3) ^ 2 + (s2 - s3) ^ 2) with hQ2
  have hQ : 0 ≤ Q2 := by positivity
  set M : ℝ := 2 / 3 * (s1 + s2 + s3) with hM
  refine ⟨(M + Real.sqrt Q2) / 2, (M - Real.sqrt Q2) / 2, by ring, ?_, ?_⟩
  · have hs := Real.sq_sqrt hQ
    have : (M + Real.sqrt Q2) / 2 * ((M - Real.sqrt Q2) / 2) = (M ^ 2 - Real.sqrt Q2 ^ 2) / 4 := by
      ring
    rw [this, hs, hQ2, hM]; ring
  · have hs := Real.sq_sqrt hQ
    have : ((M + Real.sqrt Q2) / 2 - (M - Real.sqrt Q2) / 2) ^ 2 = Real.sqrt Q2 ^ 2 := by ring
    rw [this, hs]

/-- The pull between two bodies: each strength against the other tables' strengths. -/
def pair3 (s1 s2 s3 t1 t2 t3 : ℝ) : ℝ :=
  s1 * t2 + s1 * t3 + s2 * t1 + s2 * t3 + s3 * t1 + s3 * t2

/-- **Same kind: no pull.** -/
theorem same_kind_no_pull (s t : ℝ) : pair3 s 0 0 t 0 0 = 0 := by unfold pair3; ring

/-- **Different kinds pull.** -/
theorem different_kinds_pull (s t : ℝ) : pair3 s 0 0 0 t 0 = s * t := by unfold pair3; ring

/-- **Mass and charge.** `Σ_{a≠b} s_a t_b = ⅔·M·M' − q·q'`, `q_a = s_a − M/3`. -/
theorem pull_mass_charge (s1 s2 s3 t1 t2 t3 : ℝ) :
    pair3 s1 s2 s3 t1 t2 t3 =
      2 / 3 * (s1 + s2 + s3) * (t1 + t2 + t3) -
        ((s1 - (s1 + s2 + s3) / 3) * (t1 - (t1 + t2 + t3) / 3) +
          (s2 - (s1 + s2 + s3) / 3) * (t2 - (t1 + t2 + t3) / 3) +
          (s3 - (s1 + s2 + s3) / 3) * (t3 - (t1 + t2 + t3) / 3)) := by
  unfold pair3; ring

/-- **One of each kind has no charge.** -/
theorem three_kinds_no_charge (s : ℝ) :
    (s - (s + s + s) / 3 = 0) ∧ ((s - (s + 0 + 0) / 3) + (0 - (s + 0 + 0) / 3) +
      (0 - (s + 0 + 0) / 3) = 0) := by
  constructor <;> ring

end TopDown.Chi.ThreeChi
