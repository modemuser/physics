import TopDown.Chi.ChiPassing

/-!
# The χ on a cell's links and the χ in the cell (point 4 of the spine) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-001, BOT-069
**Shows:**
- Formalises top-down statements including null_part_det, chi_is_two_null, det_is_meeting_of_halves, null_meeting, parallel_no_meeting, head_on.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.ChiOnLinks

open TopDown.Chi.ManyChi Finset

/-- An amount `a` going one cell a tick along `n`. -/
def nullT (a : ℝ) : ℝ := a
/-- Its direction part. -/
def nullX (a : ℝ) (n : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => a * n i

/-- **What is on a link has determinant nothing.** -/
theorem null_part_det (a : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) :
    det4 (nullT a) (nullX a n) = 0 := by
  unfold det4 nullT nullX dot at *
  linear_combination (-a ^ 2) * hn

/-- **A χ is two such, along one line**: bits along its direction, ticks against. -/
theorem chi_is_two_null (t r : ℝ) (n : Fin 3 → ℝ) (i : Fin 3) :
    t = nullT ((t + r) / 2) + nullT ((t - r) / 2) ∧
      r * n i = nullX ((t + r) / 2) n i + nullX ((t - r) / 2) (fun j => -n j) i := by
  unfold nullT nullX
  constructor <;> ring

/-- **A χ's determinant is the meeting of its two halves** (twice it): `α·ω`. -/
theorem det_is_meeting_of_halves (t r : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) :
    det4 t (fun i => r * n i) = (t - r) * (t + r) ∧
      2 * mink (nullT ((t + r) / 2)) (nullX ((t + r) / 2) n) (nullT ((t - r) / 2))
        (nullX ((t - r) / 2) (fun j => -n j)) = (t - r) * (t + r) := by
  unfold det4 mink nullT nullX dot at *
  constructor
  · linear_combination (-r ^ 2) * hn
  · linear_combination ((t + r) * (t - r) / 2) * hn

/-- **How two things on links meet.** -/
theorem null_meeting (a b : ℝ) (n m : Fin 3 → ℝ) :
    mink (nullT a) (nullX a n) (nullT b) (nullX b m) = a * b * (1 - dot n m) := by
  unfold mink nullT nullX dot; ring

/-- **Going the same way they do not meet.** -/
theorem parallel_no_meeting (a b : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) :
    mink (nullT a) (nullX a n) (nullT b) (nullX b n) = 0 := by
  rw [null_meeting, hn]; ring

/-- **Against each other they meet with `2ab`.** -/
theorem head_on (a b : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) :
    mink (nullT a) (nullX a n) (nullT b) (nullX b (fun j => -n j)) = 2 * (a * b) := by
  have h : dot n (fun j => -n j) = -1 := by unfold dot at *; linarith
  rw [null_meeting, h]; ring

/-- **The ruler of two tables is their bits head-on.** -/
theorem ruler_is_head_on (ωp ωm : ℝ) (n : Fin 3 → ℝ) (hn : dot n n = 1) :
    det4 (nullT ωp + nullT ωm) (fun i => nullX ωp n i + nullX ωm (fun j => -n j) i) =
      (2 * ωp) * (2 * ωm) := by
  unfold det4 nullT nullX dot at *
  linear_combination (-(ωp - ωm) ^ 2) * hn

section ScatteringWalk

variable {ι : Type*} [Fintype ι]

/-- What the scattering sends out on link `i`: `(2/q)·Σf − f i`. -/
noncomputable def out (f : ι → ℝ) (i : ι) : ℝ := 2 / (Fintype.card ι : ℝ) * ∑ j, f j - f i

/-- **The scattering keeps the ticking.** -/
theorem scatter_keeps_ticking (f : ι → ℝ) (hq : (Fintype.card ι : ℝ) ≠ 0) :
    ∑ i, out f i = ∑ i, f i := by
  unfold out
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **The scattering keeps the direction.** -/
theorem scatter_keeps_direction (f : ι → ℝ) (m : ι → Fin 3 → ℝ) (c : Fin 3)
    (hm : ∑ i, m i c = 0) :
    ∑ i, out f i * m i c = ∑ i, f i * (-m i c) := by
  unfold out
  simp only [sub_mul, sum_sub_distrib, mul_neg, sum_neg_distrib]
  rw [← mul_sum, hm, mul_zero, zero_sub]

/-- **Each line keeps its direction.** On a line with the two links `+m` and `−m`: `a` arrived
going along `−m`, `b` going along `+m`; out go `(2/q)p − a` along `+m` and `(2/q)p − b` along `−m`.
The line's direction part, forward less backward, is `b − a` before and after. -/
theorem line_keeps_direction (p q a b : ℝ) : (2 / q * p - a) - (2 / q * p - b) = b - a := by ring

/-- **Each line's ticking is turned over about the mean.** With `q/2` lines the mean ticking of a
line is `2p/q`; a line with ticking `a + b` has `2·(2p/q) − (a + b)` after the scattering. -/
theorem line_ticking_reflects (p q a b : ℝ) :
    (2 / q * p - a) + (2 / q * p - b) = 2 * (2 * p / q) - (a + b) := by ring

end ScatteringWalk

end TopDown.Chi.ChiOnLinks
