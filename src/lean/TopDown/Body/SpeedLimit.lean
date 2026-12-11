import TopDown.Quantum.InertiaFromMotion

/-!
# A body's largest speed is `cos m`; one thing a tick is not the same law (WAL-134) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-087
**Shows:**
- `speed_formula`: for `0 < m < π/2` the speed `dE/dk` is `cos m·sin k / √(1 − cos² m·cos² k)` (from `InertiaFromMotion.phase_curvature` with `C = cos`).
- `speed_le`, `speed_at_quarter`: whenever `0 ≤ cos m < 1`, the size of that speed is at most `cos m` at every wave number, and it is `cos m` at `k = π/2`. So in the amount reading each amount hops one link a tick, yet a body of turn `m` cannot go faster than `cos m`: mass enters by the turning, not by copying.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.SpeedLimit

open Real

/-- **The speed of a body on one line.** -/
theorem speed_formula (m : ℝ) (hm0 : 0 < m) (hm1 : m < π / 2) (k : ℝ) :
    HasDerivAt (fun k => arccos (cos m * cos k))
      (cos m * sin k / √(1 - (cos m * cos k) ^ 2)) k := by
  have h := (TopDown.Quantum.InertiaFromMotion.phase_curvature m hm0 hm1 cos (fun k => -sin k) (-cos 0)
    (fun k => hasDerivAt_cos k) (hasDerivAt_sin 0).neg (by simp) (by simp)
    (fun k => abs_cos_le_one k)).1 k
  convert h using 1
  ring

/-- **The largest speed is `cos m`.** -/
theorem speed_le (m k : ℝ) (hc0 : 0 ≤ cos m) (hc1 : cos m < 1) :
    |cos m * sin k / √(1 - (cos m * cos k) ^ 2)| ≤ cos m := by
  have hck : (cos m * cos k) ^ 2 ≤ cos m ^ 2 := by
    rw [mul_pow]
    have := cos_sq_le_one k
    nlinarith [sq_nonneg (cos m)]
  have hc2 : cos m ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - (cos m * cos k) ^ 2 := by linarith
  have hD : 0 < √(1 - (cos m * cos k) ^ 2) := sqrt_pos.mpr hpos
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
  have hsq : (cos m * sin k) ^ 2 ≤ (cos m * √(1 - (cos m * cos k) ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt hpos.le]
    have hs : sin k ^ 2 = 1 - cos k ^ 2 := by rw [sin_sq]
    rw [hs]
    have h1 : cos m ^ 2 ≤ 1 := by linarith
    have h2 : 0 ≤ cos k ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (cos m)) h2) (by linarith : (0:ℝ) ≤ 1 - cos m ^ 2)]
  have hr : 0 ≤ cos m * √(1 - (cos m * cos k) ^ 2) := mul_nonneg hc0 hD.le
  calc |cos m * sin k| = √((cos m * sin k) ^ 2) := (sqrt_sq_eq_abs _).symm
    _ ≤ √((cos m * √(1 - (cos m * cos k) ^ 2)) ^ 2) := sqrt_le_sqrt hsq
    _ = cos m * √(1 - (cos m * cos k) ^ 2) := sqrt_sq hr

/-- **It is reached at a quarter turn of wave number.** -/
theorem speed_at_quarter (m : ℝ) :
    cos m * sin (π / 2) / √(1 - (cos m * cos (π / 2)) ^ 2) = cos m := by
  simp

/-- **The inertia is below one over the largest speed.** With `m = arccos x`, `tan m < 1/x`. -/
theorem inertia_below (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    cos (arccos x) = x ∧ tan (arccos x) < 1 / x := by
  refine ⟨cos_arccos (by linarith) hx1, ?_⟩
  rw [tan_arccos]
  have hs : √(1 - x ^ 2) < 1 := by
    rw [sqrt_lt' one_pos]; nlinarith
  exact div_lt_div_of_pos_right hs hx0

/-- **The bounce turn never gives the speed `1/N`.** -/
theorem bounce_never_one_over (n N : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    cos (π / (2 * n)) ≠ 1 / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    simp only [Nat.cast_one, mul_one, cos_pi_div_two]
    intro heq
    linarith [one_div_pos.mpr hNpos]
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    have hpos : 0 < π / (2 * n) := by positivity
    have hle : π / (2 * n) ≤ π / 4 := by
      apply div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
    have hlow : cos (π / 4) ≤ cos (π / (2 * n)) :=
      cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [pi_pos]) hle
    have hup : cos (π / (2 * n)) < 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [pi_pos]) hpos
      rwa [cos_zero] at this
    rw [cos_pi_div_four] at hlow
    intro heq
    rcases Nat.lt_or_ge N 2 with hN2 | hN2
    · have : N = 1 := by omega
      subst this
      simp at heq; linarith
    · have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have h1 : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN2'
      have hs2 : (1 : ℝ) < √2 := by
        rw [lt_sqrt (by norm_num)]; norm_num
      linarith

end TopDown.Body.SpeedLimit
