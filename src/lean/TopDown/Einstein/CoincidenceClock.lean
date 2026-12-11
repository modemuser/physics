import Mathlib

/-!
# Which mean of the two legs a clock keeps decides its slowing (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-124
**Shows:**
- `rate_arith`: keep the arithmetic mean of the legs `m` (the sum): rate `1/m`, no slowing.
- `rate_min`: keep the shorter leg `N_L = m` (`v >= 0`): rate `(1 - v)/m`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.CoincidenceClock

/-- the two legs of a pair of zigzags of period `P` and drift `v` -/
noncomputable def legR (P v : ℝ) : ℝ := P * (1 + v) / 2
noncomputable def legL (P v : ℝ) : ℝ := P * (1 - v) / 2

theorem rate_arith (P v m : ℝ) (hP : 0 < P) (hm : 0 < m)
    (h : (legR P v + legL P v) / 2 = m) : 2 / P = 1 / m := by
  unfold legR legL at h
  field_simp
  linarith

theorem rate_min (P v m : ℝ) (hP : 0 < P) (hm : 0 < m)
    (h : legL P v = m) : 2 / P = (1 - v) / m := by
  unfold legL at h
  field_simp
  linarith

theorem rate_harm (P v m : ℝ) (hP : 0 < P) (hm : 0 < m)
    (h : 2 * legR P v * legL P v / (legR P v + legL P v) = m) :
    2 / P = (1 - v ^ 2) / m := by
  unfold legR legL at h
  have hs : P * (1 + v) / 2 + P * (1 - v) / 2 = P := by ring
  rw [hs] at h
  field_simp at h ⊢
  nlinarith [h]

theorem rate_geo (P v m : ℝ) (hP : 0 < P) (hm : 0 < m) (hv : v ^ 2 < 1)
    (h : legR P v * legL P v = m ^ 2) : 2 / P = Real.sqrt (1 - v ^ 2) / m := by
  unfold legR legL at h
  have hs : 0 < 1 - v ^ 2 := by linarith
  have h1 : (P * Real.sqrt (1 - v ^ 2)) ^ 2 = (2 * m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs.le]; nlinarith [h]
  have hx : 0 < P * Real.sqrt (1 - v ^ 2) := mul_pos hP (Real.sqrt_pos.mpr hs)
  have h2 : P * Real.sqrt (1 - v ^ 2) = 2 * m := by
    have := (sq_eq_sq₀ hx.le (by linarith : (0:ℝ) ≤ 2 * m)).mp h1
    exact this
  field_simp
  linarith

theorem window_rate (ρ v K τ : ℝ) (hρ : 0 < ρ) (hv : v ^ 2 < 1) (_hK : 0 < K) (hτ : 0 < τ)
    (h : (ρ * (1 - v) * τ) * (ρ * (1 + v) * τ) = K) :
    1 / τ = ρ * Real.sqrt (1 - v ^ 2) / Real.sqrt K := by
  have hs : 0 < 1 - v ^ 2 := by linarith
  have h1 : Real.sqrt K = τ * (ρ * Real.sqrt (1 - v ^ 2)) := by
    have hx : 0 < τ * (ρ * Real.sqrt (1 - v ^ 2)) :=
      mul_pos hτ (mul_pos hρ (Real.sqrt_pos.mpr hs))
    have h3 : (τ * (ρ * Real.sqrt (1 - v ^ 2))) ^ 2 = K := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]; nlinarith [h]
    rw [← h3]; exact Real.sqrt_sq hx.le
  rw [h1]
  have : 0 < ρ * Real.sqrt (1 - v ^ 2) := mul_pos hρ (Real.sqrt_pos.mpr hs)
  field_simp

end TopDown.Einstein.CoincidenceClock
