import Mathlib

/-!
# A clock that counts the light of two streams (the model's runs 778 and 781, redone) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-116
**Shows:**
- Formalises top-down statements including clock_square, clock_doppler, clock_doppler_root, clock_galilean.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.ClockCountsLight

/-- Turns a tick of the zigzag walker. -/
noncomputable def turns (N a b : ℝ) : ℝ := 2 / (N / a + N / b)

/-- Drift of the zigzag walker (one link a tick). -/
noncomputable def drift (a b : ℝ) : ℝ := (b - a) / (b + a)

theorem clock_square (N a b : ℝ) (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) :
    (turns N a b) ^ 2 * ((N / a) * (N / b)) = 1 - (drift a b) ^ 2 := by
  unfold turns drift
  have hab : 0 < a + b := by linarith
  field_simp
  ring

theorem clock_doppler (N r k : ℝ) (hN : 0 < N) (hr : 0 < r) (hk : 0 < k) :
    (turns N (r * k) (r / k) / (r / N)) ^ 2 = 1 - (drift (r * k) (r / k)) ^ 2 := by
  unfold turns drift
  have hk2 : 0 < r * k + r / k := by positivity
  have hk3 : r / k + r * k ≠ 0 := by positivity
  field_simp
  ring

theorem clock_doppler_root (N r k : ℝ) (hN : 0 < N) (hr : 0 < r) (hk : 0 < k) :
    turns N (r * k) (r / k) / (r / N) = Real.sqrt (1 - (drift (r * k) (r / k)) ^ 2) := by
  have h := clock_doppler N r k hN hr hk
  have hpos : 0 ≤ turns N (r * k) (r / k) / (r / N) := by
    unfold turns; positivity
  rw [← h, Real.sqrt_sq hpos]

theorem clock_galilean (N r f : ℝ) (hN : 0 < N) (hr : 0 < r) (hf1 : f < 1) (hf2 : -1 < f) :
    turns N (r * (1 + f)) (r * (1 - f)) / (r / N) = 1 - (drift (r * (1 + f)) (r * (1 - f))) ^ 2
      ∧ drift (r * (1 + f)) (r * (1 - f)) = -f := by
  have h1 : 0 < 1 + f := by linarith
  have h2 : 0 < 1 - f := by linarith
  constructor
  · unfold turns drift
    have h3 : r * (1 + f) + r * (1 - f) ≠ 0 := by positivity
    field_simp
    ring
  · unfold drift
    have h3 : r * (1 - f) + r * (1 + f) ≠ 0 := by positivity
    field_simp
    ring

end TopDown.Einstein.ClockCountsLight
