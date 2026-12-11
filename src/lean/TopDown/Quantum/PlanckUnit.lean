import Mathlib

/-!
# Planck's constant as bookkeeping: one unit of turn, no second constant (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-132
**Shows:**
- `scale_forced`: if `a·E`, `b·k`, `d·μ` are to obey the same law `E² = μ² + k²` (a shape with one speed, "one link a tick") for every `μ, k`, then `a = d` and `a = b`.
- `law_homogeneous`: the long-wave law is unchanged when `E, k, μ` are rescaled together.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.PlanckUnit

open Real

/-- **One scale factor for energy, momentum and mass.** If rescaled `E, k, μ` obey the law
`E² = μ² + k²` for every `μ, k`, the three factors are equal. -/
theorem scale_forced (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : ∀ μ k : ℝ, (a * Real.sqrt (μ ^ 2 + k ^ 2)) ^ 2 = (d * μ) ^ 2 + (b * k) ^ 2) :
    a = d ∧ a = b := by
  have h2' : a ^ 2 = b ^ 2 := by
    have : (a * Real.sqrt (0 ^ 2 + 1 ^ 2)) ^ 2 = (d * 0) ^ 2 + (b * 1) ^ 2 := h 0 1
    simpa using this
  have h1' : a ^ 2 = d ^ 2 := by
    have : (a * Real.sqrt (1 ^ 2 + 0 ^ 2)) ^ 2 = (d * 1) ^ 2 + (b * 0) ^ 2 := h 1 0
    simpa using this
  constructor
  · nlinarith [sq_nonneg (a - d), sq_nonneg (a + d)]
  · nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- The long-wave law is homogeneous: rescale energy, momentum and mass together. -/
theorem law_homogeneous (E μ k l : ℝ) (h : E ^ 2 = μ ^ 2 + k ^ 2) :
    (l * E) ^ 2 = (l * μ) ^ 2 + (l * k) ^ 2 := by
  have : (l * E) ^ 2 = l ^ 2 * E ^ 2 := by ring
  rw [this, h]; ring

/-- The phase of a plane wave after `t` ticks and `x` links, with unit changes `l` (energy and
momentum) and `1/l` (ticks and links), is unchanged. -/
theorem phase_conjugate (E k t x l : ℝ) (hl : l ≠ 0) :
    (l * E) * (t / l) - (l * k) * (x / l) = E * t - k * x := by
  field_simp

/-- The exact law fixes the unit of turn: doubling `E = μ = k = π/2` breaks `cos E = cos μ cos k`. -/
theorem exact_law_fixes_unit :
    cos (π / 2) = cos (π / 2) * cos (π / 2) ∧
    cos (2 * (π / 2)) ≠ cos (2 * (π / 2)) * cos (2 * (π / 2)) := by
  constructor
  · simp
  · have : 2 * (π / 2) = π := by ring
    rw [this]; simp; norm_num

/-- With no mass the exact law `cos E = cos μ cos k` reads `cos E = cos k`: `E = ±k` up to full
turns (energy and momentum are one kind of turn, speed one). -/
theorem light_is_one_unit (E k : ℝ) (h : cos E = cos 0 * cos k) :
    ∃ n : ℤ, k = 2 * n * π + E ∨ k = 2 * n * π - E := by
  rw [cos_zero, one_mul] at h
  exact (Real.cos_eq_cos_iff.1 h)

/-- With no momentum `cos E = cos μ`: `E = ±μ` up to full turns (the phase at rest is the mass). -/
theorem rest_is_mass (E μ : ℝ) (h : cos E = cos μ * cos 0) :
    ∃ n : ℤ, μ = 2 * n * π + E ∨ μ = 2 * n * π - E := by
  rw [cos_zero, mul_one] at h
  exact (Real.cos_eq_cos_iff.1 h)

end TopDown.Quantum.PlanckUnit
