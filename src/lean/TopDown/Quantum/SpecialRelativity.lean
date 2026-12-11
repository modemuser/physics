import TopDown.Dynamics.Coupling.ForcedSource

/-!
# Long wavelengths: where the lattice obeys special relativity (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-018
**Shows:**
- Formalises top-down statements including one_sub_cos, ccc_long_wave, body_long_wave, forced_T00_Tkk, one_rule_boost.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.SpecialRelativity

open Real

/-- `1 − cos x` lies between `0` and `x²/2`, within `5x⁴/96` of the latter, for `|x| ≤ 1`. -/
lemma one_sub_cos {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ 1 - cos x ∧ 1 - cos x ≤ x ^ 2 / 2 ∧ x ^ 2 / 2 - (1 - cos x) ≤ x ^ 4 * (5 / 96) := by
  have h4 : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  have hb := Real.cos_bound hx
  rw [h4] at hb
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := Real.cos_le_one x
  refine ⟨by linarith, by linarith, ?_⟩
  have := (abs_le.1 hb).2
  linarith

/-- **The product of the three cosines at long wavelengths.** -/
theorem ccc_long_wave {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    0 ≤ cos x * cos y * cos z - (1 - (x ^ 2 + y ^ 2 + z ^ 2) / 2) ∧
      cos x * cos y * cos z - (1 - (x ^ 2 + y ^ 2 + z ^ 2) / 2) ≤ (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 / 4 := by
  obtain ⟨a0, a1, a2⟩ := one_sub_cos hx
  obtain ⟨b0, b1, b2⟩ := one_sub_cos hy
  obtain ⟨c0, c1, c2⟩ := one_sub_cos hz
  have hz2 : z ^ 2 ≤ 1 := by
    have := sq_le_one_iff_abs_le_one z |>.2 hz; simpa using this
  have c3 : 1 - cos z ≤ 1 := by linarith
  have key : cos x * cos y * cos z - (1 - (x ^ 2 + y ^ 2 + z ^ 2) / 2)
      = (x ^ 2 / 2 - (1 - cos x)) + (y ^ 2 / 2 - (1 - cos y)) + (z ^ 2 / 2 - (1 - cos z))
        + (1 - cos x) * (1 - cos y) + (1 - cos x) * (1 - cos z) + (1 - cos y) * (1 - cos z)
        - (1 - cos x) * (1 - cos y) * (1 - cos z) := by ring
  have ab0 : 0 ≤ (1 - cos x) * (1 - cos y) := mul_nonneg a0 b0
  have ac0 : 0 ≤ (1 - cos x) * (1 - cos z) := mul_nonneg a0 c0
  have bc0 : 0 ≤ (1 - cos y) * (1 - cos z) := mul_nonneg b0 c0
  have abc0 : 0 ≤ (1 - cos x) * (1 - cos y) * (1 - cos z) := mul_nonneg ab0 c0
  have abc1 : (1 - cos x) * (1 - cos y) * (1 - cos z) ≤ (1 - cos x) * (1 - cos y) :=
    mul_le_of_le_one_right ab0 c3
  have ab1 : (1 - cos x) * (1 - cos y) ≤ (x ^ 2 / 2) * (y ^ 2 / 2) :=
    mul_le_mul a1 b1 b0 (by positivity)
  have ac1 : (1 - cos x) * (1 - cos z) ≤ (x ^ 2 / 2) * (z ^ 2 / 2) :=
    mul_le_mul a1 c1 c0 (by positivity)
  have bc1 : (1 - cos y) * (1 - cos z) ≤ (y ^ 2 / 2) * (z ^ 2 / 2) :=
    mul_le_mul b1 c1 c0 (by positivity)
  have poly : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 / 4
      - ((x ^ 4 + y ^ 4 + z ^ 4) * (5 / 96)
        + ((x ^ 2 / 2) * (y ^ 2 / 2) + (x ^ 2 / 2) * (z ^ 2 / 2) + (y ^ 2 / 2) * (z ^ 2 / 2)))
      = (19 / 96) * (x ^ 4 + y ^ 4 + z ^ 4) + (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) / 4 := by
    ring
  have pos : 0 ≤ (19 / 96) * (x ^ 4 + y ^ 4 + z ^ 4)
      + (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) / 4 := by positivity
  rw [key]
  constructor
  · linarith
  · linarith

/-- **The body's law at long wavelengths**: the same leading form, and a handed part of third order. -/
theorem body_long_wave {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |cos x * cos y * cos z + sin x * sin y * sin z - (1 - (x ^ 2 + y ^ 2 + z ^ 2) / 2)|
      ≤ (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 / 4 + |x * y * z| := by
  obtain ⟨h0, h1⟩ := ccc_long_wave hx hy hz
  have hs : |sin x * sin y * sin z| ≤ |x * y * z| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs (abs_nonneg _) (abs_nonneg _))
      Real.abs_sin_le_abs (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hs' := abs_le.1 hs
  have hq : 0 ≤ |x * y * z| := abs_nonneg _
  rw [abs_le]
  constructor <;> linarith [hs'.1, hs'.2]

/-- **What a body must write is its energy plus its momentum times its speed.** -/
theorem forced_T00_Tkk (m p : ℝ) :
    TopDown.Dynamics.Coupling.ForcedSource.forcedSource (fun q => √(m ^ 2 + q ^ 2)) (p / √(m ^ 2 + p ^ 2)) p 0
      = √(m ^ 2 + p ^ 2) + p ^ 2 / √(m ^ 2 + p ^ 2) := by
  rw [TopDown.Dynamics.Coupling.ForcedSource.forcedSource_flat]; ring

/-- **The one rule has the same form in every frame**: `k·p` for `k = (1, n)` after a boost along the
first axis equals `k·p` before. -/
theorem one_rule_boost (E P₁ P₂ P₃ n₁ n₂ n₃ γ β : ℝ) (h : γ ^ 2 * (1 - β ^ 2) = 1) :
    γ * (1 - β * n₁) * (γ * (E - β * P₁)) - (γ * (n₁ - β) * (γ * (P₁ - β * E)) + n₂ * P₂ + n₃ * P₃)
      = E - (n₁ * P₁ + n₂ * P₂ + n₃ * P₃) := by
  linear_combination (E - n₁ * P₁) * h

end TopDown.Quantum.SpecialRelativity
