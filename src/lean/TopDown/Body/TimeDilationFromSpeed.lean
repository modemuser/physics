import Mathlib
import TopDown.Horizon.WallSendsBack
import TopDown.Body.MovingParts

/-!
# The phase along a moving body's path against the root, with an explicit bound (28 Nov box) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-128
**Shows:**
- `phase_miss_eq`: `R = N / (m sin m)` with `N = E sin E − m sin m − k cos m sin k`.
- `xsinx_between`: `cos m − cos E ≤ E sin E − m sin m ≤ 2 (cos m − cos E)` (from `x cos x ≤ sin x` and two monotone functions on `[0, π/2]`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.TimeDilationFromSpeed

open TopDown.Horizon.WallSendsBack

lemma xcos_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi / 2) : x * Real.cos x ≤ Real.sin x := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  rcases h1.eq_or_lt with h' | h'
  · subst h'; simp
  · have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h'⟩
    have := Real.lt_tan h h'
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
    exact this.le

lemma xsinx_upper {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    b * Real.sin b - a * Real.sin a ≤ 2 * (Real.cos a - Real.cos b) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => -2 * Real.cos x - x * Real.sin x)
      (2 * Real.sin x - (Real.sin x + x * Real.cos x)) x := by
    intro x
    have h1 := ((Real.hasDerivAt_cos x).const_mul (-2))
    have h2 := ((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x))
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn (fun x => -2 * Real.cos x - x * Real.sin x) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact (continuous_const.mul Real.continuous_cos |>.sub (continuous_id.mul Real.continuous_sin)).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have := xcos_le_sin (x := x) (by linarith [hx.1]) (by linarith [hx.2])
      linarith
  have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this
  linarith

lemma xsinx_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    Real.cos a - Real.cos b ≤ b * Real.sin b - a * Real.sin a := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * Real.sin x + Real.cos x)
      (x * Real.cos x) x := by
    intro x
    have h2 := ((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x))
    exact (h2.add (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hmono : MonotoneOn (fun x => x * Real.sin x + Real.cos x) (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact ((continuous_id.mul Real.continuous_sin).add Real.continuous_cos).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have hc : 0 ≤ Real.cos x :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have : 0 ≤ x := by linarith [hx.1]
      positivity
  have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this
  linarith

section main
variable {m k : ℝ}

lemma energy_ge (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (hk1 : k ≤ Real.pi / 2) (hk0 : 0 ≤ k) :
    m ≤ energy m k ∧ energy m k ≤ Real.pi / 2 := by
  have hc0 : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hm1⟩
  have hck : 0 ≤ Real.cos k := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hk1⟩
  have hck1 : Real.cos k ≤ 1 := Real.cos_le_one k
  constructor
  · have h := Real.arccos_le_arccos (show Real.cos m * Real.cos k ≤ Real.cos m by nlinarith)
    rw [Real.arccos_cos hm0.le (by linarith [Real.pi_pos])] at h
    exact h
  · unfold energy
    exact Real.arccos_le_pi_div_two.mpr (by positivity)

/-- the root, written as `sin m / sin E` -/
lemma sqrt_eq (hm0 : 0 < m) (hm1 : m < Real.pi / 2) :
    √(1 - speed m k ^ 2) = Real.sin m / Real.sin (energy m k) := by
  rw [MovingParts.one_sub_v_sq hm0 hm1, ← div_pow]
  exact Real.sqrt_sq (div_nonneg (sin_m_pos m hm0 hm1).le
    (sin_energy_pos m k hm0 hm1).le)

/-- the relative miss of the phase rate against the root -/
noncomputable def phaseMiss (m k : ℝ) : ℝ :=
  (energy m k - k * speed m k) / (m * √(1 - speed m k ^ 2)) - 1

/-- `E − k v = m √(1 − v²) (1 + R)` by the meaning of `R` -/
theorem phase_eq (hm0 : 0 < m) (hm1 : m < Real.pi / 2) :
    energy m k - k * speed m k = m * √(1 - speed m k ^ 2) * (1 + phaseMiss m k) := by
  have hs := (sin_m_pos m hm0 hm1).ne'
  have hsE := (sin_energy_pos m k hm0 hm1).ne'
  have : m * √(1 - speed m k ^ 2) ≠ 0 := by
    rw [sqrt_eq hm0 hm1]; positivity
  unfold phaseMiss
  rw [add_sub_cancel, mul_div_cancel₀ _ this]

/-- `R = N / (m sin m)`, `N = E sin E − m sin m − k cos m sin k` -/
theorem phase_miss_eq (hm0 : 0 < m) (hm1 : m < Real.pi / 2) :
    phaseMiss m k = (energy m k * Real.sin (energy m k) - m * Real.sin m
      - k * Real.cos m * Real.sin k) / (m * Real.sin m) := by
  have hs := (sin_m_pos m hm0 hm1).ne'
  have hsE := (sin_energy_pos m k hm0 hm1).ne'
  unfold phaseMiss
  rw [sqrt_eq hm0 hm1, MovingParts.speed_eq]
  field_simp
  ring

theorem xsinx_between (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (hk0 : 0 ≤ k) (hk1 : k ≤ Real.pi / 2) :
    Real.cos m - Real.cos (energy m k) ≤ energy m k * Real.sin (energy m k) - m * Real.sin m ∧
    energy m k * Real.sin (energy m k) - m * Real.sin m ≤ 2 * (Real.cos m - Real.cos (energy m k)) := by
  obtain ⟨h1, h2⟩ := energy_ge hm0 hm1 hk1 hk0
  exact ⟨xsinx_lower hm0.le h1 h2, xsinx_upper hm0.le h1 h2⟩

theorem N_bound (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (hk0 : 0 ≤ k) (hk1 : k ≤ Real.pi / 2) :
    |energy m k * Real.sin (energy m k) - m * Real.sin m - k * Real.cos m * Real.sin k|
      ≤ k ^ 2 * Real.cos m := by
  obtain ⟨hlo, hhi⟩ := xsinx_between hm0 hm1 hk0 hk1
  rw [cos_energy m k hm0 hm1] at hlo hhi
  have hc0 : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hm1⟩
  have hks : 0 ≤ Real.sin k := Real.sin_nonneg_of_nonneg_of_le_pi hk0 (by linarith [Real.pi_pos])
  have hsk : Real.sin k ≤ k := Real.sin_le hk0
  have hcos : 1 - k ^ 2 / 2 ≤ Real.cos k := Real.one_sub_sq_div_two_le_cos
  have hck1 : Real.cos k ≤ 1 := Real.cos_le_one k
  have e1 : k * Real.sin k ≤ k ^ 2 := by nlinarith
  have e2 : 0 ≤ k * Real.sin k := by positivity
  have e3 : Real.cos m * (k * Real.sin k) ≤ Real.cos m * k ^ 2 := mul_le_mul_of_nonneg_left e1 hc0.le
  have e4 : 0 ≤ Real.cos m * (k * Real.sin k) := by positivity
  have e5 : Real.cos m * (1 - Real.cos k) ≤ Real.cos m * (k ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have e6 : 0 ≤ Real.cos m * (1 - Real.cos k) := mul_nonneg hc0.le (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

theorem phase_rate_bound (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (hk0 : 0 ≤ k)
    (hk1 : k ≤ Real.pi / 2) :
    |phaseMiss m k| ≤ k ^ 2 * Real.cos m / (m * Real.sin m) := by
  have hs := sin_m_pos m hm0 hm1
  rw [phase_miss_eq hm0 hm1, abs_div, abs_of_pos (mul_pos hm0 hs)]
  exact div_le_div_of_nonneg_right (N_bound hm0 hm1 hk0 hk1) (mul_pos hm0 hs).le

/-- the simple form: `|R| ≤ (k/m)²` -/
theorem phase_rate_bound_simple (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (hk0 : 0 ≤ k)
    (hk1 : k ≤ Real.pi / 2) : |phaseMiss m k| ≤ k ^ 2 / m ^ 2 := by
  refine (phase_rate_bound hm0 hm1 hk0 hk1).trans ?_
  have hs := sin_m_pos m hm0 hm1
  have hc : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hm1⟩
  have ht : m < Real.tan m := Real.lt_tan hm0 hm1
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  rw [div_le_div_iff₀ (mul_pos hm0 hs) (by positivity)]
  have : k ^ 2 * Real.cos m * m ^ 2 ≤ k ^ 2 * (m * Real.sin m) := by
    have : Real.cos m * m ^ 2 ≤ m * Real.sin m := by nlinarith
    nlinarith [sq_nonneg k]
  exact this

/-- the miss goes to nothing with `k` at fixed `m` (no uniformity in `m` claimed) -/
theorem phase_miss_at_zero (hm0 : 0 < m) (hm1 : m < Real.pi / 2) : phaseMiss m 0 = 0 := by
  have := phase_rate_bound hm0 hm1 (le_refl 0) (by linarith [Real.pi_pos])
  simpa using this

end main

end TopDown.Body.TimeDilationFromSpeed
