import Mathlib
import TopDown.Cosmos.SwellingWorld
import TopDown.Statics.Light.RedshiftAndDelay

/-!
# Far places part, and light is stretched, under the swelling rule (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** COS-059
**Shows:**
- Formalises top-down statements including ruler_at_rest, bits_at_rest, hubble_rate, hubble_exact, hubble_step, phase_per_tick.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Cosmos.CosmologicalRedshift

open TopDown.Cosmos.SwellingWorld TopDown.Statics.Light.RedshiftAndDelay Real

/-- The ruler (length of a link) of the swelling world at rest is `s²`: paper one's `(2η)²` with
`η = s/2`, read through `mcvittie_is_boost` at `u = 0`. -/
theorem ruler_at_rest (s : ℝ) (hs : 0 < s) :
    (2 * boostE (Real.log s) ((1 - 0) / 2) ((1 + 0) / 2)) ^ 2 = s ^ 2 := by
  have h := (mcvittie_is_boost s 0 hs).2
  rw [h]
  field_simp
  ring

/-- The swelling rule at rest, from `exchange`: if the budget grows at `h s` and the field's count
(zero) stays zero, bits are made at `h` times the bits present (`s/2`). -/
theorem bits_at_rest (s h : ℝ) :
    (h * s + -(h * (s * 0))) / 2 = h * (s * (1 + 0) / 2) :=
  (exchange s 0 h (h * s) (-(h * (s * 0))) rfl rfl).1.symm ▸ by ring

/-- **Hubble's form.** Two places `n` links apart, links of length `s²`, with the budget growing by
the swelling rule `s' = h s`: the distance grows at `2h` times itself, the same for every pair. -/
theorem hubble_rate (s : ℝ → ℝ) (h n t : ℝ) (hs : HasDerivAt s (h * s t) t) :
    HasDerivAt (fun t => n * s t ^ 2) (2 * h * (n * s t ^ 2)) t := by
  have h2 := (hs.pow 2).const_mul n
  convert h2 using 1
  norm_num
  ring

/-- **Exact growth.** If the rule holds at every time the budget is `s₀ e^{ht}`, the distance
`D(t) = D(0) e^{2ht}`. -/
theorem hubble_exact (s : ℝ → ℝ) (h : ℝ) (hs : ∀ t, HasDerivAt s (h * s t) t) (t : ℝ) :
    s t = s 0 * Real.exp (h * t) := by
  have hd : ∀ x, HasDerivAt (fun x => s x * Real.exp (-(h * x))) 0 x := by
    intro x
    have e1 : HasDerivAt (fun x => Real.exp (-(h * x))) (Real.exp (-(h * x)) * (-(h))) x := by
      have := ((hasDerivAt_id x).const_mul h).neg.exp
      simpa using this
    have := (hs x).mul e1
    convert this using 1
    ring
  have hc : ∀ x, s x * Real.exp (-(h * x)) = s 0 * Real.exp (-(h * 0)) := by
    intro x
    exact is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) x 0
  have := hc t
  have he : Real.exp (-(h * t)) ≠ 0 := (Real.exp_pos _).ne'
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
  calc s t = s t * Real.exp (-(h * t)) * Real.exp (h * t) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ = s 0 * Real.exp (h * t) := by rw [this]

/-- **The same in whole ticks.** If each tick the budget gains `h` times itself, a pair `n` links
apart has its distance multiplied by `(1+h)²` a tick, the same for every pair. -/
theorem hubble_step (s : ℕ → ℝ) (h n : ℝ) (hs : ∀ k, s (k + 1) = (1 + h) * s k) (k : ℕ) :
    n * s (k + 1) ^ 2 = (1 + h) ^ 2 * (n * s k ^ 2) := by
  rw [hs k]; ring

/-- **Light's phase per tick.** Light's law `E² = (N/L)² p²` (`light_line`) with the phase per link
`k ≥ 0`, the clock `N > 0`, the ruler `L > 0` and the phase per tick `E ≥ 0`: `E = (N/L) k`. -/
theorem phase_per_tick (E N L k : ℝ) (hN : 0 < N) (hL : 0 < L) (hE : 0 ≤ E) (hk : 0 ≤ k)
    (hlaw : TopDown.Chi.RungCountDown.shell E 0 N (fun i j => if i = j then 1 / L ^ 2 else 0)
      (fun _ => 0) (fun i => if i = 0 then k else 0) = 0) :
    E = N / L * k := by
  have h := (light_line E N L (fun i => if i = 0 then k else 0) hN.ne' hL.ne').1 hlaw
  simp at h
  have hnn : 0 ≤ N / L * k := by positivity
  nlinarith [sq_nonneg (E - N / L * k), sq_nonneg (E + N / L * k)]

/-- **The stretching of light.** At rest the clock is one. Put in (`hkept`): the phase per link `p t`
of the wave is the same `k` at every time (the swelling does not change it). Then light sent at `t₁` and
taken in at `t₂` is read at frequencies in the ratio `ν_sent/ν_taken = L(t₂)/L(t₁)`, with `L = s²`
the length of a link. -/
theorem cosmological_redshift (s E p : ℝ → ℝ) (k t₁ t₂ : ℝ) (hk : 0 < k)
    (hs : ∀ t, 0 < s t) (hE : ∀ t, 0 ≤ E t)
    (hlaw : ∀ t, TopDown.Chi.RungCountDown.shell (E t) 0 1
      (fun i j => if i = j then 1 / (s t ^ 2) ^ 2 else 0) (fun _ => 0)
      (fun i => if i = 0 then p t else 0) = 0)
    (hkept : ∀ t, p t = k) :
    (E t₁ / 1) / (E t₂ / 1) = s t₂ ^ 2 / s t₁ ^ 2 := by
  have f : ∀ t, E t = 1 / s t ^ 2 * k := by
    intro t
    have hl := hlaw t
    rw [hkept t] at hl
    have := phase_per_tick (E t) 1 (s t ^ 2) k one_pos (by have := hs t; positivity) (hE t)
      hk.le hl
    simpa using this
  rw [f t₁, f t₂]
  have a := (hs t₁).ne'
  have b := (hs t₂).ne'
  field_simp

/-- **The ratio in the rule's own rate.** With the budget `s₀ e^{ht}` (`hubble_exact`) the ratio of
the scales is `e^{2h (t₂ − t₁)}`. -/
theorem scale_ratio_exp (s : ℝ → ℝ) (h : ℝ) (hs : ∀ t, HasDerivAt s (h * s t) t)
    (hpos : ∀ t, 0 < s t) (t₁ t₂ : ℝ) :
    s t₂ ^ 2 / s t₁ ^ 2 = Real.exp (2 * h * (t₂ - t₁)) := by
  rw [hubble_exact s h hs t₁, hubble_exact s h hs t₂]
  have h0 : s 0 ≠ 0 := by
    have := hpos 0
    exact this.ne'
  rw [div_eq_iff (by positivity), mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ]
  have e : ((2 : ℕ) : ℝ) * (h * t₂) = ((2 : ℕ) : ℝ) * (h * t₁) + 2 * h * (t₂ - t₁) := by
    push_cast; ring
  rw [e, Real.exp_add]
  ring

/-- **First order.** The ratio `s(t₂)²/s(t₁)²` has the slope `2h` at `t₂ = t₁`: `z` grows as `2h`
times the time light has been on its way. -/
theorem redshift_first_order (s : ℝ → ℝ) (h t₁ : ℝ) (hs : HasDerivAt s (h * s t₁) t₁)
    (h0 : s t₁ ≠ 0) :
    HasDerivAt (fun t₂ => s t₂ ^ 2 / s t₁ ^ 2) (2 * h) t₁ := by
  have h1 := (hs.pow 2).div_const (s t₁ ^ 2)
  convert h1 using 1
  field_simp
  ring

end TopDown.Cosmos.CosmologicalRedshift
