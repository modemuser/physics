import Mathlib
import Physics.Masses.ThreeFamiliesOneClock

/-!
# A matter wave in gravity: the Colella-Overhauser-Werner phase

**Records:** CRY-737
**Shows:**
- `two_path_turn`: the two arm words satisfy `word₁ = R(n (q₁ - q₂) μ) · word₂`: the relative turn is `R((p₁ - p₂) μ)`, `p_i = q_i n`; and `rot_split`: `R(p₁ μ) = R((p₁ - p₂) μ) R(p₂ μ)`.
- `fringe`: for `K K = -1`, `K` skew on a real inner product space, `‖R(a) v + R(b) v‖² = 2 ‖v‖² (1 + cos(a - b))`, the interferometer's output `I = 2 (1 + cos Δ)`; and `interference_output`: for the two arm words on a common state with `U₀` an isometry, the recombined intensity is `2 ‖v‖² (1 + cos Δ)`, `Δ = n μ (N(Φ₁).
- `N_first_order`: `N(Φ) = 1 - Φ + Φ²/(2+Φ)` exactly; `clock_difference_bound`: for `0 ≤ Φ_i ≤ 1`, `|N(Φ₁) - N(Φ₂) + (Φ₁ - Φ₂)| ≤ (Φ₁² + Φ₂²)/2`.
- `phase_ratio_families`: for three families with mass angles `μ σ_j` the fringe phases are in the ratio `σ_i/σ_j` of their masses: the phase is proportional to the mass (the equivalence principle in the interferometer; the COW phase depends on `m`).
- `matter_wave_in_gravity` collects the above.
**Does not show:**
- That the meeting acts ONLY at advancing events, that the dealing is exact, and that the dealing frequency IS the clock `N(Φ)` are hypotheses. The bodies are at rest on each arm: the horizontal motion and the beam's de Broglie wavelength are not modelled; the textbook `m g h T/ħ` is the rest-phase difference.
**Rests on:** BodyMeetingAtClockRate, ClockAndRulerRules
-/

namespace Physics.Gravity.MatterWaveInGravity

open Physics.Gravity.TwoRulesGiveSchwarzschild (N alpha omega)
open Physics.Masses.ThreeFamiliesOneClock (rot rot_add word word_eq rest_phase)

/-! ### 1. The relative turn -/

section Turn

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- `R(p₁ μ) = R((p₁ - p₂) μ) R(p₂ μ)`. -/
theorem rot_split (K : R) (hK : K * K = -1) (p₁ p₂ μ : ℝ) :
    rot K (p₁ * μ) = rot K ((p₁ - p₂) * μ) * rot K (p₂ * μ) := by
  rw [rot_add K hK]; congr 1; ring

/-- Two arms of `n` ticks at dealing frequencies `q₁`, `q₂`: the first word is the second turned by
`R(n (q₁ - q₂) μ)`. -/
theorem two_path_turn (K U₀ : R) (hK : K * K = -1) (hU : K * U₀ = U₀ * K) (μ q₁ q₂ : ℝ)
    (l₁ l₂ : List Bool) (hn : l₁.length = l₂.length)
    (h₁ : (l₁.count true : ℝ) = q₁ * l₁.length) (h₂ : (l₂.count true : ℝ) = q₂ * l₂.length) :
    word K U₀ μ l₁ = rot K (l₁.length * ((q₁ - q₂) * μ)) * word K U₀ μ l₂ := by
  rw [(rest_phase K U₀ hK hU μ q₁ l₁ h₁).1, (rest_phase K U₀ hK hU μ q₂ l₂ h₂).1, ← hn]
  rw [← mul_assoc (rot K _), rot_add K hK]
  congr 2; ring

end Turn

/-! ### 2. The fringe -/

section Fringe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The interferometer output: `‖R(a) v + R(b) v‖² = 2 ‖v‖² (1 + cos(a - b))`. -/
theorem fringe (K : Module.End ℝ E) (hK : K * K = -1)
    (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w)) (a b : ℝ) (v : E) :
    ‖(rot K a + rot K b) v‖ ^ 2 = 2 * ‖v‖ ^ 2 * (1 + Real.cos (a - b)) := by
  have hKK : ∀ u : E, K (K u) = -u := fun u => by
    have := congrArg (fun f : Module.End ℝ E => f u) hK
    simpa using this
  have h0 : inner ℝ v (K v) = 0 := by
    have := hskew v v
    have h2 : inner ℝ (K v) v = inner ℝ v (K v) := real_inner_comm _ _
    linarith
  have h1 : inner ℝ (K v) (K v) = ‖v‖ ^ 2 := by
    rw [hskew, hKK, inner_neg_right, real_inner_self_eq_norm_sq, neg_neg]
  have e : (rot K a + rot K b) v
      = (Real.cos a + Real.cos b) • v - (Real.sin a + Real.sin b) • K v := by
    simp [rot, add_smul, sub_eq_add_neg]; abel
  rw [e, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, h1, h0, real_inner_comm v (K v), RCLike.conj_to_real]
  rw [Real.cos_sub]
  have := Real.sin_sq_add_cos_sq a
  have := Real.sin_sq_add_cos_sq b
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b, sq_nonneg ‖v‖]

/-- An isometry keeps the norm under iteration. -/
theorem norm_pow_apply (U : Module.End ℝ E) (hU : ∀ u : E, ‖U u‖ = ‖u‖) (n : ℕ) (v : E) :
    ‖(U ^ n) v‖ = ‖v‖ := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, hU, ih]

/-- The recombined intensity of the two arm words on a common state: `2 ‖v‖² (1 + cos Δ)`,
`Δ = n (q₁ - q₂) μ`. -/
theorem interference_output (K U₀ : Module.End ℝ E) (hK : K * K = -1)
    (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w)) (hU : K * U₀ = U₀ * K)
    (hiso : ∀ u : E, ‖U₀ u‖ = ‖u‖) (μ q₁ q₂ : ℝ) (l₁ l₂ : List Bool)
    (hn : l₁.length = l₂.length)
    (h₁ : (l₁.count true : ℝ) = q₁ * l₁.length) (h₂ : (l₂.count true : ℝ) = q₂ * l₂.length)
    (v : E) :
    ‖(word K U₀ μ l₁ + word K U₀ μ l₂) v‖ ^ 2
      = 2 * ‖v‖ ^ 2 * (1 + Real.cos (l₁.length * ((q₁ - q₂) * μ))) := by
  rw [(rest_phase K U₀ hK hU μ q₁ l₁ h₁).1, (rest_phase K U₀ hK hU μ q₂ l₂ h₂).1, ← hn,
    ← add_mul, Module.End.mul_apply]
  have := fringe K hK hskew (l₁.length * (q₁ * μ)) (l₁.length * (q₂ * μ)) ((U₀ ^ l₁.length) v)
  rw [norm_pow_apply U₀ hiso] at this
  rw [this]; congr 3; ring

end Fringe

/-! ### 3. First order in the potential -/

/-- `N(Φ) = 1 - Φ + Φ²/(2+Φ)` exactly. -/
theorem N_first_order {Φ : ℝ} (h : -2 < Φ) : N Φ = 1 - Φ + Φ ^ 2 / (2 + Φ) := by
  have : 2 + Φ ≠ 0 := by linarith
  rw [Physics.Gravity.TwoRulesGiveSchwarzschild.N_form h]
  field_simp; ring

theorem N_remainder_bound {Φ : ℝ} (h0 : 0 ≤ Φ) : 0 ≤ Φ ^ 2 / (2 + Φ) ∧ Φ ^ 2 / (2 + Φ) ≤ Φ ^ 2 / 2 := by
  refine ⟨by positivity, ?_⟩
  exact div_le_div_of_nonneg_left (sq_nonneg Φ) (by norm_num) (by linarith)

/-- The clock difference of the two arms is minus the potential difference, with remainder
`≤ (Φ₁² + Φ₂²)/2`. -/
theorem clock_difference_bound {Φ₁ Φ₂ : ℝ} (h₁ : 0 ≤ Φ₁) (h₂ : 0 ≤ Φ₂) :
    |N Φ₁ - N Φ₂ + (Φ₁ - Φ₂)| ≤ (Φ₁ ^ 2 + Φ₂ ^ 2) / 2 := by
  rw [N_first_order (by linarith), N_first_order (by linarith)]
  obtain ⟨a1, a2⟩ := N_remainder_bound h₁
  obtain ⟨b1, b2⟩ := N_remainder_bound h₂
  have e : 1 - Φ₁ + Φ₁ ^ 2 / (2 + Φ₁) - (1 - Φ₂ + Φ₂ ^ 2 / (2 + Φ₂)) + (Φ₁ - Φ₂)
      = Φ₁ ^ 2 / (2 + Φ₁) - Φ₂ ^ 2 / (2 + Φ₂) := by ring
  rw [e, abs_le]; constructor <;> linarith

/-- The interference phase of two arms of `n` ticks at potentials `Φ₁`, `Φ₂`, mass angle `μ`:
`n (N(Φ₁) μ) - n (N(Φ₂) μ)`. -/
noncomputable def cowPhase (μ : ℝ) (n : ℕ) (Φ₁ Φ₂ : ℝ) : ℝ := n * (N Φ₁ * μ) - n * (N Φ₂ * μ)

theorem cowPhase_eq (μ : ℝ) (n : ℕ) (Φ₁ Φ₂ : ℝ) :
    cowPhase μ n Φ₁ Φ₂ = n * (μ * (N Φ₁ - N Φ₂)) := by unfold cowPhase; ring

/-- The COW phase `μ g h n` in a uniform field `Φ₂ - Φ₁ = g h`, with an explicit remainder. -/
theorem cow_phase {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) {Φ₁ Φ₂ g h : ℝ} (h₁ : 0 ≤ Φ₁) (h₂ : 0 ≤ Φ₂)
    (hgh : Φ₂ - Φ₁ = g * h) :
    |cowPhase μ n Φ₁ Φ₂ - μ * g * h * n| ≤ μ * n * ((Φ₁ ^ 2 + Φ₂ ^ 2) / 2) := by
  have hb := clock_difference_bound h₁ h₂
  have e : cowPhase μ n Φ₁ Φ₂ - μ * g * h * n
      = (μ * n) * (N Φ₁ - N Φ₂ + (Φ₁ - Φ₂)) := by
    rw [cowPhase_eq]
    have : g * h = Φ₂ - Φ₁ := hgh.symm
    calc _ = n * (μ * (N Φ₁ - N Φ₂)) - μ * (g * h) * n := by ring
      _ = _ := by rw [this]; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-! ### 4. Three families: the phase is proportional to the mass -/

/-- The fringe phases of the families `μ σ_j` are in the ratio `σ_i/σ_j`. -/
theorem phase_ratio_families {μ : ℝ} (hμ : μ ≠ 0) (n : ℕ) (hn : n ≠ 0) {Φ₁ Φ₂ : ℝ}
    (hΦ : N Φ₁ ≠ N Φ₂) (σi σj : ℝ) (hσ : σj ≠ 0) :
    cowPhase (μ * σi) n Φ₁ Φ₂ / cowPhase (μ * σj) n Φ₁ Φ₂ = σi / σj := by
  rw [cowPhase_eq, cowPhase_eq]
  have : N Φ₁ - N Φ₂ ≠ 0 := sub_ne_zero.mpr hΦ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-! ### 5. The collected statement -/

/-- **The Colella-Overhauser-Werner phase on the tower's objects.** Two arms of `n` ticks, a body at
rest on each (mass angle `μ`), dealt at the clocks `N(Φ₁)`, `N(Φ₂)`:
(1) the first arm's word is the second's turned by `R(Δ)`, `Δ = n μ (N(Φ₁) - N(Φ₂))`;
(2) the recombined intensity is `2 ‖v‖² (1 + cos Δ)`;
(3) in a uniform field `Φ₂ - Φ₁ = g h` (`0 ≤ Φ_i`), `|Δ - μ g h n| ≤ μ n (Φ₁² + Φ₂²)/2`:
`Δφ = m g h T/ħ` (`μ = m c² Δt/ħ`, `Φ = g z/c²`, `T = n Δt`);
(4) three families `μ σ_j` have phases in the ratio `σ_i/σ_j`.
Assumed: the meeting acts only at advancing events, exact dealing at the clock, bodies at rest on
each arm (horizontal motion and the de Broglie wavelength not modelled). -/
theorem matter_wave_in_gravity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K U₀ : Module.End ℝ E) (hK : K * K = -1)
    (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w)) (hU : K * U₀ = U₀ * K)
    (hiso : ∀ u : E, ‖U₀ u‖ = ‖u‖) {μ : ℝ} (hμ : 0 ≤ μ) {Φ₁ Φ₂ g h : ℝ}
    (hΦ₁ : 0 ≤ Φ₁) (hΦ₂ : 0 ≤ Φ₂) (hgh : Φ₂ - Φ₁ = g * h) (l₁ l₂ : List Bool)
    (hn : l₁.length = l₂.length)
    (h₁ : (l₁.count true : ℝ) = N Φ₁ * l₁.length) (h₂ : (l₂.count true : ℝ) = N Φ₂ * l₂.length) :
    word K U₀ μ l₁ = rot K (cowPhase μ l₁.length Φ₁ Φ₂) * word K U₀ μ l₂
    ∧ (∀ v : E, ‖(word K U₀ μ l₁ + word K U₀ μ l₂) v‖ ^ 2
        = 2 * ‖v‖ ^ 2 * (1 + Real.cos (cowPhase μ l₁.length Φ₁ Φ₂)))
    ∧ |cowPhase μ l₁.length Φ₁ Φ₂ - μ * g * h * l₁.length|
        ≤ μ * l₁.length * ((Φ₁ ^ 2 + Φ₂ ^ 2) / 2)
    ∧ (μ ≠ 0 → l₁.length ≠ 0 → N Φ₁ ≠ N Φ₂ → ∀ σi σj : ℝ, σj ≠ 0 →
        cowPhase (μ * σi) l₁.length Φ₁ Φ₂ / cowPhase (μ * σj) l₁.length Φ₁ Φ₂ = σi / σj) := by
  have hphase : (l₁.length : ℝ) * ((N Φ₁ - N Φ₂) * μ) = cowPhase μ l₁.length Φ₁ Φ₂ := by
    rw [cowPhase_eq]; ring
  refine ⟨?_, ?_, cow_phase hμ _ hΦ₁ hΦ₂ hgh, fun hm hn0 hN σi σj hσ =>
    phase_ratio_families hm _ hn0 hN σi σj hσ⟩
  · rw [two_path_turn K U₀ hK hU μ (N Φ₁) (N Φ₂) l₁ l₂ hn h₁ h₂, hphase]
  · intro v
    rw [interference_output K U₀ hK hskew hU hiso μ (N Φ₁) (N Φ₂) l₁ l₂ hn h₁ h₂ v, hphase]

end Physics.Gravity.MatterWaveInGravity
