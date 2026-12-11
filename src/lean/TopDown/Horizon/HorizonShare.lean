import TopDown.Horizon.HorizonTurn
import TopDown.Horizon.Membrane

/-!
# The wall's share for a signal: how far `exp(−πΩ/κ)` is the wall's `k` (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-047, WAL-048
**Shows:**
- Formalises top-down statements including kSig_pos, kSig_le_one, kSig_eq_one_iff, kSig_strictAnti, kSig_rising_in_pull, kSig_mass.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.HorizonShare

open Real

/-- The share a wall of pull `κ` holds of a signal turning `Ω` a far tick: `exp(−πΩ/κ)`. -/
noncomputable def kSig (κ Ω : ℝ) : ℝ := exp (-(π * Ω / κ))

/-! ## 1. It is a share -/

/-- BOTTOM, algebra. The share is more than nothing. -/
theorem kSig_pos (κ Ω : ℝ) : 0 < kSig κ Ω := exp_pos _

/-- BOTTOM, algebra. For a wall (`κ > 0`) and a signal that turns forward (`Ω ≥ 0`) the share is
at most one. -/
theorem kSig_le_one (κ Ω : ℝ) (hκ : 0 < κ) (hΩ : 0 ≤ Ω) : kSig κ Ω ≤ 1 := by
  unfold kSig
  rw [exp_le_one_iff]
  have : 0 ≤ π * Ω / κ := by have := pi_pos; positivity
  linarith

/-- BOTTOM, algebra. The share is one exactly when the signal does not turn: the static wall. -/
theorem kSig_eq_one_iff (κ Ω : ℝ) (hκ : 0 < κ) : kSig κ Ω = 1 ↔ Ω = 0 := by
  unfold kSig
  rw [exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h pi_ne_zero
    · exact h
    · exact absurd h hκ.ne'
  · intro h; exact Or.inl (Or.inr h)

/-- BOTTOM, algebra. The share falls strictly as the signal turns faster. -/
theorem kSig_strictAnti (κ : ℝ) (hκ : 0 < κ) : StrictAnti (fun Ω => kSig κ Ω) := by
  intro a b hab
  unfold kSig
  rw [exp_lt_exp, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab pi_pos) hκ

/-- BOTTOM, algebra. For a turning signal a wall of larger pull holds more of it. -/
theorem kSig_rising_in_pull (Ω κ₁ κ₂ : ℝ) (hΩ : 0 < Ω) (h1 : 0 < κ₁) (h12 : κ₁ < κ₂) :
    kSig κ₁ Ω < kSig κ₂ Ω := by
  unfold kSig
  rw [exp_lt_exp, neg_lt_neg_iff]
  have : 0 < π * Ω := mul_pos pi_pos hΩ
  exact div_lt_div_of_pos_left this h1 h12

/-- BOTTOM, algebra. With the pull `κ = 1/(4M)` the share is `exp(−4πMΩ)`. -/
theorem kSig_mass (M Ω : ℝ) : kSig (1 / (4 * M)) Ω = exp (-(4 * π * M * Ω)) := by
  unfold kSig
  congr 2
  rw [div_div_eq_mul_div, div_one]; ring

/-- BOTTOM, algebra. For a turning signal the share falls as the wall's mass grows: a small wall
holds more. -/
theorem kSig_falling_in_mass (Ω M₁ M₂ : ℝ) (hΩ : 0 < Ω) (h12 : M₁ < M₂) :
    kSig (1 / (4 * M₂)) Ω < kSig (1 / (4 * M₁)) Ω := by
  rw [kSig_mass, kSig_mass, exp_lt_exp, neg_lt_neg_iff]
  have hp : 0 < 4 * π * Ω := by have := pi_pos; positivity
  nlinarith

/-! ## 2. Signals add, shares multiply -/

/-- BOTTOM, algebra. The share for two turnings added is the product of the shares. -/
theorem kSig_add (κ Ω₁ Ω₂ : ℝ) : kSig κ (Ω₁ + Ω₂) = kSig κ Ω₁ * kSig κ Ω₂ := by
  unfold kSig
  rw [← exp_add]; congr 1; ring

/-- BOTTOM, algebra. The share squared is `exp(−2πΩ/κ)`, the weight of `HorizonTurn.half_turn_weight`. -/
theorem kSig_sq (κ Ω : ℝ) : kSig κ Ω ^ 2 = exp (-(2 * π / κ * Ω)) := by
  unfold kSig
  rw [← exp_nat_mul]; congr 1; push_cast; ring

/-- BOTTOM, algebra. The share squared is the share at twice the turning. -/
theorem kSig_sq_double (κ Ω : ℝ) : kSig κ Ω ^ 2 = kSig κ (2 * Ω) := by
  rw [sq, ← kSig_add]; congr 1; ring

/-- TEXTBOOK (`HorizonTurn.carried_size`). Carried half a turn round the wall the falling way, the
signal's size is `kSig`. -/
theorem kSig_is_mirror_size (Ω κ ℓ : ℝ) : ‖HorizonTurn.psiPath Ω κ ℓ (-π)‖ = kSig κ Ω := by
  rw [HorizonTurn.carried_size]; unfold kSig; congr 1; ring

/-- TEXTBOOK, premise as in `HorizonTurn.way_round` (the mirror side holds no more than the signal).
The weight on the mirror side is the share squared. -/
theorem kSig_sq_is_weight (Ω κ ℓ σ : ℝ) (hΩ : 0 < Ω) (hκ : 0 < κ) (hσ : σ = 1 ∨ σ = -1)
    (hsmall : ‖HorizonTurn.psiPath Ω κ ℓ (σ * π)‖ ≤ 1) :
    ‖HorizonTurn.psiPath Ω κ ℓ (σ * π)‖ ^ 2 = kSig κ Ω ^ 2 := by
  rw [HorizonTurn.half_turn_weight Ω κ ℓ σ hΩ hκ hσ hsmall, kSig_sq]

/-! ## 3. A place drawn further out, for a signal -/

/-- The ratio `b e^{−iθ}` (`b > 0`) raised to `iΩ/κ` along the path that turns by `θ`: written as
`exp(i(Ω/κ)(ln b − iθ))`, as `HorizonTurn.psiPath` is, with no cut of the complex logarithm. -/
noncomputable def raised (Ω κ b θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((Ω / κ : ℝ) : ℂ) * ((Real.log b : ℂ) - Complex.I * θ))

/-- BOTTOM, algebra. The size of the raised ratio is `e^{(Ω/κ)θ}`, whatever `b`. -/
theorem raised_size (Ω κ b θ : ℝ) : ‖raised Ω κ b θ‖ = exp (Ω / κ * θ) := by
  have h := HorizonTurn.carried_size Ω κ b θ
  unfold HorizonTurn.psiPath at h
  unfold raised
  exact h

/-- TEXTBOOK picture, algebra. The signal at `bℓ` carried by `θ` is the signal at `ℓ` times the
ratio `b e^{−iθ}` raised to `iΩ/κ`. -/
theorem psiPath_scaled (Ω κ ℓ b θ : ℝ) (hℓ : 0 < ℓ) (hb : 0 < b) :
    HorizonTurn.psiPath Ω κ (b * ℓ) θ = HorizonTurn.psi Ω κ ℓ * raised Ω κ b θ := by
  unfold HorizonTurn.psiPath HorizonTurn.psi raised
  rw [← Complex.exp_add, Real.log_mul hb.ne' hℓ.ne']
  congr 1
  push_cast
  ring

/-- BOTTOM, algebra. Along the ray, going from `ℓ` to `bℓ` multiplies the signal by
`exp(i(Ω/κ) ln b)`, of size one: only the phase changes. -/
theorem same_side_factor (Ω κ ℓ b : ℝ) (hℓ : 0 < ℓ) (hb : 0 < b) :
    HorizonTurn.psi Ω κ (b * ℓ) =
        HorizonTurn.psi Ω κ ℓ * Complex.exp (((Ω / κ * Real.log b : ℝ) : ℂ) * Complex.I) ∧
      ‖Complex.exp (((Ω / κ * Real.log b : ℝ) : ℂ) * Complex.I)‖ = 1 := by
  refine ⟨?_, Complex.norm_exp_ofReal_mul_I _⟩
  unfold HorizonTurn.psi
  rw [← Complex.exp_add, Real.log_mul hb.ne' hℓ.ne']
  congr 1
  push_cast
  ring

/-- BOTTOM given the ray (`HorizonTurn.ray_time`). If the ray reaches `bℓ` from `ℓ` in the far time
`t`, the phase gained, `(Ω/κ) ln b`, is `Ω t`: the signal's turning over that time. -/
theorem phase_is_far_time (Ω κ ℓ b t : ℝ) (hℓ : 0 < ℓ) (hb : 0 < b) (hκ : κ ≠ 0)
    (h : ℓ * exp (κ * t) = b * ℓ) : Ω / κ * Real.log b = Ω * t := by
  have ht := HorizonTurn.ray_time ℓ (b * ℓ) κ t hℓ (mul_pos hb hℓ) hκ h
  have : b * ℓ / ℓ = b := by field_simp
  rw [this] at ht
  rw [ht]; field_simp

/-- BOTTOM, algebra. Two drawings on the same side, by `b` then `c`, are one drawing by `bc`: the
raised ratios multiply. -/
theorem same_side_twice (Ω κ b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    raised Ω κ (b * c) 0 = raised Ω κ b 0 * raised Ω κ c 0 := by
  unfold raised
  rw [← Complex.exp_add, Real.log_mul hb.ne' hc.ne']
  congr 1
  push_cast
  ring

/-- TEXTBOOK. The share for a signal is the size of the ratio of the two places raised to `iΩ/κ`.
Same side (ratio `b > 0`, `θ = 0`): size one. Across the wall (ratio `−1`, half a turn the falling
way, `θ = −π`): size `kSig`. Across and further out (ratio `−b`): size `kSig` again. -/
theorem share_is_ratio_power (Ω κ b : ℝ) (hb : 0 < b) :
    ((b : ℂ) * Complex.exp (-(Complex.I * (0 : ℝ))) = b ∧ ‖raised Ω κ b 0‖ = 1) ∧
      (((1 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (-π : ℝ))) = -1 ∧
        ‖raised Ω κ 1 (-π)‖ = kSig κ Ω) ∧
      ((b : ℂ) * Complex.exp (-(Complex.I * (-π : ℝ))) = -b ∧ ‖raised Ω κ b (-π)‖ = kSig κ Ω) := by
  have _ := hb
  have hpi : Complex.exp (-(Complex.I * ((-π : ℝ) : ℂ))) = -1 := by
    rw [show -(Complex.I * ((-π : ℝ) : ℂ)) = (π : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have hk : ∀ c, ‖raised Ω κ c (-π)‖ = kSig κ Ω := by
    intro c; rw [raised_size]; unfold kSig; congr 1; ring
  refine ⟨⟨by simp, by rw [raised_size]; simp⟩, ⟨by rw [hpi]; simp, hk 1⟩, ⟨by rw [hpi]; ring, hk b⟩⟩

/-! ## 4. Against the static share -/

/-- BOTTOM, algebra. `1/kSig − 1 = exp(πΩ/κ) − 1`, at least `πΩ/κ`, and equal to it only when the
signal does not turn. -/
theorem inv_sub_one_ge (κ Ω : ℝ) (hκ : 0 < κ) :
    1 / kSig κ Ω - 1 = exp (π * Ω / κ) - 1 ∧ π * Ω / κ ≤ 1 / kSig κ Ω - 1 ∧
      (1 / kSig κ Ω - 1 = π * Ω / κ ↔ Ω = 0) := by
  have he : 1 / kSig κ Ω - 1 = exp (π * Ω / κ) - 1 := by
    unfold kSig; rw [exp_neg, one_div, inv_inv]
  refine ⟨he, ?_, ?_⟩
  · rw [he]; linarith [add_one_le_exp (π * Ω / κ)]
  · rw [he]
    constructor
    · intro h
      by_contra hΩ
      have hx : π * Ω / κ ≠ 0 := div_ne_zero (mul_ne_zero pi_ne_zero hΩ) hκ.ne'
      have := add_one_lt_exp hx
      linarith
    · intro h; subst h; simp

/-- BOTTOM, algebra. The `b` that `Membrane.share_is_scale` would need for `kSig`: the static form
`1/k − 1 = (b − 1)/(2h₁)` holds for `kSig` exactly when `b = 1 + 2h₁(exp(πΩ/κ) − 1)`. -/
theorem b_needed (κ Ω h₁ b : ℝ) (hh : h₁ ≠ 0) :
    1 / kSig κ Ω - 1 = (b - 1) / (2 * h₁) ↔ b = 1 + 2 * h₁ * (exp (π * Ω / κ) - 1) := by
  have he : 1 / kSig κ Ω - 1 = exp (π * Ω / κ) - 1 := by
    unfold kSig; rw [exp_neg, one_div, inv_inv]
  rw [he]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; rw [h]; field_simp; ring

/-! ## 5. Walls in a row -/

/-- BOTTOM, algebra. The product of two walls' shares is the share of one wall whose `1/κ` is the
sum of theirs. -/
theorem walls_in_row (κ₁ κ₂ Ω : ℝ) (h1 : κ₁ ≠ 0) (h2 : κ₂ ≠ 0) (h12 : κ₁ + κ₂ ≠ 0) :
    kSig κ₁ Ω * kSig κ₂ Ω = exp (-(π * Ω * (1 / κ₁ + 1 / κ₂))) ∧
      kSig κ₁ Ω * kSig κ₂ Ω = kSig (1 / (1 / κ₁ + 1 / κ₂)) Ω := by
  have hs : 1 / κ₁ + 1 / κ₂ ≠ 0 := by
    rw [div_add_div _ _ h1 h2]; exact div_ne_zero (by rw [add_comm]; simpa using h12) (mul_ne_zero h1 h2)
  have hp : kSig κ₁ Ω * kSig κ₂ Ω = exp (-(π * Ω * (1 / κ₁ + 1 / κ₂))) := by
    unfold kSig; rw [← exp_add]; congr 1; field_simp; ring
  refine ⟨hp, ?_⟩
  rw [hp]; unfold kSig; congr 2
  rw [div_div_eq_mul_div, div_one]

/-- BOTTOM, algebra. With `κ = 1/(4M)` for each, two walls in a row hold what one wall of the summed
mass holds. -/
theorem walls_in_row_mass (M₁ M₂ Ω : ℝ) :
    kSig (1 / (4 * M₁)) Ω * kSig (1 / (4 * M₂)) Ω = kSig (1 / (4 * (M₁ + M₂))) Ω := by
  rw [kSig_mass, kSig_mass, kSig_mass, ← exp_add]; congr 1; ring

/-- Premise named (`hrow`: the shares of walls in a row multiply; NOT shown). Then the share held
behind two walls of masses `M₁`, `M₂` is that of one wall of mass `M₁ + M₂`. -/
theorem walls_in_row_premise (M₁ M₂ Ω S : ℝ)
    (hrow : S = kSig (1 / (4 * M₁)) Ω * kSig (1 / (4 * M₂)) Ω) :
    S = kSig (1 / (4 * (M₁ + M₂))) Ω := by
  rw [hrow, walls_in_row_mass]

/-! ## 6. The part not held -/

/-- BOTTOM, algebra. The part of a signal the mirror side does not hold, `1 − kSig` in size and
`1 − kSig²` in weight, lies in `[0, 1)`, and each is nothing only for a signal that does not turn.
No identity with the static `1 − k` is claimed. -/
theorem left_over (κ Ω : ℝ) (hκ : 0 < κ) (hΩ : 0 ≤ Ω) :
    (0 ≤ 1 - kSig κ Ω ∧ 1 - kSig κ Ω < 1 ∧ (1 - kSig κ Ω = 0 ↔ Ω = 0)) ∧
      (0 ≤ 1 - kSig κ Ω ^ 2 ∧ 1 - kSig κ Ω ^ 2 < 1 ∧ (1 - kSig κ Ω ^ 2 = 0 ↔ Ω = 0)) := by
  have hp := kSig_pos κ Ω
  have hl := kSig_le_one κ Ω hκ hΩ
  have he := kSig_eq_one_iff κ Ω hκ
  refine ⟨⟨by linarith, by linarith, ?_⟩, ⟨by nlinarith, by nlinarith, ?_⟩⟩
  · rw [← he]; constructor <;> intro h <;> linarith
  · rw [← he]
    constructor
    · intro h
      have : (kSig κ Ω - 1) * (kSig κ Ω + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    · intro h; rw [h]; norm_num

end TopDown.Horizon.HorizonShare
