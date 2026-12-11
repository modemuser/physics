import TopDown.Horizon.HorizonCells
import TopDown.Einstein.FresnelDragging

/-!
# The wall's turn: why a wall's readings count once per full turn (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-035, WAL-040, WAL-053
**Shows:**
- Formalises top-down statements including light_lengths_a_tick, ray_grows, ray_unique, ray_time, ray_never_back, signal_size.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- That all readings of a horizon are functions of the boosted place. The route by ways (WAL-050) gets κ/(2π) as a consequence, given W and R.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.HorizonTurn

open Real

/-! ## 1. Light next to a wall -/

/-- BOTTOM. Light needs ruler over clock steps for one cell (`FresnelDragging.wait_in_bits`); a cell is
ruler-many lengths, so light goes the clock in lengths a tick: `(2ω)² / ((2ω)²/(α/ω)) = α/ω`. -/
theorem light_lengths_a_tick (α ω : ℝ) (hα : α ≠ 0) (hω : ω ≠ 0) :
    (2 * ω) ^ 2 / ((2 * ω) ^ 2 / (α / ω)) = α / ω := by
  have hL : (2 * ω) ^ 2 ≠ 0 := by positivity
  rw [TopDown.Einstein.FresnelDragging.wait_in_bits α ω hα hω]
  field_simp

/-- BOTTOM. The ray `ℓ(t) = ℓ₀ e^{κt}` has the slope `κ ℓ(t)`: it goes clock-many lengths a far
tick when the clock is `κℓ`. -/
theorem ray_grows (ℓ₀ κ t : ℝ) :
    HasDerivAt (fun x => ℓ₀ * exp (κ * x)) (κ * (ℓ₀ * exp (κ * t))) t := by
  have hl : HasDerivAt (fun x => κ * x) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  have := (hl.exp).const_mul ℓ₀
  convert this using 1; ring

/-- BOTTOM given the premise `hspeed` (the length to the wall grows at the clock `κℓ`, light's speed
in lengths, `light_lengths_a_tick`): the ray is `ℓ(0) e^{κt}` and nothing else. -/
theorem ray_unique (κ : ℝ) (ℓ : ℝ → ℝ) (hspeed : ∀ t, HasDerivAt ℓ (κ * ℓ t) t) (t : ℝ) :
    ℓ t = ℓ 0 * exp (κ * t) := by
  have hd : ∀ x, HasDerivAt (fun x => ℓ x * exp (-(κ * x))) 0 x := by
    intro x
    have he : HasDerivAt (fun y => exp (-(κ * y))) (exp (-(κ * x)) * (-κ)) x := by
      have : HasDerivAt (fun y => -(κ * y)) (-κ) x := by
        have h0 := ((hasDerivAt_id x).const_mul κ).neg
        rw [mul_one] at h0
        exact h0
      exact this.exp
    have := (hspeed x).mul he
    convert this using 1; ring
  have hc : ℓ t * exp (-(κ * t)) = ℓ 0 * exp (-(κ * 0)) := is_const_of_deriv_eq_zero
    (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  simp only [mul_zero, neg_zero, exp_zero, mul_one] at hc
  have := congrArg (fun y => y * exp (κ * t)) hc
  rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
  exact this

/-- BOTTOM. The far time for the ray to go from `ℓ₀` to `ℓ₁` is `ln(ℓ₁/ℓ₀)/κ`. -/
theorem ray_time (ℓ₀ ℓ₁ κ t : ℝ) (h0 : 0 < ℓ₀) (_h1 : 0 < ℓ₁) (hκ : κ ≠ 0)
    (h : ℓ₀ * exp (κ * t) = ℓ₁) : t = Real.log (ℓ₁ / ℓ₀) / κ := by
  have : ℓ₁ / ℓ₀ = exp (κ * t) := by rw [← h]; field_simp
  rw [this, Real.log_exp]; field_simp

/-- BOTTOM. A ray never comes out of the wall in a finite far time: for every time `T` there is a
start `0 < ℓ₀ < ℓ₁` from which reaching `ℓ₁` takes longer than `T`. -/
theorem ray_never_back (ℓ₁ κ T : ℝ) (h1 : 0 < ℓ₁) (hκ : 0 < κ) :
    ∃ ℓ₀, 0 < ℓ₀ ∧ ℓ₀ < ℓ₁ ∧ T < Real.log (ℓ₁ / ℓ₀) / κ := by
  refine ⟨ℓ₁ * exp (-(κ * (|T| + 1))), by positivity, ?_, ?_⟩
  · have : exp (-(κ * (|T| + 1))) < 1 := by
      rw [Real.exp_lt_one_iff]; have := abs_nonneg T; nlinarith
    nlinarith
  · have : ℓ₁ / (ℓ₁ * exp (-(κ * (|T| + 1)))) = exp (κ * (|T| + 1)) := by
      rw [exp_neg]; field_simp
    rw [this, Real.log_exp]
    have : κ * (|T| + 1) / κ = |T| + 1 := by field_simp
    rw [this]; linarith [le_abs_self T]

/-! ## 2. A steady signal along the ray -/

/-- The signal turning `Ω` a far tick, read where the ray is at `ℓ`: `exp(i (Ω/κ) ln ℓ)`. -/
noncomputable def psi (Ω κ ℓ : ℝ) : ℂ := Complex.exp (((Ω / κ * Real.log ℓ : ℝ) : ℂ) * Complex.I)

/-- BOTTOM. The signal has size one everywhere along the ray. -/
theorem signal_size (Ω κ ℓ : ℝ) : ‖psi Ω κ ℓ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- BOTTOM. The signal repeats each time the length grows by the factor `e^{2πκ/Ω}`. -/
theorem signal_repeats (Ω κ ℓ : ℝ) (hΩ : Ω ≠ 0) (hκ : κ ≠ 0) (hℓ : 0 < ℓ) :
    psi Ω κ (exp (2 * π * κ / Ω) * ℓ) = psi Ω κ ℓ := by
  unfold psi
  rw [Real.log_mul (exp_pos _).ne' hℓ.ne', Real.log_exp]
  have : Ω / κ * (2 * π * κ / Ω + Real.log ℓ) = Ω / κ * Real.log ℓ + 2 * π := by
    field_simp; ring
  rw [this]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-! ## 3. The mirror is half a turn of the boost -/

/-- TEXTBOOK picture (`HorizonEntropy.boost_at_turn`), algebra BOTTOM. The boost by the turned rapidity
`iπ` is minus the identity: `cosh(iπ) = −1`, `sinh(iπ) = 0`. -/
theorem half_turn_mirror :
    Complex.cosh ((π : ℂ) * Complex.I) = -1 ∧ Complex.sinh ((π : ℂ) * Complex.I) = 0 := by
  rw [(HorizonEntropy.boost_at_turn π).1, (HorizonEntropy.boost_at_turn π).2]
  constructor
  · exact_mod_cast Complex.cos_pi
  · rw [Complex.sin_pi, zero_mul]

/-- TEXTBOOK picture. At `2π` the boost is the identity (`HorizonEntropy.turn_closes_at_full`). -/
theorem full_turn_same :
    Complex.cosh (2 * (π : ℂ) * Complex.I) = 1 ∧ Complex.sinh (2 * (π : ℂ) * Complex.I) = 0 := by
  rw [(HorizonEntropy.boost_at_turn _).1, (HorizonEntropy.boost_at_turn _).2]
  have hc := HorizonEntropy.turn_closes_at_full.2.1
  have hs := HorizonEntropy.turn_closes_at_full.2.2
  constructor
  · rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos, hc]
    simp
  · rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin, hs]
    simp

/-- TEXTBOOK picture, BOTTOM algebra. The place `(ℓ cosh φ, ℓ sinh φ)` boosted further by `iπ` is
`(−ℓ cosh φ, −ℓ sinh φ)`: the place at `−ℓ`, the mirror side; by `2πi` it is the place itself. -/
theorem half_turn_point (ℓ φ : ℝ) :
    (ℓ : ℂ) * Complex.cosh (φ + π * Complex.I) = ((-ℓ : ℝ) : ℂ) * Complex.cosh φ ∧
      (ℓ : ℂ) * Complex.sinh (φ + π * Complex.I) = ((-ℓ : ℝ) : ℂ) * Complex.sinh φ ∧
      (ℓ : ℂ) * Complex.cosh (φ + 2 * π * Complex.I) = (ℓ : ℂ) * Complex.cosh φ ∧
      (ℓ : ℂ) * Complex.sinh (φ + 2 * π * Complex.I) = (ℓ : ℂ) * Complex.sinh φ := by
  obtain ⟨c1, s1⟩ := half_turn_mirror
  obtain ⟨c2, s2⟩ := full_turn_same
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Complex.cosh_add, c1, s1]; push_cast; ring
  · rw [Complex.sinh_add, c1, s1]; push_cast; ring
  · rw [Complex.cosh_add, c2, s2]; ring
  · rw [Complex.sinh_add, c2, s2]; ring

/-! ## 4. The signal carried round by half a turn -/

/-- The signal on the path `ℓ ↦ ℓ e^{−iθ}` round the wall: `ln ℓ` becomes `ln ℓ − iθ`. -/
noncomputable def psiPath (Ω κ ℓ θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((Ω / κ : ℝ) : ℂ) * ((Real.log ℓ : ℂ) - Complex.I * θ))

/-- TEXTBOOK. Carried round by `θ` the signal is `ψ(ℓ)·e^{(Ω/κ)θ}`; the other way, `θ ↦ −θ`, gives
`ψ(ℓ)·e^{−(Ω/κ)θ}`. At `θ = π` the factors are `e^{±πΩ/κ}`. -/
theorem carried_round (Ω κ ℓ θ : ℝ) :
    psiPath Ω κ ℓ θ = psi Ω κ ℓ * (exp (Ω / κ * θ) : ℂ) ∧
      psiPath Ω κ ℓ (-θ) = psi Ω κ ℓ * (exp (-(Ω / κ * θ)) : ℂ) := by
  have key : ∀ t : ℝ, psiPath Ω κ ℓ t = psi Ω κ ℓ * (exp (Ω / κ * t) : ℂ) := by
    intro t
    unfold psiPath psi
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  refine ⟨key θ, ?_⟩
  rw [key]
  congr 3
  ring

/-- TEXTBOOK. The size of the carried signal is `e^{(Ω/κ)θ}`. -/
theorem carried_size (Ω κ ℓ θ : ℝ) : ‖psiPath Ω κ ℓ θ‖ = exp (Ω / κ * θ) := by
  rw [(carried_round Ω κ ℓ θ).1, norm_mul, signal_size, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (exp_pos _).le]

/-- TEXTBOOK premise named (`hsmall`: the mirror side holds no more of a signal than the outside).
Of the two ways round, `σ = 1` or `σ = −1`, only `σ = −1` keeps the size at most one, for
`Ω, κ > 0`; the size on the mirror side is then `e^{−πΩ/κ}`. -/
theorem way_round (Ω κ ℓ σ : ℝ) (hΩ : 0 < Ω) (hκ : 0 < κ) (hσ : σ = 1 ∨ σ = -1)
    (hsmall : ‖psiPath Ω κ ℓ (σ * π)‖ ≤ 1) :
    σ = -1 ∧ ‖psiPath Ω κ ℓ (σ * π)‖ = exp (-(π * Ω / κ)) := by
  have hpos : 0 < Ω / κ * π := by have := pi_pos; positivity
  rcases hσ with h | h
  · exfalso
    rw [carried_size, h, one_mul] at hsmall
    have : 1 < exp (Ω / κ * π) := one_lt_exp_iff.mpr hpos
    linarith
  · refine ⟨h, ?_⟩
    rw [carried_size, h]
    congr 1; ring

/-- TEXTBOOK, premise as in `way_round`. The weight on the mirror side, the square of the size, is
`e^{−(2π/κ)Ω}`. -/
theorem half_turn_weight (Ω κ ℓ σ : ℝ) (hΩ : 0 < Ω) (hκ : 0 < κ) (hσ : σ = 1 ∨ σ = -1)
    (hsmall : ‖psiPath Ω κ ℓ (σ * π)‖ ≤ 1) :
    ‖psiPath Ω κ ℓ (σ * π)‖ ^ 2 = exp (-(2 * π / κ * Ω)) := by
  rw [(way_round Ω κ ℓ σ hΩ hκ hσ hsmall).2, ← exp_nat_mul]
  congr 1; push_cast; ring

/-- BOTTOM, algebra. The square of the half-turn size is the weight: `(e^{−πΩ/κ})² = e^{−2πΩ/κ}`. -/
theorem full_is_square (Ω κ : ℝ) : exp (-(π * Ω / κ)) ^ 2 = exp (-(2 * π * Ω / κ)) := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring

/-! ## 5. The temperature -/

/-- TEXTBOOK premise (Boltzmann's weight `exp(−Ω/T)`, as in `Thermodynamics.tolman_balance`). If it equals
`exp(−2πΩ/κ)` for every `Ω > 0`, then `T = κ/(2π)`. -/
theorem temp_from_weight (κ T : ℝ) (hκ : 0 < κ) (hT : 0 < T)
    (hw : ∀ Ω : ℝ, 0 < Ω → exp (-(Ω / T)) = exp (-(2 * π / κ * Ω))) : T = κ / (2 * π) := by
  have h := hw 1 one_pos
  rw [exp_eq_exp] at h
  have hp : 0 < π := pi_pos
  have : 1 / T = 2 * π / κ := by linarith
  field_simp at this ⊢
  linarith

/-- TEXTBOOK premises named: the way round (`hσ`, `hsmall`), Boltzmann's weight (`hboltz`, the weight
of the mirror side being the square of the carried size), every wall alike (`hSdef`) and the first
law (`hd`, `hlaw`), for the wall of mass `M`, pull `κ = 1/(4M)`. Then the entropy a unit of area is
a quarter and the wall's entropy is its area `16πM²` over four. -/
theorem wall_entropy_quarter (M κ T s d ℓ σ : ℝ) (S : ℝ → ℝ) (hM : 0 < M) (hs : 0 < s) (hT : 0 < T)
    (hκdef : κ = 1 / (4 * M)) (hσ : σ = 1 ∨ σ = -1)
    (hsmall : ∀ Ω : ℝ, 0 < Ω → ‖psiPath Ω κ ℓ (σ * π)‖ ≤ 1)
    (hboltz : ∀ Ω : ℝ, 0 < Ω → exp (-(Ω / T)) = ‖psiPath Ω κ ℓ (σ * π)‖ ^ 2)
    (hSdef : S = fun x => s * (16 * π * x ^ 2)) (hd : HasDerivAt S d M) (hlaw : T * d = 1) :
    T = κ / (2 * π) ∧ s = 1 / 4 ∧ S M = 16 * π * M ^ 2 / 4 := by
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hTk : T = κ / (2 * π) := temp_from_weight κ T hκ hT (fun Ω hΩ => by
    rw [hboltz Ω hΩ, half_turn_weight Ω κ ℓ σ hΩ hκ hσ (hsmall Ω hΩ)])
  have hp : 0 < π := pi_pos
  have hpull := (HorizonCells.alike_gives_pull s M T d S hs hM hSdef hd hlaw).2
  rw [hTk, hκdef] at hpull
  have hc : 1 / (8 * π * s) = 1 / (2 * π) := by
    have hM' : (1 / (4 * M)) ≠ 0 := by positivity
    have := mul_right_cancel₀ hM' (by rw [← hpull]; ring : 1 / (2 * π) * (1 / (4 * M)) =
      1 / (8 * π * s) * (1 / (4 * M)))
    exact this.symm
  have hs4 : s = 1 / 4 := by
    field_simp at hc
    linarith
  refine ⟨hTk, hs4, ?_⟩
  rw [hSdef, hs4]; ring

/-! ## 6. Once per turn, said about readings -/

/-- TEXTBOOK. The boost with rapidity `κt` at the turned time `t = is` is the turn by `κs`. -/
theorem boost_turned_time (κ s : ℝ) :
    Complex.cosh ((κ : ℂ) * (Complex.I * s)) = Complex.cos (κ * s) ∧
      Complex.sinh ((κ : ℂ) * (Complex.I * s)) = Complex.sin (κ * s) * Complex.I := by
  have : (κ : ℂ) * (Complex.I * s) = (κ * s : ℂ) * Complex.I := by ring
  rw [this]
  exact HorizonEntropy.boost_at_turn _

/-- TEXTBOOK. Any reading `F` that depends on the wall's place only through the boosted place, the
pair `(cos κs, sin κs)` at turned time `s`, takes the same value at `s` and `s + 2π/κ`
(`HorizonEntropy.turn_closes_at_full`, `HorizonEntropy.period_inverse`). It is NOT shown that all readings
of a wall are of this kind. -/
theorem once_per_turn {β : Type*} (F : ℝ × ℝ → β) (κ s : ℝ) (hκ : κ ≠ 0) :
    F (Real.cos (κ * (s + 2 * π / κ)), Real.sin (κ * (s + 2 * π / κ))) =
      F (Real.cos (κ * s), Real.sin (κ * s)) := by
  have h : κ * (s + 2 * π / κ) = κ * s + 2 * π := by
    rw [mul_add, (HorizonEntropy.period_inverse κ hκ).1]
  rw [h, Real.cos_add, Real.sin_add, HorizonEntropy.turn_closes_at_full.2.1,
    HorizonEntropy.turn_closes_at_full.2.2]
  simp

/-! ## 7. In turns -/

/-- BOTTOM, rewriting. With `f = Ω/(2π)` turns a far tick and the temperature per turn `κ`, the
weight `exp(−(2π/κ)Ω)` is `exp(−(2π)² f/κ)`. -/
theorem weight_in_turns (κ f : ℝ) :
    exp (-(2 * π / κ * (2 * π * f))) = exp (-((2 * π) ^ 2 * f / κ)) := by
  congr 1; ring

end TopDown.Horizon.HorizonTurn
