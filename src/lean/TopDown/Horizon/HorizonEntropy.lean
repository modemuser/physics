import TopDown.Horizon.Membrane
import TopDown.Charge.ChargedHorizon
import TopDown.Horizon.Thermodynamics

/-!
# The wall's entropy: what the lattice fixes and what it leaves open (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-032, WAL-034, WAL-036
**Shows:**
- Formalises top-down statements including area_over, slope_is_inverse_temp, family_slope, family_unique, family_first_law, temp_times_entropy.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.HorizonEntropy

open Real

/-! ### The family -/

/-- BOTTOM. The area `16πM²` over `8πc` is `2M²/c`. -/
theorem area_over (M c : ℝ) (hc : c ≠ 0) :
    16 * π * M ^ 2 / (8 * π * c) = 2 * M ^ 2 / c := by
  have hp : π ≠ 0 := pi_ne_zero
  field_simp; ring

/-- BOTTOM. With `κ = 1/(4M)` the slope `4M/c` is one over `c κ`, one over the far temperature. -/
theorem slope_is_inverse_temp (M c : ℝ) (hM : M ≠ 0) (hc : c ≠ 0) :
    4 * M / c = 1 / (c * (1 / (4 * M))) := by
  field_simp

/-- BOTTOM. `S(M) = 2M²/c` has the slope `4M/c`. -/
theorem family_slope (M c : ℝ) : HasDerivAt (fun x : ℝ => 2 * x ^ 2 / c) (4 * M / c) M := by
  have h := ((hasDerivAt_pow 2 M).const_mul (2 : ℝ)).div_const c
  convert h using 1
  push_cast; ring

/-- BOTTOM. Any `S` whose slope is `4M/c` at every `M`, with `S 0 = 0`, is `2M²/c`. -/
theorem family_unique (c : ℝ) (S : ℝ → ℝ) (hS : ∀ x, HasDerivAt S (4 * x / c) x) (h0 : S 0 = 0)
    (M : ℝ) : S M = 2 * M ^ 2 / c := by
  have hd : ∀ x, HasDerivAt (fun y => S y - 2 * y ^ 2 / c) 0 x := by
    intro x
    have := (hS x).sub (family_slope x c)
    rwa [sub_self] at this
  have hdiff : Differentiable ℝ (fun y => S y - 2 * y ^ 2 / c) := fun x => (hd x).differentiableAt
  have hc := is_const_of_deriv_eq_zero hdiff (fun x => (hd x).deriv) M 0
  simp only [h0] at hc
  linarith [hc, show (2 : ℝ) * 0 ^ 2 / c = 0 by simp]

/-- BOTTOM. With `T∞ = cκ` and `S = A/(8πc)`, the far temperature times the change of entropy is
`κ/(8π)` times the change of area: with `Membrane.wall_first_law`, `dM = T∞ dS`. -/
theorem family_first_law (c κ dA : ℝ) (hc : c ≠ 0) :
    (c * κ) * (dA / (8 * π * c)) = κ / (8 * π) * dA := by
  have hp : π ≠ 0 := pi_ne_zero
  field_simp

/-! ### The product -/

/-- BOTTOM. `T∞ · S = cκ · 2M²/c = M/2` with `κ = 1/(4M)`, whatever `c` is (Smarr). -/
theorem temp_times_entropy (M c : ℝ) (hM : M ≠ 0) (hc : c ≠ 0) :
    c * (1 / (4 * M)) * (2 * M ^ 2 / c) = M / 2 := by
  field_simp; ring

/-- BOTTOM. With the heat a tick `h = πM/8`, `M/2 = (4/π) h`. -/
theorem temp_times_entropy_heat (M h : ℝ) (hh : h = π * M / 8) : M / 2 = 4 / π * h := by
  have hp : π ≠ 0 := pi_ne_zero
  rw [hh]; field_simp; ring

/-! ### The quarter -/

/-- BOTTOM. The entropy `A/(8πc)` is the quarter of the area exactly when `c = 1/(2π)`. -/
theorem quarter_iff (A c : ℝ) (hA : A ≠ 0) (hc : c ≠ 0) :
    A / (8 * π * c) = A / 4 ↔ c = 1 / (2 * π) := by
  have hp : π ≠ 0 := pi_ne_zero
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  constructor
  · intro h
    have : 8 * π * c = 4 := by
      have := mul_left_cancel₀ hA (by linarith [h] : A * 4 = A * (8 * π * c))
      linarith
    field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-! ### Near the wall -/

/-- BOTTOM. If the clock is `κ ℓ` and `T · clock = cκ`, temperature times the nodes to the wall is
`c`, for every wall. -/
theorem near_wall_c (κ ℓ T c : ℝ) (hκ : κ ≠ 0) (hbal : T * (κ * ℓ) = c * κ) : T * ℓ = c := by
  rw [Membrane.near_wall_alike κ ℓ T (c * κ) hκ hbal]; field_simp

/-- BOTTOM. With `c = 1/(2π)`: temperature × nodes to the wall × `2π` is one, whatever the mass. -/
theorem near_wall_turn (κ ℓ T : ℝ) (hκ : κ ≠ 0) (hbal : T * (κ * ℓ) = 1 / (2 * π) * κ) :
    T * ℓ * (2 * π) = 1 := by
  have hp : π ≠ 0 := pi_ne_zero
  rw [near_wall_c κ ℓ T _ hκ hbal]; field_simp

/-! ### Where the full turn comes from (TEXTBOOK) -/

/-- TEXTBOOK. `(ρ cosh κt, ρ sinh κt)` moves with slopes `(ρκ sinh κt, ρκ cosh κt)`, whose square
length is `(κρ)²` at every `t`: the clock at `ρ` runs at `κρ`; a step `dt` is a boost by `κ dt`. -/
theorem clock_is_rapidity (ρ κ t : ℝ) :
    HasDerivAt (fun x => ρ * Real.cosh (κ * x)) (ρ * (κ * Real.sinh (κ * t))) t ∧
      HasDerivAt (fun x => ρ * Real.sinh (κ * x)) (ρ * (κ * Real.cosh (κ * t))) t ∧
      (ρ * (κ * Real.cosh (κ * t))) ^ 2 - (ρ * (κ * Real.sinh (κ * t))) ^ 2 = (κ * ρ) ^ 2 := by
  have hl : HasDerivAt (fun x => κ * x) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  refine ⟨?_, ?_, ?_⟩
  · have := (hl.cosh).const_mul ρ
    convert this using 1; ring
  · have := (hl.sinh).const_mul ρ
    convert this using 1; ring
  · have := Real.cosh_sq (κ * t)
    nlinarith [this]

/-- TEXTBOOK. A boost at the imaginary rapidity `iθ` is a turn by `θ`. -/
theorem boost_at_turn (θ : ℂ) :
    Complex.cosh (θ * Complex.I) = Complex.cos θ ∧
      Complex.sinh (θ * Complex.I) = Complex.sin θ * Complex.I :=
  ⟨Complex.cosh_mul_I θ, Complex.sinh_mul_I θ⟩

/-- TEXTBOOK. The turn is not the identity for `0 < θ < 2π`, and is at `θ = 2π`. -/
theorem turn_closes_at_full :
    (∀ θ : ℝ, 0 < θ → θ < 2 * π → Real.cos θ ≠ 1) ∧
      Real.cos (2 * π) = 1 ∧ Real.sin (2 * π) = 0 := by
  refine ⟨?_, Real.cos_two_pi, Real.sin_two_pi⟩
  intro θ h0 h1 h
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) h1).mp h
  linarith

/-- TEXTBOOK. Turned time closes after `2π/κ`; its inverse is `κ/(2π)`. Reading it as a
temperature is the textbook's step, not derived here. -/
theorem period_inverse (κ : ℝ) (hκ : κ ≠ 0) :
    κ * (2 * π / κ) = 2 * π ∧ 1 / (2 * π / κ) = κ / (2 * π) := by
  have hp : π ≠ 0 := pi_ne_zero
  constructor
  · field_simp
  · field_simp

/-! ### Counting on the wall, in cells -/

/-- BOTTOM. With a Planck area `g` cell areas, `S = A_P/4` and `A_P = A_cells/g`, the entropy is
`A_cells/(4g)`: `1/(4g)` nats on each flat square of one cell. -/
theorem per_square (Acells g : ℝ) (hg : g ≠ 0) :
    Acells / g / 4 = Acells / (4 * g) ∧ Acells / (4 * g) = Acells * (1 / (4 * g)) := by
  constructor
  · field_simp
  · ring

/-- BOTTOM. With `g = 8/(π² G₀)` that is `π² G₀/32` nats a square. -/
theorem per_square_lattice (G₀ : ℝ) (hG : G₀ ≠ 0) :
    1 / (4 * (8 / (π ^ 2 * G₀))) = π ^ 2 * G₀ / 32 := by
  have hp : π ≠ 0 := pi_ne_zero
  field_simp; ring

/-- BOTTOM (numbers). For `1.393 < G₀ < 1.394`, `π² G₀/32` lies strictly between `0.42` and `0.44`. -/
theorem per_square_bounds (G₀ : ℝ) (h1 : 1.393 < G₀) (h2 : G₀ < 1.394) :
    0.42 < π ^ 2 * G₀ / 32 ∧ π ^ 2 * G₀ / 32 < 0.44 := by
  have p1 := pi_gt_d2
  have p2 := pi_lt_d2
  have q1 : (9.85 : ℝ) < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < (9.93 : ℝ) := by nlinarith
  constructor <;> nlinarith

/-- BOTTOM (numbers). So the count a square is not one bit, `ln 2`. -/
theorem per_square_not_bit (G₀ : ℝ) (h1 : 1.393 < G₀) (h2 : G₀ < 1.394) :
    π ^ 2 * G₀ / 32 < Real.log 2 := by
  have := (per_square_bounds G₀ h1 h2).2
  have := log_two_gt_d9
  linarith

/-- BOTTOM. One bit a square, `1/(4g) = ln 2`, needs `g = 1/(4 ln 2)`; with `g = 8/(π²G₀)` that
is `G₀ = 32 ln 2/π²`. -/
theorem bit_needs (g G₀ : ℝ) (hg : g ≠ 0) (hG : G₀ ≠ 0) :
    (1 / (4 * g) = Real.log 2 ↔ g = 1 / (4 * Real.log 2)) ∧
      (8 / (π ^ 2 * G₀) = 1 / (4 * Real.log 2) ↔ G₀ = 32 * Real.log 2 / π ^ 2) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hp : π ≠ 0 := pi_ne_zero
  constructor
  · constructor
    · intro h; rw [← h]; field_simp
    · intro h; rw [h]; field_simp
  · constructor
    · intro h; field_simp at h ⊢; linarith
    · intro h; rw [h]; field_simp; ring

/-- BOTTOM (numbers). `32 ln 2/π² > 2.2`: not the lattice's `G₀ ≈ 1.393`. -/
theorem bit_needs_large : 2.2 < 32 * Real.log 2 / π ^ 2 := by
  have p1 := pi_gt_d2
  have p2 := pi_lt_d2
  have l := log_two_gt_d9
  have q2 : π ^ 2 < (9.93 : ℝ) := by nlinarith
  have q0 : 0 < π ^ 2 := by positivity
  rw [lt_div_iff₀ q0]
  nlinarith

/-! ### General `c` with the count -/

/-- BOTTOM. The entropy a flat square, `1/(8π c g)`, is `n (ln 2 − ½)` exactly when
`c = 1/(8π g n (ln 2 − ½))`. No claim that either side is right. -/
theorem count_iff (c g n : ℝ) (hc : c ≠ 0) (hg : g ≠ 0) (hn : n ≠ 0) :
    1 / (8 * π * c * g) = n * (Real.log 2 - 1 / 2) ↔
      c = 1 / (8 * π * g * n * (Real.log 2 - 1 / 2)) := by
  have hp : π ≠ 0 := pi_ne_zero
  have hl : Real.log 2 - 1 / 2 ≠ 0 := by
    have := log_two_gt_d9; intro h; linarith
  constructor
  · intro h
    rw [div_eq_iff (by positivity)] at h
    rw [eq_div_iff (by positivity)]
    linear_combination (-1 : ℝ) * h
  · intro h; rw [h]; field_simp

/-- BOTTOM. With `g = 8/(π² G₀)`, that `c` is `π G₀/(64 n (ln 2 − ½))`. -/
theorem count_c_lattice (G₀ n : ℝ) (hG : G₀ ≠ 0) (hn : n ≠ 0) :
    1 / (8 * π * (8 / (π ^ 2 * G₀)) * n * (Real.log 2 - 1 / 2)) =
      π * G₀ / (64 * n * (Real.log 2 - 1 / 2)) := by
  have hp : π ≠ 0 := pi_ne_zero
  have hl : Real.log 2 - 1 / 2 ≠ 0 := by
    have := log_two_gt_d9; intro h; linarith
  field_simp; ring

/-- BOTTOM (numbers). A count a wall cell of `n (ln 2 − ½)`, with `n = 2`, needs `c` larger than
`1/(2π)`, the textbook's. -/
theorem count_two_not_turn (G₀ : ℝ) (h1 : 1.393 < G₀) (_h2 : G₀ < 1.394) :
    1 / (2 * π) < π * G₀ / (64 * 2 * (Real.log 2 - 1 / 2)) := by
  have p1 := pi_gt_d2
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have hl : 0 < Real.log 2 - 1 / 2 := by linarith
  have q1 : (9.85 : ℝ) < π * π := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- BOTTOM (numbers). With `n = 1` too, `c` is larger than `1/(2π)` (about `0.354`). -/
theorem count_one_not_turn (G₀ : ℝ) (h1 : 1.393 < G₀) (_h2 : G₀ < 1.394) :
    1 / (2 * π) < π * G₀ / (64 * 1 * (Real.log 2 - 1 / 2)) := by
  have p1 := pi_gt_d2
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have hl : 0 < Real.log 2 - 1 / 2 := by linarith
  have q1 : (9.85 : ℝ) < π * π := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### With charge -/

/-- BOTTOM. The charged wall: with `T∞ = cκ`, `κ = s/(M+s)²`, `S = A/(8πc)` (so `dS = dA/(8πc)`)
and the first law of `ChargedHorizon.first_law_charged`, `dM = T∞ dS + Φ_H dQ`. -/
theorem charged_first_law_entropy (M Q s dM dQ ds dA c : ℝ) (hMs : M + s ≠ 0) (hc : c ≠ 0)
    (hd : s * ds = M * dM - Q * dQ) (hA : dA = 8 * π * (M + s) * (dM + ds)) :
    dM = c * (s / (M + s) ^ 2) * (dA / (8 * π * c)) + Q / (M + s) * dQ := by
  rw [family_first_law c _ dA hc]
  exact TopDown.Charge.ChargedHorizon.first_law_charged M Q s dM dQ ds dA hMs hd hA

/-- BOTTOM. With charge, `2 T∞ S + Φ_H Q = M` for `S = 4π(M+s)²/(8πc)`, whatever `c` is. -/
theorem charged_temp_times_entropy (M Q s c : ℝ) (hMs : M + s ≠ 0) (hc : c ≠ 0)
    (hss : s ^ 2 = M ^ 2 - Q ^ 2) :
    2 * (c * (s / (M + s) ^ 2)) * (4 * π * (M + s) ^ 2 / (8 * π * c)) + Q / (M + s) * Q = M := by
  have hp : π ≠ 0 := pi_ne_zero
  have e := TopDown.Charge.ChargedHorizon.smarr_charged M Q s hMs hss
  have : 2 * (c * (s / (M + s) ^ 2)) * (4 * π * (M + s) ^ 2 / (8 * π * c)) =
      s / (M + s) ^ 2 * (4 * π * (M + s) ^ 2) / (4 * π) := by
    field_simp
    ring
  rw [this]; exact e

end TopDown.Horizon.HorizonEntropy
