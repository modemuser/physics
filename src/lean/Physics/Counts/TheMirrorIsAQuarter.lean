import Physics.E8.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# TheMirrorIsAQuarter

**Records:** CRY-1284
**Shows:**
- `tanh_add_pi_div_two_I`: `tanh (φ + (π/2) * I) = (tanh φ)⁻¹` (when `sinh φ ≠ 0`, `cosh φ ≠ 0`).
- `exp_neg_two_add_pi_div_two_I`: `exp (-2 * (φ + (π/2) * I)) = -exp (-2 * φ)` (`N ↦ -N`).
- `t_C_two_quarter_turns`: two quarter turns shift `t_C M φ` by `8 π i M` ("out through the wall and back").
- `inv_u`, `inv_alpha`, `inv_omega`, `inv_shares_sum`, `inv_N`, `inv_psi`: at `ρ' = M²/(4ρ)`, `u' = 1/u`, `α' = -α/u`, `ω' = ω/u`, `α' + ω' = 1`, `N' = -N`, `ψ' = ψ/u`.
- `inv_ruler_radial`, `inv_ruler_angular`: `ψ(u')⁴ * (-M²/(4ρ²))² = ψ(u)⁴` and `ψ(u')⁴ * ρ'² = ψ(u)⁴ * ρ²` (exact spatial ruler invariance).
**Does not show:**
- Does not decide dynamically whether the mirrored second side `N < 0` is populated (see T4, U9).
**Rests on:** ClockRule, PositiveShares
-/

namespace Physics.Counts.TheMirrorIsAQuarter

open Complex

noncomputable def alpha (u : ℝ) : ℝ := (1 - u) / 2
noncomputable def omega (u : ℝ) : ℝ := (1 + u) / 2
noncomputable def N (u : ℝ) : ℝ := alpha u / omega u
noncomputable def psi (u : ℝ) : ℝ := 2 * omega u

noncomputable def t_C (M φ : ℂ) : ℂ :=
  8 * M * φ + 2 * M * Complex.log (1 - Complex.exp (-4 * φ)) -
    2 * M / (1 - Complex.exp (-4 * φ))

theorem tanh_add_pi_div_two_I (φ : ℂ) (hsh : Complex.sinh φ ≠ 0) (_hch : Complex.cosh φ ≠ 0) :
    Complex.tanh (φ + (↑Real.pi / 2) * I) = (Complex.tanh φ)⁻¹ := by
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh,
    Complex.sinh_add, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  have hsin : Complex.sin (↑Real.pi / 2) = 1 := by
    rw [show (↑Real.pi / 2 : ℂ) = ↑(Real.pi / 2) by push_cast; rfl, ← Complex.ofReal_sin,
      Real.sin_pi_div_two]
    norm_num
  have hcos : Complex.cos (↑Real.pi / 2) = 0 := by
    rw [show (↑Real.pi / 2 : ℂ) = ↑(Real.pi / 2) by push_cast; rfl, ← Complex.ofReal_cos,
      Real.cos_pi_div_two]
    norm_num
  rw [hsin, hcos]
  field_simp [hsh, Complex.I_ne_zero]
  ring

theorem exp_neg_two_add_pi_div_two_I (φ : ℂ) :
    Complex.exp (-2 * (φ + (↑Real.pi / 2) * I)) = -Complex.exp (-2 * φ) := by
  rw [show -2 * (φ + (↑Real.pi / 2) * I) = -2 * φ + -(↑Real.pi * I) by ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem exp_neg_four_add_pi_div_two_I (φ : ℂ) :
    Complex.exp (-4 * (φ + (↑Real.pi / 2) * I)) = Complex.exp (-4 * φ) := by
  rw [show -4 * (φ + (↑Real.pi / 2) * I) = -4 * φ + -(2 * ↑Real.pi * I) by ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  norm_num

theorem t_C_quarter_turn (M φ : ℂ) :
    t_C M (φ + (↑Real.pi / 2) * I) = t_C M φ + 4 * ↑Real.pi * I * M := by
  unfold t_C
  rw [exp_neg_four_add_pi_div_two_I]
  ring

theorem t_C_two_quarter_turns (M φ : ℂ) :
    t_C M ((φ + (↑Real.pi / 2) * I) + (↑Real.pi / 2) * I) = t_C M φ + 8 * ↑Real.pi * I * M := by
  rw [t_C_quarter_turn, t_C_quarter_turn]
  ring

theorem inv_u (M ρ : ℝ) (hM : M ≠ 0) (hρ : ρ ≠ 0) :
    M / (2 * (M ^ 2 / (4 * ρ))) = (M / (2 * ρ))⁻¹ := by
  field_simp [hM, hρ]
  norm_num

theorem inv_alpha (u : ℝ) (hu : u ≠ 0) :
    alpha u⁻¹ = -alpha u / u := by
  unfold alpha
  field_simp [hu]
  ring

theorem inv_omega (u : ℝ) (hu : u ≠ 0) :
    omega u⁻¹ = omega u / u := by
  unfold omega
  field_simp [hu]
  ring

theorem inv_shares_sum (u : ℝ) (hu : u ≠ 0) :
    alpha u⁻¹ + omega u⁻¹ = 1 := by
  unfold alpha omega
  field_simp [hu]
  ring

theorem inv_N (u : ℝ) (hu : u ≠ 0) (h1pu : 1 + u ≠ 0) :
    N u⁻¹ = -N u := by
  unfold N alpha omega
  have hup1 : u + 1 ≠ 0 := by intro h; apply h1pu; linarith
  have h1 : 1 + u⁻¹ ≠ 0 := by
    rw [show 1 + u⁻¹ = (u + 1) / u by field_simp [hu]]
    exact div_ne_zero hup1 hu
  field_simp [hu, h1pu, h1]
  ring

theorem inv_psi (u : ℝ) (hu : u ≠ 0) :
    psi u⁻¹ = psi u / u := by
  unfold psi omega
  field_simp [hu]
  ring

theorem inv_ruler_radial (M ρ : ℝ) (hM : M ≠ 0) (hρ : ρ ≠ 0) :
    psi (M / (2 * (M ^ 2 / (4 * ρ)))) ^ 4 * (-(M ^ 2 / (4 * ρ ^ 2))) ^ 2 =
      psi (M / (2 * ρ)) ^ 4 := by
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  unfold psi omega
  field_simp [hM, hρ, hM2, hρ2]
  ring

theorem inv_ruler_angular (M ρ : ℝ) (hM : M ≠ 0) (hρ : ρ ≠ 0) :
    psi (M / (2 * (M ^ 2 / (4 * ρ)))) ^ 4 * (M ^ 2 / (4 * ρ)) ^ 2 =
      psi (M / (2 * ρ)) ^ 4 * ρ ^ 2 := by
  unfold psi omega
  field_simp [hM, hρ]
  norm_num
  ring

theorem pair_same_counts_time_reversed (M ρ ρ' : ℝ)
    (hM : M ≠ 0) (hρ : ρ ≠ 0) (_hρ' : ρ' ≠ 0)
    (hpair : ρ * ρ' = (M / 2) ^ 2) (h1pu : 1 + M / (2 * ρ) ≠ 0) :
    N (M / (2 * ρ')) = -N (M / (2 * ρ)) := by
  have hρ'_eq : ρ' = M ^ 2 / (4 * ρ) := by
    field_simp [hρ]
    linarith [hpair]
  rw [hρ'_eq, inv_u M ρ hM hρ]
  exact inv_N (M / (2 * ρ)) (div_ne_zero hM (mul_ne_zero two_ne_zero hρ)) h1pu

theorem discrete_mirror_shell (M B k : ℝ) (hM : M ≠ 0) (hB : B ≠ 0) (hB2k : B - 2 * k ≠ 0) :
    M ^ 2 / (4 * ((M / 2) * (B / (B - 2 * k)))) = M / 2 - k * M / B := by
  field_simp [hM, hB, hB2k]
  ring

#print axioms tanh_add_pi_div_two_I
#print axioms exp_neg_two_add_pi_div_two_I
#print axioms exp_neg_four_add_pi_div_two_I
#print axioms t_C_quarter_turn
#print axioms t_C_two_quarter_turns
#print axioms inv_u
#print axioms inv_alpha
#print axioms inv_omega
#print axioms inv_shares_sum
#print axioms inv_N
#print axioms inv_psi
#print axioms inv_ruler_radial
#print axioms inv_ruler_angular
#print axioms pair_same_counts_time_reversed
#print axioms discrete_mirror_shell

end Physics.Counts.TheMirrorIsAQuarter
