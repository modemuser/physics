import Physics.E8.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# TheAngleAndTheMass

**Records:** CRY-1286
**Shows:**
- `spherical_pythagoras_at_rest`: at `φ_k = 0`, `arccos (cos m * cos 0) = m` for `0 ≤ m ≤ π`.
- `hasDerivAt_w_wrt_m`: for `0 < m < π` and `|cos φ_k| < 1` (or `cos m cos φ_k ∈ (-1, 1)`), `∂w/∂m = sin m * cos φ_k / sqrt(1 - (cos m * cos φ_k)^2)`.
- `dT_dt_at_rest`: at rest (`φ_k = 0`, `0 < m < π`), `sin m * cos 0 / sin m = 1` (so the `(t, T)` direction is `dT/dt = 1`, angle `π/4` relative to light `dT/dt = 0`, independent of `m`).
- `dT_dt_light`: at `m = 0`, `sin 0 * cos φ_k / sin w = 0`.
- `rest_frequency_on_circle`: `m * ((1 - sin θ)/(1 + sin θ)) = m * tan(π/4 - θ/2)^2` for `θ ∈ (-π/2, π/2)`.
**Does not show:**
- Does not derive a particle's mass angle `m` from the shares `(α, ω)` (they are independent angles on different spheres).
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.TheAngleAndTheMass

open Real

noncomputable def w_shell (m φ_k : ℝ) : ℝ := Real.arccos (Real.cos m * Real.cos φ_k)
noncomputable def N_lat (θ : ℝ) : ℝ := (1 - Real.sin θ) / (1 + Real.sin θ)

theorem spherical_pythagoras_at_rest (m : ℝ) (hm0 : 0 ≤ m) (hmpi : m ≤ Real.pi) :
    w_shell m 0 = m := by
  unfold w_shell
  rw [Real.cos_zero, mul_one, Real.arccos_cos hm0 hmpi]

theorem hasDerivAt_w_wrt_m (m φ_k : ℝ)
    (hgt : -1 < Real.cos m * Real.cos φ_k) (hlt : Real.cos m * Real.cos φ_k < 1) :
    HasDerivAt (fun x => w_shell x φ_k)
      (Real.sin m * Real.cos φ_k / Real.sqrt (1 - (Real.cos m * Real.cos φ_k) ^ 2)) m := by
  have hne1 : Real.cos m * Real.cos φ_k ≠ -1 := ne_of_gt hgt
  have hne2 : Real.cos m * Real.cos φ_k ≠ 1 := ne_of_lt hlt
  have h_acos : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (Real.cos m * Real.cos φ_k) ^ 2)))
      (Real.cos m * Real.cos φ_k) := Real.hasDerivAt_arccos hne1 hne2
  have h_mul : HasDerivAt (fun x => Real.cos x * Real.cos φ_k) (-Real.sin m * Real.cos φ_k) m :=
    (Real.hasDerivAt_cos m).mul_const (Real.cos φ_k)
  convert h_acos.comp m h_mul using 1
  · ext x; rfl
  · ring

theorem dT_dt_at_rest (m : ℝ) (hm0 : 0 < m) (hmpi : m < Real.pi) :
    Real.sin m * Real.cos 0 / Real.sqrt (1 - (Real.cos m * Real.cos 0) ^ 2) = 1 := by
  have hsin_pos : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi hm0 hmpi
  rw [Real.cos_zero, mul_one, mul_one]
  have hid : 1 - Real.cos m ^ 2 = Real.sin m ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq m]
  rw [hid, Real.sqrt_sq hsin_pos.le, div_self hsin_pos.ne']

theorem dT_dt_light (φ_k : ℝ) (_hsin : Real.sqrt (1 - (Real.cos 0 * Real.cos φ_k) ^ 2) ≠ 0) :
    Real.sin 0 * Real.cos φ_k / Real.sqrt (1 - (Real.cos 0 * Real.cos φ_k) ^ 2) = 0 := by
  rw [Real.sin_zero, zero_mul, zero_div]

theorem rest_frequency_on_circle (m θ : ℝ) (ht1 : -(Real.pi / 2) < θ) (ht2 : θ < Real.pi / 2) :
    m * N_lat θ = m * Real.tan (Real.pi / 4 - θ / 2) ^ 2 := by
  unfold N_lat
  set x : ℝ := Real.pi / 4 - θ / 2
  have hx1 : -(Real.pi / 2) < x := by dsimp only [x]; linarith [Real.pi_pos]
  have hx2 : x < Real.pi / 2 := by dsimp only [x]; linarith [Real.pi_pos]
  have hcos_x_ne : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨hx1, hx2⟩).ne'
  have hcos_t_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨ht1, ht2⟩
  have h1psin : 1 + Real.sin θ ≠ 0 := by
    have : -1 < Real.sin θ := by
      have h := Real.sin_sq_add_cos_sq θ
      nlinarith
    linarith
  have hsin_eq : Real.sin θ = Real.cos (2 * x) := by
    have h2x : 2 * x = Real.pi / 2 - θ := by dsimp only [x]; ring
    rw [h2x, Real.cos_pi_div_two_sub]
  rw [hsin_eq, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hden : 1 + (2 * Real.cos x ^ 2 - 1) = 2 * Real.cos x ^ 2 := by ring
  have hnum : 1 - (2 * Real.cos x ^ 2 - 1) = 2 * Real.sin x ^ 2 := by linarith
  rw [hden, hnum]
  field_simp [hcos_x_ne]

theorem rest_frequency_in_phi (m φ : ℝ) :
    m * ((1 - Real.tanh φ) / (1 + Real.tanh φ)) = m * Real.exp (-2 * φ) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp : Real.exp φ ≠ 0 := (Real.exp_pos φ).ne'
  have hneg : Real.exp (-φ) = (Real.exp φ)⁻¹ := Real.exp_neg φ
  have he2 : Real.exp (-2 * φ) = (Real.exp φ ^ 2)⁻¹ := by
    rw [show -2 * φ = -(φ + φ) by ring, Real.exp_neg, Real.exp_add, sq]
  have hden : Real.exp φ + Real.exp (-φ) ≠ 0 := by positivity
  rw [he2]
  field_simp [hexp, hden]
  rw [hneg]
  field_simp [hexp]
  ring

theorem theta_zero_all_masses (m : ℝ) :
    N_lat 0 = 1 ∧ m * N_lat 0 = m := by
  unfold N_lat
  rw [Real.sin_zero]
  norm_num

#print axioms spherical_pythagoras_at_rest
#print axioms hasDerivAt_w_wrt_m
#print axioms dT_dt_at_rest
#print axioms dT_dt_light
#print axioms rest_frequency_on_circle
#print axioms rest_frequency_in_phi
#print axioms theta_zero_all_masses

end Physics.Matter.TheAngleAndTheMass
