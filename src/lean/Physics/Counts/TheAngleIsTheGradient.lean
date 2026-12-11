import Physics.E8.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# TheAngleIsTheGradient

**Records:** CRY-1281
**Shows:**
- `tau_eq_cos_theta`: `τ(u) = cos (θ(u))` on `-1 ≤ u ≤ 1`.
- `sin_theta_eq_u`: `sin (θ(u)) = u` on `-1 ≤ u ≤ 1`.
- `alpha_omega_eq_cos_sq_div_four`: `α(u) * ω(u) = cos (θ(u)) ^ 2 / 4`.
- `psi_eq_one_add_sin_theta`: `ψ(u) = 1 + sin (θ(u))`.
- `N_eq_tan_sq`: `N(u) = tan (π / 4 - θ(u) / 2) ^ 2` on `-1 < u < 1`.
**Does not show:**
- Does not derive why the observer's angle advances by `α ω` per tick (BOT-126) or fix `B`.
**Rests on:** ClockRule, PositiveShares
-/

namespace Physics.Counts.TheAngleIsTheGradient

open Real Filter Topology

noncomputable def alpha (u : ℝ) : ℝ := (1 - u) / 2
noncomputable def omega (u : ℝ) : ℝ := (1 + u) / 2
noncomputable def tau (u : ℝ) : ℝ := 2 * Real.sqrt (alpha u * omega u)
noncomputable def N (u : ℝ) : ℝ := alpha u / omega u
noncomputable def psi (u : ℝ) : ℝ := 2 * omega u
noncomputable def theta (u : ℝ) : ℝ := Real.arcsin u
noncomputable def gd (φ : ℝ) : ℝ := Real.arcsin (Real.tanh φ)

theorem sin_theta_eq_u (u : ℝ) (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    Real.sin (theta u) = u :=
  Real.sin_arcsin h1 h2

theorem tau_eq_cos_theta (u : ℝ) (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    tau u = Real.cos (theta u) := by
  unfold tau alpha omega theta
  rw [Real.cos_arcsin]
  have hprod : (1 - u) / 2 * ((1 + u) / 2) = (1 - u ^ 2) / 4 := by ring
  rw [hprod, Real.sqrt_div (by nlinarith) 4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

theorem alpha_omega_eq_cos_sq_div_four (u : ℝ) (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    alpha u * omega u = Real.cos (theta u) ^ 2 / 4 := by
  unfold alpha omega theta
  rw [Real.cos_arcsin, Real.sq_sqrt (by nlinarith)]
  ring

theorem psi_eq_one_add_sin_theta (u : ℝ) (h1 : -1 ≤ u) (h2 : u ≤ 1) :
    psi u = 1 + Real.sin (theta u) := by
  unfold psi omega
  rw [sin_theta_eq_u u h1 h2]
  ring

theorem N_eq_tan_sq (u : ℝ) (h1 : -1 < u) (h2 : u < 1) :
    N u = Real.tan (Real.pi / 4 - theta u / 2) ^ 2 := by
  unfold N alpha omega
  have hsin : Real.sin (theta u) = u := sin_theta_eq_u u h1.le h2.le
  have h1pu : 1 + u ≠ 0 := by linarith
  have hlhs : (1 - u) / 2 / ((1 + u) / 2) = (1 - Real.sin (theta u)) / (1 + Real.sin (theta u)) := by
    rw [hsin]; field_simp
  rw [hlhs]
  set x : ℝ := Real.pi / 4 - theta u / 2
  have ht1 : -(Real.pi / 2) < theta u := Real.neg_pi_div_two_lt_arcsin.mpr h1
  have ht2 : theta u < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr h2
  have hx1 : -(Real.pi / 2) < x := by dsimp only [x]; linarith [Real.pi_pos]
  have hx2 : x < Real.pi / 2 := by dsimp only [x]; linarith [Real.pi_pos]
  have hcos_x_ne : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨hx1, hx2⟩).ne'
  have hsin_eq : Real.sin (theta u) = Real.cos (2 * x) := by
    have h2x : 2 * x = Real.pi / 2 - theta u := by dsimp only [x]; ring
    rw [h2x, Real.cos_pi_div_two_sub]
  rw [hsin_eq, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hden : 1 + (2 * Real.cos x ^ 2 - 1) = 2 * Real.cos x ^ 2 := by ring
  have hnum : 1 - (2 * Real.cos x ^ 2 - 1) = 2 * Real.sin x ^ 2 := by linarith
  rw [hden, hnum]
  field_simp [hcos_x_ne]

theorem tanh_abs_lt_one (φ : ℝ) : |Real.tanh φ| < 1 := by
  rw [abs_lt]
  have hch : 0 < Real.cosh φ := Real.cosh_pos φ
  have h1 : Real.sinh φ < Real.cosh φ := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have hexp : 0 < Real.exp (-φ) := Real.exp_pos (-φ)
    linarith
  have h2 : -Real.cosh φ < Real.sinh φ := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have hexp : 0 < Real.exp φ := Real.exp_pos φ
    linarith
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor
  · rw [lt_div_iff₀ hch]; linarith
  · rw [div_lt_iff₀ hch]; linarith

theorem tanh_mem_Ioo (φ : ℝ) : -1 < Real.tanh φ ∧ Real.tanh φ < 1 :=
  abs_lt.mp (tanh_abs_lt_one φ)

theorem gd_sin_eq_tanh (φ : ℝ) : Real.sin (gd φ) = Real.tanh φ := by
  have h := tanh_mem_Ioo φ
  exact Real.sin_arcsin h.1.le h.2.le

theorem gd_cos_eq_sech (φ : ℝ) : Real.cos (gd φ) = (Real.cosh φ)⁻¹ := by
  unfold gd
  rw [Real.cos_arcsin]
  have hch : 0 < Real.cosh φ := Real.cosh_pos φ
  have hid : 1 - Real.tanh φ ^ 2 = (Real.cosh φ)⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch2 : Real.cosh φ ^ 2 - Real.sinh φ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq φ
    field_simp [hch.ne']
    linarith
  rw [hid, Real.sqrt_sq (inv_nonneg.mpr hch.le)]

theorem N_tanh_eq_exp_neg_two (φ : ℝ) : N (Real.tanh φ) = Real.exp (-2 * φ) := by
  unfold N alpha omega
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp : Real.exp φ ≠ 0 := (Real.exp_pos φ).ne'
  have hneg : Real.exp (-φ) = (Real.exp φ)⁻¹ := Real.exp_neg φ
  have h2 : Real.exp (-2 * φ) = (Real.exp φ ^ 2)⁻¹ := by
    rw [show -2 * φ = -(φ + φ) by ring, Real.exp_neg, Real.exp_add, sq]
  have hden : Real.exp φ + Real.exp (-φ) ≠ 0 := by positivity
  rw [h2]
  field_simp [hexp, hden]
  rw [hneg]
  field_simp [hexp]
  ring

theorem hasDerivAt_sinh_local (φ : ℝ) : HasDerivAt Real.sinh (Real.cosh φ) φ := by
  have h1 : HasDerivAt Real.exp (Real.exp φ) φ := Real.hasDerivAt_exp φ
  have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-φ)) φ := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) φ := (hasDerivAt_id' φ).neg
    simpa [Function.comp_def, mul_neg_one] using (Real.hasDerivAt_exp (-φ)).comp φ hneg
  convert (h1.sub h2).div_const 2 using 1
  · ext x; exact Real.sinh_eq x
  · rw [Real.cosh_eq]; ring

theorem hasDerivAt_cosh_local (φ : ℝ) : HasDerivAt Real.cosh (Real.sinh φ) φ := by
  have h1 : HasDerivAt Real.exp (Real.exp φ) φ := Real.hasDerivAt_exp φ
  have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-φ)) φ := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) φ := (hasDerivAt_id' φ).neg
    simpa [Function.comp_def, mul_neg_one] using (Real.hasDerivAt_exp (-φ)).comp φ hneg
  convert (h1.add h2).div_const 2 using 1
  · ext x; exact Real.cosh_eq x
  · rw [Real.sinh_eq]; ring

theorem hasDerivAt_tanh (φ : ℝ) : HasDerivAt Real.tanh ((Real.cosh φ)⁻¹ ^ 2) φ := by
  have hch : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have h := (hasDerivAt_sinh_local φ).div (hasDerivAt_cosh_local φ) hch
  convert h using 1
  · ext x; exact Real.tanh_eq_sinh_div_cosh x
  · have hch2 : Real.cosh φ ^ 2 - Real.sinh φ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq φ
    field_simp [hch]
    linarith

theorem hasDerivAt_gd (φ : ℝ) : HasDerivAt gd (Real.cosh φ)⁻¹ φ := by
  have hmem := tanh_mem_Ioo φ
  have hne1 : Real.tanh φ ≠ -1 := ne_of_gt hmem.1
  have hne2 : Real.tanh φ ≠ 1 := ne_of_lt hmem.2
  have h_asin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - Real.tanh φ ^ 2)) (Real.tanh φ) :=
    Real.hasDerivAt_arcsin hne1 hne2
  have hcomp := h_asin.comp φ (hasDerivAt_tanh φ)
  have hch : 0 < Real.cosh φ := Real.cosh_pos φ
  have hsqrt : Real.sqrt (1 - Real.tanh φ ^ 2) = (Real.cosh φ)⁻¹ := by
    have hid : 1 - Real.tanh φ ^ 2 = (Real.cosh φ)⁻¹ ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hch2 : Real.cosh φ ^ 2 - Real.sinh φ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq φ
      field_simp [hch.ne']
      linarith
    rw [hid, Real.sqrt_sq (inv_nonneg.mpr hch.le)]
  convert hcomp using 1
  · ext x; rfl
  · rw [hsqrt]; field_simp [hch.ne']

theorem endpoints_zero (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) :
    (theta u = 0 ↔ u = 0) ∧ (alpha u = omega u ↔ u = 0) ∧ (N u = 1 ↔ u = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro ht
      have := congrArg Real.sin ht
      rw [sin_theta_eq_u u (by linarith) h1.le, Real.sin_zero] at this
      exact this
    · intro hu; subst hu; unfold theta; exact Real.arcsin_zero
  · unfold alpha omega
    constructor <;> intro h <;> linarith
  · unfold N alpha omega
    have hden : (1 + u) / 2 ≠ 0 := by linarith
    rw [div_eq_one_iff_eq hden]
    constructor <;> intro h <;> linarith

theorem theta_tendsto_pi_div_two :
    Tendsto (fun α : ℝ => theta (1 - 2 * α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
  have hcont : ContinuousAt Real.arcsin 1 := Real.continuous_arcsin.continuousAt
  have hlim : Tendsto (fun α : ℝ => 1 - 2 * α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h0 : Tendsto (fun α : ℝ => 1 - 2 * α) (nhds 0) (nhds (1 - 2 * 0)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.tendsto
    norm_num at h0
    exact h0.mono_left nhdsWithin_le_nhds
  simpa [theta, Real.arcsin_one, Function.comp_def] using hcont.tendsto.comp hlim

theorem whole_count_complement_angle (B k : ℝ) (hB : 0 < B) (hk0 : 0 ≤ k) (hkB : 2 * k ≤ B) :
    Real.pi / 2 - theta ((B - 2 * k) / B) = 2 * Real.arcsin (Real.sqrt (k / B)) := by
  have hk_div_nonneg : 0 ≤ k / B := div_nonneg hk0 hB.le
  have hk_div_le_half : k / B ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hB (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (k / B) := Real.sqrt_nonneg _
  have hsqrt_le_one : Real.sqrt (k / B) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsqrt_le_inv_sqrt2 : Real.sqrt (k / B) ≤ Real.sqrt (1 / 2) :=
    Real.sqrt_le_sqrt hk_div_le_half
  have ha_nonneg : 0 ≤ Real.arcsin (Real.sqrt (k / B)) :=
    Real.arcsin_nonneg.mpr hsqrt_nonneg
  have ha_le : Real.arcsin (Real.sqrt (k / B)) ≤ Real.pi / 4 := by
    have hsqrt_le_half_pi : Real.sqrt (1 / 2) = Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
      rw [Real.sqrt_sq (by positivity)]
    have h1 : Real.arcsin (Real.sqrt (k / B)) ≤ Real.arcsin (Real.sin (Real.pi / 4)) := by
      rw [← hsqrt_le_half_pi]
      exact Real.arcsin_le_arcsin hsqrt_le_inv_sqrt2
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
  set y : ℝ := 2 * Real.arcsin (Real.sqrt (k / B))
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith
  have hy_pi : y ≤ Real.pi / 2 := by dsimp only [y]; linarith
  have hcos_y : Real.cos y = (B - 2 * k) / B := by
    dsimp only [y]
    rw [Real.cos_two_mul']
    set a := Real.arcsin (Real.sqrt (k / B))
    have hsin_sq : Real.sin a ^ 2 = k / B := by
      rw [Real.sin_arcsin (by linarith) hsqrt_le_one]
      exact Real.sq_sqrt hk_div_nonneg
    have hcos_sq : Real.cos a ^ 2 = 1 - k / B := by
      linarith [Real.sin_sq_add_cos_sq a]
    rw [hcos_sq, hsin_sq]
    field_simp [hB.ne']
    ring
  have h_eq : Real.arcsin (Real.cos y) = Real.pi / 2 - y := by
    rw [← Real.sin_pi_div_two_sub, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  unfold theta
  rw [← hcos_y, h_eq]
  ring

#print axioms sin_theta_eq_u
#print axioms tau_eq_cos_theta
#print axioms alpha_omega_eq_cos_sq_div_four
#print axioms psi_eq_one_add_sin_theta
#print axioms N_eq_tan_sq
#print axioms gd_sin_eq_tanh
#print axioms gd_cos_eq_sech
#print axioms N_tanh_eq_exp_neg_two
#print axioms hasDerivAt_gd
#print axioms endpoints_zero
#print axioms theta_tendsto_pi_div_two
#print axioms whole_count_complement_angle

end Physics.Counts.TheAngleIsTheGradient
