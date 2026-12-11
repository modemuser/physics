import Physics.E8.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# TicksAreTheFlatChart

**Records:** CRY-1282
**Shows:**
- `rho_of_phi_gt`: for `M > 0` and `φ > 0`, `M / 2 < rho_of_phi M φ`.
- `hasDerivAt_t_of_phi`: `dt/dφ = 8 * M / (1 - exp (-4 * φ)) ^ 2`.
- `hasDerivAt_rho_of_phi`: `dρ/dφ = -(M / 2) / sinh φ ^ 2`.
- `chain_rule_light_speed`: `-(ψ(φ)² / N(φ)) * (dρ/dφ) = 8 * M / (1 - exp (-4 * φ)) ^ 2`.
- `t_sub_linear_bounds`: for `0 < φ₀ ≤ φ`, `t_of_phi M φ - 8 * M * φ` is bounded between `2 * M * log (1 - exp (-4 * φ₀)) - 2 * M / (1 - exp (-4 * φ₀))` and `-2 * M`.
**Does not show:**
- Does not derive the two rules (`N = α/ω`, `ψ = 2ω`) or the harmonic profile `u = M/(2ρ)`.
- Does not treat whole-count discretization (see T1, U3).
**Rests on:** ClockRule, PositiveShares
-/

namespace Physics.Counts.TicksAreTheFlatChart

open Real Filter Topology

noncomputable def rho_of_phi (M φ : ℝ) : ℝ := M / (2 * Real.tanh φ)
noncomputable def N_phi (φ : ℝ) : ℝ := Real.exp (-2 * φ)
noncomputable def psi_phi (φ : ℝ) : ℝ := 2 / (1 + Real.exp (-2 * φ))

noncomputable def t_of_phi (M φ : ℝ) : ℝ :=
  8 * M * φ + 2 * M * Real.log (1 - Real.exp (-4 * φ)) - 2 * M / (1 - Real.exp (-4 * φ))

noncomputable def s_of_phi (M φ : ℝ) : ℝ :=
  M / Real.sinh (2 * φ) - M * Real.log (Real.tanh φ)

theorem sinh_pos_of_pos {φ : ℝ} (hφ : 0 < φ) : 0 < Real.sinh φ := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-φ) < Real.exp φ := Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem tanh_pos_of_pos {φ : ℝ} (hφ : 0 < φ) : 0 < Real.tanh φ := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_of_pos hφ) (Real.cosh_pos φ)

theorem tanh_lt_one_of_pos {φ : ℝ} (_hφ : 0 < φ) : Real.tanh φ < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos φ)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have : 0 < Real.exp (-φ) := Real.exp_pos (-φ)
  linarith

theorem rho_of_phi_gt (M φ : ℝ) (_hM : 0 < M) (hφ : 0 < φ) :
    M / 2 < rho_of_phi M φ := by
  unfold rho_of_phi
  have ht1 : 0 < Real.tanh φ := tanh_pos_of_pos hφ
  have ht2 : Real.tanh φ < 1 := tanh_lt_one_of_pos hφ
  rw [show M / (2 * Real.tanh φ) = (M / 2) / Real.tanh φ by ring]
  exact lt_div_iff₀ ht1 |>.mpr (by nlinarith)

theorem one_sub_exp_neg_four_pos {φ : ℝ} (hφ : 0 < φ) : 0 < 1 - Real.exp (-4 * φ) := by
  have h1 : Real.exp (-4 * φ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma hasDerivAt_exp_mul (c φ : ℝ) :
    HasDerivAt (fun x => Real.exp (c * x)) (c * Real.exp (c * φ)) φ := by
  have hlin : HasDerivAt (fun x : ℝ => c * x) c φ := by
    simpa using (hasDerivAt_id' φ).const_mul c
  convert (Real.hasDerivAt_exp (c * φ)).comp φ hlin using 1
  · ext x; rfl
  · ring

theorem hasDerivAt_t_of_phi (M φ : ℝ) (hφ : 0 < φ) :
    HasDerivAt (t_of_phi M) (8 * M / (1 - Real.exp (-4 * φ)) ^ 2) φ := by
  have hpos : 0 < 1 - Real.exp (-4 * φ) := one_sub_exp_neg_four_pos hφ
  have hne : 1 - Real.exp (-4 * φ) ≠ 0 := hpos.ne'
  have h_e4 : HasDerivAt (fun x => Real.exp (-4 * x)) (-4 * Real.exp (-4 * φ)) φ :=
    hasDerivAt_exp_mul (-4) φ
  have h_g : HasDerivAt (fun x => 1 - Real.exp (-4 * x)) (4 * Real.exp (-4 * φ)) φ := by
    convert (hasDerivAt_const φ (1 : ℝ)).sub h_e4 using 1
    ring
  have h_log : HasDerivAt (fun x => Real.log (1 - Real.exp (-4 * x)))
      ((1 - Real.exp (-4 * φ))⁻¹ * (4 * Real.exp (-4 * φ))) φ := by
    convert (Real.hasDerivAt_log hne).comp φ h_g using 1
    ext x; rfl
  have h_inv : HasDerivAt (fun x => (1 - Real.exp (-4 * x))⁻¹)
      (-(4 * Real.exp (-4 * φ)) / (1 - Real.exp (-4 * φ)) ^ 2) φ :=
    h_g.inv hne
  have h1 : HasDerivAt (fun x => 8 * M * x) (8 * M) φ := by
    simpa using (hasDerivAt_id' φ).const_mul (8 * M)
  have h2 := h_log.const_mul (2 * M)
  have h3 := h_inv.const_mul (2 * M)
  convert (h1.add h2).sub h3 using 1
  · ext x; unfold t_of_phi; dsimp only [Pi.add_apply, Pi.sub_apply]; ring
  · set y : ℝ := 1 - Real.exp (-4 * φ)
    have hy : y ≠ 0 := hne
    have he : Real.exp (-4 * φ) = 1 - y := by simp [y]
    rw [he]
    field_simp [hy]
    ring

theorem hasDerivAt_sinh_local (φ : ℝ) : HasDerivAt Real.sinh (Real.cosh φ) φ := by
  convert ((hasDerivAt_exp_mul 1 φ).sub (hasDerivAt_exp_mul (-1) φ)).div_const 2 using 1
  · ext x; rw [Real.sinh_eq]; simp
  · rw [Real.cosh_eq]; simp

theorem hasDerivAt_cosh_local (φ : ℝ) : HasDerivAt Real.cosh (Real.sinh φ) φ := by
  convert ((hasDerivAt_exp_mul 1 φ).add (hasDerivAt_exp_mul (-1) φ)).div_const 2 using 1
  · ext x; rw [Real.cosh_eq]; simp
  · rw [Real.sinh_eq]; simp; ring

theorem hasDerivAt_tanh_local (φ : ℝ) : HasDerivAt Real.tanh ((Real.cosh φ)⁻¹ ^ 2) φ := by
  have hch : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  convert (hasDerivAt_sinh_local φ).div (hasDerivAt_cosh_local φ) hch using 1
  · ext x; exact Real.tanh_eq_sinh_div_cosh x
  · have hch2 : Real.cosh φ ^ 2 - Real.sinh φ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq φ
    field_simp [hch]; linarith

theorem hasDerivAt_rho_of_phi (M φ : ℝ) (hφ : 0 < φ) :
    HasDerivAt (rho_of_phi M) (-(M / 2) / Real.sinh φ ^ 2) φ := by
  have hsh : Real.sinh φ ≠ 0 := (sinh_pos_of_pos hφ).ne'
  have hch : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have ht : Real.tanh φ ≠ 0 := (tanh_pos_of_pos hφ).ne'
  have h_inv : HasDerivAt (fun x => (Real.tanh x)⁻¹) (-((Real.cosh φ)⁻¹ ^ 2) / Real.tanh φ ^ 2) φ :=
    (hasDerivAt_tanh_local φ).inv ht
  convert h_inv.const_mul (M / 2) using 1
  · ext x; unfold rho_of_phi; ring
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hsh, hch]

private lemma exp_neg_two_eq (φ : ℝ) : Real.exp (-2 * φ) = (Real.exp φ ^ 2)⁻¹ := by
  rw [show -2 * φ = -(φ + φ) by ring, Real.exp_neg, Real.exp_add, sq]

private lemma exp_two_eq (φ : ℝ) : Real.exp (2 * φ) = Real.exp φ ^ 2 := by
  rw [show 2 * φ = φ + φ by ring, Real.exp_add, sq]

private lemma exp_neg_four_eq (φ : ℝ) : Real.exp (-4 * φ) = (Real.exp φ ^ 4)⁻¹ := by
  rw [show -4 * φ = -(2 * φ + 2 * φ) by ring, Real.exp_neg, Real.exp_add, exp_two_eq]
  ring

theorem chain_rule_light_speed (M φ : ℝ) (hφ : 0 < φ) :
    -(psi_phi φ ^ 2 / N_phi φ) * (-(M / 2) / Real.sinh φ ^ 2) =
      8 * M / (1 - Real.exp (-4 * φ)) ^ 2 := by
  unfold psi_phi N_phi
  have hE1 : 1 < Real.exp φ := Real.one_lt_exp_iff.mpr hφ
  set E : ℝ := Real.exp φ
  have hE_ne : E ≠ 0 := (Real.exp_pos φ).ne'
  have hE_m1 : E - 1 ≠ 0 := by linarith
  have hE_p1 : E + 1 ≠ 0 := by linarith
  have hE2_p1 : E ^ 2 + 1 ≠ 0 := by positivity
  rw [Real.sinh_eq, Real.exp_neg, exp_neg_two_eq, exp_neg_four_eq]
  change -( (2 / (1 + (E ^ 2)⁻¹)) ^ 2 / (E ^ 2)⁻¹ ) * (-(M / 2) / ((E - E⁻¹) / 2) ^ 2) =
    8 * M / (1 - (E ^ 4)⁻¹) ^ 2
  have hs_fac : E - E⁻¹ = (E - 1) * (E + 1) / E := by field_simp [hE_ne]; ring
  have h4_fac : 1 - (E ^ 4)⁻¹ = (E - 1) * (E + 1) * (E ^ 2 + 1) / E ^ 4 := by
    field_simp [hE_ne]; ring
  rw [hs_fac, h4_fac]
  field_simp [hE_ne, hE_m1, hE_p1, hE2_p1]
  ring

theorem t_sub_linear_bounds (M φ₀ φ : ℝ) (hM : 0 < M) (hφ₀ : 0 < φ₀) (hφ : φ₀ ≤ φ) :
    2 * M * Real.log (1 - Real.exp (-4 * φ₀)) - 2 * M / (1 - Real.exp (-4 * φ₀))
      ≤ t_of_phi M φ - 8 * M * φ ∧ t_of_phi M φ - 8 * M * φ ≤ -2 * M := by
  have h0 : 0 < 1 - Real.exp (-4 * φ₀) := one_sub_exp_neg_four_pos hφ₀
  have hp : 0 < 1 - Real.exp (-4 * φ) := one_sub_exp_neg_four_pos (by linarith)
  have hle : 1 - Real.exp (-4 * φ₀) ≤ 1 - Real.exp (-4 * φ) := by
    have : Real.exp (-4 * φ) ≤ Real.exp (-4 * φ₀) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hlt1 : 1 - Real.exp (-4 * φ) < 1 := by
    have : 0 < Real.exp (-4 * φ) := Real.exp_pos _
    linarith
  have hdiff : t_of_phi M φ - 8 * M * φ =
      2 * M * Real.log (1 - Real.exp (-4 * φ)) - 2 * M / (1 - Real.exp (-4 * φ)) := by
    unfold t_of_phi; ring
  rw [hdiff]
  constructor
  · have hlog : Real.log (1 - Real.exp (-4 * φ₀)) ≤ Real.log (1 - Real.exp (-4 * φ)) :=
      Real.log_le_log h0 hle
    have hdiv : 2 * M / (1 - Real.exp (-4 * φ)) ≤ 2 * M / (1 - Real.exp (-4 * φ₀)) :=
      div_le_div_of_nonneg_left (by linarith) h0 hle
    nlinarith
  · have hlog : Real.log (1 - Real.exp (-4 * φ)) ≤ 0 :=
      Real.log_nonpos (le_of_lt hp) (le_of_lt hlt1)
    have hdiv : 2 * M ≤ 2 * M / (1 - Real.exp (-4 * φ)) := by
      rw [le_div_iff₀ hp]
      nlinarith
    nlinarith

theorem t_tendsto_atTop (M : ℝ) (hM : 0 < M) :
    Tendsto (t_of_phi M) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  set c : ℝ := 2 * M * Real.log (1 - Real.exp (-4)) - 2 * M / (1 - Real.exp (-4))
  refine ⟨max 1 ((B - c) / (8 * M)), fun φ hφ => ?_⟩
  have hφ1 : 1 ≤ φ := le_trans (le_max_left _ _) hφ
  have hφB : (B - c) / (8 * M) ≤ φ := le_trans (le_max_right _ _) hφ
  have hlb := (t_sub_linear_bounds M 1 φ hM one_pos hφ1).1
  have hc : c ≤ t_of_phi M φ - 8 * M * φ := by
    simpa [c] using hlb
  have h8 : B - c ≤ 8 * M * φ := by
    rw [div_le_iff₀ (by positivity)] at hφB
    linarith
  linarith

theorem hasDerivAt_s_of_phi (M φ : ℝ) (hφ : 0 < φ) :
    HasDerivAt (s_of_phi M) (-N_phi φ * (8 * M / (1 - Real.exp (-4 * φ)) ^ 2)) φ := by
  have hsh2 : Real.sinh (2 * φ) ≠ 0 := (sinh_pos_of_pos (by linarith)).ne'
  have ht_pos : 0 < Real.tanh φ := tanh_pos_of_pos hφ
  have ht_ne : Real.tanh φ ≠ 0 := ht_pos.ne'
  have h_s2 : HasDerivAt (fun x => Real.sinh (2 * x)) (2 * Real.cosh (2 * φ)) φ := by
    have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 φ := by
      simpa using (hasDerivAt_id' φ).const_mul 2
    convert (hasDerivAt_sinh_local (2 * φ)).comp φ hlin using 1
    · ext x; rfl
    · ring
  have h_inv_s2 : HasDerivAt (fun x => (Real.sinh (2 * x))⁻¹)
      (-(2 * Real.cosh (2 * φ)) / Real.sinh (2 * φ) ^ 2) φ :=
    h_s2.inv hsh2
  have h_log_t : HasDerivAt (fun x => Real.log (Real.tanh x))
      ((Real.tanh φ)⁻¹ * (Real.cosh φ)⁻¹ ^ 2) φ := by
    convert (Real.hasDerivAt_log ht_ne).comp φ (hasDerivAt_tanh_local φ) using 1
    ext x; rfl
  have h_term1 := h_inv_s2.const_mul M
  have h_term2 := h_log_t.const_mul M
  convert h_term1.sub h_term2 using 1
  · ext x; unfold s_of_phi; dsimp only [Pi.sub_apply]; ring
  · unfold N_phi
    have hE1 : 1 < Real.exp φ := Real.one_lt_exp_iff.mpr hφ
    set E : ℝ := Real.exp φ
    have hE_ne : E ≠ 0 := (Real.exp_pos φ).ne'
    have hE_m1 : E - 1 ≠ 0 := by linarith
    have hE_p1 : E + 1 ≠ 0 := by linarith
    have hE2_p1 : E ^ 2 + 1 ≠ 0 := by positivity
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq,
      Real.exp_neg, Real.exp_neg, exp_two_eq, exp_neg_two_eq, exp_neg_four_eq]
    change -(E ^ 2)⁻¹ * (8 * M / (1 - (E ^ 4)⁻¹) ^ 2) =
      M * (-(2 * ((E ^ 2 + (E ^ 2)⁻¹) / 2)) / ((E ^ 2 - (E ^ 2)⁻¹) / 2) ^ 2) -
        M * (((E - E⁻¹) / 2 / ((E + E⁻¹) / 2))⁻¹ * ((E + E⁻¹) / 2)⁻¹ ^ 2)
    have h1 : E - E⁻¹ = (E - 1) * (E + 1) / E := by field_simp [hE_ne]; ring
    have h2 : E + E⁻¹ = (E ^ 2 + 1) / E := by field_simp [hE_ne]
    have h3 : E ^ 2 - (E ^ 2)⁻¹ = (E - 1) * (E + 1) * (E ^ 2 + 1) / E ^ 2 := by
      field_simp [hE_ne]; ring
    have h4 : 1 - (E ^ 4)⁻¹ = (E - 1) * (E + 1) * (E ^ 2 + 1) / E ^ 4 := by
      field_simp [hE_ne]; ring
    rw [h1, h2, h3, h4]
    field_simp [hE_ne, hE_m1, hE_p1, hE2_p1]
    ring

theorem s_tendsto_zero (M : ℝ) :
    Tendsto (s_of_phi M) atTop (nhds 0) := by
  have hexp_top : Tendsto Real.exp atTop atTop := Real.tendsto_exp_atTop
  have h2_top : Tendsto (fun φ : ℝ => 2 * φ) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have hsinh_top : Tendsto Real.sinh atTop atTop := by
    have h_low : Tendsto (fun x : ℝ => (Real.exp x - 1) / 2) atTop atTop :=
      (hexp_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ h_low
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.sinh_eq]
    have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hsinh2_top : Tendsto (fun φ : ℝ => Real.sinh (2 * φ)) atTop atTop :=
    hsinh_top.comp h2_top
  have hterm1 : Tendsto (fun φ : ℝ => M / Real.sinh (2 * φ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsinh2_top
  have htanh_one : Tendsto Real.tanh atTop (nhds 1) := by
    have h_e2 : Tendsto (fun φ : ℝ => Real.exp (-2 * φ)) atTop (nhds 0) := by
      have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h2_top
      simpa [Function.comp_def, neg_mul] using h0
    have hnum : Tendsto (fun φ : ℝ => 1 - Real.exp (-2 * φ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h_e2
    have hden : Tendsto (fun φ : ℝ => 1 + Real.exp (-2 * φ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add h_e2
    have hq : Tendsto (fun φ : ℝ => (1 - Real.exp (-2 * φ)) / (1 + Real.exp (-2 * φ))) atTop (nhds 1) := by
      simpa [Pi.div_def] using hnum.div hden (by norm_num)
    refine hq.congr (fun φ => ?_)
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, exp_neg_two_eq]
    set E : ℝ := Real.exp φ
    have hE_ne : E ≠ 0 := (Real.exp_pos φ).ne'
    have hden1 : 1 + (E ^ 2)⁻¹ ≠ 0 := by positivity
    have hden2 : E + E⁻¹ ≠ 0 := by positivity
    field_simp [hE_ne, hden1, hden2]
  have hlog_zero : Tendsto (fun φ : ℝ => Real.log (Real.tanh φ)) atTop (nhds 0) := by
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log (by norm_num)
    simpa [Function.comp_def, Real.log_one] using hcont.tendsto.comp htanh_one
  have hterm2 : Tendsto (fun φ : ℝ => M * Real.log (Real.tanh φ)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hlog_zero)
  have hsub := hterm1.sub hterm2
  convert hsub using 1
  · ext x; rfl
  · norm_num

theorem massive_turn_phi (φ₀ m : ℝ) (hm0 : 0 < m) (hmpi : m < Real.pi / 2) :
    N_phi (φ₀ + Real.log ((Real.pi - m) / m) / 2) =
      N_phi φ₀ * (m / (Real.pi - m)) := by
  unfold N_phi
  have hm_ne : m ≠ 0 := hm0.ne'
  have hpm : 0 < Real.pi - m := by linarith [Real.pi_pos]
  rw [show -2 * (φ₀ + Real.log ((Real.pi - m) / m) / 2) =
      (-2 * φ₀) + (-Real.log ((Real.pi - m) / m)) by ring]
  rw [Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hpm hm0)]
  field_simp [hm_ne, hpm.ne']

#print axioms rho_of_phi_gt
#print axioms hasDerivAt_t_of_phi
#print axioms hasDerivAt_rho_of_phi
#print axioms chain_rule_light_speed
#print axioms t_sub_linear_bounds
#print axioms t_tendsto_atTop
#print axioms hasDerivAt_s_of_phi
#print axioms s_tendsto_zero
#print axioms massive_turn_phi

end Physics.Counts.TicksAreTheFlatChart
