import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.E8.Basic

/-!
# TheSameMapOnTheStack

**Records:** CRY-1287
**Shows:**
- `u_stack_eq_tanh`: `(cp * exp(t * log ρ) - cm * exp(-t * log ρ)) / (cp * exp(t * log ρ) + cm * exp(-t * log ρ)) = tanh (t * log ρ + (1/2) * log (cp / cm))`.
- `N_stack_eq_exp`: `(cm * exp(-t * log ρ)) / (cp * exp(t * log ρ)) = exp (-2 * (t * log ρ + (1/2) * log (cp / cm)))`.
- `u_stack_tendsto_one`: as `t → +∞` (`ρ > 1`), `u_stack ρ cp cm t → 1`.
- `theta_stack_tendsto_pi_div_two`: as `t → +∞`, `arcsin (u_stack ρ cp cm t) → π / 2` (the pole `v_+`).
- `swap cp cm negates u`: swapping `cp ↔ cm` sends `u_stack ↦ -u_stack` and `N_stack ↦ (N_stack)⁻¹`.
**Does not show:**
- Does not derive that one day (`30` ticks) equals the black-sphere thermal period `8 π M` or fix `ρ_n` units.
**Rests on:** none (mathematics only)
-/

namespace Physics.World.TheSameMapOnTheStack

open Real Filter Topology

noncomputable def u_stack (ρ cp cm t : ℝ) : ℝ :=
  (cp * Real.exp (t * Real.log ρ) - cm * Real.exp (-t * Real.log ρ)) /
    (cp * Real.exp (t * Real.log ρ) + cm * Real.exp (-t * Real.log ρ))

noncomputable def N_stack (ρ cp cm t : ℝ) : ℝ :=
  (cm * Real.exp (-t * Real.log ρ)) / (cp * Real.exp (t * Real.log ρ))

theorem u_stack_eq_tanh (ρ cp cm t : ℝ) (hcp : 0 < cp) (hcm : 0 < cm) :
    u_stack ρ cp cm t = Real.tanh (t * Real.log ρ + Real.log (cp / cm) / 2) := by
  unfold u_stack
  set a : ℝ := t * Real.log ρ
  set b : ℝ := Real.log (cp / cm) / 2
  have h_eb : Real.exp (2 * b) = cp / cm := by
    have h2b : 2 * b = Real.log (cp / cm) := by dsimp only [b]; ring
    rw [h2b, Real.exp_log (div_pos hcp hcm)]
  have h_eb_pos : 0 < Real.exp b := Real.exp_pos b
  have h_eb_sq : Real.exp b ^ 2 = cp / cm := by
    rw [← h_eb, show 2 * b = b + b by ring, Real.exp_add, sq]
  rw [show -t * Real.log ρ = -a by dsimp only [a]; ring]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he_p : Real.exp (a + b) = Real.exp a * Real.exp b := Real.exp_add a b
  have he_m : Real.exp (-(a + b)) = (Real.exp a * Real.exp b)⁻¹ := by rw [Real.exp_neg, he_p]
  have he_na : Real.exp (-a) = (Real.exp a)⁻¹ := Real.exp_neg a
  change (cp * Real.exp a - cm * Real.exp (-a)) / (cp * Real.exp a + cm * Real.exp (-a)) =
    (Real.exp (a + b) - Real.exp (-(a + b))) / 2 / ((Real.exp (a + b) + Real.exp (-(a + b))) / 2)
  rw [he_p, he_m, he_na]
  have h_ea_ne : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  have h_eb_ne : Real.exp b ≠ 0 := h_eb_pos.ne'
  have h_den1 : cp * Real.exp a + cm * (Real.exp a)⁻¹ ≠ 0 := by positivity
  have h_den2 : (Real.exp a * Real.exp b + (Real.exp a * Real.exp b)⁻¹) / 2 ≠ 0 := by positivity
  have h_cp_eq : cp = cm * Real.exp b ^ 2 := by
    rw [h_eb_sq]; field_simp [hcm.ne']
  rw [h_cp_eq]
  field_simp [h_ea_ne, h_eb_ne, h_den1, h_den2]

theorem N_stack_eq_exp (ρ cp cm t : ℝ) (hcp : 0 < cp) (hcm : 0 < cm) :
    N_stack ρ cp cm t = Real.exp (-2 * (t * Real.log ρ + Real.log (cp / cm) / 2)) := by
  unfold N_stack
  set a : ℝ := t * Real.log ρ
  set b : ℝ := Real.log (cp / cm) / 2
  have h_arg : -2 * (a + b) = (-2 * a) + (-Real.log (cp / cm)) := by
    dsimp only [b]; ring
  rw [h_arg, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hcp hcm)]
  have h_e2a : Real.exp (-2 * a) = (Real.exp a)⁻¹ / Real.exp a := by
    rw [show -2 * a = -a + -a by ring, Real.exp_add, Real.exp_neg]
    ring
  rw [h_e2a]
  rw [show -t * Real.log ρ = -a by dsimp only [a]; ring, Real.exp_neg]
  have h_ea_ne : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  field_simp [hcp.ne', hcm.ne', h_ea_ne]

theorem u_stack_tendsto_one (ρ cp cm : ℝ) (hρ : 1 < ρ) (hcp : 0 < cp) (hcm : 0 < cm) :
    Tendsto (u_stack ρ cp cm) atTop (nhds 1) := by
  have hlog_pos : 0 < Real.log ρ := Real.log_pos hρ
  have h_arg_top : Tendsto (fun t : ℝ => t * Real.log ρ + Real.log (cp / cm) / 2) atTop atTop :=
    (tendsto_id.atTop_mul_const hlog_pos).atTop_add tendsto_const_nhds
  have h2_top : Tendsto (fun t : ℝ => 2 * (t * Real.log ρ + Real.log (cp / cm) / 2)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) h_arg_top
  have h_e2 : Tendsto (fun t : ℝ => Real.exp (-2 * (t * Real.log ρ + Real.log (cp / cm) / 2)))
      atTop (nhds 0) := by
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h2_top
    simpa [Function.comp_def, neg_mul] using h0
  have hnum : Tendsto (fun t : ℝ => 1 - Real.exp (-2 * (t * Real.log ρ + Real.log (cp / cm) / 2)))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h_e2
  have hden : Tendsto (fun t : ℝ => 1 + Real.exp (-2 * (t * Real.log ρ + Real.log (cp / cm) / 2)))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add h_e2
  have hq : Tendsto (fun t : ℝ =>
      (1 - Real.exp (-2 * (t * Real.log ρ + Real.log (cp / cm) / 2))) /
        (1 + Real.exp (-2 * (t * Real.log ρ + Real.log (cp / cm) / 2)))) atTop (nhds 1) := by
    simpa [Pi.div_def] using hnum.div hden (by norm_num)
  refine hq.congr (fun t => ?_)
  rw [u_stack_eq_tanh ρ cp cm t hcp hcm]
  set x : ℝ := t * Real.log ρ + Real.log (cp / cm) / 2
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have he2 : Real.exp (-2 * x) = (Real.exp x ^ 2)⁻¹ := by
    rw [show -2 * x = -(x + x) by ring, Real.exp_neg, Real.exp_add, sq]
  rw [he2]
  have hE_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hd1 : 1 + (Real.exp x ^ 2)⁻¹ ≠ 0 := by positivity
  have hd2 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp [hE_ne, hd1, hd2]

theorem theta_stack_tendsto_pi_div_two (ρ cp cm : ℝ) (hρ : 1 < ρ) (hcp : 0 < cp) (hcm : 0 < cm) :
    Tendsto (fun t => Real.arcsin (u_stack ρ cp cm t)) atTop (nhds (Real.pi / 2)) := by
  have hcont : ContinuousAt Real.arcsin 1 := Real.continuous_arcsin.continuousAt
  simpa [Function.comp_def, Real.arcsin_one] using
    hcont.tendsto.comp (u_stack_tendsto_one ρ cp cm hρ hcp hcm)

theorem swap_cp_cm_negates_u (ρ cp cm t : ℝ) (hcp : 0 < cp) (hcm : 0 < cm) :
    u_stack ρ cm cp (-t) = -u_stack ρ cp cm t ∧
      N_stack ρ cm cp (-t) = (N_stack ρ cp cm t)⁻¹ := by
  constructor
  · unfold u_stack
    have hneg : -t * Real.log ρ = -(t * Real.log ρ) := by ring
    have hpos : - -t * Real.log ρ = t * Real.log ρ := by ring
    rw [hneg, hpos]
    have hden : cp * Real.exp (t * Real.log ρ) + cm * Real.exp (-(t * Real.log ρ)) ≠ 0 := by positivity
    have hden' : cm * Real.exp (-(t * Real.log ρ)) + cp * Real.exp (t * Real.log ρ) ≠ 0 := by positivity
    field_simp [hden, hden']
    ring
  · unfold N_stack
    have hneg : -t * Real.log ρ = -(t * Real.log ρ) := by ring
    have hpos : - -t * Real.log ρ = t * Real.log ρ := by ring
    rw [hneg, hpos]
    have h1 : Real.exp (t * Real.log ρ) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : Real.exp (-(t * Real.log ρ)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hcp.ne', hcm.ne', h1, h2]

theorem day_period_mass_iff (M : ℝ) :
    8 * Real.pi * M = 30 ↔ M = 15 / (4 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor <;> intro h
  · field_simp [hpi]; linarith
  · rw [h]; field_simp [hpi]; norm_num

#print axioms u_stack_eq_tanh
#print axioms N_stack_eq_exp
#print axioms u_stack_tendsto_one
#print axioms theta_stack_tendsto_pi_div_two
#print axioms swap_cp_cm_negates_u
#print axioms day_period_mass_iff

end Physics.World.TheSameMapOnTheStack
