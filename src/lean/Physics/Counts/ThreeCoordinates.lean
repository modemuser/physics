import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.Counts.TheAngleIsTheGradient

/-!
# ThreeCoordinates

**Records:** CRY-1312
**Shows:**
- Proves the main results (le_iff_omega, lt_iff_omega, alpha_lt_one, omega_lt_one, u_eq_two_omega_sub_one, alpha_eq_of_u, omega_eq_of_u, u_mem_Ioo) on the module's objects.
**Does not show:**
- Does not derive why shares satisfy `BOT-126` or `u = M / (2 ρ)`, step does it select a quantum state or derive a temperature.
**Rests on:** ClockRule, PositiveShares, RulerRule
-/

namespace Physics.Counts.ThreeCoordinates

open Real Filter Topology
open Physics.Counts.TheAngleIsTheGradient

/-- A point of the hinge: two positive shares `alpha` and `omega` summing to one.
In the model's reading, `alpha` is the share of empty ticks and `omega` the share of bit-carrying ticks. -/
@[ext]
structure Hinge where
  alpha : ℝ
  omega : ℝ
  alpha_pos : 0 < alpha
  omega_pos : 0 < omega
  sum_one : alpha + omega = 1

namespace Hinge

/-- Linear order on `Hinge` induced by `omega` (equivalently by `u = 2 * omega - 1`). -/
noncomputable instance : LinearOrder Hinge where
  le h₁ h₂ := h₁.omega ≤ h₂.omega
  lt h₁ h₂ := h₁.omega < h₂.omega
  le_refl _ := le_refl _
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm h₁ h₂ h12 h21 := by
    have homega : h₁.omega = h₂.omega := le_antisymm h12 h21
    ext
    · linarith [h₁.sum_one, h₂.sum_one, homega]
    · exact homega
  le_total h₁ h₂ := le_total h₁.omega h₂.omega
  toDecidableLE := Classical.decRel _

theorem le_iff_omega {h₁ h₂ : Hinge} : h₁ ≤ h₂ ↔ h₁.omega ≤ h₂.omega := Iff.rfl
theorem lt_iff_omega {h₁ h₂ : Hinge} : h₁ < h₂ ↔ h₁.omega < h₂.omega := Iff.rfl

theorem alpha_lt_one (h : Hinge) : h.alpha < 1 := by linarith [h.omega_pos, h.sum_one]
theorem omega_lt_one (h : Hinge) : h.omega < 1 := by linarith [h.alpha_pos, h.sum_one]

/-- Excess `u = omega - alpha ∈ (-1, 1)`. -/
noncomputable def u (h : Hinge) : ℝ := h.omega - h.alpha

/-- Spread root `tau = 2 * sqrt(alpha * omega)`. -/
noncomputable def tau (h : Hinge) : ℝ := 2 * Real.sqrt (h.alpha * h.omega)

/-- Clock / lapse `N = alpha / omega ∈ (0, ∞)`. -/
noncomputable def N (h : Hinge) : ℝ := h.alpha / h.omega

/-- Ruler factor `psi = 2 * omega ∈ (0, 2)`. -/
noncomputable def psi (h : Hinge) : ℝ := 2 * h.omega

/-- Membrane coordinate: the half angle `lambda = arccos(sqrt alpha) ∈ (0, π/2)`. -/
noncomputable def lambda (h : Hinge) : ℝ := Real.arccos (Real.sqrt h.alpha)

/-- Inside coordinate: the observer's angle `theta = arcsin(omega - alpha) ∈ (-π/2, π/2)`. -/
noncomputable def theta (h : Hinge) : ℝ := Real.arcsin h.u

/-- Outside coordinate: the flat chart height `phi = (1/2) * log(omega / alpha) ∈ ℝ`. -/
noncomputable def phi (h : Hinge) : ℝ := (1 / 2) * Real.log (h.omega / h.alpha)

theorem u_eq_two_omega_sub_one (h : Hinge) : h.u = 2 * h.omega - 1 := by
  unfold u; linarith [h.sum_one]

theorem alpha_eq_of_u (h : Hinge) : h.alpha = (1 - h.u) / 2 := by
  unfold u; linarith [h.sum_one]

theorem omega_eq_of_u (h : Hinge) : h.omega = (1 + h.u) / 2 := by
  unfold u; linarith [h.sum_one]

theorem u_mem_Ioo (h : Hinge) : h.u ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [u_eq_two_omega_sub_one]
  exact ⟨by linarith [h.omega_pos], by linarith [h.omega_lt_one]⟩

theorem bridge_batch19 (h : Hinge) :
    h.alpha = Physics.Counts.TheAngleIsTheGradient.alpha h.u ∧
    h.omega = Physics.Counts.TheAngleIsTheGradient.omega h.u ∧
    h.tau = Physics.Counts.TheAngleIsTheGradient.tau h.u ∧
    h.N = Physics.Counts.TheAngleIsTheGradient.N h.u ∧
    h.psi = Physics.Counts.TheAngleIsTheGradient.psi h.u ∧
    h.theta = Physics.Counts.TheAngleIsTheGradient.theta h.u := by
  refine ⟨h.alpha_eq_of_u, h.omega_eq_of_u, ?_, ?_, ?_, rfl⟩
  · unfold tau Physics.Counts.TheAngleIsTheGradient.tau
      Physics.Counts.TheAngleIsTheGradient.alpha
      Physics.Counts.TheAngleIsTheGradient.omega
    rw [h.alpha_eq_of_u, h.omega_eq_of_u]
  · unfold N Physics.Counts.TheAngleIsTheGradient.N
      Physics.Counts.TheAngleIsTheGradient.alpha
      Physics.Counts.TheAngleIsTheGradient.omega
    rw [h.alpha_eq_of_u, h.omega_eq_of_u]
  · unfold psi Physics.Counts.TheAngleIsTheGradient.psi
      Physics.Counts.TheAngleIsTheGradient.omega
    rw [h.omega_eq_of_u]

theorem le_iff_u {h₁ h₂ : Hinge} : h₁ ≤ h₂ ↔ h₁.u ≤ h₂.u := by
  rw [le_iff_omega, u_eq_two_omega_sub_one, u_eq_two_omega_sub_one]
  constructor <;> intro h <;> linarith

/-! ## Identities of the observer's angle `theta` (inside) -/

theorem sin_theta (h : Hinge) : Real.sin h.theta = h.u := by
  have hu := h.u_mem_Ioo
  exact sin_theta_eq_u h.u hu.1.le hu.2.le

theorem cos_theta (h : Hinge) : Real.cos h.theta = h.tau := by
  have hu := h.u_mem_Ioo
  have hb := h.bridge_batch19
  rw [hb.2.2.2.2.2, hb.2.2.1]
  exact (tau_eq_cos_theta h.u hu.1.le hu.2.le).symm

theorem alpha_omega_eq_cos_sq_div_four (h : Hinge) :
    h.alpha * h.omega = Real.cos h.theta ^ 2 / 4 := by
  have hu := h.u_mem_Ioo
  have hb := h.bridge_batch19
  rw [hb.1, hb.2.1, hb.2.2.2.2.2]
  exact Physics.Counts.TheAngleIsTheGradient.alpha_omega_eq_cos_sq_div_four h.u hu.1.le hu.2.le

theorem psi_eq_one_add_sin_theta (h : Hinge) : h.psi = 1 + Real.sin h.theta := by
  have hu := h.u_mem_Ioo
  have hb := h.bridge_batch19
  rw [hb.2.2.2.2.1, hb.2.2.2.2.2]
  exact Physics.Counts.TheAngleIsTheGradient.psi_eq_one_add_sin_theta h.u hu.1.le hu.2.le

theorem N_eq_tan_sq (h : Hinge) :
    h.N = Real.tan (Real.pi / 4 - h.theta / 2) ^ 2 := by
  have hu := h.u_mem_Ioo
  have hb := h.bridge_batch19
  rw [hb.2.2.2.1, hb.2.2.2.2.2]
  exact Physics.Counts.TheAngleIsTheGradient.N_eq_tan_sq h.u hu.1 hu.2

theorem theta_mem_Ioo (h : Hinge) : h.theta ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hu := h.u_mem_Ioo
  exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr hu.1, Real.arcsin_lt_pi_div_two.mpr hu.2⟩

/-! ## Identities of the half angle `lambda` (in the membrane) -/

theorem sqrt_alpha_mem_Ioo (h : Hinge) : Real.sqrt h.alpha ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_pos.mpr h.alpha_pos, ?_⟩
  rw [Real.sqrt_lt' one_pos]
  simpa using h.alpha_lt_one

theorem lambda_mem_Ioo (h : Hinge) : h.lambda ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
  have hs := h.sqrt_alpha_mem_Ioo
  unfold lambda
  constructor
  · have hlt : Real.arccos 1 < Real.arccos (Real.sqrt h.alpha) :=
      Real.arccos_lt_arccos (by linarith [hs.1]) hs.2 (by norm_num)
    simpa [Real.arccos_one] using hlt
  · have hlt : Real.arccos (Real.sqrt h.alpha) < Real.arccos 0 :=
      Real.arccos_lt_arccos (by norm_num) hs.1 (by linarith [hs.2])
    simpa [Real.arccos_zero] using hlt

theorem cos_lambda (h : Hinge) : Real.cos h.lambda = Real.sqrt h.alpha := by
  unfold lambda
  have hs := h.sqrt_alpha_mem_Ioo
  exact Real.cos_arccos (by linarith [hs.1]) (by linarith [hs.2])

theorem cos_sq_lambda (h : Hinge) : Real.cos h.lambda ^ 2 = h.alpha := by
  rw [cos_lambda, Real.sq_sqrt h.alpha_pos.le]

theorem sin_lambda (h : Hinge) : Real.sin h.lambda = Real.sqrt h.omega := by
  have hlam := h.lambda_mem_Ioo
  have hsin_pos : 0 < Real.sin h.lambda :=
    Real.sin_pos_of_pos_of_lt_pi hlam.1 (by linarith [hlam.2, Real.pi_pos])
  have hsq : Real.sin h.lambda ^ 2 = h.omega := by
    have h1 := Real.sin_sq_add_cos_sq h.lambda
    rw [cos_sq_lambda] at h1
    linarith [h.sum_one]
  rw [← Real.sqrt_sq hsin_pos.le, hsq]

theorem sin_sq_lambda (h : Hinge) : Real.sin h.lambda ^ 2 = h.omega := by
  rw [sin_lambda, Real.sq_sqrt h.omega_pos.le]

theorem theta_eq_two_lambda_sub_pi_div_two (h : Hinge) :
    h.theta = 2 * h.lambda - Real.pi / 2 := by
  have hlam := h.lambda_mem_Ioo
  have hth := h.theta_mem_Ioo
  have harg1 : 2 * h.lambda - Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  have hsin_eq : Real.sin (2 * h.lambda - Real.pi / 2) = Real.sin h.theta := by
    rw [sin_theta]
    have h1 : Real.sin (2 * h.lambda - Real.pi / 2) = -Real.cos (2 * h.lambda) := by
      rw [show 2 * h.lambda - Real.pi / 2 = -(Real.pi / 2 - 2 * h.lambda) by ring,
        Real.sin_neg, Real.sin_pi_div_two_sub]
    rw [h1, Real.cos_two_mul', cos_sq_lambda, sin_sq_lambda]
    unfold u; ring
  have hinj := congrArg Real.arcsin hsin_eq
  rw [Real.arcsin_sin harg1.1 harg1.2, Real.arcsin_sin hth.1.le hth.2.le] at hinj
  exact hinj.symm

theorem N_eq_cot_sq_lambda (h : Hinge) :
    h.N = (Real.cos h.lambda / Real.sin h.lambda) ^ 2 := by
  unfold N
  rw [div_pow, cos_sq_lambda, sin_sq_lambda]

/-! ## Identities of the chart height `phi` (outside) -/

theorem phi_eq_log_tan_lambda (h : Hinge) : h.phi = Real.log (Real.tan h.lambda) := by
  unfold phi
  rw [Real.tan_eq_sin_div_cos, sin_lambda, cos_lambda]
  have ha : 0 < h.alpha := h.alpha_pos
  have ho : 0 < h.omega := h.omega_pos
  have hsq : Real.sqrt h.omega / Real.sqrt h.alpha = Real.sqrt (h.omega / h.alpha) := by
    rw [Real.sqrt_div ho.le]
  rw [hsq, Real.log_sqrt (div_pos ho ha).le]
  ring

theorem tan_lambda_eq_exp_phi (h : Hinge) : Real.tan h.lambda = Real.exp h.phi := by
  have hlam := h.lambda_mem_Ioo
  have hcos_pos : 0 < Real.cos h.lambda := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlam.1, Real.pi_pos], hlam.2⟩
  have hsin_pos : 0 < Real.sin h.lambda := Real.sin_pos_of_pos_of_lt_pi hlam.1 (by linarith [hlam.2, Real.pi_pos])
  have htan_pos : 0 < Real.tan h.lambda := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  rw [phi_eq_log_tan_lambda, Real.exp_log htan_pos]

theorem N_eq_exp_neg_two_phi (h : Hinge) : h.N = Real.exp (-2 * h.phi) := by
  unfold N phi
  have ha : 0 < h.alpha := h.alpha_pos
  have ho : 0 < h.omega := h.omega_pos
  rw [show -2 * ((1 / 2) * Real.log (h.omega / h.alpha)) = -Real.log (h.omega / h.alpha) by ring]
  rw [Real.exp_neg, Real.exp_log (div_pos ho ha), inv_div]

theorem tanh_phi (h : Hinge) : Real.tanh h.phi = h.u := by
  have ho : 0 < h.omega := h.omega_pos
  have ha : 0 < h.alpha := h.alpha_pos
  have hsum : h.alpha + h.omega = 1 := h.sum_one
  have hexp2 : Real.exp (2 * h.phi) = h.omega / h.alpha := by
    unfold phi
    rw [show 2 * ((1 / 2) * Real.log (h.omega / h.alpha)) = Real.log (h.omega / h.alpha) by ring,
      Real.exp_log (div_pos ho ha)]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hep : Real.exp h.phi ≠ 0 := (Real.exp_pos h.phi).ne'
  have hsq : Real.exp h.phi ^ 2 = h.omega / h.alpha := by
    rw [← hexp2, show 2 * h.phi = h.phi + h.phi by ring, Real.exp_add, sq]
  have hneg : Real.exp (-h.phi) = (Real.exp h.phi)⁻¹ := Real.exp_neg h.phi
  have hden : Real.exp h.phi + Real.exp (-h.phi) ≠ 0 := by positivity
  rw [hneg]
  field_simp [hep, hden]
  rw [hsq]
  unfold u
  field_simp [ha.ne']
  rw [add_comm h.omega h.alpha, hsum]
  ring

theorem theta_eq_gd_phi (h : Hinge) : h.theta = gd h.phi := by
  unfold theta gd
  rw [tanh_phi]

/-! ## Constructors and equivalences / order isomorphisms -/

/-- Construct a `Hinge` from `lambda ∈ (0, π/2)`. -/
noncomputable def ofLambda (lam : Set.Ioo (0 : ℝ) (Real.pi / 2)) : Hinge where
  alpha := Real.cos lam.1 ^ 2
  omega := Real.sin lam.1 ^ 2
  alpha_pos := sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [lam.2.1, Real.pi_pos], lam.2.2⟩)
  omega_pos := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi lam.2.1 (by linarith [lam.2.2, Real.pi_pos]))
  sum_one := by rw [add_comm]; exact Real.sin_sq_add_cos_sq lam.1

/-- Construct a `Hinge` from `theta ∈ (-π/2, π/2)`. -/
noncomputable def ofTheta (th : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : Hinge where
  alpha := (1 - Real.sin th.1) / 2
  omega := (1 + Real.sin th.1) / 2
  alpha_pos := by
    have hcos : 0 < Real.cos th.1 := Real.cos_pos_of_mem_Ioo th.2
    have h1 : Real.cos th.1 ^ 2 = (1 - Real.sin th.1) * (1 + Real.sin th.1) := by
      linarith [Real.sin_sq_add_cos_sq th.1]
    have hge : -1 ≤ Real.sin th.1 := Real.neg_one_le_sin th.1
    have hle : Real.sin th.1 ≤ 1 := Real.sin_le_one th.1
    nlinarith [sq_pos_of_pos hcos]
  omega_pos := by
    have hcos : 0 < Real.cos th.1 := Real.cos_pos_of_mem_Ioo th.2
    have h1 : Real.cos th.1 ^ 2 = (1 - Real.sin th.1) * (1 + Real.sin th.1) := by
      linarith [Real.sin_sq_add_cos_sq th.1]
    have hge : -1 ≤ Real.sin th.1 := Real.neg_one_le_sin th.1
    have hle : Real.sin th.1 ≤ 1 := Real.sin_le_one th.1
    nlinarith [sq_pos_of_pos hcos]
  sum_one := by ring

/-- Construct a `Hinge` from `phi ∈ ℝ`. -/
noncomputable def ofPhi (φ : ℝ) : Hinge where
  alpha := (1 - Real.tanh φ) / 2
  omega := (1 + Real.tanh φ) / 2
  alpha_pos := by linarith [(tanh_mem_Ioo φ).2]
  omega_pos := by linarith [(tanh_mem_Ioo φ).1]
  sum_one := by ring

/-- Construct a `Hinge` from clock `n ∈ (0, ∞)`. -/
noncomputable def ofN (n : Set.Ioi (0 : ℝ)) : Hinge where
  alpha := n.1 / (1 + n.1)
  omega := 1 / (1 + n.1)
  alpha_pos := by
    have hn : 0 < n.1 := n.2
    exact div_pos hn (by linarith)
  omega_pos := by
    have hn : 0 < n.1 := n.2
    exact div_pos one_pos (by linarith)
  sum_one := by
    have hn : 0 < n.1 := n.2
    have hden : 1 + n.1 ≠ 0 := by linarith
    field_simp [hden]
    ring

/-- Order isomorphism between `Hinge` and `lambda ∈ (0, π/2)`. -/
noncomputable def equivLambda : Hinge ≃o Set.Ioo (0 : ℝ) (Real.pi / 2) where
  toFun h := ⟨h.lambda, h.lambda_mem_Ioo⟩
  invFun lam := ofLambda lam
  left_inv h := by
    ext
    · exact h.cos_sq_lambda
    · exact h.sin_sq_lambda
  right_inv lam := by
    ext
    dsimp [ofLambda, lambda]
    have hcos_nonneg : 0 ≤ Real.cos lam.1 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [lam.2.1, Real.pi_pos], lam.2.2⟩).le
    rw [Real.sqrt_sq hcos_nonneg, Real.arccos_cos lam.2.1.le (by linarith [lam.2.2, Real.pi_pos])]
  map_rel_iff' {h₁ h₂} := by
    change h₁.lambda ≤ h₂.lambda ↔ h₁.omega ≤ h₂.omega
    constructor
    · intro hle
      have h1 : h₁.lambda ∈ Set.Icc 0 Real.pi :=
        ⟨h₁.lambda_mem_Ioo.1.le, by linarith [h₁.lambda_mem_Ioo.2, Real.pi_pos]⟩
      have h2 : h₂.lambda ∈ Set.Icc 0 Real.pi :=
        ⟨h₂.lambda_mem_Ioo.1.le, by linarith [h₂.lambda_mem_Ioo.2, Real.pi_pos]⟩
      have hcos : Real.cos h₂.lambda ≤ Real.cos h₁.lambda := Real.cos_le_cos_of_nonneg_of_le_pi h1.1 h2.2 hle
      have hcos_pos₁ : 0 ≤ Real.cos h₁.lambda := by rw [cos_lambda]; positivity
      have hcos_pos₂ : 0 ≤ Real.cos h₂.lambda := by rw [cos_lambda]; positivity
      have hsq : Real.cos h₂.lambda ^ 2 ≤ Real.cos h₁.lambda ^ 2 := by nlinarith
      rw [cos_sq_lambda, cos_sq_lambda] at hsq
      linarith [h₁.sum_one, h₂.sum_one]
    · intro hle
      have hsq : Real.cos h₂.lambda ^ 2 ≤ Real.cos h₁.lambda ^ 2 := by
        rw [cos_sq_lambda, cos_sq_lambda]
        linarith [h₁.sum_one, h₂.sum_one]
      have hcos_pos₁ : 0 ≤ Real.cos h₁.lambda := by rw [cos_lambda]; positivity
      have hcos_pos₂ : 0 ≤ Real.cos h₂.lambda := by rw [cos_lambda]; positivity
      have hcos : Real.cos h₂.lambda ≤ Real.cos h₁.lambda := by nlinarith
      have h1 : h₁.lambda ∈ Set.Icc 0 Real.pi :=
        ⟨h₁.lambda_mem_Ioo.1.le, by linarith [h₁.lambda_mem_Ioo.2, Real.pi_pos]⟩
      have h2 : h₂.lambda ∈ Set.Icc 0 Real.pi :=
        ⟨h₂.lambda_mem_Ioo.1.le, by linarith [h₂.lambda_mem_Ioo.2, Real.pi_pos]⟩
      by_contra hlt
      have hlt' : Real.cos h₁.lambda < Real.cos h₂.lambda := Real.cos_lt_cos_of_nonneg_of_le_pi h2.1 h1.2 (lt_of_not_ge hlt)
      linarith

/-- Order isomorphism between `Hinge` and `theta ∈ (-π/2, π/2)`. -/
noncomputable def equivTheta : Hinge ≃o Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) where
  toFun h := ⟨h.theta, h.theta_mem_Ioo⟩
  invFun th := ofTheta th
  left_inv h := by
    ext
    · dsimp [ofTheta]
      rw [h.sin_theta, ← h.alpha_eq_of_u]
    · dsimp [ofTheta]
      rw [h.sin_theta, ← h.omega_eq_of_u]
  right_inv th := by
    ext
    dsimp [ofTheta, theta, u]
    have hdiff : (1 + Real.sin th.1) / 2 - (1 - Real.sin th.1) / 2 = Real.sin th.1 := by ring
    rw [hdiff, Real.arcsin_sin th.2.1.le th.2.2.le]
  map_rel_iff' {h₁ h₂} := by
    change h₁.theta ≤ h₂.theta ↔ h₁.omega ≤ h₂.omega
    rw [← le_iff_omega, le_iff_u]
    unfold theta
    constructor
    · intro hle
      have hs : Real.sin (Real.arcsin h₁.u) ≤ Real.sin (Real.arcsin h₂.u) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (h₁.theta_mem_Ioo.1.le) (h₂.theta_mem_Ioo.2.le) hle
      simpa [Real.sin_arcsin h₁.u_mem_Ioo.1.le h₁.u_mem_Ioo.2.le,
        Real.sin_arcsin h₂.u_mem_Ioo.1.le h₂.u_mem_Ioo.2.le] using hs
    · intro hle
      exact Real.arcsin_le_arcsin hle

/-- Order isomorphism between `Hinge` and `phi ∈ ℝ`. -/
noncomputable def equivPhi : Hinge ≃o ℝ where
  toFun h := h.phi
  invFun φ := ofPhi φ
  left_inv h := by
    ext
    · change (1 - Real.tanh h.phi) / 2 = h.alpha
      rw [h.tanh_phi, ← h.alpha_eq_of_u]
    · change (1 + Real.tanh h.phi) / 2 = h.omega
      rw [h.tanh_phi, ← h.omega_eq_of_u]
  right_inv φ := by
    dsimp [ofPhi, phi]
    have hnum : (1 + Real.tanh φ) / 2 / ((1 - Real.tanh φ) / 2) = Real.exp (2 * φ) := by
      have hN := N_tanh_eq_exp_neg_two φ
      unfold Physics.Counts.TheAngleIsTheGradient.N
        Physics.Counts.TheAngleIsTheGradient.alpha
        Physics.Counts.TheAngleIsTheGradient.omega at hN
      have hexp : Real.exp (-2 * φ) = (Real.exp (2 * φ))⁻¹ := by
        rw [show -2 * φ = -(2 * φ) by ring, Real.exp_neg]
      rw [hexp] at hN
      have hden1 : (1 - Real.tanh φ) / 2 ≠ 0 := by linarith [(tanh_mem_Ioo φ).2]
      have hden2 : (1 + Real.tanh φ) / 2 ≠ 0 := by linarith [(tanh_mem_Ioo φ).1]
      have h_inv : ((1 - Real.tanh φ) / 2 / ((1 + Real.tanh φ) / 2))⁻¹ = (Real.exp (2 * φ))⁻¹⁻¹ :=
        congrArg Inv.inv hN
      simpa [inv_div, inv_inv] using h_inv
    rw [hnum, Real.log_exp]
    ring
  map_rel_iff' {h₁ h₂} := by
    change h₁.phi ≤ h₂.phi ↔ h₁.omega ≤ h₂.omega
    have hq₁ : 0 < h₁.omega / h₁.alpha := div_pos h₁.omega_pos h₁.alpha_pos
    have hq₂ : 0 < h₂.omega / h₂.alpha := div_pos h₂.omega_pos h₂.alpha_pos
    unfold phi
    constructor
    · intro hle
      have hlog : Real.log (h₁.omega / h₁.alpha) ≤ Real.log (h₂.omega / h₂.alpha) := by linarith
      have hdiv : h₁.omega / h₁.alpha ≤ h₂.omega / h₂.alpha := (Real.log_le_log_iff hq₁ hq₂).mp hlog
      have ha₁ : 0 < h₁.alpha := h₁.alpha_pos
      have ha₂ : 0 < h₂.alpha := h₂.alpha_pos
      rw [div_le_div_iff₀ ha₁ ha₂] at hdiv
      have hs1 : h₁.alpha = 1 - h₁.omega := by linarith [h₁.sum_one]
      have hs2 : h₂.alpha = 1 - h₂.omega := by linarith [h₂.sum_one]
      rw [hs1, hs2] at hdiv
      nlinarith
    · intro hle
      have ha₁ : 0 < h₁.alpha := h₁.alpha_pos
      have ha₂ : 0 < h₂.alpha := h₂.alpha_pos
      have hs1 : h₁.alpha = 1 - h₁.omega := by linarith [h₁.sum_one]
      have hs2 : h₂.alpha = 1 - h₂.omega := by linarith [h₂.sum_one]
      have hdiv : h₁.omega / h₁.alpha ≤ h₂.omega / h₂.alpha := by
        rw [div_le_div_iff₀ ha₁ ha₂, hs1, hs2]
        nlinarith
      have hlog : Real.log (h₁.omega / h₁.alpha) ≤ Real.log (h₂.omega / h₂.alpha) :=
        Real.log_le_log hq₁ hdiv
      linarith

/-- Equivalence between `Hinge` and `N ∈ (0, ∞)`. -/
noncomputable def equivN : Hinge ≃ Set.Ioi (0 : ℝ) where
  toFun h := ⟨h.N, div_pos h.alpha_pos h.omega_pos⟩
  invFun n := ofN n
  left_inv h := by
    ext
    · dsimp [ofN, N]
      have ho : h.omega ≠ 0 := h.omega_pos.ne'
      have hsum : h.alpha + h.omega = 1 := h.sum_one
      field_simp [ho]
      rw [add_comm h.omega h.alpha, hsum, div_one]
    · dsimp [ofN, N]
      have ho : h.omega ≠ 0 := h.omega_pos.ne'
      have hsum : h.alpha + h.omega = 1 := h.sum_one
      field_simp [ho]
      rw [add_comm h.omega h.alpha, hsum, div_one]
  right_inv n := by
    ext
    dsimp [ofN, N]
    have hn : 0 < n.1 := n.2
    have hden : 1 + n.1 ≠ 0 := by linarith
    field_simp [hden]

/-- Order isomorphism reversing order into `N ∈ (0, ∞)` (larger `omega` means smaller clock `N`). -/
noncomputable def orderIsoNDual : Hinge ≃o (Set.Ioi (0 : ℝ))ᵒᵈ where
  toEquiv := equivN.trans OrderDual.toDual
  map_rel_iff' {h₁ h₂} := by
    change h₂.N ≤ h₁.N ↔ h₁.omega ≤ h₂.omega
    unfold N
    have ho1 : 0 < h₁.omega := h₁.omega_pos
    have ho2 : 0 < h₂.omega := h₂.omega_pos
    rw [div_le_div_iff₀ ho2 ho1]
    have hs1 : h₁.alpha = 1 - h₁.omega := by linarith [h₁.sum_one]
    have hs2 : h₂.alpha = 1 - h₂.omega := by linarith [h₂.sum_one]
    rw [hs1, hs2]
    constructor <;> intro h <;> nlinarith

/-! ## Empty space and limit endpoints -/

theorem empty_space_iff (h : Hinge) :
    (h.alpha = h.omega) ↔
      (h.lambda = Real.pi / 4 ∧ h.theta = 0 ∧ h.phi = 0 ∧ h.N = 1) := by
  have hlam : h.lambda = Real.pi / 4 ↔ h.alpha = h.omega := by
    constructor
    · intro hl
      have hc := h.cos_sq_lambda
      rw [hl, Real.cos_pi_div_four] at hc
      have ha : h.alpha = 1 / 2 := by
        rw [← hc, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith [h.sum_one]
    · intro ha
      have ha_half : h.alpha = 1 / 2 := by linarith [h.sum_one]
      unfold lambda
      rw [ha_half]
      have hsq : Real.sqrt (1 / 2 : ℝ) = Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four, show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity)]
      rw [hsq, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hth : h.theta = 0 ↔ h.alpha = h.omega := by
    constructor
    · intro ht
      have hs := h.sin_theta
      rw [ht, Real.sin_zero] at hs
      unfold u at hs; linarith
    · intro ha
      unfold theta u
      rw [ha, sub_self, Real.arcsin_zero]
  have hph : h.phi = 0 ↔ h.alpha = h.omega := by
    unfold phi
    have hq : 0 < h.omega / h.alpha := div_pos h.omega_pos h.alpha_pos
    constructor
    · intro hp
      have hl0 : Real.log (h.omega / h.alpha) = 0 := by linarith
      have h1 : h.omega / h.alpha = 1 := (Real.log_eq_zero.mp hl0).resolve_left hq.ne' |>.resolve_right (by linarith [hq])
      exact ((div_eq_one_iff_eq h.alpha_pos.ne').mp h1).symm
    · intro ha
      rw [ha, div_self h.omega_pos.ne', Real.log_one, mul_zero]
  have hN : h.N = 1 ↔ h.alpha = h.omega := by
    unfold N
    exact div_eq_one_iff_eq h.omega_pos.ne'
  exact ⟨fun ha => ⟨hlam.mpr ha, hth.mpr ha, hph.mpr ha, hN.mpr ha⟩, fun ⟨hl, _⟩ => hlam.mp hl⟩

/-- Family of hinge points parameterized by `alpha ∈ (0, 1)`. -/
noncomputable def ofAlpha (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : Hinge where
  alpha := a
  omega := 1 - a
  alpha_pos := ha0
  omega_pos := by linarith
  sum_one := by ring

theorem limit_alpha_to_zero :
    (∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), a < 1) ∧
    Tendsto (fun a : ℝ => Real.arccos (Real.sqrt a)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Real.pi / 2)) ∧
    Tendsto (fun a : ℝ => Physics.Counts.TheAngleIsTheGradient.theta (1 - 2 * a))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Real.pi / 2)) ∧
    Tendsto (fun a : ℝ => (1 / 2 : ℝ) * Real.log ((1 - a) / a))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop ∧
    Tendsto (fun a : ℝ => a / (1 - a)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  refine ⟨?_, ?_, theta_tendsto_pi_div_two, ?_, ?_⟩
  · have hmem : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := IsOpen.mem_nhds isOpen_Iio (by norm_num : (0 : ℝ) ∈ Set.Iio 1)
    exact Filter.eventually_iff_exists_mem.mpr ⟨Set.Ioi 0 ∩ Set.Iio 1,
      inter_mem_nhdsWithin (Set.Ioi 0) hmem, fun x hx => hx.2⟩
  · have hsqrt : Tendsto Real.sqrt (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hac : ContinuousAt Real.arccos 0 := Real.continuous_arccos.continuousAt
    simpa [Function.comp_def, Real.arccos_zero] using hac.tendsto.comp hsqrt
  · have hinv : Tendsto (fun a : ℝ => a⁻¹) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero
    have hq : Tendsto (fun a : ℝ => (1 - a) / a) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop := by
      have h1m : Tendsto (fun a : ℝ => 1 - a) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
        have hc : ContinuousAt (fun a : ℝ => 1 - a) 0 :=
          (continuous_const.sub continuous_id).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hmul : Tendsto (fun a : ℝ => (1 - a) * a⁻¹) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop :=
        Filter.Tendsto.pos_mul_atTop one_pos h1m hinv
      simpa [div_eq_mul_inv] using hmul
    have hlog := Real.tendsto_log_atTop.comp hq
    exact Filter.Tendsto.const_mul_atTop (by norm_num) hlog
  · have hc : ContinuousAt (fun a : ℝ => a / (1 - a)) 0 :=
      ContinuousAt.div continuousAt_id (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

end Hinge

#print axioms Hinge.sin_theta
#print axioms Hinge.cos_theta
#print axioms Hinge.alpha_omega_eq_cos_sq_div_four
#print axioms Hinge.psi_eq_one_add_sin_theta
#print axioms Hinge.N_eq_tan_sq
#print axioms Hinge.cos_lambda
#print axioms Hinge.sin_lambda
#print axioms Hinge.theta_eq_two_lambda_sub_pi_div_two
#print axioms Hinge.N_eq_cot_sq_lambda
#print axioms Hinge.phi_eq_log_tan_lambda
#print axioms Hinge.tan_lambda_eq_exp_phi
#print axioms Hinge.N_eq_exp_neg_two_phi
#print axioms Hinge.tanh_phi
#print axioms Hinge.theta_eq_gd_phi
#print axioms Hinge.equivLambda
#print axioms Hinge.equivTheta
#print axioms Hinge.equivPhi
#print axioms Hinge.equivN
#print axioms Hinge.orderIsoNDual
#print axioms Hinge.empty_space_iff
#print axioms Hinge.limit_alpha_to_zero

end Physics.Counts.ThreeCoordinates
