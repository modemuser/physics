import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Physics.Stack.TheCoil
import Physics.World.TheSameMapOnTheStack

/-!
# TheStackOnTheHinge

**Records:** CRY-1322
**Shows:**
- Proves the main results (stackHinge_u, stackHinge_N, stackHinge_phi, stackHinge_tan_lambda, stackHinge_theta_tendsto, three_storeys_on_the_hinge) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.World.TheStackOnTheHinge

open Real Filter Topology
open Physics.Counts.ThreeCoordinates
open Physics.Stack.TheCoil
open Physics.World.TheSameMapOnTheStack
open Physics.Stack.Nine (ofPair)
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.DayOutFromHub (turn9c)
open Physics.Tick.DayClosedForm (Tvec)
open Physics.Stack.TurnHoldsOneHop
open Physics.Stack.CoilReturnsOneFrameOn

/-- Hinge point of the E10..E13 boost plane `(cp * ρ^t, cm * ρ^{-t})`. -/
noncomputable def stackHinge (ρ cp cm t : ℝ) (hcp : 0 < cp) (hcm : 0 < cm) : Hinge where
  alpha := (cm * Real.exp (-t * Real.log ρ)) /
    (cp * Real.exp (t * Real.log ρ) + cm * Real.exp (-t * Real.log ρ))
  omega := (cp * Real.exp (t * Real.log ρ)) /
    (cp * Real.exp (t * Real.log ρ) + cm * Real.exp (-t * Real.log ρ))
  alpha_pos := by
    have hden : 0 < cp * Real.exp (t * Real.log ρ) + cm * Real.exp (-t * Real.log ρ) := by positivity
    exact div_pos (by positivity) hden
  omega_pos := by
    have hden : 0 < cp * Real.exp (t * Real.log ρ) + cm * Real.exp (-t * Real.log ρ) := by positivity
    exact div_pos (by positivity) hden
  sum_one := by
    have hden : cp * Real.exp (t * Real.log ρ) + cm * Real.exp (-t * Real.log ρ) ≠ 0 := by positivity
    field_simp [hden]
    ring

theorem stackHinge_u (ρ cp cm t : ℝ) (hcp : 0 < cp) (hcm : 0 < cm) :
    (stackHinge ρ cp cm t hcp hcm).u = u_stack ρ cp cm t := by
  unfold Hinge.u stackHinge u_stack
  ring

theorem stackHinge_N (ρ cp cm t : ℝ) (hcp : 0 < cp) (hcm : 0 < cm) :
    (stackHinge ρ cp cm t hcp hcm).N = N_stack ρ cp cm t := by
  unfold Hinge.N stackHinge N_stack
  have hden : cp * Real.exp (t * Real.log ρ) + cm * Real.exp (-t * Real.log ρ) ≠ 0 := by positivity
  field_simp [hden]

theorem stackHinge_phi (ρ cp cm t : ℝ) (hcp : 0 < cp) (hcm : 0 < cm) :
    (stackHinge ρ cp cm t hcp hcm).phi = t * Real.log ρ + Real.log (cp / cm) / 2 := by
  have hN1 := (stackHinge ρ cp cm t hcp hcm).N_eq_exp_neg_two_phi
  rw [stackHinge_N, N_stack_eq_exp ρ cp cm t hcp hcm] at hN1
  have harg := Real.exp_injective hN1.symm
  linarith

theorem stackHinge_tan_lambda (ρ cp cm t : ℝ) (hcp : 0 < cp) (hcm : 0 < cm) :
    Real.tan (stackHinge ρ cp cm t hcp hcm).lambda =
      Real.sqrt (cp / cm) * Real.exp (t * Real.log ρ) := by
  rw [(stackHinge ρ cp cm t hcp hcm).tan_lambda_eq_exp_phi, stackHinge_phi]
  rw [Real.exp_add, ← Real.log_sqrt (div_pos hcp hcm).le, Real.exp_log (Real.sqrt_pos.mpr (div_pos hcp hcm))]
  ring

theorem stackHinge_theta_tendsto (ρ cp cm : ℝ) (hρ : 1 < ρ) (hcp : 0 < cp) (hcm : 0 < cm) :
    Tendsto (fun t => (stackHinge ρ cp cm t hcp hcm).theta) atTop (nhds (Real.pi / 2)) := by
  have heq : (fun t => (stackHinge ρ cp cm t hcp hcm).theta) =
      (fun t => Real.arcsin (u_stack ρ cp cm t)) := by
    ext t
    unfold Hinge.theta
    rw [stackHinge_u]
  rw [heq]
  exact theta_stack_tendsto_pi_div_two ρ cp cm hρ hcp hcm

/-- Unified three-storey theorem:
- E8 (the day / angle): 30 turns return every E8 vector to itself (`Wf_iter_thirty`).
- E9 (the coil / chart level): each root `(α, n)` with `f ≠ 0` advances by `∓ f / gcd(|f|, 30)`
  frames after `r = 30 / gcd(|f|, 30)` turns (`day_acts_as_screw`).
- E10+ (the radius / boost `ρ^t`): `stackHinge` puts `(cp ρ^t, cm ρ^{-t})` onto `Hinge` with
  chart height `phi = t ln ρ + (1/2) ln(cp/cm)` and `theta → π/2`. -/
theorem three_storeys_on_the_hinge (ρ cp cm : ℝ) (hρ : 1 < ρ) (hcp : 0 < cp) (hcm : 0 < cm) :
    (∀ α : V, (Wf^[30]) α = α) ∧
    (∀ α ∈ rl, pairD Tvec α ≠ 0 →
      let f := pairD Tvec α
      let k_rep := Nat.gcd f.natAbs 30
      let r := ringLen α
      (r = 30 / k_rep ∧ 1 ≤ r ∧ r ∣ 30) ∧
      (∀ n : ℤ,
        turn9c^[r] (ofPair α n) = ofPair α (n - f / (k_rep : ℤ)) ∧
        turnBack^[r] (ofPair α n) = ofPair α (n + f / (k_rep : ℤ)))) ∧
    (∀ t : ℝ,
      (stackHinge ρ cp cm t hcp hcm).phi = t * Real.log ρ + Real.log (cp / cm) / 2 ∧
      (stackHinge ρ cp cm t hcp hcm).N = N_stack ρ cp cm t) ∧
    Tendsto (fun t => (stackHinge ρ cp cm t hcp hcm).theta) atTop (nhds (Real.pi / 2)) :=
  ⟨Wf_iter_thirty, day_acts_as_screw,
    fun t => ⟨stackHinge_phi ρ cp cm t hcp hcm, stackHinge_N ρ cp cm t hcp hcm⟩,
    stackHinge_theta_tendsto ρ cp cm hρ hcp hcm⟩

#print axioms stackHinge_u
#print axioms stackHinge_N
#print axioms stackHinge_phi
#print axioms stackHinge_tan_lambda
#print axioms stackHinge_theta_tendsto
#print axioms three_storeys_on_the_hinge

end Physics.World.TheStackOnTheHinge
