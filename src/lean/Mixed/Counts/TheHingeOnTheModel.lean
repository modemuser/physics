import Mixed.Counts.TheHinge
import Physics.Stack.TheSeriesTurnsAtNine
import Physics.Counts.OneVariableThroughNine
import Physics.Stack.TheCoilIsTheStack
import Mixed.Counts.TheChiOfTheFirstStoreyIsTheTable
import Physics.Gravity.TheTwoRulesAreAtAPoint
import Physics.Counts.TheHalfOfTheTickOnTheHinge
import Reached.RapidityIsAHeight

/-!
# The hinge on the model

**Records:** CRY-1353
**Shows:**
- Proves the main results (hinge_on_the_model_summary) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Counts.TheHingeOnTheModel

open Real Matrix Filter Topology
open Mixed.Counts.TheHinge
open Physics.Counts.ThreeCoordinates
open Physics.Stack.TheSeriesTurnsAtNine
open Physics.Counts.OneVariableThroughNine
open Physics.Stack.TheCoilIsTheStack
open Mixed.Counts.TheChiOfTheFirstStoreyIsTheTable
open Physics.Gravity.TheTwoRulesAreAtAPoint
open Physics.Counts.TheHalfOfTheTickOnTheHinge
open Reached.RapidityIsAHeight

/-- Master Batch 21 join theorem uniting `TheHinge` (`Batch 20`) with all seven model-object
joins `M1`–`M7`. -/
theorem hinge_on_the_model_summary :
    -- M1: det = 9 - n and rotation / translation / boost
    ((Physics.Stack.OneCubicAboveTheStack.cartanMat 6).det = 3 ∧
     (Physics.Stack.OneCubicAboveTheStack.cartanMat 9).det = 0 ∧
     (Physics.Stack.OneCubicAboveTheStack.cartanMat 12).det = -3 ∧
     Physics.Stack.OneCubicAboveTheStack.T9 ^ 30 ≠ 1) ∧
    -- M3: E9 covering has 28 closed loops and 212 open coils over the 240 E8 roots
    (Physics.Particles.ThreeAndFamilies.rl.length = 240 ∧
     (Physics.Particles.ThreeAndFamilies.rl.filter fun α =>
       decide (Physics.Tick.ThreeSixtyFours.pairD Physics.Tick.DayClosedForm.Tvec α = 0)).length = 28 ∧
     (Physics.Particles.ThreeAndFamilies.rl.filter fun α =>
       decide (Physics.Tick.ThreeSixtyFours.pairD Physics.Tick.DayClosedForm.Tvec α ≠ 0)).length = 212) ∧
    -- M4: unit quaternion doublet maps to det = 0 chiTable matching one_hand_null
    (∀ q : Quaternion ℝ, ∀ hq : q ∈ Mixed.Counts.ChiIsTheFirstStorey.unitSphere,
      ∀ hz1 : Mixed.Counts.ChiIsTheFirstStorey.z1 q ≠ 0,
      ∀ hz2 : Mixed.Counts.ChiIsTheFirstStorey.z2 q ≠ 0,
      (chiTableOfQuat q hq hz1 hz2).det = 0 ∧
      TopDown.Chi.ManyChi.det4 (Quaternion.normSq q) (TopDown.Chi.ChiFromQuaternion.dirOf q) = 0) ∧
    -- M5: isotropic Schwarzschild two-rules profile at Hinge.ofPhi
    (∀ M φ : ℝ, 0 < M → 0 < φ →
      (Hinge.ofPhi φ).N ^ 2 = Real.exp (-4 * φ) ∧
      Physics.Counts.TicksAreTheFlatChart.rho_of_phi M φ * (Hinge.ofPhi φ).psi ^ 2 =
        2 * M / (1 - Real.exp (-4 * φ))) ∧
    -- M6: whole-frame plain (19/40) vs mean-square (1/2 equator)
    (wholeFramePlainHinge.N = 21 / 19 ∧ wholeFrameMeanSqHinge.phi = 0) ∧
    -- M7: Einstein velocity addition adds Hinge.phi
    (∀ v₁ v₂ : ℝ, ∀ h₁ : |v₁| < 1, ∀ h₂ : |v₂| < 1,
      (velHinge (velAdd v₁ v₂) (velAdd_abs_lt_one h₁ h₂)).phi =
        (velHinge v₁ h₁).phi + (velHinge v₂ h₂).phi) := by
  refine ⟨⟨C6_det, C9_det_eq, C12_det, T9_not_finite_order 30 (by norm_num)⟩,
    ⟨coil_and_loop_counts.1, coil_and_loop_counts.2.1, coil_and_loop_counts.2.2.1⟩,
    fun q hq hz1 hz2 => ⟨(chiTableOfQuat_lightlike_and_null q hq hz1 hz2).2.2.2.1,
      TopDown.Chi.ChiFromQuaternion.one_hand_null q⟩,
    fun M φ hM hφ => ⟨(isotropic_metric_in_phi M φ hM hφ).1,
      (isotropic_metric_in_phi M φ hM hφ).2.2.1⟩,
    ⟨wholeFramePlainHinge_coords.2.1, wholeFrameMeanSqHinge_equator.2.2.1⟩,
    fun v₁ v₂ h₁ h₂ => (velAdd_phi_add h₁ h₂).1⟩

end Mixed.Counts.TheHingeOnTheModel

#print axioms Mixed.Counts.TheHingeOnTheModel.hinge_on_the_model_summary