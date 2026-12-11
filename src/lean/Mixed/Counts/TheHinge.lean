import Physics.Counts.ThreeCoordinates
import Physics.Counts.TheSquareDoublesTheAngle
import Physics.Counts.TheChartIsALogarithm
import Physics.Stack.TheCoil
import Physics.Counts.PullingTheCoil
import Mixed.Counts.ChiAsATable
import Mixed.Counts.TheMirrorOnTheTable
import Physics.Gravity.WholeCountsOnTheHinge
import Physics.Gravity.TheTwoRulesOnTheHinge
import Physics.Counts.KelvinOnTheHinge
import Physics.World.TheStackOnTheHinge

/-!
# TheHinge

**Records:** CRY-1323
**Shows:**
- Proves the main results (hinge_master_summary) on the module's objects.
**Does not show:**
- Does NOT derive `BOT-126` (`αω` per tick), does NOT select any quantum state (`|0_W>` vs `|0_B>`), and does NOT derive Hawking temperature `T_H = κ / (2 π)` or entropy `S = A / 4` (tested in Part S: `ThePairAcrossTheWall.lean` and `TheMarkAsLosingThePhase.lean`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Counts.TheHinge

export Physics.Counts.ThreeCoordinates (Hinge)

namespace Hinge

export Physics.Counts.ThreeCoordinates.Hinge
  (alpha omega alpha_pos omega_pos sum_one
   u tau N psi lambda theta phi
   le_iff_omega lt_iff_omega le_iff_u
   u_eq_two_omega_sub_one alpha_eq_of_u omega_eq_of_u u_mem_Ioo
   bridge_batch19 sin_theta cos_theta alpha_omega_eq_cos_sq_div_four
   psi_eq_one_add_sin_theta N_eq_tan_sq theta_mem_Ioo
   cos_lambda cos_sq_lambda sin_lambda sin_sq_lambda
   theta_eq_two_lambda_sub_pi_div_two N_eq_cot_sq_lambda
   phi_eq_log_tan_lambda tan_lambda_eq_exp_phi N_eq_exp_neg_two_phi tanh_phi theta_eq_gd_phi
   ofLambda ofTheta ofPhi ofN ofAlpha
   equivLambda equivTheta equivPhi equivN orderIsoNDual
   empty_space_iff limit_alpha_to_zero)

export Physics.Counts.TheSquareDoublesTheAngle
  (amp amp_normSq amp_norm_eq_one amp_eq_exp amp_sq amp_sq_eq_exp amp_arg amp_sq_arg
   amp_sq_circle amp_sq_eq_neg_I_mul_circle sq_two_to_one alpha_omega_eq_re_im_sq
   N_eq_cot_sq psi_sq_eq_four_sin_pow_four crossing_time_in_lambda)

export Physics.Counts.TheChartIsALogarithm
  (phi_eq_half_log phi_eq_log_tan N_eq_exp_neg_two_phi_hinge composite_square_then_log
   area_factor_eq_inv_four_alpha_omega)

export Physics.Counts.PullingTheCoil
  (hinge_N_eq_spiral_pitch_sq)

export Mixed.Counts.ChiAsATable
  (chiTable blochX blochY blochZ blochNormSq
   chiTable_isHermitian chiTable_trace_one chiTable_pauli_decomp
   chiTable_det chiTable_det_eq_bloch chiTable_det_eq_det4
   chiTable_posSemidef_iff chiTable_det_zero_iff_sphere
   outer ampVec ampVec_unit outer_ampVec_eq_chiTable chiTable_det_zero_iff_outer)

export Mixed.Counts.TheMirrorOnTheTable
  (hingeFlip hingeFlip_involutive hingeFlip_coords equatorMirror unitaryFlip wignerFlip
   equatorMirror_chiTable equatorMirror_involutive equatorMirror_bloch equatorMirror_det
   equatorMirror_posSemidef_iff unitaryFlip_chiTable wignerFlip_chiTable
   limit_inversion_leaves_bloch_ball)

export Physics.Gravity.TheTwoRulesOnTheHinge
  (two_rules_bridge two_rules_on_hinge)

end Hinge

export Physics.Counts.TheChartIsALogarithm
  (phiOfTheta phiOfTheta_eq_hinge_phi stereoNorth stereoNorth_eq_exp
   mercatorEquiv mercatorEquiv_apply mercator_conformal_metric mercator_scale_and_area_factors)

export Physics.Stack.TheCoil
  (helix projCircle helix_injective helixEquiv helix_proj_on_circle helix_proj_surjective
   helix_proj_fibre exp_eq_exp_iff_add_two_pi_I expStripEquiv
   stackRootEquiv stack_proj_forgets_frame day_acts_as_screw thirty_turns_screw)

export Physics.Counts.PullingTheCoil
  (R_lam z_lam R_lam_equiv z_lam_strip_equiv
   z_lam_at_zero_horiz_ray z_lam_at_zero_vert_circle
   z_lam_at_pi_div_two_horiz_circle z_lam_at_pi_div_two_vert_ray
   z_lam_horiz_log_spiral z_lam_vert_log_spiral)

export Mixed.Counts.ChiAsATable
  (quat_outer_table quat_phase_reconciliation)

export Physics.Gravity.WholeCountsOnTheHinge
  (wholeHinge wholeHinge_u wholeHinge_lambda wholeHinge_theta wholeHinge_phi wholeHinge_N
   wholeHinge_bridge_shells wholeHinge_complement_theta
   mark_step_monotone mark_step_phi_diff last_step_gaps last_step_phi_tendsto_atTop)

export Physics.Gravity.TheTwoRulesOnTheHinge
  (schwarzschildHinge schwarzschildHinge_u rho_in_hinge_coords
   schwarzschild_N_sq_in_phi areal_radius_in_phi radial_metric_factor_in_phi
   photon_sphere_on_hinge isco_on_hinge limit_proper_area)

export Physics.Counts.KelvinOnTheHinge
  (limit_sphere_complex_quarter_turn sphereHinge kelvinImageHinge
   kelvinImageHinge_phi kelvin_N_mobius_on_hinge kelvin_neg_N_iff_limit)

export Physics.World.TheStackOnTheHinge
  (stackHinge stackHinge_u stackHinge_N stackHinge_phi stackHinge_tan_lambda
   stackHinge_theta_tendsto three_storeys_on_the_hinge)

/-- Master summary identity for any point `h : Hinge`: the three seats (membrane `lambda`,
inside `theta`, outside `phi`), the square map, the logarithm, the Bloch sphere pure state,
and the two working rules agree identically. -/
theorem hinge_master_summary (h : Hinge) (β : ℝ) :
    Real.cos h.lambda ^ 2 = h.alpha ∧
    Real.sin h.lambda ^ 2 = h.omega ∧
    Real.sin h.theta = h.u ∧
    Real.cos h.theta = h.tau ∧
    h.theta = 2 * h.lambda - Real.pi / 2 ∧
    Real.tanh h.phi = h.u ∧
    Real.tan h.lambda = Real.exp h.phi ∧
    h.N = Real.exp (-2 * h.phi) ∧
    (Hinge.amp h ^ 2).im = h.tau ∧
    -(Hinge.amp h ^ 2).re = h.u ∧
    (Hinge.chiTable h (↑(Real.sqrt (h.alpha * h.omega)) * Complex.exp (↑β * Complex.I))).det = 0 :=
  ⟨h.cos_sq_lambda, h.sin_sq_lambda, h.sin_theta, h.cos_theta,
    h.theta_eq_two_lambda_sub_pi_div_two, h.tanh_phi, h.tan_lambda_eq_exp_phi,
    h.N_eq_exp_neg_two_phi, (Hinge.amp_sq_circle h).1, (Hinge.amp_sq_circle h).2,
    (Hinge.chiTable_det_zero_iff_outer h _).mpr
      ⟨Hinge.ampVec h β, Hinge.ampVec_unit h β, (Hinge.outer_ampVec_eq_chiTable h β).symm⟩⟩

#print axioms hinge_master_summary

end Mixed.Counts.TheHinge
