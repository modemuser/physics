import Mathlib
import Physics.Gravity.GravityTests
import Mixed.Gravity.LightBendingFromTheRay
import Mixed.Gravity.GeodesicWithAngles

/-!
# The Three Records Tightened (`ThreeRecordsTightened`)

**Records:** CRY-1594
**Shows:**
- Proves the main results (cry086_tightened, cry085_model_index_delay_bound, cry083_accel_comparison) on the module's objects.
**Does not show:**
- `CRY-085` bounds the model's exact index along a *straight* segment; integrating delay along the curved Fermat ray itself is not proved here.
- `CRY-083` exhibits why "a slow body's acceleration is `-∇ ln N`" (`newton_inverse_square`) is a reading rather than an identity of `geodesicEq4`.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.ThreeRecordsTightened

open Physics.Gravity.TwoRulesGiveSchwarzschild (N psi C)
open Physics.Gravity.GravityTests (index_bound light_bends_twice_newton shapiro_delay newton_inverse_square)
open Mixed.Gravity.LightBendingFromTheRay (rayU0 rayDeflection bending_from_the_ray)
open Physics.Gravity.GeodesicFromTheShares (Gamma_r_tt Gamma_r_tt_eq)
open Mixed.Gravity.GeodesicWithAngles (radial_christoffel4_eq_Gamma geodesicEq4)

/-- **`CRY-086` tightened:** composes the straight-line first-order gradient integral (`4M/b`)
    of `light_bends_twice_newton` with the exact curved Fermat ray deflection (`CRY-815`). -/
theorem cry086_tightened (M b : ℝ) (hM : 0 < M) (hb_pos : 0 < b)
    (hb : 27 * M ^ 2 < b ^ 2) :
    (∫ x : ℝ, 2 * M * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3 = 4 * M / b) ∧
    (∃ Δφ : ℝ, Δφ = rayDeflection (M * rayU0 M b) ∧
      0 ≤ Δφ - 4 * M / b ∧
      (6 * M ≤ b → |Δφ - 4 * M / b| ≤ (36 * Real.pi + 16) * (M / b) ^ 2)) := by
  obtain ⟨_, _, _, hint, _⟩ := light_bends_twice_newton
  obtain ⟨Δφ, hdef, _, _, _, _, _, hrem⟩ := bending_from_the_ray M b hM hb_pos hb
  exact ⟨hint M b hb_pos, ⟨Δφ, hdef, hrem.2.1, fun h6 => (hrem.2.2.2 h6).1⟩⟩

/-- **`CRY-085` tightened for the model's own optical index `1 / C(M/√(x² + b²))`:**
    on any straight segment `[x₁, x₂]` (`x₁ ≤ x₂`) at impact parameter `M ≤ b` (`0 < b`),
    the integral of the model's exact optical index `1/C` agrees with `shapiro_delay 2 M b x₁ x₂`
    up to `4 * π * M² / b`. -/
theorem cry085_model_index_delay_bound (M b x₁ x₂ : ℝ) (hM : 0 ≤ M) (hb : 0 < b)
    (hMb : M ≤ b) (hx : x₁ ≤ x₂) :
    let idx : ℝ → ℝ := fun x => 1 / C (M / Real.sqrt (x ^ 2 + b ^ 2))
    let approx : ℝ → ℝ := fun x => 1 + 2 * M / Real.sqrt (x ^ 2 + b ^ 2)
    IntervalIntegrable idx MeasureTheory.volume x₁ x₂ →
    |(∫ x in x₁..x₂, idx x) - ((x₂ - x₁) + 2 * M * Real.log ((x₂ + Real.sqrt (x₂ ^ 2 + b ^ 2)) /
        (x₁ + Real.sqrt (x₁ ^ 2 + b ^ 2))))| ≤ 4 * Real.pi * M ^ 2 / b := by
  intro idx approx hIdxInt
  have hsh := shapiro_delay 2 M b x₁ x₂ hb
  have hsh' : ∫ x in x₁..x₂, approx x =
      (x₂ - x₁) + 2 * M * Real.log ((x₂ + Real.sqrt (x₂ ^ 2 + b ^ 2)) /
        (x₁ + Real.sqrt (x₁ ^ 2 + b ^ 2))) := by
    simpa [approx, mul_assoc] using hsh
  rw [← hsh']
  have hApprCont : Continuous approx := by
    refine continuous_const.add (continuous_const.div ?_ fun x => ?_)
    · exact ((continuous_pow 2).add continuous_const).sqrt
    · have hp : 0 < x ^ 2 + b ^ 2 := by positivity
      exact (Real.sqrt_pos.mpr hp).ne'
  have hApprInt : IntervalIntegrable approx MeasureTheory.volume x₁ x₂ :=
    hApprCont.intervalIntegrable x₁ x₂
  have hdiff_eq : (∫ x in x₁..x₂, idx x) - (∫ x in x₁..x₂, approx x) =
      ∫ x in x₁..x₂, (idx x - approx x) :=
    (intervalIntegral.integral_sub hIdxInt hApprInt).symm
  rw [hdiff_eq]
  have hInvSqCont : Continuous (fun x : ℝ => 4 * M ^ 2 / (x ^ 2 + b ^ 2)) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) fun x => by positivity
  have hInvSqInt : IntervalIntegrable (fun x => 4 * M ^ 2 / (x ^ 2 + b ^ 2))
      MeasureTheory.volume x₁ x₂ :=
    hInvSqCont.intervalIntegrable x₁ x₂
  have hpt : ∀ x ∈ Set.uIcc x₁ x₂, ‖idx x - approx x‖ ≤ 4 * M ^ 2 / (x ^ 2 + b ^ 2) := by
    intro x _
    have hpos_r : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hb_le : b ≤ Real.sqrt (x ^ 2 + b ^ 2) := by
      have hsq : b ^ 2 ≤ x ^ 2 + b ^ 2 := by linarith [sq_nonneg x]
      exact (Real.sqrt_sq hb.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hU0 : 0 ≤ M / Real.sqrt (x ^ 2 + b ^ 2) := div_nonneg hM hpos_r.le
    have hU1 : M / Real.sqrt (x ^ 2 + b ^ 2) ≤ 1 :=
      (div_le_one hpos_r).mpr (hMb.trans hb_le)
    have hbd := index_bound hU0 hU1
    have hsq : (M / Real.sqrt (x ^ 2 + b ^ 2)) ^ 2 = M ^ 2 / (x ^ 2 + b ^ 2) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
    have hbd' : |idx x - approx x| ≤ 4 * (M ^ 2 / (x ^ 2 + b ^ 2)) := by
      simpa [idx, approx, mul_div_assoc', hsq] using hbd
    simpa [Real.norm_eq_abs, mul_div_assoc'] using hbd'
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hx
    (MeasureTheory.ae_of_all _ fun t ht => hpt t (Set.mem_uIcc.mpr (Or.inl ⟨ht.1.le, ht.2⟩)))
    hInvSqInt
  have hatan : ∫ x in x₁..x₂, (4 * M ^ 2 / (x ^ 2 + b ^ 2)) =
      (4 * M ^ 2 / b) * (Real.arctan (x₂ / b) - Real.arctan (x₁ / b)) := by
    let F : ℝ → ℝ := fun x => (4 * M ^ 2 / b) * Real.arctan (x / b)
    have hF : ∀ x ∈ Set.uIcc x₁ x₂, HasDerivAt F (4 * M ^ 2 / (x ^ 2 + b ^ 2)) x := fun x _ => by
      have ha : HasDerivAt (fun t => t / b) (1 / b) x := by
        simpa [one_div] using (hasDerivAt_id x).div_const b
      have hcomp := (Real.hasDerivAt_arctan (x / b)).comp x ha
      have hmul : HasDerivAt F ((4 * M ^ 2 / b) * (1 / (1 + (x / b) ^ 2) * (1 / b))) x :=
        hcomp.const_mul (4 * M ^ 2 / b)
      convert hmul using 1
      have hb0 : b ≠ 0 := hb.ne'
      field_simp [hb0]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hInvSqInt
    simpa [F, mul_sub] using hftc
  have hbound_atan : Real.arctan (x₂ / b) - Real.arctan (x₁ / b) ≤ Real.pi := by
    have hhi := Real.arctan_lt_pi_div_two (x₂ / b)
    have hlo := Real.neg_pi_div_two_lt_arctan (x₁ / b)
    linarith
  have h4pos : 0 ≤ 4 * M ^ 2 / b := by positivity
  calc |∫ x in x₁..x₂, (idx x - approx x)|
      = ‖∫ x in x₁..x₂, (idx x - approx x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in x₁..x₂, (4 * M ^ 2 / (x ^ 2 + b ^ 2)) := h1
    _ = (4 * M ^ 2 / b) * (Real.arctan (x₂ / b) - Real.arctan (x₁ / b)) := hatan
    _ ≤ (4 * M ^ 2 / b) * Real.pi := mul_le_mul_of_nonneg_left hbound_atan h4pos
    _ = 4 * Real.pi * M ^ 2 / b := by ring

/-- **`CRY-083` tightened:** `(ln N)' = 4M / (4ρ² - M²) = M/ρ² + O(M³/ρ⁴)` (`newton_inverse_square`)
    versus the radial geodesic Christoffel acceleration at rest `Gamma_r_tt M ρ` (`geodesicEq4`):
    coordinate rest acceleration `Gamma_r_tt M ρ = 64 M ρ⁴ (2ρ - M) / (2ρ + M)⁷` differs from
    `(ln N)'` by the explicit factor `16 ρ⁴ (2ρ - M)² / (2ρ + M)⁶ = 1 - 4 M/ρ + O(M²/ρ²)`,
    while proper-time rest acceleration `Gamma_r_tt M ρ / N(M/ρ)²` carries `1 / ψ⁴`. -/
theorem cry083_accel_comparison (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) (hMρ : M ≤ ρ) :
    let dlnN := 4 * M / (4 * ρ ^ 2 - M ^ 2)
    HasDerivAt (fun r : ℝ => Real.log (N (M / r))) dlnN ρ ∧
    dlnN - M / ρ ^ 2 = M ^ 3 / (ρ ^ 2 * (4 * ρ ^ 2 - M ^ 2)) ∧
    Gamma_r_tt M ρ = 64 * M * ρ ^ 4 * (2 * ρ - M) / (2 * ρ + M) ^ 7 ∧
    Gamma_r_tt M ρ = dlnN * (16 * ρ ^ 4 * (2 * ρ - M) ^ 2 / (2 * ρ + M) ^ 6) ∧
    Gamma_r_tt M ρ / N (M / ρ) ^ 2 = dlnN / psi (M / ρ) ^ 4 := by
  have hinv := newton_inverse_square M ρ hM hMρ hρ
  have hGtt := Gamma_r_tt_eq hM hρ
  have h2rm : 2 * ρ - M ≠ 0 := by linarith
  have h2rp : 2 * ρ + M ≠ 0 := by linarith
  have h4rm : 4 * ρ ^ 2 - M ^ 2 ≠ 0 := by nlinarith
  have hN_eq : N (M / ρ) = (2 * ρ - M) / (2 * ρ + M) := by
    simp only [N, Physics.Gravity.TwoRulesGiveSchwarzschild.alpha,
      Physics.Gravity.TwoRulesGiveSchwarzschild.omega]
    field_simp [hρ.ne', h2rp]
  have hpsi_eq : psi (M / ρ) = (2 * ρ + M) / (2 * ρ) := by
    simp only [psi, Physics.Gravity.TwoRulesGiveSchwarzschild.omega]
    field_simp [hρ.ne']
  refine ⟨hinv.1, hinv.2.1, ?_, ?_, ?_⟩
  · -- Check exact form of Gamma_r_tt M ρ from Gamma_r_tt_eq
    rw [hGtt, hN_eq, hpsi_eq]
    simp only [Physics.Gravity.GeodesicFromTheShares.N_share']
    field_simp [hρ.ne', h2rp]
    ring
  · rw [hGtt, hN_eq, hpsi_eq]
    simp only [Physics.Gravity.GeodesicFromTheShares.N_share']
    rw [show (4 * ρ ^ 2 - M ^ 2 : ℝ) = (2 * ρ - M) * (2 * ρ + M) by ring]
    field_simp [hρ.ne', h2rm, h2rp]
    ring
  · rw [hGtt, hN_eq, hpsi_eq]
    simp only [Physics.Gravity.GeodesicFromTheShares.N_share']
    rw [show (4 * ρ ^ 2 - M ^ 2 : ℝ) = (2 * ρ - M) * (2 * ρ + M) by ring]
    field_simp [hρ.ne', h2rm, h2rp]

end Mixed.Gravity.ThreeRecordsTightened
