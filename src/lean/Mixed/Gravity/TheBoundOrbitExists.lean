import Mathlib
import Physics.Gravity.PerihelionFromTheShares
import Mixed.Gravity.GeodesicWithAngles
import Mixed.Gravity.PerihelionFromTheMotion

/-!
# Existence of the Bound Orbit for `geodesicEq4` (`TheBoundOrbitExists`)

**Records:** CRY-1669
**Shows:**
- Proves the main results (r3_polar_eq', Rddot_theta_identity, Rdot_sq_theta_identity, radial_geodesic_algebraic_identity, bound_orbit_exists_for_geodesic4) on the module's objects.
**Does not show:**
- Does not derive the 4D geodesic motion law itself from the discrete walk (`CRY-776`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.TheBoundOrbitExists

open Real Filter Topology Set MeasureTheory
open Physics.Gravity.TwoRulesGiveSchwarzschild (N psi psi_isotropic N_isotropic)
open Mixed.Gravity.EinsteinAtRestFromTheShares (r3 space4 dpsiShares dNShares)
open Mixed.Gravity.GeodesicWithAngles
  (normSq3 geodesicEq4 E_killing4 metricNorm4 angMom4 geodesicEq4_iff)
open Physics.Gravity.PerihelionFromTheShares
  (arealR arealR_eq N_mul_psi_sq N_share_pos psi_share_pos N_mul_psi_sq_pos
   isoRho_gt_half_M arealR_isoRho isoRho_hasDerivAt
   orbitL_sq orbitE_sq bound_orbit_denom_pos orbitL_sq_pos orbitE_sq_pos_lt_one
   binet_cubic_factor binet_theta_identity
   radDenom apsidalIntegrand apsidalAngle radDenom_bounds continuous_apsidalIntegrand
   apsidalIntegrand_ge_one uTheta RTheta rhoTheta phiTheta tauTheta tTheta
   uTheta_pos RTheta_gt_2M continuous_tauIntegrand continuous_tIntegrand
   strictMono_and_surj_of_deriv_ge phiTheta_two_pi)
open Mixed.Gravity.PerihelionFromTheMotion (perihelion_from_geodesic4)

private lemma r3_polar_eq' {x : Fin 3 → ℝ} {ρ φ : ℝ} (hρ : 0 < ρ)
    (hx0 : x 0 = ρ * Real.cos φ) (hx1 : x 1 = ρ * Real.sin φ) (hx2 : x 2 = 0) :
    r3 x = ρ := by
  unfold r3
  have hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ρ ^ 2 := by
    rw [hx0, hx1, hx2]
    calc (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 + 0 ^ 2
        = ρ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = ρ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = ρ ^ 2 := by ring
  rw [hs]
  exact Real.sqrt_sq hρ.le

private lemma Rddot_theta_identity {M p e s : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    -(orbitL_sq M p e * uTheta p e s ^ 2 * e / p) *
      (Real.cos s * radDenom M p e s - (M * e / p) * Real.sin s ^ 2) =
      uTheta p e s ^ 2 * (-M + orbitL_sq M p e * uTheta p e s -
        3 * M * orbitL_sq M p e * uTheta p e s ^ 2) := by
  have hp_pos : 0 < p := by nlinarith
  have hden := bound_orbit_denom_pos hM he0 he1 hp
  have hden_eq : 1 - M * (3 + e ^ 2) / p = (p - M * (3 + e ^ 2)) / p := by
    field_simp [hp_pos.ne']
  have hpm_pos : 0 < p - M * (3 + e ^ 2) := by
    have : 0 < (p - M * (3 + e ^ 2)) / p := hden_eq ▸ hden
    exact (div_pos_iff_of_pos_right hp_pos).1 this
  have hsin2 : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
  unfold orbitL_sq uTheta radDenom
  rw [hden_eq, hsin2]
  field_simp [hp_pos.ne', hpm_pos.ne']
  ring

private lemma Rdot_sq_theta_identity {M p e s : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    let L2 := orbitL_sq M p e
    let E2 := orbitE_sq M p e
    let u := uTheta p e s
    let rad := radDenom M p e s
    (L2 * (e / p) ^ 2 * Real.sin s ^ 2 * rad) =
      E2 - (1 - 2 * M * u) * (1 + L2 * u ^ 2) := by
  have hp_pos : 0 < p := by nlinarith
  have hLsq_pos := orbitL_sq_pos hM he0 he1 hp
  have hbin := binet_theta_identity (M := M) (p := p) (e := e) (θ := s) hM hp_pos.ne'
  have hcub := binet_cubic_factor hM he0 he1 hp (u := uTheta p e s)
  dsimp only
  have h1 : (e * Real.sin s / p) ^ 2 * radDenom M p e s =
      2 * M * uTheta p e s ^ 3 - uTheta p e s ^ 2 +
        (2 * M / orbitL_sq M p e) * uTheta p e s + (orbitE_sq M p e - 1) / orbitL_sq M p e := by
    rw [hcub]
    unfold radDenom uTheta at *
    exact hbin.symm
  have h2 : orbitL_sq M p e * (e / p) ^ 2 * Real.sin s ^ 2 * radDenom M p e s =
      orbitL_sq M p e * ((e * Real.sin s / p) ^ 2 * radDenom M p e s) := by ring
  rw [h2, h1]
  field_simp [hLsq_pos.ne']
  ring

private lemma radial_geodesic_algebraic_identity (M L E ρ Rdot Rddot : ℝ)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hhor : M < 2 * ρ)
    (hRdot : Rdot ^ 2 = E ^ 2 - N (M / ρ) ^ 2 * (1 + L ^ 2 / arealR M ρ ^ 2))
    (hRddot : Rddot = -M / arealR M ρ ^ 2 + L ^ 2 / arealR M ρ ^ 3 -
      3 * M * L ^ 2 / arealR M ρ ^ 4) :
    let psiVal := psi (M / ρ)
    let NVal := N (M / ρ)
    let J := NVal * psiVal ^ 2
    let rhodot := Rdot / J
    let rhoddot := (Rddot * J - (M ^ 2 / (2 * ρ ^ 3)) * rhodot ^ 2 * J) / J ^ 2
    let tdot := E / NVal ^ 2
    let phidot := L / arealR M ρ ^ 2
    let dNdr := 4 * M / (2 * ρ + M) ^ 2
    let dpsidr := -M / (2 * ρ ^ 2)
    rhoddot - ρ * phidot ^ 2 + (NVal * dNdr / psiVal ^ 4) * tdot ^ 2 +
      (2 * dpsidr / psiVal) * rhodot ^ 2 -
      (2 * dpsidr / psiVal) * (ρ ^ 2 * phidot ^ 2) = 0 := by
  have hU : -2 < M / ρ := by
    have : 0 ≤ M / ρ := by positivity
    linarith
  have hNpos : 0 < N (M / ρ) := N_share_pos hM hρ hhor
  have hψpos : 0 < psi (M / ρ) := psi_share_pos hM hρ
  have hJpos : 0 < N (M / ρ) * psi (M / ρ) ^ 2 := N_mul_psi_sq_pos M ρ hM hρ hhor
  have h2rm : 2 * ρ - M ≠ 0 := by linarith
  have h2rp : 2 * ρ + M ≠ 0 := by positivity
  have hNeq : N (M / ρ) = (2 * ρ - M) / (2 * ρ + M) := by
    rw [N_isotropic M ρ hU]; field_simp [hρ.ne', h2rp]
  have hψeq : psi (M / ρ) = (2 * ρ + M) / (2 * ρ) := by
    rw [psi_isotropic]; field_simp [hρ.ne']
  have hReq : arealR M ρ = (2 * ρ + M) ^ 2 / (4 * ρ) := arealR_eq M ρ hρ.ne'
  have hRpos : 0 < arealR M ρ := by rw [hReq]; positivity
  dsimp only
  rw [hRddot]
  have hJne : N (M / ρ) * psi (M / ρ) ^ 2 ≠ 0 := hJpos.ne'
  have hEsq : E ^ 2 = Rdot ^ 2 + N (M / ρ) ^ 2 * (1 + L ^ 2 / arealR M ρ ^ 2) := by linarith [hRdot]
  -- Eliminate E^2 linearly using hEsq, then clear denominators and ring!
  have hrew : (E / N (M / ρ) ^ 2) ^ 2 = E ^ 2 / N (M / ρ) ^ 4 := by ring
  rw [show (N (M / ρ) * (4 * M / (2 * ρ + M) ^ 2) / psi (M / ρ) ^ 4) *
      (E / N (M / ρ) ^ 2) ^ 2 =
      (N (M / ρ) * (4 * M / (2 * ρ + M) ^ 2) / psi (M / ρ) ^ 4) *
      (E ^ 2 / N (M / ρ) ^ 4) by rw [hrew]]
  rw [hEsq, hNeq, hψeq, hReq]
  field_simp [hρ.ne', h2rm, h2rp]
  ring

/-- **Global `C²` bound-orbit existence for `geodesicEq4` (`B68`):**
    for all `0 < M`, `0 ≤ e < 1`, `(6 + 2e) M < p`, there exists a global `C²` equatorial solution
    `(X, X', X'')` of the 4D geodesic equations `geodesicEq4 M` of `gShares4 M` with unit timelike
    norm `-1`, conserved energy `√(orbitE_sq M p e)` and angular momentum `√(orbitL_sq M p e)`,
    polar coordinates `(ρ, φ)` strictly outside `M/2`, monotone descent from apoapsis `p/(1-e)`
    to periapsis `p/(1+e)` on `[0, τ₁]`, full return at `τ₂` with `φ τ₂ - φ 0 = apsidalAngle M p e`,
    and exact perihelion advance `Δφ = 6π M / p + O((M/p)²)` from `perihelion_from_geodesic4`. -/
theorem bound_orbit_exists_for_geodesic4 {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e)
    (he1 : e < 1) (hp : (6 + 2 * e) * M < p) :
    let L := Real.sqrt (orbitL_sq M p e)
    let E := Real.sqrt (orbitE_sq M p e)
    ∃ X X' X'' : ℝ → Fin 4 → ℝ, ∃ ρ φ : ℝ → ℝ, ∃ τ₁ τ₂ : ℝ,
      0 < τ₁ ∧ τ₁ < τ₂ ∧
      (∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
        HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) ∧
      (∀ τ κ, geodesicEq4 M X X' X'' τ κ) ∧
      (∀ τ, M < 2 * r3 (space4 (X τ))) ∧
      metricNorm4 M (X 0) (X' 0) = -1 ∧
      E_killing4 M X X' 0 = E ∧
      angMom4 M (X 0) (X' 0) 0 1 = L ∧
      (∀ τ, X τ 3 = 0 ∧ X' τ 3 = 0) ∧
      (∀ τ, 0 < ρ τ ∧ X τ 1 = ρ τ * Real.cos (φ τ) ∧ X τ 2 = ρ τ * Real.sin (φ τ) ∧
        DifferentiableAt ℝ ρ τ ∧ DifferentiableAt ℝ φ τ) ∧
      arealR M (ρ 0) = p / (1 - e) ∧
      arealR M (ρ τ₁) = p / (1 + e) ∧
      arealR M (ρ τ₂) = p / (1 - e) ∧
      (0 < e → ∀ τ ∈ Ioo 0 τ₁,
        p / (1 + e) < arealR M (ρ τ) ∧ arealR M (ρ τ) < p / (1 - e)) ∧
      (0 < e → ∀ τ ∈ Ioo 0 τ₁, deriv (fun s => arealR M (ρ s)) τ < 0) ∧
      φ τ₂ - φ 0 = apsidalAngle M p e ∧
      (∃ Δφ : ℝ, Δφ = apsidalAngle M p e - 2 * Real.pi ∧
        (0 < e → φ τ₁ - φ 0 = (Δφ + 2 * Real.pi) / 2) ∧
        0 ≤ Δφ - 6 * Real.pi * M / p ∧
        |Δφ - 6 * Real.pi * M / p| ≤
          (128 * Real.pi / Real.sqrt (1 - 2 * (3 + e) * M / p)) * (M / p) ^ 2 ∧
        (9 * M ≤ p → |Δφ - 6 * Real.pi * M / p| ≤ 384 * Real.pi * (M / p) ^ 2)) := by
  set L := Real.sqrt (orbitL_sq M p e)
  set E := Real.sqrt (orbitE_sq M p e)
  have hp_pos : 0 < p := by nlinarith
  have hLsq_pos : 0 < orbitL_sq M p e := orbitL_sq_pos hM he0 he1 hp
  have hL_pos : 0 < L := Real.sqrt_pos.2 hLsq_pos
  have hL_sq : L ^ 2 = orbitL_sq M p e := Real.sq_sqrt hLsq_pos.le
  have hEsq_pos : 0 < orbitE_sq M p e := (orbitE_sq_pos_lt_one hM he0 he1 hp).1
  have hE_pos : 0 < E := Real.sqrt_pos.2 hEsq_pos
  have hE_sq : E ^ 2 = orbitE_sq M p e := Real.sq_sqrt hEsq_pos.le
  have hcont_phi := continuous_apsidalIntegrand hM he0 he1 hp
  have hcont_tau := continuous_tauIntegrand hM he0 he1 hp
  have hcont_t := continuous_tIntegrand hM he0 he1 hp
  have hphi_der : ∀ θ, HasDerivAt (phiTheta M p e) (apsidalIntegrand M p e θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hcont_phi.intervalIntegrable 0 θ)
      (hcont_phi.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont_phi.continuousAt
  have htau_der : ∀ θ, HasDerivAt (tauTheta M p e)
      (apsidalIntegrand M p e θ / (L * uTheta p e θ ^ 2)) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hcont_tau.intervalIntegrable 0 θ)
      (hcont_tau.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont_tau.continuousAt
  have ht_der : ∀ θ, HasDerivAt (tTheta M p e)
      (E * apsidalIntegrand M p e θ /
        (N (M / rhoTheta M p e θ) ^ 2 * L * uTheta p e θ ^ 2)) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hcont_t.intervalIntegrable 0 θ)
      (hcont_t.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont_t.continuousAt
  set cτ : ℝ := p ^ 2 / (L * (1 + e) ^ 2)
  have hcτ_pos : 0 < cτ := by positivity
  have htau_lb : ∀ θ, cτ ≤ apsidalIntegrand M p e θ / (L * uTheta p e θ ^ 2) := fun θ => by
    have ha := apsidalIntegrand_ge_one hM he0 he1 hp θ
    have hu := uTheta_pos hp_pos he0 he1 θ
    have hLuu : L * uTheta p e θ ^ 2 ≤ L * ((1 + e) / p) ^ 2 := by
      have : uTheta p e θ ^ 2 ≤ ((1 + e) / p) ^ 2 := by nlinarith [hu.2.1, hu.2.2]
      exact mul_le_mul_of_nonneg_left this hL_pos.le
    have hLuu_pos : 0 < L * uTheta p e θ ^ 2 := mul_pos hL_pos (sq_pos_of_pos hu.2.2)
    calc cτ = 1 / (L * ((1 + e) / p) ^ 2) := by
            dsimp only [cτ]; field_simp [hp_pos.ne', hL_pos.ne']
      _ ≤ 1 / (L * uTheta p e θ ^ 2) := one_div_le_one_div_of_le hLuu_pos hLuu
      _ ≤ apsidalIntegrand M p e θ / (L * uTheta p e θ ^ 2) :=
            div_le_div_of_nonneg_right ha hLuu_pos.le
  have htau_ms := strictMono_and_surj_of_deriv_ge hcτ_pos htau_der htau_lb
  let e_tau : ℝ ≃o ℝ := htau_ms.1.orderIsoOfSurjective (tauTheta M p e) htau_ms.2
  let θ_of_τ : ℝ → ℝ := e_tau.symm
  have hθτ_cont : Continuous θ_of_τ := e_tau.symm.continuous
  have hθτ_inv : ∀ τ, tauTheta M p e (θ_of_τ τ) = τ := fun τ => e_tau.apply_symm_apply τ
  have hθτ_left : ∀ θ, θ_of_τ (tauTheta M p e θ) = θ := fun θ => e_tau.symm_apply_apply θ
  have hθτ_der : ∀ τ, HasDerivAt θ_of_τ
      (L * uTheta p e (θ_of_τ τ) ^ 2 * Real.sqrt (radDenom M p e (θ_of_τ τ))) τ := fun τ => by
    set s := θ_of_τ τ
    have hb := radDenom_bounds hM he0 he1 hp s
    have hsr_pos : 0 < Real.sqrt (radDenom M p e s) := Real.sqrt_pos.2 hb.2.2.1
    have hu_pos : 0 < uTheta p e s := (uTheta_pos hp_pos he0 he1 s).2.2
    have hne : apsidalIntegrand M p e s / (L * uTheta p e s ^ 2) ≠ 0 := by
      have ha : 0 < apsidalIntegrand M p e s :=
        lt_of_lt_of_le zero_lt_one (apsidalIntegrand_ge_one hM he0 he1 hp s)
      positivity
    have hinv := (htau_der s).of_local_left_inverse hθτ_cont.continuousAt hne
      (Eventually.of_forall hθτ_inv)
    refine hinv.congr_deriv ?_
    unfold apsidalIntegrand
    field_simp [hsr_pos.ne', hL_pos.ne', hu_pos.ne']
  -- Trajectory and closed-form first and second derivatives
  let t : ℝ → ℝ := fun τ => tTheta M p e (θ_of_τ τ)
  let ρ : ℝ → ℝ := fun τ => rhoTheta M p e (θ_of_τ τ)
  let φ : ℝ → ℝ := fun τ => phiTheta M p e (θ_of_τ τ)
  let t' : ℝ → ℝ := fun τ => E / N (M / ρ τ) ^ 2
  let φ' : ℝ → ℝ := fun τ => L * uTheta p e (θ_of_τ τ) ^ 2
  let R' : ℝ → ℝ := fun τ => -(L * e / p) * Real.sin (θ_of_τ τ) * Real.sqrt (radDenom M p e (θ_of_τ τ))
  let ρ' : ℝ → ℝ := fun τ => R' τ / (N (M / ρ τ) * psi (M / ρ τ) ^ 2)
  let R'' : ℝ → ℝ := fun τ =>
    uTheta p e (θ_of_τ τ) ^ 2 * (-M + L ^ 2 * uTheta p e (θ_of_τ τ) -
      3 * M * L ^ 2 * uTheta p e (θ_of_τ τ) ^ 2)
  let ρ'' : ℝ → ℝ := fun τ =>
    (R'' τ * (N (M / ρ τ) * psi (M / ρ τ) ^ 2) -
      R' τ * (M ^ 2 / (2 * ρ τ ^ 3) * ρ' τ)) /
      (N (M / ρ τ) * psi (M / ρ τ) ^ 2) ^ 2
  let t'' : ℝ → ℝ := fun τ =>
    -2 * ((4 * M / (2 * ρ τ + M) ^ 2) * ρ' τ) / N (M / ρ τ) * t' τ
  let φ'' : ℝ → ℝ := fun τ =>
    -(2 / ρ τ + 4 * (-M / (2 * ρ τ ^ 2)) / psi (M / ρ τ)) * ρ' τ * φ' τ
  let X : ℝ → Fin 4 → ℝ := fun τ => ![t τ, ρ τ * Real.cos (φ τ), ρ τ * Real.sin (φ τ), 0]
  let X' : ℝ → Fin 4 → ℝ := fun τ =>
    ![t' τ,
      ρ' τ * Real.cos (φ τ) - ρ τ * Real.sin (φ τ) * φ' τ,
      ρ' τ * Real.sin (φ τ) + ρ τ * Real.cos (φ τ) * φ' τ,
      0]
  let X'' : ℝ → Fin 4 → ℝ := fun τ =>
    ![t'' τ,
      (ρ'' τ - ρ τ * φ' τ ^ 2) * Real.cos (φ τ) - (ρ τ * φ'' τ + 2 * ρ' τ * φ' τ) * Real.sin (φ τ),
      (ρ'' τ - ρ τ * φ' τ ^ 2) * Real.sin (φ τ) + (ρ τ * φ'' τ + 2 * ρ' τ * φ' τ) * Real.cos (φ τ),
      0]
  have hρ_gt : ∀ τ, M / 2 < ρ τ := fun τ =>
    isoRho_gt_half_M hM (RTheta_gt_2M hM he0 he1 hp (θ_of_τ τ))
  have hρ_pos : ∀ τ, 0 < ρ τ := fun τ => by linarith [hρ_gt τ]
  have hhor : ∀ τ, M < 2 * ρ τ := fun τ => by linarith [hρ_gt τ]
  have hR_eq : ∀ τ, arealR M (ρ τ) = RTheta p e (θ_of_τ τ) := fun τ =>
    arealR_isoRho hM (RTheta_gt_2M hM he0 he1 hp (θ_of_τ τ))
  have ht_comp : ∀ τ, HasDerivAt t (t' τ) τ := fun τ => by
    have hN_pos := N_share_pos hM.le (hρ_pos τ) (hhor τ)
    have hu_pos := (uTheta_pos hp_pos he0 he1 (θ_of_τ τ)).2.2
    have hsr_pos := Real.sqrt_pos.2 (radDenom_bounds hM he0 he1 hp (θ_of_τ τ)).2.2.1
    have hc := (ht_der (θ_of_τ τ)).comp τ (hθτ_der τ)
    refine hc.congr_deriv ?_
    dsimp only [t', ρ, apsidalIntegrand]
    field_simp [hN_pos.ne', hL_pos.ne', hu_pos.ne', hsr_pos.ne']
  have hφ_comp : ∀ τ, HasDerivAt φ (φ' τ) τ := fun τ => by
    have hsr_pos := Real.sqrt_pos.2 (radDenom_bounds hM he0 he1 hp (θ_of_τ τ)).2.2.1
    have hc := (hphi_der (θ_of_τ τ)).comp τ (hθτ_der τ)
    refine hc.congr_deriv ?_
    dsimp only [φ', apsidalIntegrand]
    field_simp [hsr_pos.ne']
  have hρ_comp : ∀ τ, HasDerivAt ρ (ρ' τ) τ := fun τ => by
    set s := θ_of_τ τ
    have hR2M : 2 * M < RTheta p e s := RTheta_gt_2M hM he0 he1 hp s
    have hu_pos := (uTheta_pos hp_pos he0 he1 s).2.2
    have hN_pos := N_share_pos hM.le (hρ_pos τ) (hhor τ)
    have hψ_pos := psi_share_pos hM.le (hρ_pos τ)
    have hu_s_der : HasDerivAt (uTheta p e) (e * Real.sin s / p) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).sub ((Real.hasDerivAt_cos s).const_mul e)
      exact (h1.div_const p).congr_deriv (by ring)
    have hR_s_der : HasDerivAt (RTheta p e) (-(e * Real.sin s / p) / uTheta p e s ^ 2) s :=
      ((hasDerivAt_const s (1 : ℝ)).div hu_s_der hu_pos.ne').congr_deriv (by ring)
    have hρ_s_der : HasDerivAt (rhoTheta M p e)
        ((1 / (N (M / ρ τ) * psi (M / ρ τ) ^ 2)) * (-(e * Real.sin s / p) / uTheta p e s ^ 2)) s :=
      (isoRho_hasDerivAt hM hR2M).comp s hR_s_der
    have hc := hρ_s_der.comp τ (hθτ_der τ)
    refine hc.congr_deriv ?_
    dsimp only [ρ', R']
    field_simp [hN_pos.ne', hψ_pos.ne', hu_pos.ne']
    ring
  have hR'_der : ∀ τ, HasDerivAt R' (R'' τ) τ := fun τ => by
    have hrad_pos : 0 < radDenom M p e (θ_of_τ τ) :=
      (radDenom_bounds hM he0 he1 hp (θ_of_τ τ)).2.2.1
    have hsr_pos : 0 < Real.sqrt (radDenom M p e (θ_of_τ τ)) := Real.sqrt_pos.2 hrad_pos
    have hsin_der : HasDerivAt (fun τ => Real.sin (θ_of_τ τ))
        (Real.cos (θ_of_τ τ) * (L * uTheta p e (θ_of_τ τ) ^ 2 *
          Real.sqrt (radDenom M p e (θ_of_τ τ)))) τ :=
      (Real.hasDerivAt_sin (θ_of_τ τ)).comp τ (hθτ_der τ)
    have hrad_s_der : HasDerivAt (radDenom M p e)
        (-(2 * M * e * Real.sin (θ_of_τ τ) / p)) (θ_of_τ τ) := by
      unfold radDenom
      have hcos : HasDerivAt (fun x => 3 - e * Real.cos x) (e * Real.sin (θ_of_τ τ)) (θ_of_τ τ) :=
        ((hasDerivAt_const (θ_of_τ τ) (3 : ℝ)).sub
          ((Real.hasDerivAt_cos (θ_of_τ τ)).const_mul e)).congr_deriv (by ring)
      have hc := hcos.const_mul (2 * M / p)
      have hsub := (hasDerivAt_const (θ_of_τ τ) (1 : ℝ)).sub hc
      exact hsub.congr_deriv (by ring)
    have hsr_der : HasDerivAt (fun τ => Real.sqrt (radDenom M p e (θ_of_τ τ)))
        ((-(2 * M * e * Real.sin (θ_of_τ τ) / p) / (2 * Real.sqrt (radDenom M p e (θ_of_τ τ)))) *
          (L * uTheta p e (θ_of_τ τ) ^ 2 * Real.sqrt (radDenom M p e (θ_of_τ τ)))) τ :=
      (hrad_s_der.sqrt hrad_pos.ne').comp τ (hθτ_der τ)
    have hprod := (hsin_der.const_mul (-(L * e / p))).mul hsr_der
    refine hprod.congr_deriv ?_
    set s := θ_of_τ τ
    have hid := Rddot_theta_identity (M := M) (p := p) (e := e) (s := s) hM he0 he1 hp
    rw [← hL_sq] at hid
    have hLHS : -(L * e / p) *
        (Real.cos s * (L * uTheta p e s ^ 2 * Real.sqrt (radDenom M p e s))) *
        Real.sqrt (radDenom M p e s) +
      -(L * e / p) * Real.sin s *
        (-(2 * M * e * Real.sin s / p) / (2 * Real.sqrt (radDenom M p e s)) *
          (L * uTheta p e s ^ 2 * Real.sqrt (radDenom M p e s))) =
        -(L ^ 2 * uTheta p e s ^ 2 * e / p) *
          (Real.cos s * radDenom M p e s - (M * e / p) * Real.sin s ^ 2) := by
      have hsq : Real.sqrt (radDenom M p e s) ^ 2 = radDenom M p e s :=
        Real.sq_sqrt hrad_pos.le
      field_simp [hsr_pos.ne']
      rw [hsq]
      ring
    change -(L * e / p) *
        (Real.cos s * (L * uTheta p e s ^ 2 * Real.sqrt (radDenom M p e s))) *
        Real.sqrt (radDenom M p e s) +
      -(L * e / p) * Real.sin s *
        (-(2 * M * e * Real.sin s / p) / (2 * Real.sqrt (radDenom M p e s)) *
          (L * uTheta p e s ^ 2 * Real.sqrt (radDenom M p e s))) = R'' τ
    rw [hLHS]
    exact hid
  have hJ_der : ∀ τ, HasDerivAt (fun s => N (M / ρ s) * psi (M / ρ s) ^ 2)
      (M ^ 2 / (2 * ρ τ ^ 3) * ρ' τ) τ := fun τ => by
    have hev : (fun s => N (M / ρ s) * psi (M / ρ s) ^ 2) =
        fun s => 1 - M ^ 2 / (4 * ρ s ^ 2) := by
      ext s; exact N_mul_psi_sq M (ρ s) hM.le (hρ_pos s)
    rw [hev]
    have hden_der : HasDerivAt (fun s => 4 * ρ s ^ 2) (8 * ρ τ * ρ' τ) τ := by
      have hsq := (hρ_comp τ).pow 2
      exact (hsq.const_mul 4).congr_deriv (by ring)
    have hfrac := (hasDerivAt_const τ (M ^ 2)).div hden_der (by positivity [hρ_pos τ])
    refine ((hasDerivAt_const τ (1 : ℝ)).sub hfrac).congr_deriv ?_
    field_simp [(hρ_pos τ).ne']
    ring
  have hρ'_der : ∀ τ, HasDerivAt ρ' (ρ'' τ) τ := fun τ => by
    have hJpos := N_mul_psi_sq_pos M (ρ τ) hM.le (hρ_pos τ) (hhor τ)
    exact (hR'_der τ).div (hJ_der τ) hJpos.ne'
  have hN_der : ∀ τ, HasDerivAt (fun s => N (M / ρ s))
      ((4 * M / (2 * ρ τ + M) ^ 2) * ρ' τ) τ := fun τ => by
    have hev : (fun s => N (M / ρ s)) = fun s => (2 * ρ s - M) / (2 * ρ s + M) := by
      ext s
      have hU : -2 < M / ρ s := by
        have : 0 ≤ M / ρ s := div_nonneg hM.le (hρ_pos s).le
        linarith
      rw [N_isotropic M (ρ s) hU]
      have h2rp : 2 * ρ s + M ≠ 0 := by positivity [hρ_pos s]
      field_simp [(hρ_pos s).ne', h2rp]
    rw [hev]
    have hnum : HasDerivAt (fun s => 2 * ρ s - M) (2 * ρ' τ) τ := by
      simpa using ((hρ_comp τ).const_mul 2).sub_const M
    have hden : HasDerivAt (fun s => 2 * ρ s + M) (2 * ρ' τ) τ := by
      simpa using ((hρ_comp τ).const_mul 2).add_const M
    have hd := hnum.div hden (by positivity [hρ_pos τ])
    refine hd.congr_deriv ?_
    have h2rp : 2 * ρ τ + M ≠ 0 := by positivity [hρ_pos τ]
    field_simp [h2rp]
    ring
  have ht'_der : ∀ τ, HasDerivAt t' (t'' τ) τ := fun τ => by
    have hNpos := N_share_pos hM.le (hρ_pos τ) (hhor τ)
    have h2rp : 2 * ρ τ + M ≠ 0 := by positivity [hρ_pos τ]
    have hd := (hasDerivAt_const τ E).div ((hN_der τ).pow 2) (pow_ne_zero 2 hNpos.ne')
    refine hd.congr_deriv ?_
    dsimp only [t'', t']
    simp only [Pi.pow_apply]
    field_simp [hNpos.ne', h2rp]
    ring
  have hψ_der : ∀ τ, HasDerivAt (fun s => psi (M / ρ s))
      ((-M / (2 * ρ τ ^ 2)) * ρ' τ) τ := fun τ => by
    have hev : (fun s => psi (M / ρ s)) = fun s => 1 + M / (2 * ρ s) := by
      ext s; exact psi_isotropic M (ρ s)
    rw [hev]
    have hden : HasDerivAt (fun s => 2 * ρ s) (2 * ρ' τ) τ :=
      ((hρ_comp τ).const_mul 2).congr_deriv (by ring)
    have hfrac := (hasDerivAt_const τ M).div hden (by positivity [hρ_pos τ])
    refine ((hasDerivAt_const τ (1 : ℝ)).add hfrac).congr_deriv ?_
    field_simp [(hρ_pos τ).ne']
    ring
  have hφ'_der : ∀ τ, HasDerivAt φ' (φ'' τ) τ := fun τ => by
    have hev : φ' = fun s => L / (ρ s ^ 2 * psi (M / ρ s) ^ 4) := by
      ext s
      have hRsq : ρ s ^ 2 * psi (M / ρ s) ^ 4 = arealR M (ρ s) ^ 2 := by unfold arealR; ring
      rw [hRsq, hR_eq s]
      unfold φ' RTheta
      have hu_pos := (uTheta_pos hp_pos he0 he1 (θ_of_τ s)).2.2
      field_simp [hu_pos.ne']
    rw [hev]
    have hψpos := psi_share_pos hM.le (hρ_pos τ)
    have hden_pos : 0 < ρ τ ^ 2 * psi (M / ρ τ) ^ 4 := by positivity [hρ_pos τ, hψpos]
    have hden_der : HasDerivAt (fun s => ρ s ^ 2 * psi (M / ρ s) ^ 4)
        ((2 * ρ τ * ρ' τ) * psi (M / ρ τ) ^ 4 +
          ρ τ ^ 2 * (4 * psi (M / ρ τ) ^ 3 * ((-M / (2 * ρ τ ^ 2)) * ρ' τ))) τ :=
      (((hρ_comp τ).pow 2).mul ((hψ_der τ).pow 4)).congr_deriv
        (by simp only [Pi.pow_apply]; field_simp [(hρ_pos τ).ne']; ring)
    have hd := (hasDerivAt_const τ L).div hden_der hden_pos.ne'
    refine hd.congr_deriv ?_
    have hφeq : φ' τ = L / (ρ τ ^ 2 * psi (M / ρ τ) ^ 4) := congrFun hev τ
    dsimp only [φ'']
    rw [hφeq]
    field_simp [(hρ_pos τ).ne', hψpos.ne']
    ring
  -- Check derivatives of X and X'
  have hder : ∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ := by
    intro τ μ
    have hcos_der : HasDerivAt (fun s => Real.cos (φ s)) (-Real.sin (φ τ) * φ' τ) τ :=
      (Real.hasDerivAt_cos (φ τ)).comp τ (hφ_comp τ)
    have hsin_der : HasDerivAt (fun s => Real.sin (φ s)) (Real.cos (φ τ) * φ' τ) τ :=
      (Real.hasDerivAt_sin (φ τ)).comp τ (hφ_comp τ)
    have hx1_der : HasDerivAt (fun s => ρ s * Real.cos (φ s))
        (ρ' τ * Real.cos (φ τ) - ρ τ * Real.sin (φ τ) * φ' τ) τ :=
      ((hρ_comp τ).mul hcos_der).congr_deriv (by ring)
    have hx2_der : HasDerivAt (fun s => ρ s * Real.sin (φ s))
        (ρ' τ * Real.sin (φ τ) + ρ τ * Real.cos (φ τ) * φ' τ) τ :=
      ((hρ_comp τ).mul hsin_der).congr_deriv (by ring)
    have hx1'_der : HasDerivAt (fun s => ρ' s * Real.cos (φ s) - ρ s * Real.sin (φ s) * φ' s)
        ((ρ'' τ - ρ τ * φ' τ ^ 2) * Real.cos (φ τ) -
          (ρ τ * φ'' τ + 2 * ρ' τ * φ' τ) * Real.sin (φ τ)) τ := by
      have hA := (hρ'_der τ).mul hcos_der
      have hB := ((hρ_comp τ).mul hsin_der).mul (hφ'_der τ)
      exact (hA.sub hB).congr_deriv (by simp only [Pi.mul_apply]; ring)
    have hx2'_der : HasDerivAt (fun s => ρ' s * Real.sin (φ s) + ρ s * Real.cos (φ s) * φ' s)
        ((ρ'' τ - ρ τ * φ' τ ^ 2) * Real.sin (φ τ) +
          (ρ τ * φ'' τ + 2 * ρ' τ * φ' τ) * Real.cos (φ τ)) τ := by
      have hA := (hρ'_der τ).mul hsin_der
      have hB := ((hρ_comp τ).mul hcos_der).mul (hφ'_der τ)
      exact (hA.add hB).congr_deriv (by simp only [Pi.mul_apply]; ring)
    fin_cases μ
    · exact ⟨ht_comp τ, ht'_der τ⟩
    · exact ⟨hx1_der, hx1'_der⟩
    · exact ⟨hx2_der, hx2'_der⟩
    · exact ⟨hasDerivAt_const τ (0 : ℝ), hasDerivAt_const τ (0 : ℝ)⟩
  -- Check r3 (space4 (X τ)) = ρ τ
  have hr3_eq : ∀ τ, r3 (space4 (X τ)) = ρ τ := fun τ =>
    r3_polar_eq' (hρ_pos τ) rfl rfl rfl
  have hMr : ∀ τ, M < 2 * r3 (space4 (X τ)) := fun τ => by
    rw [hr3_eq τ]; exact hhor τ
  -- Check geodesicEq4
  have hgeo : ∀ τ κ, geodesicEq4 M X X' X'' τ κ := by
    intro τ
    suffices ∀ κ, geodesicEq4 M X X' X'' τ κ from fun κ => this κ
    rw [geodesicEq4_iff hM.le (hMr τ)]
    have hψpos := psi_share_pos hM.le (hρ_pos τ)
    have hNpos := N_share_pos hM.le (hρ_pos τ) (hhor τ)
    have h2rp : 2 * ρ τ + M ≠ 0 := by positivity [hρ_pos τ]
    have hdpsi0 : dpsiShares M (space4 (X τ)) 0 = (-M / (2 * ρ τ ^ 2)) * Real.cos (φ τ) := by
      unfold dpsiShares; rw [hr3_eq τ]
      change -(M * (ρ τ * Real.cos (φ τ))) / (2 * ρ τ ^ 3) = _
      field_simp [(hρ_pos τ).ne']
    have hdpsi1 : dpsiShares M (space4 (X τ)) 1 = (-M / (2 * ρ τ ^ 2)) * Real.sin (φ τ) := by
      unfold dpsiShares; rw [hr3_eq τ]
      change -(M * (ρ τ * Real.sin (φ τ))) / (2 * ρ τ ^ 3) = _
      field_simp [(hρ_pos τ).ne']
    have hdpsi2 : dpsiShares M (space4 (X τ)) 2 = 0 := by
      unfold dpsiShares
      change -(M * (0 : ℝ)) / (2 * r3 (space4 (X τ)) ^ 3) = 0; ring
    have hdN0 : dNShares M (space4 (X τ)) 0 = (4 * M / (2 * ρ τ + M) ^ 2) * Real.cos (φ τ) := by
      unfold dNShares; rw [hr3_eq τ, hdpsi0, psi_isotropic]
      field_simp [(hρ_pos τ).ne', h2rp]; ring
    have hdN1 : dNShares M (space4 (X τ)) 1 = (4 * M / (2 * ρ τ + M) ^ 2) * Real.sin (φ τ) := by
      unfold dNShares; rw [hr3_eq τ, hdpsi1, psi_isotropic]
      field_simp [(hρ_pos τ).ne', h2rp]; ring
    have hdN2 : dNShares M (space4 (X τ)) 2 = 0 := by
      unfold dNShares; rw [hdpsi2]; ring
    have htrig : Real.cos (φ τ) ^ 2 + Real.sin (φ τ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ τ)
    have hsumN : (∑ i : Fin 3, dNShares M (space4 (X τ)) i * X' τ i.succ) =
        (4 * M / (2 * ρ τ + M) ^ 2) * ρ' τ := by
      rw [Fin.sum_univ_three]
      change dNShares M (space4 (X τ)) 0 * X' τ 1 + dNShares M (space4 (X τ)) 1 * X' τ 2 +
        dNShares M (space4 (X τ)) 2 * X' τ 3 = _
      rw [hdN0, hdN1, hdN2]
      change _ * (ρ' τ * Real.cos (φ τ) - ρ τ * Real.sin (φ τ) * φ' τ) +
        _ * (ρ' τ * Real.sin (φ τ) + ρ τ * Real.cos (φ τ) * φ' τ) + 0 * 0 = _
      linear_combination ((4 * M / (2 * ρ τ + M) ^ 2) * ρ' τ) * htrig
    have hsumψ : (∑ i : Fin 3, dpsiShares M (space4 (X τ)) i * X' τ i.succ) =
        (-M / (2 * ρ τ ^ 2)) * ρ' τ := by
      rw [Fin.sum_univ_three]
      change dpsiShares M (space4 (X τ)) 0 * X' τ 1 + dpsiShares M (space4 (X τ)) 1 * X' τ 2 +
        dpsiShares M (space4 (X τ)) 2 * X' τ 3 = _
      rw [hdpsi0, hdpsi1, hdpsi2]
      change _ * (ρ' τ * Real.cos (φ τ) - ρ τ * Real.sin (φ τ) * φ' τ) +
        _ * (ρ' τ * Real.sin (φ τ) + ρ τ * Real.cos (φ τ) * φ' τ) + 0 * 0 = _
      linear_combination ((-M / (2 * ρ τ ^ 2)) * ρ' τ) * htrig
    have hnsq : normSq3 (space4 (X' τ)) = ρ' τ ^ 2 + ρ τ ^ 2 * φ' τ ^ 2 := by
      unfold normSq3 space4
      change X' τ 1 ^ 2 + X' τ 2 ^ 2 + X' τ 3 ^ 2 = _
      change (ρ' τ * Real.cos (φ τ) - ρ τ * Real.sin (φ τ) * φ' τ) ^ 2 +
        (ρ' τ * Real.sin (φ τ) + ρ τ * Real.cos (φ τ) * φ' τ) ^ 2 + 0 ^ 2 = _
      linear_combination (ρ' τ ^ 2 + ρ τ ^ 2 * φ' τ ^ 2) * htrig
    have hRdot_sq : R' τ ^ 2 =
        E ^ 2 - N (M / ρ τ) ^ 2 * (1 + L ^ 2 / arealR M (ρ τ) ^ 2) := by
      set s := θ_of_τ τ
      have hrad_nn : 0 ≤ radDenom M p e s := (radDenom_bounds hM he0 he1 hp s).2.2.1.le
      have hNsq : N (M / ρ τ) ^ 2 = 1 - 2 * M * uTheta p e s := by
        have h1 : N (M / ρ τ) ^ 2 = 1 - 2 * M / arealR M (ρ τ) :=
          Physics.Gravity.TwoRulesGiveSchwarzschild.N_sq_areal M (ρ τ) (hρ_pos τ) hM.le
        rw [hR_eq τ] at h1
        unfold RTheta at h1
        change N (M / ρ τ) ^ 2 = 1 - 2 * M / (1 / uTheta p e s) at h1
        have hu_pos := (uTheta_pos hp_pos he0 he1 s).2.2
        rw [h1]; field_simp [hu_pos.ne']
      have hR_u : L ^ 2 / arealR M (ρ τ) ^ 2 = L ^ 2 * uTheta p e s ^ 2 := by
        rw [hR_eq τ]; unfold RTheta
        change L ^ 2 / (1 / uTheta p e s) ^ 2 = L ^ 2 * uTheta p e s ^ 2
        have hu_pos := (uTheta_pos hp_pos he0 he1 s).2.2
        field_simp [hu_pos.ne']
      rw [hNsq, hR_u]
      have hid := Rdot_sq_theta_identity (M := M) (p := p) (e := e) (s := s) hM he0 he1 hp
      rw [← hL_sq, ← hE_sq] at hid
      have hLHS : R' τ ^ 2 = L ^ 2 * (e / p) ^ 2 * Real.sin s ^ 2 * radDenom M p e s := by
        dsimp only [R']
        rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
        ring
      rw [hLHS]
      exact hid
    have hRddot_eq : R'' τ = -M / arealR M (ρ τ) ^ 2 + L ^ 2 / arealR M (ρ τ) ^ 3 -
        3 * M * L ^ 2 / arealR M (ρ τ) ^ 4 := by
      rw [hR_eq τ]
      unfold RTheta R''
      have hu_pos := (uTheta_pos hp_pos he0 he1 (θ_of_τ τ)).2.2
      field_simp [hu_pos.ne']
    have hrad_id := radial_geodesic_algebraic_identity M L E (ρ τ) (R' τ) (R'' τ)
      hM.le (hρ_pos τ) (hhor τ) hRdot_sq hRddot_eq
    have hφ_eq : φ' τ = L / arealR M (ρ τ) ^ 2 := by
      rw [hR_eq τ]; unfold φ' RTheta
      have hu_pos := (uTheta_pos hp_pos he0 he1 (θ_of_τ τ)).2.2
      field_simp [hu_pos.ne']
    have hJpos := N_mul_psi_sq_pos M (ρ τ) hM.le (hρ_pos τ) (hhor τ)
    have hρ''_eq : ρ'' τ =
        (R'' τ * (N (M / ρ τ) * psi (M / ρ τ) ^ 2) -
          (M ^ 2 / (2 * ρ τ ^ 3)) * ρ' τ ^ 2 * (N (M / ρ τ) * psi (M / ρ τ) ^ 2)) /
        (N (M / ρ τ) * psi (M / ρ τ) ^ 2) ^ 2 := by
      dsimp only [ρ'', ρ']; field_simp [hJpos.ne']
    have hrad_use : ρ'' τ - ρ τ * φ' τ ^ 2 +
        (N (M / ρ τ) * (4 * M / (2 * ρ τ + M) ^ 2) / psi (M / ρ τ) ^ 4) * t' τ ^ 2 +
        (2 * (-M / (2 * ρ τ ^ 2)) / psi (M / ρ τ)) * ρ' τ ^ 2 -
        (2 * (-M / (2 * ρ τ ^ 2)) / psi (M / ρ τ)) * (ρ τ ^ 2 * φ' τ ^ 2) = 0 := by
      rw [hρ''_eq, hφ_eq]; exact hrad_id
    have hang_zero : ρ τ * φ'' τ + 2 * ρ' τ * φ' τ +
        (4 / psi (M / ρ τ)) * ((-M / (2 * ρ τ ^ 2)) * ρ' τ) * (ρ τ * φ' τ) = 0 := by
      dsimp only [φ'']
      field_simp [(hρ_pos τ).ne', hψpos.ne']
      ring
    refine ⟨?_, fun k => ?_⟩
    · rw [hr3_eq τ, hsumN]
      change t'' τ + 2 * ((4 * M / (2 * ρ τ + M) ^ 2) * ρ' τ) / N (M / ρ τ) * t' τ = 0
      dsimp only [t'']
      ring
    · rw [hr3_eq τ, hsumψ, hnsq]
      fin_cases k
      · change X'' τ 1 +
          (N (M / ρ τ) * dNShares M (space4 (X τ)) 0 / psi (M / ρ τ) ^ 4) * X' τ 0 ^ 2 +
          (4 / psi (M / ρ τ)) * ((-M / (2 * ρ τ ^ 2)) * ρ' τ) * X' τ 1 -
          (2 / psi (M / ρ τ)) * dpsiShares M (space4 (X τ)) 0 *
            (ρ' τ ^ 2 + ρ τ ^ 2 * φ' τ ^ 2) = 0
        rw [hdN0, hdpsi0]
        change ((ρ'' τ - ρ τ * φ' τ ^ 2) * Real.cos (φ τ) -
            (ρ τ * φ'' τ + 2 * ρ' τ * φ' τ) * Real.sin (φ τ)) +
          (N (M / ρ τ) * ((4 * M / (2 * ρ τ + M) ^ 2) * Real.cos (φ τ)) / psi (M / ρ τ) ^ 4) *
            t' τ ^ 2 +
          (4 / psi (M / ρ τ)) * ((-M / (2 * ρ τ ^ 2)) * ρ' τ) *
            (ρ' τ * Real.cos (φ τ) - ρ τ * Real.sin (φ τ) * φ' τ) -
          (2 / psi (M / ρ τ)) * ((-M / (2 * ρ τ ^ 2)) * Real.cos (φ τ)) *
            (ρ' τ ^ 2 + ρ τ ^ 2 * φ' τ ^ 2) = 0
        linear_combination (Real.cos (φ τ)) * hrad_use - (Real.sin (φ τ)) * hang_zero
      · change X'' τ 2 +
          (N (M / ρ τ) * dNShares M (space4 (X τ)) 1 / psi (M / ρ τ) ^ 4) * X' τ 0 ^ 2 +
          (4 / psi (M / ρ τ)) * ((-M / (2 * ρ τ ^ 2)) * ρ' τ) * X' τ 2 -
          (2 / psi (M / ρ τ)) * dpsiShares M (space4 (X τ)) 1 *
            (ρ' τ ^ 2 + ρ τ ^ 2 * φ' τ ^ 2) = 0
        rw [hdN1, hdpsi1]
        change ((ρ'' τ - ρ τ * φ' τ ^ 2) * Real.sin (φ τ) +
            (ρ τ * φ'' τ + 2 * ρ' τ * φ' τ) * Real.cos (φ τ)) +
          (N (M / ρ τ) * ((4 * M / (2 * ρ τ + M) ^ 2) * Real.sin (φ τ)) / psi (M / ρ τ) ^ 4) *
            t' τ ^ 2 +
          (4 / psi (M / ρ τ)) * ((-M / (2 * ρ τ ^ 2)) * ρ' τ) *
            (ρ' τ * Real.sin (φ τ) + ρ τ * Real.cos (φ τ) * φ' τ) -
          (2 / psi (M / ρ τ)) * ((-M / (2 * ρ τ ^ 2)) * Real.sin (φ τ)) *
            (ρ' τ ^ 2 + ρ τ ^ 2 * φ' τ ^ 2) = 0
        linear_combination (Real.sin (φ τ)) * hrad_use + (Real.cos (φ τ)) * hang_zero
      · change 0 + (N (M / ρ τ) * dNShares M (space4 (X τ)) 2 / psi (M / ρ τ) ^ 4) * X' τ 0 ^ 2 +
          (4 / psi (M / ρ τ)) * ((-M / (2 * ρ τ ^ 2)) * ρ' τ) * 0 -
          (2 / psi (M / ρ τ)) * dpsiShares M (space4 (X τ)) 2 *
            (ρ' τ ^ 2 + ρ τ ^ 2 * φ' τ ^ 2) = 0
        rw [hdN2, hdpsi2]; ring
  -- Check initial values metricNorm4, E_killing4, angMom4
  have hE_kill : E_killing4 M X X' 0 = E := by
    unfold E_killing4
    rw [hr3_eq 0]
    have hNpos := N_share_pos hM.le (hρ_pos 0) (hhor 0)
    change N (M / ρ 0) ^ 2 * t' 0 = E
    dsimp only [t']
    field_simp [hNpos.ne']
  have hang_mom : angMom4 M (X 0) (X' 0) 0 1 = L := by
    unfold angMom4
    change psi (M / r3 (space4 (X 0))) ^ 4 * (X 0 1 * X' 0 2 - X 0 2 * X' 0 1) = L
    rw [hr3_eq 0]
    have hψpos := psi_share_pos hM.le (hρ_pos 0)
    have htrig : Real.cos (φ 0) ^ 2 + Real.sin (φ 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ 0)
    have hRsq : ρ 0 ^ 2 * psi (M / ρ 0) ^ 4 = arealR M (ρ 0) ^ 2 := by unfold arealR; ring
    have hφ_eq : φ' 0 = L / arealR M (ρ 0) ^ 2 := by
      rw [hR_eq 0]; unfold φ' RTheta
      have hu_pos := (uTheta_pos hp_pos he0 he1 (θ_of_τ 0)).2.2
      field_simp [hu_pos.ne']
    change psi (M / ρ 0) ^ 4 * ((ρ 0 * Real.cos (φ 0)) * (ρ' 0 * Real.sin (φ 0) +
        ρ 0 * Real.cos (φ 0) * φ' 0) -
      (ρ 0 * Real.sin (φ 0)) * (ρ' 0 * Real.cos (φ 0) - ρ 0 * Real.sin (φ 0) * φ' 0)) = L
    have h1 : (ρ 0 * Real.cos (φ 0)) * (ρ' 0 * Real.sin (φ 0) + ρ 0 * Real.cos (φ 0) * φ' 0) -
        (ρ 0 * Real.sin (φ 0)) * (ρ' 0 * Real.cos (φ 0) - ρ 0 * Real.sin (φ 0) * φ' 0) =
        ρ 0 ^ 2 * φ' 0 := by
      linear_combination (ρ 0 ^ 2 * φ' 0) * htrig
    rw [h1, ← mul_assoc, mul_comm (psi (M / ρ 0) ^ 4) (ρ 0 ^ 2), hRsq, hφ_eq]
    have hRpos : 0 < arealR M (ρ 0) := by
      rw [arealR_eq M (ρ 0) (hρ_pos 0).ne']; positivity [hρ_pos 0]
    field_simp [hRpos.ne']
  have hnorm0 : metricNorm4 M (X 0) (X' 0) = -1 := by
    unfold metricNorm4 normSq3
    rw [hr3_eq 0]
    unfold space4
    have hNpos := N_share_pos hM.le (hρ_pos 0) (hhor 0)
    have hψpos := psi_share_pos hM.le (hρ_pos 0)
    have htrig : Real.cos (φ 0) ^ 2 + Real.sin (φ 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ 0)
    have hRsq : ρ 0 ^ 2 * psi (M / ρ 0) ^ 4 = arealR M (ρ 0) ^ 2 := by unfold arealR; ring
    have hJpos := N_mul_psi_sq_pos M (ρ 0) hM.le (hρ_pos 0) (hhor 0)
    have hφ_eq : φ' 0 = L / arealR M (ρ 0) ^ 2 := by
      rw [hR_eq 0]; unfold φ' RTheta
      have hu_pos := (uTheta_pos hp_pos he0 he1 (θ_of_τ 0)).2.2
      field_simp [hu_pos.ne']
    have hRdot_sq : R' 0 ^ 2 =
        E ^ 2 - N (M / ρ 0) ^ 2 * (1 + L ^ 2 / arealR M (ρ 0) ^ 2) := by
      set s := θ_of_τ 0
      have hrad_nn : 0 ≤ radDenom M p e s := (radDenom_bounds hM he0 he1 hp s).2.2.1.le
      have hNsq : N (M / ρ 0) ^ 2 = 1 - 2 * M * uTheta p e s := by
        have h1 : N (M / ρ 0) ^ 2 = 1 - 2 * M / arealR M (ρ 0) :=
          Physics.Gravity.TwoRulesGiveSchwarzschild.N_sq_areal M (ρ 0) (hρ_pos 0) hM.le
        rw [hR_eq 0] at h1; unfold RTheta at h1
        change N (M / ρ 0) ^ 2 = 1 - 2 * M / (1 / uTheta p e s) at h1
        have hu_pos := (uTheta_pos hp_pos he0 he1 s).2.2
        rw [h1]; field_simp [hu_pos.ne']
      have hR_u : L ^ 2 / arealR M (ρ 0) ^ 2 = L ^ 2 * uTheta p e s ^ 2 := by
        rw [hR_eq 0]; unfold RTheta
        change L ^ 2 / (1 / uTheta p e s) ^ 2 = L ^ 2 * uTheta p e s ^ 2
        have hu_pos := (uTheta_pos hp_pos he0 he1 s).2.2
        field_simp [hu_pos.ne']
      rw [hNsq, hR_u]
      have hid := Rdot_sq_theta_identity (M := M) (p := p) (e := e) (s := s) hM he0 he1 hp
      rw [← hL_sq, ← hE_sq] at hid
      have hLHS : R' 0 ^ 2 = L ^ 2 * (e / p) ^ 2 * Real.sin s ^ 2 * radDenom M p e s := by
        dsimp only [R']; rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]; ring
      rw [hLHS]; exact hid
    have hx0 : X' 0 0 = t' 0 := rfl
    have hx1 : X' 0 (Fin.succ 0) = ρ' 0 * Real.cos (φ 0) - ρ 0 * Real.sin (φ 0) * φ' 0 := rfl
    have hx2 : X' 0 (Fin.succ 1) = ρ' 0 * Real.sin (φ 0) + ρ 0 * Real.cos (φ 0) * φ' 0 := rfl
    have hx3 : X' 0 (Fin.succ 2) = 0 := rfl
    rw [hx0, hx1, hx2, hx3]
    have h1 : (ρ' 0 * Real.cos (φ 0) - ρ 0 * Real.sin (φ 0) * φ' 0) ^ 2 +
        (ρ' 0 * Real.sin (φ 0) + ρ 0 * Real.cos (φ 0) * φ' 0) ^ 2 + 0 ^ 2 =
        ρ' 0 ^ 2 + ρ 0 ^ 2 * φ' 0 ^ 2 := by
      linear_combination (ρ' 0 ^ 2 + ρ 0 ^ 2 * φ' 0 ^ 2) * htrig
    rw [h1, mul_add]
    have hRpos : 0 < arealR M (ρ 0) := by
      rw [arealR_eq M (ρ 0) (hρ_pos 0).ne']; positivity [hρ_pos 0]
    dsimp only [t', ρ']
    have hRφ : psi (M / ρ 0) ^ 4 * ρ 0 ^ 2 * φ' 0 ^ 2 = L ^ 2 / arealR M (ρ 0) ^ 2 := by
      rw [mul_comm (psi (M / ρ 0) ^ 4), hRsq, hφ_eq]
      field_simp [hRpos.ne']
    rw [← mul_assoc, hRφ]
    have hEsq : E ^ 2 = R' 0 ^ 2 + N (M / ρ 0) ^ 2 * (1 + L ^ 2 / arealR M (ρ 0) ^ 2) := by
      linarith [hRdot_sq]
    have hrew : (E / N (M / ρ 0) ^ 2) ^ 2 = E ^ 2 / N (M / ρ 0) ^ 4 := by ring
    rw [hrew, hEsq]
    field_simp [hNpos.ne', hψpos.ne', hRpos.ne']
    ring
  -- Boundary times τ₁, τ₂ and perihelion composition
  set τ₁ := tauTheta M p e Real.pi
  set τ₂ := tauTheta M p e (2 * Real.pi)
  have htau0 : tauTheta M p e 0 = 0 := by unfold tauTheta; simp
  have h0_lt_τ₁ : 0 < τ₁ := by rw [← htau0]; exact htau_ms.1 Real.pi_pos
  have hτ₁_lt_τ₂ : τ₁ < τ₂ := htau_ms.1 (by linarith [Real.pi_pos])
  have hθ0 : θ_of_τ 0 = 0 := by
    calc θ_of_τ 0 = θ_of_τ (tauTheta M p e 0) := by rw [htau0]
      _ = 0 := hθτ_left 0
  have hθ1 : θ_of_τ τ₁ = Real.pi := hθτ_left Real.pi
  have hθ2 : θ_of_τ τ₂ = 2 * Real.pi := hθτ_left (2 * Real.pi)
  have hR0 : arealR M (ρ 0) = p / (1 - e) := by
    rw [hR_eq 0, hθ0]; unfold RTheta uTheta; simp
  have hR1 : arealR M (ρ τ₁) = p / (1 + e) := by
    rw [hR_eq τ₁, hθ1]; unfold RTheta uTheta; simp
  have hR2 : arealR M (ρ τ₂) = p / (1 - e) := by
    rw [hR_eq τ₂, hθ2]; unfold RTheta uTheta; simp
  have hIo : 0 < e → ∀ τ ∈ Ioo 0 τ₁,
      p / (1 + e) < arealR M (ρ τ) ∧ arealR M (ρ τ) < p / (1 - e) := by
    intro he_pos τ ⟨h0τ, hτ1⟩
    have hs0 : 0 < θ_of_τ τ := by rw [← hθ0]; exact e_tau.symm.strictMono h0τ
    have hs1 : θ_of_τ τ < Real.pi := by rw [← hθ1]; exact e_tau.symm.strictMono hτ1
    have hcos_lt : Real.cos (θ_of_τ τ) < 1 := by
      have h := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hs0.le, hs1.le⟩ hs0
      linarith [Real.cos_zero]
    have hcos_gt : -1 < Real.cos (θ_of_τ τ) := by
      have h := Real.strictAntiOn_cos ⟨hs0.le, hs1.le⟩ ⟨Real.pi_pos.le, le_refl Real.pi⟩ hs1
      linarith [Real.cos_pi]
    rw [hR_eq τ]
    unfold RTheta uTheta
    have hu_pos := (uTheta_pos hp_pos he0 he1 (θ_of_τ τ)).2.2
    have h1me : 0 < 1 - e := by linarith
    have h1pe : 0 < 1 + e := by linarith
    have hu_lt : (1 - e * Real.cos (θ_of_τ τ)) / p < (1 + e) / p := by
      rw [div_lt_div_iff_of_pos_right hp_pos]; nlinarith
    have hu_gt : (1 - e) / p < (1 - e * Real.cos (θ_of_τ τ)) / p := by
      rw [div_lt_div_iff_of_pos_right hp_pos]; nlinarith
    have hA : p / (1 + e) = 1 / ((1 + e) / p) := by field_simp [hp_pos.ne', h1pe.ne']
    have hB : p / (1 - e) = 1 / ((1 - e) / p) := by field_simp [hp_pos.ne', h1me.ne']
    rw [hA, hB]
    exact ⟨one_div_lt_one_div_of_lt hu_pos hu_lt,
      one_div_lt_one_div_of_lt (by positivity) hu_gt⟩
  have hmono : 0 < e → ∀ τ ∈ Ioo 0 τ₁, deriv (fun s => arealR M (ρ s)) τ < 0 := by
    intro he_pos τ ⟨h0τ, hτ1⟩
    have hs0 : 0 < θ_of_τ τ := by rw [← hθ0]; exact e_tau.symm.strictMono h0τ
    have hs1 : θ_of_τ τ < Real.pi := by rw [← hθ1]; exact e_tau.symm.strictMono hτ1
    have hsin_pos : 0 < Real.sin (θ_of_τ τ) := Real.sin_pos_of_pos_of_lt_pi hs0 hs1
    have hrad_pos : 0 < radDenom M p e (θ_of_τ τ) :=
      (radDenom_bounds hM he0 he1 hp (θ_of_τ τ)).2.2.1
    have hsr_pos : 0 < Real.sqrt (radDenom M p e (θ_of_τ τ)) := Real.sqrt_pos.2 hrad_pos
    have hRder : HasDerivAt (fun s => arealR M (ρ s)) (R' τ) τ := by
      have hc := (Physics.Gravity.PerihelionFromTheShares.arealR_hasDerivAt M (ρ τ) hM.le
        (hρ_pos τ)).comp τ (hρ_comp τ)
      refine hc.congr_deriv ?_
      have hJpos := N_mul_psi_sq_pos M (ρ τ) hM.le (hρ_pos τ) (hhor τ)
      dsimp only [ρ']
      exact mul_div_cancel₀ (R' τ) hJpos.ne'
    rw [hRder.deriv]
    dsimp only [R']
    have hpos : 0 < (L * e / p) * Real.sin (θ_of_τ τ) * Real.sqrt (radDenom M p e (θ_of_τ τ)) := by
      positivity
    linarith
  have hphi0 : φ 0 = 0 := by dsimp only [φ]; rw [hθ0]; unfold phiTheta; simp
  have hphi2 : φ τ₂ - φ 0 = apsidalAngle M p e := by
    dsimp only [φ]
    rw [hθ2, hθ0, phiTheta_two_pi hM he0 he1 hp]
    unfold phiTheta; simp
  obtain ⟨Δφ, hdef, _, hhalf, hrem⟩ := perihelion_from_geodesic4 M p e hM ⟨he0, he1⟩ hp
  have hhalf_res : 0 < e → φ τ₁ - φ 0 = (Δφ + 2 * Real.pi) / 2 := fun he_pos =>
    hhalf he_pos X X' X'' ρ φ 0 τ₁ h0_lt_τ₁ hMr hder hgeo hnorm0 hE_kill hang_mom
      (fun τ => ⟨rfl, rfl⟩)
      (fun τ => ⟨hρ_pos τ, rfl, rfl, (hρ_comp τ).differentiableAt, (hφ_comp τ).differentiableAt⟩)
      hR0 hR1 (hIo he_pos) (hmono he_pos)
  exact ⟨X, X', X'', ρ, φ, τ₁, τ₂, h0_lt_τ₁, hτ₁_lt_τ₂, hder, hgeo, hMr, hnorm0,
    hE_kill, hang_mom, fun τ => ⟨rfl, rfl⟩,
    fun τ => ⟨hρ_pos τ, rfl, rfl, (hρ_comp τ).differentiableAt, (hφ_comp τ).differentiableAt⟩,
    hR0, hR1, hR2, hIo, hmono, hphi2, ⟨Δφ, hdef, hhalf_res, hrem⟩⟩

end Mixed.Gravity.TheBoundOrbitExists
