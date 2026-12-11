import Mathlib
import Mixed.Gravity.TheTestsOutsideARadius
import Mixed.Gravity.TheBoundOrbitExists
import Mixed.Gravity.PerihelionFromTheMotion

/-!
# The Bound Orbit Stays Beyond the Body (`TheTestsBeyondTheBody`)

**Records:** CRY-1856
**Shows:**
- Proves the main results (r3_space4_of_polar, arealR_le_imp_le, orbit_stays_above_periapsis, bound_orbit_beyond_the_body, witness_tests_beyond_the_body) on the module's objects.
**Does not show:**
- Does not derive the geodesic law `geodesicEq4` or the working rules `(N, ψ)` from E8/the walk.
- Does not treat hyperbolic or light rays staying outside `ρ₁`.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.TheTestsBeyondTheBody

open Filter Topology Set
open Physics.Gravity.TwoRulesGiveSchwarzschild (alpha omega N psi)
open Mixed.Gravity.EinsteinAtRestFromTheShares (r3 space4)
open Physics.Gravity.PerihelionFromTheShares
  (arealR arealR_eq isoRho isoRho_gt_half_M arealR_isoRho
   orbitE_sq orbitL_sq orbitL_sq_pos geodesic_areal_potential binet_cubic_factor apsidalAngle)
open Mixed.Gravity.GeodesicWithAngles
  (geodesicEq4 E_killing4 metricNorm4 angMom4 metricNorm4_eq_quadForm)
open Mixed.Gravity.TheSlopeIntoTheMetric (gFromSlope gFromSlopeInv)
open Mixed.Gravity.PerihelionFromTheMotion (geodesic4_equatorial_isTowerGeodesic)
open Mixed.Gravity.TheBoundOrbitExists (bound_orbit_exists_for_geodesic4)
open Mixed.Gravity.TheJoinOutsideARadius (the_join_has_a_witness)
open Mixed.Gravity.TheTestsForTheSlopesMetric
  (arealR_of_g geodesicEq_of_g metricNorm_of_g E_killing_of_g angMom_of_g)
open Mixed.Gravity.TheTestsOutsideARadius (the_tests_outside_a_radius)

private lemma r3_space4_of_polar {X : ℝ → Fin 4 → ℝ} {ρ φ : ℝ → ℝ}
    (hρp : ∀ τ, 0 < ρ τ)
    (hpl : ∀ τ, X τ 3 = 0 ∧ X τ 1 = ρ τ * Real.cos (φ τ) ∧ X τ 2 = ρ τ * Real.sin (φ τ))
    (τ : ℝ) : r3 (space4 (X τ)) = ρ τ := by
  obtain ⟨hx3, hx1, hx2⟩ := hpl τ
  unfold r3 space4
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  rw [h3, hx1, hx2, hx3]
  have htrig := Real.cos_sq_add_sin_sq (φ τ)
  have hs : (ρ τ * Real.cos (φ τ)) ^ 2 + (ρ τ * Real.sin (φ τ)) ^ 2 + 0 ^ 2 = ρ τ ^ 2 := by
    linear_combination ρ τ ^ 2 * htrig
  rw [hs, Real.sqrt_sq (hρp τ).le]

private lemma arealR_le_imp_le {M ρ₀ ρ₁ : ℝ} (hM : 0 < M)
    (hρ₀ : M < 2 * ρ₀) (hρ₁ : M < 2 * ρ₁)
    (hle : arealR M ρ₀ ≤ arealR M ρ₁) : ρ₀ ≤ ρ₁ := by
  have h0p : 0 < ρ₀ := by linarith
  have h1p : 0 < ρ₁ := by linarith
  rw [arealR_eq M ρ₀ h0p.ne', arealR_eq M ρ₁ h1p.ne'] at hle
  have hdiff : (2 * ρ₁ + M) ^ 2 / (4 * ρ₁) - (2 * ρ₀ + M) ^ 2 / (4 * ρ₀) =
      (ρ₁ - ρ₀) * (4 * ρ₀ * ρ₁ - M ^ 2) / (4 * ρ₀ * ρ₁) := by
    field_simp [h0p.ne', h1p.ne']; ring
  have hpos : 0 ≤ (ρ₁ - ρ₀) * (4 * ρ₀ * ρ₁ - M ^ 2) / (4 * ρ₀ * ρ₁) := by
    rw [← hdiff]; linarith
  have h4pos : 0 < 4 * ρ₀ * ρ₁ - M ^ 2 := by nlinarith
  have hden : 0 < 4 * ρ₀ * ρ₁ := by positivity
  have hmul : 0 ≤ (ρ₁ - ρ₀) * (4 * ρ₀ * ρ₁ - M ^ 2) := by
    exact (div_nonneg_iff.mp hpos).elim (fun h => h.1) (fun h => by linarith [h.2])
  have hsub : 0 ≤ ρ₁ - ρ₀ := nonneg_of_mul_nonneg_left hmul h4pos
  linarith

/-- Any global `C²` equatorial unit-timelike geodesic with `E = √(orbitE_sq M p e)`,
`L = √(orbitL_sq M p e)`, `M < 2 ρ τ`, and initial radius `arealR M (ρ 0) = p / (1 - e)` stays at
or outside periapsis `p / (1 + e)` in areal radius (hence `isoRho M (p / (1 + e)) ≤ ρ τ`)
for ALL proper time `τ : ℝ`. -/
theorem orbit_stays_above_periapsis {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p)
    (X X' X'' : ℝ → Fin 4 → ℝ) (ρ φ : ℝ → ℝ)
    (hder : ∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ)
    (hgeo : ∀ τ κ, geodesicEq4 M X X' X'' τ κ)
    (hMr : ∀ τ, M < 2 * r3 (space4 (X τ)))
    (hnorm0 : metricNorm4 M (X 0) (X' 0) = -1)
    (hE0 : E_killing4 M X X' 0 = Real.sqrt (orbitE_sq M p e))
    (hL0 : angMom4 M (X 0) (X' 0) 0 1 = Real.sqrt (orbitL_sq M p e))
    (hplane : ∀ τ, X τ 3 = 0 ∧ X' τ 3 = 0)
    (hpol : ∀ τ, 0 < ρ τ ∧ X τ 1 = ρ τ * Real.cos (φ τ) ∧ X τ 2 = ρ τ * Real.sin (φ τ) ∧
      DifferentiableAt ℝ ρ τ ∧ DifferentiableAt ℝ φ τ)
    (hR0 : arealR M (ρ 0) = p / (1 - e)) :
    (∀ τ : ℝ, p / (1 + e) ≤ arealR M (ρ τ)) ∧
    (∀ τ : ℝ, isoRho M (p / (1 + e)) ≤ ρ τ) := by
  have hp_pos : 0 < p := by nlinarith
  have h1me : 0 < 1 - e := by linarith
  have h1pe : 0 < 1 + e := by linarith
  have hLsq_pos : 0 < orbitL_sq M p e := orbitL_sq_pos hM he0 he1 hp
  have hL_ne : Real.sqrt (orbitL_sq M p e) ≠ 0 := (Real.sqrt_pos.2 hLsq_pos).ne'
  have hL_sq : Real.sqrt (orbitL_sq M p e) ^ 2 = orbitL_sq M p e := Real.sq_sqrt hLsq_pos.le
  have hEsq_nn : 0 ≤ orbitE_sq M p e := by
    nlinarith [(Physics.Gravity.PerihelionFromTheShares.orbitE_sq_pos_lt_one hM he0 he1 hp).1]
  have hE_sq : Real.sqrt (orbitE_sq M p e) ^ 2 = orbitE_sq M p e := Real.sq_sqrt hEsq_nn
  have htower := geodesic4_equatorial_isTowerGeodesic hM.le X X' X'' ρ φ hMr hder hgeo hnorm0
    hplane (fun τ => hpol τ)
  rw [hE0, hL0] at htower
  let u : ℝ → ℝ := fun s => 1 / arealR M (ρ s)
  have hr3_eq : ∀ s, r3 (space4 (X s)) = ρ s := fun s =>
    r3_space4_of_polar (fun t => (hpol t).1)
      (fun t => ⟨(hplane t).1, (hpol t).2.1, (hpol t).2.2.1⟩) s
  have hhor : ∀ s, M < 2 * ρ s := fun s => by rw [← hr3_eq s]; exact hMr s
  have hRpos : ∀ s, 0 < arealR M (ρ s) := fun s => by
    rw [arealR_eq M (ρ s) (hpol s).1.ne']; positivity [(hpol s).1]
  have hcont_u : Continuous u := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have hρc : ContinuousAt ρ s := (hpol s).2.2.2.1.continuousAt
    have hRc : ContinuousAt (fun t => arealR M (ρ t)) s := by
      have : ContinuousAt (arealR M) (ρ s) := by
        have hd := Physics.Gravity.PerihelionFromTheShares.arealR_hasDerivAt M (ρ s) hM.le (hpol s).1
        exact hd.continuousAt
      exact this.comp hρc
    exact (continuousAt_const.div hRc (hRpos s).ne')
  have hcub_nonneg : ∀ s : ℝ,
      0 ≤ 2 * M * (u s - (1 - e) / p) * ((1 + e) / p - u s) * (1 / (2 * M) - 2 / p - u s) := by
    intro s
    have hpot := geodesic_areal_potential M (Real.sqrt (orbitE_sq M p e))
      (Real.sqrt (orbitL_sq M p e)) (fun t => X t 0) ρ φ s hM.le (hpol s).1 (hhor s) (htower s)
    have hRdot2 : 0 ≤ deriv (fun t => arealR M (ρ t)) s ^ 2 := sq_nonneg _
    have hL : orbitL_sq M p e = Real.sqrt (orbitL_sq M p e) ^ 2 := hL_sq.symm
    have hE : orbitE_sq M p e = Real.sqrt (orbitE_sq M p e) ^ 2 := hE_sq.symm
    have hid : Real.sqrt (orbitE_sq M p e) ^ 2 -
        (1 - 2 * M * u s) * (1 + Real.sqrt (orbitL_sq M p e) ^ 2 * u s ^ 2) =
        orbitL_sq M p e * (2 * M * u s ^ 3 - u s ^ 2 +
          (2 * M / orbitL_sq M p e) * u s + (orbitE_sq M p e - 1) / orbitL_sq M p e) := by
      rw [← hL, ← hE]; field_simp [hLsq_pos.ne']; ring
    have hrhs : 0 ≤ Real.sqrt (orbitE_sq M p e) ^ 2 -
        (1 - 2 * M * u s) * (1 + Real.sqrt (orbitL_sq M p e) ^ 2 * u s ^ 2) := by
      have hpu : (1 - 2 * M / arealR M (ρ s)) *
          (1 + Real.sqrt (orbitL_sq M p e) ^ 2 / arealR M (ρ s) ^ 2) =
          (1 - 2 * M * u s) * (1 + Real.sqrt (orbitL_sq M p e) ^ 2 * u s ^ 2) := by
        dsimp only [u]; ring
      linarith [hpot, hRdot2, hpu]
    rw [hid] at hrhs
    have hfac := nonneg_of_mul_nonneg_right hrhs hLsq_pos
    rw [← binet_cubic_factor hM he0 he1 hp (u := u s)]
    exact hfac
  have hu2_lt_u3 : (1 + e) / p < 1 / (2 * M) - 2 / p := by
    have hsub : 1 / (2 * M) - 2 / p - (1 + e) / p = (p - (6 + 2 * e) * M) / (2 * M * p) := by
      field_simp [hM.ne', hp_pos.ne']; ring
    have hpos : 0 < (p - (6 + 2 * e) * M) / (2 * M * p) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hcontra : ∀ s : ℝ, (1 + e) / p < u s → u s < 1 / (2 * M) - 2 / p → False := by
    intro s hs2 hs3
    have hs1 : 0 < u s - (1 - e) / p := by
      have h12 : (1 - e) / p ≤ (1 + e) / p :=
        div_le_div_of_nonneg_right (by linarith) hp_pos.le
      linarith
    have h2s : (1 + e) / p - u s < 0 := by linarith
    have h3s : 0 < 1 / (2 * M) - 2 / p - u s := by linarith
    have hneg : 2 * M * (u s - (1 - e) / p) * ((1 + e) / p - u s) * (1 / (2 * M) - 2 / p - u s) < 0 := by
      nlinarith [mul_pos hM hs1, mul_neg_of_neg_of_pos h2s h3s]
    linarith [hcub_nonneg s]
  have hu0 : u 0 = (1 - e) / p := by
    dsimp only [u]; rw [hR0]; field_simp [hp_pos.ne', h1me.ne']
  have hu_le : ∀ τ : ℝ, u τ ≤ (1 + e) / p := by
    intro τ
    by_contra hgt
    push Not at hgt
    rcases lt_or_ge (u τ) (1 / (2 * M) - 2 / p) with hlt3 | hge3
    · exact hcontra τ hgt hlt3
    · let u_mid : ℝ := ((1 + e) / p + (1 / (2 * M) - 2 / p)) / 2
      have hm2 : (1 + e) / p < u_mid := by dsimp [u_mid]; linarith
      have hm3 : u_mid < 1 / (2 * M) - 2 / p := by dsimp [u_mid]; linarith
      have hu0m : u 0 ≤ u_mid := by
        rw [hu0]
        have : (1 - e) / p ≤ (1 + e) / p := div_le_div_of_nonneg_right (by linarith) hp_pos.le
        dsimp [u_mid]; linarith
      have hmid_le : u_mid ≤ u τ := by dsimp [u_mid]; linarith
      obtain ⟨s, _, hs⟩ : ∃ s ∈ Set.Icc (min 0 τ) (max 0 τ), u s = u_mid := by
        rcases le_total 0 τ with h0τ | hτ0
        · have hIVT := intermediate_value_Icc h0τ hcont_u.continuousOn ⟨hu0m, hmid_le⟩
          rcases hIVT with ⟨s, hs, hsu⟩
          exact ⟨s, by simp [h0τ, hs], hsu⟩
        · have hIVT := intermediate_value_Icc' hτ0 hcont_u.continuousOn ⟨hu0m, hmid_le⟩
          rcases hIVT with ⟨s, hs, hsu⟩
          exact ⟨s, by simp [hτ0, hs], hsu⟩
      exact hcontra s (by rw [hs]; exact hm2) (by rw [hs]; exact hm3)
  have hR_lb : ∀ τ : ℝ, p / (1 + e) ≤ arealR M (ρ τ) := fun τ => by
    have hle := hu_le τ
    have hu_pos : 0 < u τ := div_pos one_pos (hRpos τ)
    have h1 : p / (1 + e) = 1 / ((1 + e) / p) := by field_simp [hp_pos.ne', h1pe.ne']
    rw [h1]
    simpa [u] using one_div_le_one_div_of_le hu_pos hle
  have hp_over_2M : 2 * M < p / (1 + e) := by
    rw [lt_div_iff₀ h1pe]
    nlinarith
  have hiso_hor : M < 2 * isoRho M (p / (1 + e)) := by
    have := isoRho_gt_half_M hM hp_over_2M; linarith
  refine ⟨hR_lb, fun τ => ?_⟩
  apply arealR_le_imp_le hM hiso_hor (hhor τ)
  rw [arealR_isoRho hM hp_over_2M]
  exact hR_lb τ

/-- **Completion of `TheTestsOutsideARadius` part `(d)` for orbits whose periapsis exceeds `ρ₁`:**
under the hypotheses of `the_join_outside_a_radius`, any `(p, e)` with `0 ≤ e < 1`, `(6 + 2e) M < p`,
and `ρ₁ < isoRho M (p / (1 + e))` produces a global `C²` bound orbit that stays strictly outside `ρ₁`
for ALL `τ : ℝ` (`∀ τ : ℝ, ρ₁ < ρ τ`), so the geodesic equations and conservation laws of the
join's metric `(g, gInv)` hold unconditionally at every proper time `τ : ℝ`. -/
theorem bound_orbit_beyond_the_body (α ω : ℝ → ℝ) (ρ₁ M : ℝ)
    (hρ₁ : 0 ≤ ρ₁) (hM : 0 < M)
    (hsum : ∀ ρ > ρ₁, α ρ + ω ρ = 1)
    (hα : ∀ ρ > ρ₁, 0 < α ρ)
    (hODE : ∀ ρ > ρ₁,
      HasDerivAt (fun r => deriv (fun s => ω s - α s) r)
        (-(2 / ρ) * deriv (fun s => ω s - α s) ρ) ρ ∧
      DifferentiableAt ℝ (fun s => ω s - α s) ρ)
    (hTop : Tendsto (fun s => ω s - α s) atTop (𝓝 0))
    (hFlux : ∃ ρ₀ > ρ₁, -4 * Real.pi * ρ₀ ^ 2 * deriv (fun s => ω s - α s) ρ₀ = 2 * Real.pi * M)
    (p e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) (hp : (6 + 2 * e) * M < p)
    (hperi : ρ₁ < isoRho M (p / (1 + e))) :
    let g := gFromSlope (fun s => 2 * (ω s - α s))
    let gInv := gFromSlopeInv (fun s => 2 * (ω s - α s))
    ∃ X X' X'' : ℝ → Fin 4 → ℝ, ∃ ρ φ : ℝ → ℝ, ∃ τ₁ τ₂ : ℝ,
      0 < τ₁ ∧ τ₁ < τ₂ ∧
      (∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
        HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) ∧
      (∀ τ κ, geodesicEq4 M X X' X'' τ κ) ∧
      (∀ τ, M < 2 * r3 (space4 (X τ))) ∧
      metricNorm4 M (X 0) (X' 0) = -1 ∧
      E_killing4 M X X' 0 = Real.sqrt (orbitE_sq M p e) ∧
      angMom4 M (X 0) (X' 0) 0 1 = Real.sqrt (orbitL_sq M p e) ∧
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
        (9 * M ≤ p → |Δφ - 6 * Real.pi * M / p| ≤ 384 * Real.pi * (M / p) ^ 2)) ∧
      (∀ τ : ℝ, ρ₁ < ρ τ ∧ p / (1 + e) ≤ arealR M (ρ τ) ∧
        r3 (space4 (X τ)) = ρ τ ∧
        (∀ κ, geodesicEq_of_g g gInv X X' X'' τ κ) ∧
        metricNorm_of_g g (X τ) (X' τ) = metricNorm4 M (X τ) (X' τ) ∧
        E_killing_of_g g X X' τ = E_killing4 M X X' τ ∧
        angMom_of_g g (X τ) (X' τ) 0 1 = angMom4 M (X τ) (X' τ) 0 1 ∧
        arealR_of_g g (ρ τ) = arealR M (ρ τ)) := by
  intro g gInv
  have hT := the_tests_outside_a_radius α ω ρ₁ M hρ₁ hM hsum hα hODE hTop hFlux g gInv rfl rfl
  obtain ⟨X, X', X'', ρ, φ, τ₁, τ₂, hall, hcond⟩ := hT.2.2.2 p e he0 he1 hp
  rcases hall with ⟨h01, h12, hder, hgeo, hMr, hnorm, hE, hL, hpl, hpol, hR0, hrest⟩
  have hstay := orbit_stays_above_periapsis hM he0 he1 hp X X' X'' ρ φ hder hgeo hMr hnorm hE hL
    hpl hpol hR0
  refine ⟨X, X', X'', ρ, φ, τ₁, τ₂, h01, h12, hder, hgeo, hMr, hnorm, hE, hL, hpl, hpol, hR0,
    hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2, fun τ => ?_⟩
  have hτ : ρ₁ < ρ τ := lt_of_lt_of_le hperi (hstay.2 τ)
  rcases hcond τ hτ with ⟨hr3, hgeog, hng, hEg, hLg, hRg⟩
  exact ⟨hτ, hstay.1 τ, hr3, hgeog, hng, hEg, hLg, hRg⟩

/-- Witness of `bound_orbit_beyond_the_body`: `the_join_has_a_witness` at `M = 1` (`ρ₁ = 1 / 2`)
with eccentricity `e = 1 / 2` and semi-latus rectum `p = 10` (`(6 + 2 e) M = 7 < 10`, periapsis
`isoRho 1 (20 / 3) > 1 / 2`). -/
theorem witness_tests_beyond_the_body :
    ∃ α ω : ℝ → ℝ, ∃ ρ₁ : ℝ,
      ρ₁ = 1 / 2 ∧
      (∀ ρ > ρ₁, α ρ + ω ρ = 1) ∧
      (∃ X X' X'' : ℝ → Fin 4 → ℝ, ∃ ρ _φ : ℝ → ℝ, ∃ τ₁ τ₂ : ℝ,
        0 < τ₁ ∧ τ₁ < τ₂ ∧
        (∀ τ : ℝ, ρ₁ < ρ τ ∧ (10 : ℝ) / (1 + (1 / 2 : ℝ)) ≤ arealR 1 (ρ τ) ∧
          (∀ κ, geodesicEq_of_g (gFromSlope (fun s => 2 * (ω s - α s)))
            (gFromSlopeInv (fun s => 2 * (ω s - α s))) X X' X'' τ κ))) := by
  obtain ⟨α, ω, ρ₁, hρ₁_eq, hρ₁, hsum, hα, hODE, hTop, hFlux⟩ := the_join_has_a_witness 1 one_pos
  have h2M : 2 * (1 : ℝ) < 10 / (1 + (1 / 2 : ℝ)) := by norm_num
  have hperi : ρ₁ < isoRho 1 (10 / (1 + (1 / 2 : ℝ))) := by
    rw [hρ₁_eq]
    simpa using isoRho_gt_half_M (M := 1) (R := 10 / (1 + (1 / 2 : ℝ))) one_pos h2M
  obtain ⟨X, X', X'', ρ, φ, τ₁, τ₂, h01, h12, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hall⟩ :=
    bound_orbit_beyond_the_body α ω ρ₁ 1 hρ₁ one_pos hsum hα hODE hTop hFlux 10 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) hperi
  exact ⟨α, ω, ρ₁, hρ₁_eq, hsum, X, X', X'', ρ, φ, τ₁, τ₂, h01, h12, fun τ =>
    ⟨(hall.2 τ).1, (hall.2 τ).2.1, (hall.2 τ).2.2.2.1⟩⟩

end Mixed.Gravity.TheTestsBeyondTheBody

#print axioms Mixed.Gravity.TheTestsBeyondTheBody.orbit_stays_above_periapsis
#print axioms Mixed.Gravity.TheTestsBeyondTheBody.bound_orbit_beyond_the_body
#print axioms Mixed.Gravity.TheTestsBeyondTheBody.witness_tests_beyond_the_body
