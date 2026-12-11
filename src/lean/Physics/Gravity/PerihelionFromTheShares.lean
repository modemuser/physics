import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.GravityTests

/-!
# General-eccentricity perihelion advance from the model's shares

**Records:** CRY-144, CRY-753
**Shows:**
- Directly from the model's isotropic clock `N(M/ρ) = α(M/ρ)/ω(M/ρ)` and ruler `ψ(M/ρ) = 2ω(M/ρ)` (`TwoRulesGiveSchwarzschild`), with areal radius `R(ρ) = ρ ψ(M/ρ)²` (`arealR M ρ`) and `TR.N_sq_areal` (`N(M/ρ)² = 1 - 2M/R`):
- `geodesic_areal_potential`: any `C¹` equatorial trajectory `(t, ρ, φ)` obeying the first integrals `Is chain Geodesic M E L t ρ φ τ` of the model's isotropic metric `ds² = -N(M/ρ)² dt² + ψ(M/ρ)⁴ (dρ² + ρ² dφ²)` satisfies `Ṙ² + (1 - 2M/R)(1 + L²/R²) = E²`.
- `chain binet first integral` & `chain binet ODE`: substituting `u(φ) = 1 / arealR M (ρ)` yields the exact Binet first integral `(u')² = 2M u³ - u² + (2M/L²) u + (E² - 1)/L²` and the exact Binet ODE `u'' + u = M/L² + 3 M u²`.
- `orbitL_sq`, `orbitE_sq`, `binet_cubic_factor`: for any `M > 0`, `0 ≤ e < 1`, and `(6 + 2e) M < p` (the exact bound-orbit separatrix outside plunge), setting `L² = M p / (1 - M(3 + e²)/p)` and `E² = 1 - M(1 - e²)(1 - 4M/p) / (p(1 - M(3 + e²)/p))` factors the Binet cubic as `2M (u - u₁)(u₂ - u)(u₃ - u)` with turning.
- `half_orbit_apsidal_angle`: for `0 < e < 1`, ANY `C¹` trajectory of `Is chain Geodesic` moving monotonically from apoapsis `R = p/(1 - e)` to periapsis `R = p/(1 + e)` advances in azimuth by exactly `∫ θ in 0..π, 1 / √(1 - (2M/p)(3 - e cos θ)) = apsidalAngle M p e / 2` (proved via `θ(τ) = arccos((1 - p u(τ))/e)` and.
**Does not show:**
- Derivation of the two working rules (`N = α/ω`, `ψ = 2ω`) or of the harmonic share profile `U = M/ρ` from the discrete net dynamics (`TwoRulesGiveSchwarzschild`, `RadialHarmonicOnTheShares`).
- That a physical body on the model's discrete net follows the continuum geodesic first integrals `Is chain Geodesic` (carried as hypothesis in `half_orbit_apsidal_angle` and constructed as a continuum solution in `exists chain orbit with apsidal angle`).
- Note on domain: `QUEUE.md` sketched `6M < p`, which only guarantees existence of a bound orbit at `e = 0`; for general `e ∈ [0, 1)`, bound Schwarzschild orbits require the separatrix `(6 + 2e)M < p`, which we state explicitly.
- The two working rules `N = α/ω`, `ψ = 2ω` and harmonic profile `U = M/ρ` inside `TR.N`, `TR.psi`.
**Rests on:** ClockAndRulerRules, HamiltonianMotion, HarmonicShares, RadialHarmonicExcess
-/

namespace Physics.Gravity.PerihelionFromTheShares

open Real Filter Topology Set MeasureTheory
open Physics.Gravity.TwoRulesGiveSchwarzschild

/-! ## 1. Areal radius and geodesic radial potential from `TR.N`, `TR.psi` -/

/-- The areal radius `R = ρ · ψ(M/ρ)²` built from the tower's ruler `ψ`. -/
noncomputable def arealR (M ρ : ℝ) : ℝ := ρ * psi (M / ρ) ^ 2

lemma arealR_eq (M ρ : ℝ) (hρ : ρ ≠ 0) :
    arealR M ρ = (2 * ρ + M) ^ 2 / (4 * ρ) := by
  unfold arealR
  rw [psi_isotropic]
  field_simp
  ring

lemma N_mul_psi_sq (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    N (M / ρ) * psi (M / ρ) ^ 2 = 1 - M ^ 2 / (4 * ρ ^ 2) := by
  have hU : -2 < M / ρ := by
    have : 0 ≤ M / ρ := by positivity
    linarith
  rw [N_isotropic M ρ hU, psi_isotropic]
  have h1 : 2 * ρ + M ≠ 0 := by positivity
  field_simp
  ring

lemma N_share_pos {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hhor : M < 2 * ρ) :
    0 < N (M / ρ) := by
  have hU : -2 < M / ρ := by
    have : 0 ≤ M / ρ := by positivity
    linarith
  rw [N_isotropic M ρ hU]
  have h1 : 0 < 1 - M / (2 * ρ) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hhor
  have h2 : 0 < 1 + M / (2 * ρ) := by positivity
  exact div_pos h1 h2

lemma psi_share_pos {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) :
    0 < psi (M / ρ) := by
  rw [psi_isotropic]
  positivity

lemma N_mul_psi_sq_pos (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) (hhor : M < 2 * ρ) :
    0 < N (M / ρ) * psi (M / ρ) ^ 2 :=
  mul_pos (N_share_pos hM hρ hhor) (sq_pos_of_pos (psi_share_pos hM hρ))

theorem arealR_hasDerivAt (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    HasDerivAt (fun r => arealR M r) (N (M / ρ) * psi (M / ρ) ^ 2) ρ := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have h1 : HasDerivAt (fun r : ℝ => (2 * r + M) ^ 2 / (4 * r))
      ((2 * (2 * ρ + M) * 2 * (4 * ρ) - (2 * ρ + M) ^ 2 * 4) / (4 * ρ) ^ 2) ρ := by
    have ha : HasDerivAt (fun r : ℝ => (2 * r + M) ^ 2) (2 * (2 * ρ + M) * 2) ρ := by
      have hlin : HasDerivAt (fun r : ℝ => 2 * r + M) 2 ρ := by
        simpa using ((hasDerivAt_id' ρ).const_mul 2).add_const M
      exact (hlin.pow 2).congr_deriv (by ring)
    have hb : HasDerivAt (fun r : ℝ => 4 * r) 4 ρ := by
      simpa using (hasDerivAt_id' ρ).const_mul 4
    exact ha.div hb (by positivity)
  have h2 : HasDerivAt (fun r => arealR M r)
      ((2 * (2 * ρ + M) * 2 * (4 * ρ) - (2 * ρ + M) ^ 2 * 4) / (4 * ρ) ^ 2) ρ := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact arealR_eq M r hr.ne'
  refine h2.congr_deriv ?_
  rw [N_mul_psi_sq M ρ hM hρ]
  field_simp
  ring

/-- Inverse of `ρ ↦ arealR M ρ` outside the horizon `M/2 < ρ`:
`isoRho M R = (R - M + √(R(R - 2M))) / 2`. -/
noncomputable def isoRho (M R : ℝ) : ℝ :=
  (R - M + Real.sqrt (R * (R - 2 * M))) / 2

lemma isoRho_gt_half_M {M R : ℝ} (hM : 0 < M) (hR : 2 * M < R) :
    M / 2 < isoRho M R := by
  unfold isoRho
  have hRpos : 0 < R := by linarith
  have hsub : 0 < R - 2 * M := by linarith
  have hpos : 0 < R * (R - 2 * M) := mul_pos hRpos hsub
  have hs : 0 < Real.sqrt (R * (R - 2 * M)) := Real.sqrt_pos.2 hpos
  linarith

theorem arealR_isoRho {M R : ℝ} (hM : 0 < M) (hR : 2 * M < R) :
    arealR M (isoRho M R) = R := by
  set ρ := isoRho M R
  have hρ : M / 2 < ρ := isoRho_gt_half_M hM hR
  have hρpos : 0 < ρ := by linarith
  have hs_nonneg : 0 ≤ R * (R - 2 * M) := by nlinarith
  have hsq : Real.sqrt (R * (R - 2 * M)) ^ 2 = R * (R - 2 * M) := Real.sq_sqrt hs_nonneg
  have h2ρ : 2 * ρ - (R - M) = Real.sqrt (R * (R - 2 * M)) := by
    unfold ρ isoRho; ring
  have hquad : (2 * ρ + M) ^ 2 = 4 * R * ρ := by
    have : (2 * ρ - (R - M)) ^ 2 = R * (R - 2 * M) := by rw [h2ρ, hsq]
    linarith
  rw [arealR_eq M ρ hρpos.ne', hquad]
  field_simp

theorem isoRho_hasDerivAt {M R : ℝ} (hM : 0 < M) (hR : 2 * M < R) :
    HasDerivAt (fun r => isoRho M r) (1 / (N (M / isoRho M R) * psi (M / isoRho M R) ^ 2)) R := by
  set ρ := isoRho M R
  have hρ : M / 2 < ρ := isoRho_gt_half_M hM hR
  have hρpos : 0 < ρ := by linarith
  have hjac : N (M / ρ) * psi (M / ρ) ^ 2 ≠ 0 :=
    (N_mul_psi_sq_pos M ρ hM.le hρpos (by linarith)).ne'
  have hRpos : 0 < R := by linarith
  have hsub : 0 < R - 2 * M := by linarith
  have harg : 0 < R * (R - 2 * M) := mul_pos hRpos hsub
  have hd_arg : HasDerivAt (fun r : ℝ => r * (r - 2 * M)) (2 * R - 2 * M) R := by
    have h1 := hasDerivAt_id' R
    have h2 := (hasDerivAt_id' R).sub_const (2 * M)
    refine (h1.mul h2).congr_deriv ?_; ring
  have hd_iso : HasDerivAt (fun r => isoRho M r)
      ((1 + (2 * R - 2 * M) / (2 * Real.sqrt (R * (R - 2 * M)))) / 2) R := by
    have h1 := ((hasDerivAt_id' R).sub_const M).add (hd_arg.sqrt harg.ne')
    exact (h1.div_const 2).congr_deriv (by ring)
  refine hd_iso.congr_deriv ?_
  have hspos : 0 < Real.sqrt (R * (R - 2 * M)) := Real.sqrt_pos.2 harg
  have hsq : Real.sqrt (R * (R - 2 * M)) ^ 2 = R * (R - 2 * M) := Real.sq_sqrt harg.le
  have hs_eq : Real.sqrt (R * (R - 2 * M)) = 2 * ρ - (R - M) := by
    unfold ρ isoRho; ring
  have hR_eq : R = (2 * ρ + M) ^ 2 / (4 * ρ) := by
    rw [← arealR_isoRho hM hR, arealR_eq M ρ hρpos.ne']
  have hNψ : N (M / ρ) * psi (M / ρ) ^ 2 = (4 * ρ ^ 2 - M ^ 2) / (4 * ρ ^ 2) := by
    rw [N_mul_psi_sq M ρ hM.le hρpos]; field_simp
  rw [hNψ]
  have hs2 : 2 * ρ - (R - M) = (4 * ρ ^ 2 - M ^ 2) / (4 * ρ) := by
    rw [hR_eq]; field_simp [hρpos.ne']; ring
  have hs_val : Real.sqrt (R * (R - 2 * M)) = (4 * ρ ^ 2 - M ^ 2) / (4 * ρ) := by
    rw [hs_eq, hs2]
  rw [hs_val, hR_eq]
  have h4ρM : 4 * ρ ^ 2 - M ^ 2 ≠ 0 := by nlinarith
  have h4ρM' : ρ ^ 2 * 4 - M ^ 2 ≠ 0 := by intro h; apply h4ρM; linarith
  have h4ρ : (4 * ρ : ℝ) ≠ 0 := by positivity
  field_simp [hρpos.ne', h4ρM, h4ρM', h4ρ]
  ring

/-- First-integral geodesic equations in the equatorial plane of the tower's isotropic metric
`ds² = -N(M/ρ)² dt² + ψ(M/ρ)⁴ (dρ² + ρ² dφ²)`. -/
def IsTowerGeodesic (M E L : ℝ) (t ρ φ : ℝ → ℝ) (τ : ℝ) : Prop :=
  DifferentiableAt ℝ t τ ∧ DifferentiableAt ℝ ρ τ ∧ DifferentiableAt ℝ φ τ ∧
  N (M / ρ τ) ^ 2 * deriv t τ = E ∧
  ρ τ ^ 2 * psi (M / ρ τ) ^ 4 * deriv φ τ = L ∧
  -(N (M / ρ τ) ^ 2 * deriv t τ ^ 2) +
    psi (M / ρ τ) ^ 4 * (deriv ρ τ ^ 2 + ρ τ ^ 2 * deriv φ τ ^ 2) = -1

/-- **Geodesic reduction to the areal radial potential via `TR.N_sq_areal`:**
`Ṙ² + (1 - 2M/R)(1 + L²/R²) = E²` for `R = arealR M ρ`. -/
theorem geodesic_areal_potential (M E L : ℝ) (t ρ φ : ℝ → ℝ) (τ : ℝ)
    (hM : 0 ≤ M) (hρ : 0 < ρ τ) (_hhor : M < 2 * ρ τ)
    (hGeo : IsTowerGeodesic M E L t ρ φ τ) :
    deriv (fun s => arealR M (ρ s)) τ ^ 2 +
      (1 - 2 * M / arealR M (ρ τ)) * (1 + L ^ 2 / arealR M (ρ τ) ^ 2) = E ^ 2 := by
  rcases hGeo with ⟨_, hρ_diff, _, hE, hL, hnorm⟩
  have hψpos : 0 < psi (M / ρ τ) := psi_share_pos hM hρ
  have hE2 : N (M / ρ τ) ^ 4 * deriv t τ ^ 2 = E ^ 2 := by
    calc N (M / ρ τ) ^ 4 * deriv t τ ^ 2
        = (N (M / ρ τ) ^ 2 * deriv t τ) ^ 2 := by ring
      _ = E ^ 2 := by rw [hE]
  have hL2 : ρ τ ^ 4 * psi (M / ρ τ) ^ 8 * deriv φ τ ^ 2 = L ^ 2 := by
    calc ρ τ ^ 4 * psi (M / ρ τ) ^ 8 * deriv φ τ ^ 2
        = (ρ τ ^ 2 * psi (M / ρ τ) ^ 4 * deriv φ τ) ^ 2 := by ring
      _ = L ^ 2 := by rw [hL]
  have hm := congrArg (fun z => N (M / ρ τ) ^ 2 * z) hnorm
  have hφ : N (M / ρ τ) ^ 2 * (psi (M / ρ τ) ^ 4 * (ρ τ ^ 2 * deriv φ τ ^ 2))
      = N (M / ρ τ) ^ 2 * (L ^ 2 / (ρ τ ^ 2 * psi (M / ρ τ) ^ 4)) := by
    rw [← hL2]
    field_simp [hρ.ne', hψpos.ne']
  have ht : N (M / ρ τ) ^ 2 * (N (M / ρ τ) ^ 2 * deriv t τ ^ 2) = E ^ 2 := by
    calc N (M / ρ τ) ^ 2 * (N (M / ρ τ) ^ 2 * deriv t τ ^ 2)
        = N (M / ρ τ) ^ 4 * deriv t τ ^ 2 := by ring
      _ = E ^ 2 := hE2
  have hiso : N (M / ρ τ) ^ 2 * psi (M / ρ τ) ^ 4 * deriv ρ τ ^ 2 +
      N (M / ρ τ) ^ 2 * (1 + L ^ 2 / (ρ τ ^ 2 * psi (M / ρ τ) ^ 4)) = E ^ 2 := by
    linarith [hm, hφ, ht]
  have hRderiv : HasDerivAt (fun s => arealR M (ρ s))
      (N (M / ρ τ) * psi (M / ρ τ) ^ 2 * deriv ρ τ) τ :=
    (arealR_hasDerivAt M (ρ τ) hM hρ).comp τ hρ_diff.hasDerivAt
  rw [hRderiv.deriv]
  have hNsq : N (M / ρ τ) ^ 2 = 1 - 2 * M / arealR M (ρ τ) :=
    N_sq_areal M (ρ τ) hρ hM
  have hRsq : arealR M (ρ τ) ^ 2 = ρ τ ^ 2 * psi (M / ρ τ) ^ 4 := by
    unfold arealR; ring
  rw [← hNsq, hRsq]
  calc (N (M / ρ τ) * psi (M / ρ τ) ^ 2 * deriv ρ τ) ^ 2 +
        N (M / ρ τ) ^ 2 * (1 + L ^ 2 / (ρ τ ^ 2 * psi (M / ρ τ) ^ 4))
      = N (M / ρ τ) ^ 2 * psi (M / ρ τ) ^ 4 * deriv ρ τ ^ 2 +
        N (M / ρ τ) ^ 2 * (1 + L ^ 2 / (ρ τ ^ 2 * psi (M / ρ τ) ^ 4)) := by ring
    _ = E ^ 2 := hiso

/-! ## 2. Exact Binet first integral and Binet ODE from the tower's shares -/

/-- **Binet first integral from `IsTowerGeodesic`:**
With `u = 1 / arealR M ρ` as a function of `φ`, any `C¹` tower geodesic with `L ≠ 0` satisfies
`(u')² = 2M u³ - u² + (2M / L²) u + (E² - 1) / L²`. -/
theorem tower_binet_first_integral (M E L : ℝ) (t ρ φ u_ang : ℝ → ℝ) (u' τ : ℝ)
    (hM : 0 ≤ M) (hρ : 0 < ρ τ) (hhor : M < 2 * ρ τ) (hL : L ≠ 0)
    (hGeo : IsTowerGeodesic M E L t ρ φ τ)
    (hu_eq : ∀ᶠ s in 𝓝 τ, u_ang (φ s) = 1 / arealR M (ρ s))
    (hu_der : HasDerivAt u_ang u' (φ τ)) :
    let u := u_ang (φ τ)
    u' ^ 2 = 2 * M * u ^ 3 - u ^ 2 + (2 * M / L ^ 2) * u + (E ^ 2 - 1) / L ^ 2 := by
  have hGeo' := hGeo
  rcases hGeo with ⟨_, hρ_diff, hφ_diff, _, hL_eq, _⟩
  have hpot := geodesic_areal_potential M E L t ρ φ τ hM hρ hhor hGeo'
  have hψpos : 0 < psi (M / ρ τ) := psi_share_pos hM hρ
  have hRpos : 0 < arealR M (ρ τ) := by
    unfold arealR; positivity
  have hR_der : HasDerivAt (fun s => arealR M (ρ s))
      (deriv (fun s => arealR M (ρ s)) τ) τ := by
    have hcomp := (arealR_hasDerivAt M (ρ τ) hM hρ).comp τ hρ_diff.hasDerivAt
    exact hcomp.congr_deriv hcomp.deriv.symm
  have hinv_der : HasDerivAt (fun s => 1 / arealR M (ρ s))
      (-deriv (fun s => arealR M (ρ s)) τ / arealR M (ρ τ) ^ 2) τ := by
    have := (hasDerivAt_const τ (1 : ℝ)).div hR_der hRpos.ne'
    refine this.congr_deriv ?_; ring
  have hcomp_der : HasDerivAt (fun s => u_ang (φ s)) (u' * deriv φ τ) τ :=
    hu_der.comp τ hφ_diff.hasDerivAt
  have hu_deriv_eq : u' * deriv φ τ =
      -deriv (fun s => arealR M (ρ s)) τ / arealR M (ρ τ) ^ 2 :=
    (hcomp_der.congr_of_eventuallyEq (EventuallyEq.symm hu_eq)).unique hinv_der
  have hRsq : arealR M (ρ τ) ^ 2 = ρ τ ^ 2 * psi (M / ρ τ) ^ 4 := by
    unfold arealR; ring
  have hL_R : arealR M (ρ τ) ^ 2 * deriv φ τ = L := by
    rw [hRsq]; exact hL_eq
  have hRdot : deriv (fun s => arealR M (ρ s)) τ = -L * u' := by
    have : -deriv (fun s => arealR M (ρ s)) τ = u' * (arealR M (ρ τ) ^ 2 * deriv φ τ) := by
      calc -deriv (fun s => arealR M (ρ s)) τ
          = (-deriv (fun s => arealR M (ρ s)) τ / arealR M (ρ τ) ^ 2) * arealR M (ρ τ) ^ 2 := by
              field_simp [hRpos.ne']
        _ = (u' * deriv φ τ) * arealR M (ρ τ) ^ 2 := by rw [hu_deriv_eq]
        _ = u' * (arealR M (ρ τ) ^ 2 * deriv φ τ) := by ring
    rw [hL_R] at this
    linarith
  have hu_val : u_ang (φ τ) = 1 / arealR M (ρ τ) := hu_eq.self_of_nhds
  rw [hu_val]
  set R := arealR M (ρ τ)
  have hR0 : R ≠ 0 := hRpos.ne'
  have hpot' : L ^ 2 * u' ^ 2 + (1 - 2 * M / R) * (1 + L ^ 2 / R ^ 2) = E ^ 2 := by
    have hpot_rw : (-L * u') ^ 2 + (1 - 2 * M / R) * (1 + L ^ 2 / R ^ 2) = E ^ 2 := by
      rw [← hRdot]; exact hpot
    calc L ^ 2 * u' ^ 2 + (1 - 2 * M / R) * (1 + L ^ 2 / R ^ 2)
        = (-L * u') ^ 2 + (1 - 2 * M / R) * (1 + L ^ 2 / R ^ 2) := by ring
      _ = E ^ 2 := hpot_rw
  field_simp [hL, hR0] at hpot' ⊢
  linarith

/-- Differentiating the Binet first integral yields the exact Binet ODE
`u'' + u = M / L² + 3 M u²` at every point with `u' ≠ 0`. -/
theorem tower_binet_ODE_of_first_integral {M E L φ : ℝ} {u u' u'' : ℝ → ℝ}
    (hFI : ∀ᶠ ψ in 𝓝 φ, u' ψ ^ 2 =
      2 * M * u ψ ^ 3 - u ψ ^ 2 + (2 * M / L ^ 2) * u ψ + (E ^ 2 - 1) / L ^ 2)
    (hu : HasDerivAt u (u' φ) φ) (hu' : HasDerivAt u' (u'' φ) φ) (hne : u' φ ≠ 0) :
    u'' φ + u φ = M / L ^ 2 + 3 * M * u φ ^ 2 := by
  have hlhs : HasDerivAt (fun ψ => u' ψ ^ 2) (2 * u' φ * u'' φ) φ := by
    simpa using hu'.fun_pow 2
  have hrhs : HasDerivAt
      (fun ψ => 2 * M * u ψ ^ 3 - u ψ ^ 2 + (2 * M / L ^ 2) * u ψ + (E ^ 2 - 1) / L ^ 2)
      ((6 * M * u φ ^ 2 - 2 * u φ + 2 * M / L ^ 2) * u' φ) φ := by
    have h3 : HasDerivAt (fun ψ => 2 * M * u ψ ^ 3) (6 * M * u φ ^ 2 * u' φ) φ := by
      have h := (hu.fun_pow 3).const_mul (2 * M)
      refine h.congr_deriv ?_; simp only [Nat.cast_ofNat]; ring
    have h2 : HasDerivAt (fun ψ => u ψ ^ 2) (2 * u φ * u' φ) φ := by
      simpa using hu.fun_pow 2
    have h1 : HasDerivAt (fun ψ => (2 * M / L ^ 2) * u ψ) ((2 * M / L ^ 2) * u' φ) φ :=
      hu.const_mul (2 * M / L ^ 2)
    have h0 := hasDerivAt_const φ ((E ^ 2 - 1) / L ^ 2)
    refine (((h3.sub h2).add h1).add h0).congr_deriv ?_; ring
  have heq : 2 * u' φ * u'' φ = (6 * M * u φ ^ 2 - 2 * u φ + 2 * M / L ^ 2) * u' φ :=
    (hlhs.congr_of_eventuallyEq (EventuallyEq.symm hFI)).unique hrhs
  have hmul : 2 * u' φ * (u'' φ + u φ - (M / L ^ 2 + 3 * M * u φ ^ 2)) = 0 := by
    calc 2 * u' φ * (u'' φ + u φ - (M / L ^ 2 + 3 * M * u φ ^ 2))
        = 2 * u' φ * u'' φ - (6 * M * u φ ^ 2 - 2 * u φ + 2 * M / L ^ 2) * u' φ := by ring
      _ = 0 := sub_eq_zero.2 heq
  have h2ne : 2 * u' φ ≠ 0 := mul_ne_zero two_ne_zero hne
  linarith [(mul_eq_zero.mp hmul).resolve_left h2ne]

/-! ## 3. Exact bound-orbit parameterization `(M, p, e)` and turning-point cubic factorization -/

/-- Exact squared angular momentum `L² = M p / (1 - M(3 + e²)/p)` of a bound Schwarzschild orbit
with semi-latus rectum `p` and eccentricity `e`. -/
noncomputable def orbitL_sq (M p e : ℝ) : ℝ :=
  M * p / (1 - M * (3 + e ^ 2) / p)

/-- Exact squared energy `E² = 1 - M(1 - e²)(1 - 4M/p) / (p(1 - M(3 + e²)/p))` of a bound
Schwarzschild orbit with semi-latus rectum `p` and eccentricity `e`. -/
noncomputable def orbitE_sq (M p e : ℝ) : ℝ :=
  1 - M * (1 - e ^ 2) * (1 - 4 * M / p) / (p * (1 - M * (3 + e ^ 2) / p))

lemma bound_orbit_denom_pos {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    0 < 1 - M * (3 + e ^ 2) / p := by
  have hp_pos : 0 < p := by nlinarith
  have hlt : M * (3 + e ^ 2) < p := by
    have h1 : 3 + e ^ 2 ≤ 6 + 2 * e := by nlinarith
    nlinarith
  rw [sub_pos, div_lt_one hp_pos]
  exact hlt

lemma orbitL_sq_pos {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    0 < orbitL_sq M p e := by
  have hp_pos : 0 < p := by nlinarith
  have hden := bound_orbit_denom_pos hM he0 he1 hp
  unfold orbitL_sq
  positivity

lemma orbitE_sq_pos_lt_one {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    0 < orbitE_sq M p e ∧ orbitE_sq M p e < 1 := by
  have hp_pos : 0 < p := by nlinarith
  have hden := bound_orbit_denom_pos hM he0 he1 hp
  have hden_ne : 1 - M * (3 + e ^ 2) / p ≠ 0 := hden.ne'
  have hp4 : 4 * M < p := by nlinarith
  have h1m4 : 0 < 1 - 4 * M / p := by
    rw [sub_pos, div_lt_one hp_pos]; exact hp4
  have h1e2 : 0 < 1 - e ^ 2 := by nlinarith
  have hden_eq : 1 - M * (3 + e ^ 2) / p = (p - M * (3 + e ^ 2)) / p := by
    field_simp [hp_pos.ne']
  have hpm_pos : 0 < p - M * (3 + e ^ 2) := by
    have : 0 < (p - M * (3 + e ^ 2)) / p := hden_eq ▸ hden
    exact (div_pos_iff_of_pos_right hp_pos).1 this
  constructor
  · unfold orbitE_sq
    have hrew : 1 - M * (1 - e ^ 2) * (1 - 4 * M / p) / (p * (1 - M * (3 + e ^ 2) / p)) =
        ((p - 2 * M * (1 + e)) * (p - 2 * M * (1 - e))) /
          (p ^ 2 * (1 - M * (3 + e ^ 2) / p)) := by
      rw [hden_eq]
      field_simp [hp_pos.ne', hpm_pos.ne']
      ring
    rw [hrew]
    have hfa : 0 < p - 2 * M * (1 + e) := by nlinarith
    have hfb : 0 < p - 2 * M * (1 - e) := by nlinarith
    positivity
  · unfold orbitE_sq
    linarith [show 0 < M * (1 - e ^ 2) * (1 - 4 * M / p) / (p * (1 - M * (3 + e ^ 2) / p))
      by positivity]

/-- **Exact cubic factorization of the Binet first integral:**
`2M u³ - u² + (2M/L²) u + (E² - 1)/L² = 2M (u - (1-e)/p)((1+e)/p - u)(1/(2M) - 2/p - u)`. -/
theorem binet_cubic_factor {M p e u : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    let L2 := orbitL_sq M p e
    let E2 := orbitE_sq M p e
    2 * M * u ^ 3 - u ^ 2 + (2 * M / L2) * u + (E2 - 1) / L2 =
      2 * M * (u - (1 - e) / p) * ((1 + e) / p - u) * (1 / (2 * M) - 2 / p - u) := by
  have hp_pos : 0 < p := by nlinarith
  have hden := bound_orbit_denom_pos hM he0 he1 hp
  have hden_eq : 1 - M * (3 + e ^ 2) / p = (p - M * (3 + e ^ 2)) / p := by
    field_simp [hp_pos.ne']
  have hpm_pos : 0 < p - M * (3 + e ^ 2) := by
    have : 0 < (p - M * (3 + e ^ 2)) / p := hden_eq ▸ hden
    exact (div_pos_iff_of_pos_right hp_pos).1 this
  unfold orbitL_sq orbitE_sq
  rw [hden_eq]
  field_simp [hM.ne', hp_pos.ne', hpm_pos.ne']
  ring

/-- **Exact trigonometric substitution identity:**
For `u = (1 - e cos θ) / p`,
`2M (u - (1-e)/p)((1+e)/p - u)(1/(2M) - 2/p - u) = (e sin θ / p)² · (1 - (2M/p)(3 - e cos θ))`. -/
theorem binet_theta_identity {M p e θ : ℝ} (hM : 0 < M) (hp : p ≠ 0) :
    let u := (1 - e * Real.cos θ) / p
    2 * M * (u - (1 - e) / p) * ((1 + e) / p - u) * (1 / (2 * M) - 2 / p - u) =
      (e * Real.sin θ / p) ^ 2 * (1 - (2 * M / p) * (3 - e * Real.cos θ)) := by
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hM.ne', hp]
  rw [hsin2]
  ring

/-! ## 4. Exact apsidal angle integral for ANY monotone half-orbit & global orbit existence -/

/-- The radial integrand `1 / √(1 - (2M/p)(3 - e cos θ))` in the exact Schwarzschild apsidal angle. -/
noncomputable def radDenom (M p e θ : ℝ) : ℝ :=
  1 - (2 * M / p) * (3 - e * Real.cos θ)

/-- `1 / √(1 - (2M/p)(3 - e cos θ))`. -/
noncomputable def apsidalIntegrand (M p e θ : ℝ) : ℝ :=
  1 / Real.sqrt (radDenom M p e θ)

/-- Exact full-revolution apsidal angle `2 ∫₀^π dθ / √(1 - (2M/p)(3 - e cos θ))`. -/
noncomputable def apsidalAngle (M p e : ℝ) : ℝ :=
  2 * ∫ θ in (0 : ℝ)..Real.pi, apsidalIntegrand M p e θ

lemma radDenom_bounds {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) (θ : ℝ) :
    1 - 2 * (3 + e) * M / p ≤ radDenom M p e θ ∧
    0 < 1 - 2 * (3 + e) * M / p ∧
    0 < radDenom M p e θ ∧
    radDenom M p e θ ≤ 1 := by
  have hp_pos : 0 < p := by nlinarith
  have hcos_lb : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos_ub : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have h1 : 1 - 2 * (3 + e) * M / p ≤ radDenom M p e θ := by
    unfold radDenom
    have hle : (2 * M / p) * (3 - e * Real.cos θ) ≤ 2 * (3 + e) * M / p := by
      have h3e : 3 - e * Real.cos θ ≤ 3 + e := by nlinarith
      have h2Mp : 0 ≤ 2 * M / p := by positivity
      calc (2 * M / p) * (3 - e * Real.cos θ) ≤ (2 * M / p) * (3 + e) :=
            mul_le_mul_of_nonneg_left h3e h2Mp
        _ = 2 * (3 + e) * M / p := by ring
    linarith
  have h2 : 0 < 1 - 2 * (3 + e) * M / p := by
    rw [sub_pos, div_lt_one hp_pos]
    linarith
  have h3 : 0 < radDenom M p e θ := lt_of_lt_of_le h2 h1
  have h4 : radDenom M p e θ ≤ 1 := by
    unfold radDenom
    have h3e : 0 ≤ 3 - e * Real.cos θ := by nlinarith
    have h2Mp : 0 ≤ 2 * M / p := by positivity
    linarith [mul_nonneg h2Mp h3e]
  exact ⟨h1, h2, h3, h4⟩

lemma continuous_radDenom (M p e : ℝ) : Continuous (radDenom M p e) := by
  unfold radDenom; fun_prop

lemma continuous_apsidalIntegrand {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    Continuous (apsidalIntegrand M p e) := by
  unfold apsidalIntegrand
  refine continuous_const.div (continuous_radDenom M p e).sqrt ?_
  intro θ
  exact (Real.sqrt_pos.2 (radDenom_bounds hM he0 he1 hp θ).2.2.1).ne'

lemma apsidalIntegrand_ge_one {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) (θ : ℝ) :
    1 ≤ apsidalIntegrand M p e θ := by
  have hb := radDenom_bounds hM he0 he1 hp θ
  have hs_pos : 0 < Real.sqrt (radDenom M p e θ) := Real.sqrt_pos.2 hb.2.2.1
  have hs_le : Real.sqrt (radDenom M p e θ) ≤ 1 := Real.sqrt_le_one.2 hb.2.2.2
  unfold apsidalIntegrand
  exact one_le_div hs_pos |>.mpr hs_le

/-- **Universal half-orbit apsidal angle from `IsTowerGeodesic`:**
For ANY `0 < e < 1`, `(6 + 2e)M < p`, and ANY `C¹` trajectory `(t, ρ, φ)` satisfying
`IsTowerGeodesic M E L t ρ φ τ` on `[τ₁, τ₂]` moving monotonically from apoapsis
`arealR M (ρ τ₁) = p / (1 - e)` to periapsis `arealR M (ρ τ₂) = p / (1 + e)`,
the elapsed azimuthal angle is `φ τ₂ - φ τ₁ = apsidalAngle M p e / 2`. -/
theorem half_orbit_apsidal_angle {M p e : ℝ} (hM : 0 < M) (he0 : 0 < e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p)
    (t ρ φ : ℝ → ℝ) (τ₁ τ₂ : ℝ) (hτ : τ₁ < τ₂)
    (hρ_dom : ∀ τ ∈ Icc τ₁ τ₂, M / 2 < ρ τ)
    (hGeo : ∀ τ ∈ Icc τ₁ τ₂,
      IsTowerGeodesic M (Real.sqrt (orbitE_sq M p e)) (Real.sqrt (orbitL_sq M p e)) t ρ φ τ)
    (hapo : arealR M (ρ τ₁) = p / (1 - e))
    (hperi : arealR M (ρ τ₂) = p / (1 + e))
    (hR_range : ∀ τ ∈ Ioo τ₁ τ₂, p / (1 + e) < arealR M (ρ τ) ∧ arealR M (ρ τ) < p / (1 - e))
    (hR_mono : ∀ τ ∈ Ioo τ₁ τ₂, deriv (fun s => arealR M (ρ s)) τ < 0) :
    φ τ₂ - φ τ₁ = apsidalAngle M p e / 2 := by
  set L := Real.sqrt (orbitL_sq M p e)
  set E := Real.sqrt (orbitE_sq M p e)
  have hp_pos : 0 < p := by nlinarith
  have hLsq_pos : 0 < orbitL_sq M p e := orbitL_sq_pos hM he0.le he1 hp
  have hL_pos : 0 < L := Real.sqrt_pos.2 hLsq_pos
  have hL_sq : L ^ 2 = orbitL_sq M p e := Real.sq_sqrt hLsq_pos.le
  have hEsq_pos : 0 < orbitE_sq M p e := (orbitE_sq_pos_lt_one hM he0.le he1 hp).1
  have hE_sq : E ^ 2 = orbitE_sq M p e := Real.sq_sqrt hEsq_pos.le
  let G : ℝ → ℝ := fun θ => ∫ s in (0 : ℝ)..θ, apsidalIntegrand M p e s
  let u : ℝ → ℝ := fun τ => 1 / arealR M (ρ τ)
  let c : ℝ → ℝ := fun τ => (1 - p * u τ) / e
  let θ : ℝ → ℝ := fun τ => Real.arccos (c τ)
  have hcont_f : Continuous (apsidalIntegrand M p e) :=
    continuous_apsidalIntegrand hM he0.le he1 hp
  have hG_der : ∀ x : ℝ, HasDerivAt G (apsidalIntegrand M p e x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hcont_f.intervalIntegrable 0 x)
      (hcont_f.stronglyMeasurableAtFilter volume (𝓝 x)) hcont_f.continuousAt
  have hcont_G : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG_der x).continuousAt
  have hρ_cont : ContinuousOn ρ (Icc τ₁ τ₂) := fun τ hτm =>
    (hGeo τ hτm).2.1.continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc τ₁ τ₂) := fun τ hτm =>
    (hGeo τ hτm).2.2.1.continuousAt.continuousWithinAt
  have hR_pos_on : ∀ τ ∈ Icc τ₁ τ₂, 0 < arealR M (ρ τ) := fun τ hτm => by
    have hρp : 0 < ρ τ := by linarith [hρ_dom τ hτm]
    unfold arealR; positivity [psi_share_pos hM.le hρp]
  have hR_cont : ContinuousOn (fun τ => arealR M (ρ τ)) (Icc τ₁ τ₂) := by
    refine ContinuousOn.mul hρ_cont ?_
    refine ContinuousOn.pow ?_ 2
    have hEq : Set.EqOn (fun τ => psi (M / ρ τ)) (fun τ => 1 + M / (2 * ρ τ)) (Icc τ₁ τ₂) := by
      intro τ _; exact psi_isotropic M (ρ τ)
    refine ContinuousOn.congr ?_ hEq
    exact continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul hρ_cont)
      (fun τ hτm => (by linarith [hρ_dom τ hτm] : 2 * ρ τ ≠ 0)))
  have hu_cont : ContinuousOn u (Icc τ₁ τ₂) :=
    continuousOn_const.div hR_cont (fun τ hτm => (hR_pos_on τ hτm).ne')
  have hc_cont : ContinuousOn c (Icc τ₁ τ₂) :=
    (continuousOn_const.sub (continuousOn_const.mul hu_cont)).div_const e
  have hθ_cont : ContinuousOn θ (Icc τ₁ τ₂) :=
    Real.continuous_arccos.continuousOn.comp hc_cont (mapsTo_univ _ _)
  have hdiff_cont : ContinuousOn (fun τ => G (θ τ) - φ τ) (Icc τ₁ τ₂) :=
    (hcont_G.continuousOn.comp hθ_cont (mapsTo_univ _ _)).sub hφ_cont
  -- Check derivative of G(θ(τ)) - φ(τ) is 0 on (τ₁, τ₂)
  have hdiff_der : ∀ τ ∈ Ioo τ₁ τ₂, HasDerivAt (fun s => G (θ s) - φ s) 0 τ := by
    intro τ hτm
    have hτ_icc : τ ∈ Icc τ₁ τ₂ := Ioo_subset_Icc_self hτm
    have hρp : 0 < ρ τ := by linarith [hρ_dom τ hτ_icc]
    have hhor : M < 2 * ρ τ := by linarith [hρ_dom τ hτ_icc]
    have hGeoτ := hGeo τ hτ_icc
    have hρ_diff : DifferentiableAt ℝ ρ τ := hGeoτ.2.1
    have hφ_diff : DifferentiableAt ℝ φ τ := hGeoτ.2.2.1
    have hR_val_pos : 0 < arealR M (ρ τ) := hR_pos_on τ hτ_icc
    have hR_der : HasDerivAt (fun s => arealR M (ρ s))
        (deriv (fun s => arealR M (ρ s)) τ) τ := by
      have hcomp := (arealR_hasDerivAt M (ρ τ) hM.le hρp).comp τ hρ_diff.hasDerivAt
      exact hcomp.congr_deriv hcomp.deriv.symm
    have hu_der : HasDerivAt u (-deriv (fun s => arealR M (ρ s)) τ / arealR M (ρ τ) ^ 2) τ := by
      have := (hasDerivAt_const τ (1 : ℝ)).div hR_der hR_val_pos.ne'
      refine this.congr_deriv ?_; ring
    set Rτ := arealR M (ρ τ)
    set Rdot := deriv (fun s => arealR M (ρ s)) τ
    have hRdot_neg : Rdot < 0 := hR_mono τ hτm
    have hu_dot_pos : 0 < -Rdot / Rτ ^ 2 := by
      have : 0 < -Rdot := by linarith
      positivity
    have hR_bds := hR_range τ hτm
    have hu_bds : (1 - e) / p < u τ ∧ u τ < (1 + e) / p := by
      have h1me : 0 < 1 - e := by linarith
      have h1pe : 0 < 1 + e := by linarith
      change (1 - e) / p < 1 / Rτ ∧ 1 / Rτ < (1 + e) / p
      constructor
      · rw [div_lt_div_iff₀ hp_pos hR_val_pos]
        have hlt : Rτ * (1 - e) < p := (lt_div_iff₀ h1me).1 hR_bds.2
        linarith
      · rw [div_lt_div_iff₀ hR_val_pos hp_pos]
        have hlt : p < Rτ * (1 + e) := (div_lt_iff₀ h1pe).1 hR_bds.1
        linarith
    have hc_bds : -1 < c τ ∧ c τ < 1 := by
      have hpu1 : 1 - e < p * u τ := (div_lt_iff₀' hp_pos).1 hu_bds.1
      have hpu2 : p * u τ < 1 + e := (lt_div_iff₀' hp_pos).1 hu_bds.2
      change -1 < (1 - p * u τ) / e ∧ (1 - p * u τ) / e < 1
      constructor
      · rw [lt_div_iff₀ he0]; linarith
      · rw [div_lt_one he0]; linarith
    have hc_ne_m1 : c τ ≠ -1 := hc_bds.1.ne'
    have hc_ne_1 : c τ ≠ 1 := hc_bds.2.ne
    have hc_der : HasDerivAt c (-(p / e) * (-Rdot / Rτ ^ 2)) τ := by
      have := ((hasDerivAt_const τ (1 : ℝ)).sub (hu_der.const_mul p)).div_const e
      refine this.congr_deriv ?_; ring
    have hθ_der : HasDerivAt θ
        (-(1 / Real.sqrt (1 - c τ ^ 2)) * (-(p / e) * (-Rdot / Rτ ^ 2))) τ :=
      (Real.hasDerivAt_arccos hc_ne_m1 hc_ne_1).comp τ hc_der
    have hcosθ : Real.cos (θ τ) = c τ := Real.cos_arccos hc_bds.1.le hc_bds.2.le
    have hu_of_θ : u τ = (1 - e * Real.cos (θ τ)) / p := by
      rw [hcosθ]; dsimp only [c]; field_simp [he0.ne', hp_pos.ne']; ring
    have h1mc2 : 1 - c τ ^ 2 = p ^ 2 / e ^ 2 * ((u τ - (1 - e) / p) * ((1 + e) / p - u τ)) := by
      dsimp only [c]; field_simp [he0.ne', hp_pos.ne']; ring
    have hfac_pos : 0 < (u τ - (1 - e) / p) * ((1 + e) / p - u τ) :=
      mul_pos (by linarith [hu_bds.1]) (by linarith [hu_bds.2])
    have hu3_pos : 0 < 1 / (2 * M) - 2 / p - u τ := by
      have h1 : (1 + e) / p < 1 / (2 * M) - 2 / p := by
        have : (6 + 2 * e) * M < p := hp
        rw [lt_sub_iff_add_lt]
        have hsum : (1 + e) / p + 2 / p = (3 + e) / p := by ring
        rw [hsum, div_lt_div_iff₀ hp_pos (by positivity)]
        linarith
      linarith [hu_bds.2]
    have hpot := geodesic_areal_potential M E L t ρ φ τ hM.le hρp hhor hGeoτ
    have hRsq : Rτ ^ 2 = ρ τ ^ 2 * psi (M / ρ τ) ^ 4 := by
      unfold Rτ arealR; ring
    have hφdot_eq : deriv φ τ = L * u τ ^ 2 := by
      have hL_R : Rτ ^ 2 * deriv φ τ = L := by rw [hRsq]; exact hGeoτ.2.2.2.2.1
      change deriv φ τ = L * (1 / Rτ) ^ 2
      rw [← hL_R]
      field_simp [hR_val_pos.ne']
    have hRdot_sq : Rdot ^ 2 = L ^ 2 * (2 * M * u τ ^ 3 - u τ ^ 2 +
        (2 * M / L ^ 2) * u τ + (E ^ 2 - 1) / L ^ 2) := by
      have hu_def : u τ = 1 / Rτ := rfl
      have hpot_u : Rdot ^ 2 + (1 - 2 * M * u τ) * (1 + L ^ 2 * u τ ^ 2) = E ^ 2 := by
        rw [hu_def]
        have h1 : 2 * M * (1 / Rτ) = 2 * M / Rτ := by ring
        have h2 : L ^ 2 * (1 / Rτ) ^ 2 = L ^ 2 / Rτ ^ 2 := by ring
        rw [h1, h2]; exact hpot
      have hL2ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
      field_simp [hL2ne]
      linarith
    have hcub := binet_cubic_factor hM he0.le he1 hp (u := u τ)
    rw [← hL_sq, ← hE_sq] at hcub
    have hRdot_cub : (-Rdot / Rτ ^ 2) ^ 2 =
        deriv φ τ ^ 2 * (2 * M * (u τ - (1 - e) / p) * ((1 + e) / p - u τ) *
          (1 / (2 * M) - 2 / p - u τ)) := by
      rw [← hcub, hφdot_eq]
      have h1 : (-Rdot / Rτ ^ 2) ^ 2 = Rdot ^ 2 * u τ ^ 4 := by
        change (-Rdot / Rτ ^ 2) ^ 2 = Rdot ^ 2 * (1 / Rτ) ^ 4
        field_simp [hR_val_pos.ne']
      rw [h1, hRdot_sq]
      ring
    have h2Mu3 : 2 * M * (1 / (2 * M) - 2 / p - u τ) = radDenom M p e (θ τ) := by
      rw [hu_of_θ]
      unfold radDenom
      field_simp [hM.ne', hp_pos.ne']
      ring
    have hθ_sq : (-Rdot / Rτ ^ 2) ^ 2 =
        deriv φ τ ^ 2 * ((u τ - (1 - e) / p) * ((1 + e) / p - u τ)) * radDenom M p e (θ τ) := by
      rw [hRdot_cub, ← h2Mu3]
      ring
    have h1mc2_pos : 0 < 1 - c τ ^ 2 := by
      have h1 : 0 < 1 - c τ := sub_pos.2 hc_bds.2
      have h2 : 0 < 1 + c τ := by linarith [hc_bds.1]
      have hsq : 1 - c τ ^ 2 = (1 - c τ) * (1 + c τ) := by ring
      rw [hsq]
      exact mul_pos h1 h2
    have hrad_pos : 0 < radDenom M p e (θ τ) :=
      (radDenom_bounds hM he0.le he1 hp (θ τ)).2.2.1
    have hφdot_pos : 0 < deriv φ τ := by
      rw [hφdot_eq]
      have hu_pos : 0 < u τ := by change 0 < 1 / Rτ; positivity
      positivity
    have hs1mc2 : Real.sqrt (1 - c τ ^ 2) =
        (p / e) * Real.sqrt ((u τ - (1 - e) / p) * ((1 + e) / p - u τ)) := by
      have h1mc2' : 1 - c τ ^ 2 =
          (p / e) ^ 2 * ((u τ - (1 - e) / p) * ((1 + e) / p - u τ)) := by
        rw [h1mc2]; ring
      rw [h1mc2', Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hθ_lhs : -Rdot / Rτ ^ 2 =
        deriv φ τ * Real.sqrt ((u τ - (1 - e) / p) * ((1 + e) / p - u τ)) *
          Real.sqrt (radDenom M p e (θ τ)) := by
      have hsq_eq : (-Rdot / Rτ ^ 2) ^ 2 =
          (deriv φ τ * Real.sqrt ((u τ - (1 - e) / p) * ((1 + e) / p - u τ)) *
            Real.sqrt (radDenom M p e (θ τ))) ^ 2 := by
        rw [hθ_sq, mul_pow, mul_pow, Real.sq_sqrt hfac_pos.le, Real.sq_sqrt hrad_pos.le]
      have hpos1 : 0 ≤ -Rdot / Rτ ^ 2 := hu_dot_pos.le
      have hpos2 : 0 ≤ deriv φ τ * Real.sqrt ((u τ - (1 - e) / p) * ((1 + e) / p - u τ)) *
          Real.sqrt (radDenom M p e (θ τ)) := by positivity
      exact (sq_eq_sq₀ hpos1 hpos2).1 hsq_eq
    have hθ_simp : -(1 / Real.sqrt (1 - c τ ^ 2)) * (-(p / e) * (-Rdot / Rτ ^ 2)) =
        deriv φ τ * Real.sqrt (radDenom M p e (θ τ)) := by
      rw [hs1mc2, hθ_lhs]
      have hsf_pos : 0 < Real.sqrt ((u τ - (1 - e) / p) * ((1 + e) / p - u τ)) :=
        Real.sqrt_pos.2 hfac_pos
      set S := Real.sqrt ((u τ - (1 - e) / p) * ((1 + e) / p - u τ))
      field_simp [he0.ne', hp_pos.ne', hsf_pos.ne']
    have hGθ_der : HasDerivAt (fun s => G (θ s))
        (apsidalIntegrand M p e (θ τ) * (deriv φ τ * Real.sqrt (radDenom M p e (θ τ)))) τ :=
      (hG_der (θ τ)).comp τ (hθ_der.congr_deriv hθ_simp)
    have hGθ_val : apsidalIntegrand M p e (θ τ) *
        (deriv φ τ * Real.sqrt (radDenom M p e (θ τ))) = deriv φ τ := by
      unfold apsidalIntegrand
      have hsr_pos : 0 < Real.sqrt (radDenom M p e (θ τ)) := Real.sqrt_pos.2 hrad_pos
      field_simp [hsr_pos.ne']
    exact ((hGθ_der.congr_deriv hGθ_val).sub hφ_diff.hasDerivAt).congr_deriv (sub_self _)
  obtain ⟨τ₀, _, hτ₀⟩ := exists_hasDerivAt_eq_slope (fun τ => G (θ τ) - φ τ) (fun _ => 0)
    hτ hdiff_cont hdiff_der
  have hconst : (G (θ τ₂) - φ τ₂) - (G (θ τ₁) - φ τ₁) = 0 := by
    have := (div_eq_zero_iff.1 hτ₀.symm).resolve_right (sub_ne_zero.2 hτ.ne')
    exact this
  have hθ₁ : θ τ₁ = 0 := by
    have h1me : 1 - e ≠ 0 := by linarith
    have hc1 : c τ₁ = 1 := by
      dsimp only [c, u]
      rw [hapo]
      field_simp [hp_pos.ne', h1me, he0.ne']
      ring
    dsimp only [θ]
    rw [hc1, Real.arccos_one]
  have hθ₂ : θ τ₂ = Real.pi := by
    have h1pe : 1 + e ≠ 0 := by linarith
    have hc2 : c τ₂ = -1 := by
      dsimp only [c, u]
      rw [hperi]
      field_simp [hp_pos.ne', h1pe, he0.ne']
      ring
    dsimp only [θ]
    rw [hc2, Real.arccos_neg_one]
  have hG0 : G 0 = 0 := by dsimp only [G]; simp
  have hGpi : G Real.pi = apsidalAngle M p e / 2 := by
    unfold apsidalAngle; dsimp only [G]; ring
  rw [hθ₁, hθ₂, hG0] at hconst
  linarith

/-! ### Global geodesic orbit construction for ALL `0 ≤ e < 1` -/

noncomputable def uTheta (p e θ : ℝ) : ℝ := (1 - e * Real.cos θ) / p

noncomputable def RTheta (p e θ : ℝ) : ℝ := 1 / uTheta p e θ

noncomputable def rhoTheta (M p e θ : ℝ) : ℝ := isoRho M (RTheta p e θ)

noncomputable def phiTheta (M p e θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..θ, apsidalIntegrand M p e s

noncomputable def tauTheta (M p e θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..θ, apsidalIntegrand M p e s / (Real.sqrt (orbitL_sq M p e) * uTheta p e s ^ 2)

noncomputable def tTheta (M p e θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..θ, Real.sqrt (orbitE_sq M p e) * apsidalIntegrand M p e s /
    (N (M / rhoTheta M p e s) ^ 2 * Real.sqrt (orbitL_sq M p e) * uTheta p e s ^ 2)

lemma uTheta_pos {p e : ℝ} (hp : 0 < p) (he0 : 0 ≤ e) (he1 : e < 1) (θ : ℝ) :
    (1 - e) / p ≤ uTheta p e θ ∧ uTheta p e θ ≤ (1 + e) / p ∧ 0 < uTheta p e θ := by
  have hcos1 := Real.cos_le_one θ
  have hcos2 := Real.neg_one_le_cos θ
  have h1 : (1 - e) / p ≤ uTheta p e θ := by
    unfold uTheta
    rw [div_le_div_iff_of_pos_right hp]
    nlinarith
  have h2 : uTheta p e θ ≤ (1 + e) / p := by
    unfold uTheta
    rw [div_le_div_iff_of_pos_right hp]
    nlinarith
  have h3 : 0 < uTheta p e θ := by
    unfold uTheta
    have : e * Real.cos θ < 1 := by nlinarith
    exact div_pos (by linarith) hp
  exact ⟨h1, h2, h3⟩

lemma RTheta_gt_2M {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) (θ : ℝ) :
    2 * M < RTheta p e θ := by
  have hp_pos : 0 < p := by nlinarith
  have hu := uTheta_pos hp_pos he0 he1 θ
  unfold RTheta
  rw [lt_one_div (by positivity) hu.2.2]
  have h2M : 2 * M * ((1 + e) / p) < 1 := by
    rw [← mul_div_assoc, div_lt_one hp_pos]
    nlinarith
  have hle : uTheta p e θ < 1 / (2 * M) := by
    rw [lt_div_iff₀ (by positivity)]
    have hmul : 2 * M * uTheta p e θ ≤ 2 * M * ((1 + e) / p) :=
      mul_le_mul_of_nonneg_left hu.2.1 (by positivity)
    linarith
  exact hle

lemma continuous_uTheta (p e : ℝ) : Continuous (uTheta p e) := by
  unfold uTheta; fun_prop

lemma continuous_rhoTheta {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    Continuous (rhoTheta M p e) := by
  have hp_pos : 0 < p := by nlinarith
  have hR_cont : Continuous (RTheta p e) := by
    unfold RTheta
    refine continuous_const.div (continuous_uTheta p e) ?_
    intro θ; exact (uTheta_pos hp_pos he0 he1 θ).2.2.ne'
  unfold rhoTheta isoRho
  refine Continuous.div_const ?_ 2
  refine (hR_cont.sub continuous_const).add (Continuous.sqrt ?_)
  exact hR_cont.mul (hR_cont.sub continuous_const)

lemma continuous_tauIntegrand {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    Continuous (fun s => apsidalIntegrand M p e s / (Real.sqrt (orbitL_sq M p e) * uTheta p e s ^ 2)) := by
  have hp_pos : 0 < p := by nlinarith
  have hL_pos : 0 < Real.sqrt (orbitL_sq M p e) :=
    Real.sqrt_pos.2 (orbitL_sq_pos hM he0 he1 hp)
  refine (continuous_apsidalIntegrand hM he0 he1 hp).div ?_ ?_
  · exact continuous_const.mul ((continuous_uTheta p e).pow 2)
  · intro s
    have hu_pos := (uTheta_pos hp_pos he0 he1 s).2.2
    positivity

lemma continuous_tIntegrand {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    Continuous (fun s => Real.sqrt (orbitE_sq M p e) * apsidalIntegrand M p e s /
      (N (M / rhoTheta M p e s) ^ 2 * Real.sqrt (orbitL_sq M p e) * uTheta p e s ^ 2)) := by
  have hp_pos : 0 < p := by nlinarith
  have hL_pos : 0 < Real.sqrt (orbitL_sq M p e) :=
    Real.sqrt_pos.2 (orbitL_sq_pos hM he0 he1 hp)
  have hρ_cont := continuous_rhoTheta hM he0 he1 hp
  have hN_cont : Continuous (fun s => N (M / rhoTheta M p e s)) := by
    have hN_eq : (fun s => N (M / rhoTheta M p e s)) =
        fun s => (1 - M / (2 * rhoTheta M p e s)) / (1 + M / (2 * rhoTheta M p e s)) := by
      funext s
      have hρ : M / 2 < rhoTheta M p e s := isoRho_gt_half_M hM (RTheta_gt_2M hM he0 he1 hp s)
      have hρp : 0 < rhoTheta M p e s := by linarith
      have hU : -2 < M / rhoTheta M p e s := by
        have : 0 ≤ M / rhoTheta M p e s := by positivity
        linarith
      exact N_isotropic M (rhoTheta M p e s) hU
    rw [hN_eq]
    refine (continuous_const.sub (continuous_const.div (continuous_const.mul hρ_cont) ?_)).div
      (continuous_const.add (continuous_const.div (continuous_const.mul hρ_cont) ?_)) ?_
    · intro s
      unfold rhoTheta
      exact (by linarith [isoRho_gt_half_M hM (RTheta_gt_2M hM he0 he1 hp s)] :
        0 < 2 * isoRho M (RTheta p e s)).ne'
    · intro s
      unfold rhoTheta
      exact (by linarith [isoRho_gt_half_M hM (RTheta_gt_2M hM he0 he1 hp s)] :
        0 < 2 * isoRho M (RTheta p e s)).ne'
    · intro s
      have hρ : M / 2 < rhoTheta M p e s := isoRho_gt_half_M hM (RTheta_gt_2M hM he0 he1 hp s)
      have hρp : 0 < rhoTheta M p e s := by linarith
      positivity
  refine (continuous_const.mul (continuous_apsidalIntegrand hM he0 he1 hp)).div ?_ ?_
  · exact ((hN_cont.pow 2).mul continuous_const).mul ((continuous_uTheta p e).pow 2)
  · intro s
    have hρ : M / 2 < rhoTheta M p e s := isoRho_gt_half_M hM (RTheta_gt_2M hM he0 he1 hp s)
    have hρp : 0 < rhoTheta M p e s := by linarith
    have hhor : M < 2 * rhoTheta M p e s := by linarith
    have hNpos := N_share_pos hM.le hρp hhor
    have hu_pos := (uTheta_pos hp_pos he0 he1 s).2.2
    positivity

lemma strictMono_and_surj_of_deriv_ge {f f' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hfc : ∀ x : ℝ, c ≤ f' x) :
    StrictMono f ∧ Function.Surjective f := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hmono : StrictMono f := by
    intro a b hab
    obtain ⟨m, _, hm⟩ := exists_hasDerivAt_eq_slope f f' hab hcont.continuousOn
      (fun x _ => hf x)
    have hpos : 0 < f' m := lt_of_lt_of_le hc (hfc m)
    have : 0 < (f b - f a) / (b - a) := hm ▸ hpos
    have hba : 0 < b - a := sub_pos.2 hab
    linarith [(lt_div_iff₀ hba).1 (by linarith : 0 < (f b - f a) / (b - a))]
  have hsurj : Function.Surjective f := by
    intro y
    set R := |y - f 0| / c + 1 with hR
    have hRpos : 0 < R := by positivity
    have h0R : -R ≤ R := by linarith
    have h_ub : y ≤ f R := by
      obtain ⟨m, _, hm⟩ := exists_hasDerivAt_eq_slope f f' hRpos hcont.continuousOn
        (fun x _ => hf x)
      have hge : c ≤ (f R - f 0) / (R - 0) := hm ▸ hfc m
      rw [sub_zero, le_div_iff₀ hRpos] at hge
      have hcy : |y - f 0| ≤ c * R := by
        dsimp only [R]; field_simp [hc.ne']; linarith [abs_nonneg (y - f 0)]
      linarith [le_abs_self (y - f 0)]
    have h_lb : f (-R) ≤ y := by
      have hnegR : -R < 0 := by linarith
      obtain ⟨m, _, hm⟩ := exists_hasDerivAt_eq_slope f f' hnegR hcont.continuousOn
        (fun x _ => hf x)
      have hge : c ≤ (f 0 - f (-R)) / (0 - (-R)) := hm ▸ hfc m
      rw [zero_sub, neg_neg, le_div_iff₀ hRpos] at hge
      have hcy : |y - f 0| ≤ c * R := by
        dsimp only [R]; field_simp [hc.ne']; linarith [abs_nonneg (y - f 0)]
      linarith [neg_le_abs (y - f 0), abs_sub_comm y (f 0)]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc h0R hcont.continuousOn ⟨h_lb, h_ub⟩
    exact ⟨x, hx⟩
  exact ⟨hmono, hsurj⟩

lemma phiTheta_two_pi {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    phiTheta M p e (2 * Real.pi) = apsidalAngle M p e := by
  have hcont := continuous_apsidalIntegrand hM he0 he1 hp
  unfold phiTheta apsidalAngle
  have h1 : IntervalIntegrable (apsidalIntegrand M p e) volume 0 Real.pi :=
    hcont.intervalIntegrable 0 Real.pi
  have h2 : IntervalIntegrable (apsidalIntegrand M p e) volume Real.pi (2 * Real.pi) :=
    hcont.intervalIntegrable Real.pi (2 * Real.pi)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hsym : ∫ θ in Real.pi..(2 * Real.pi), apsidalIntegrand M p e θ =
      ∫ θ in (0 : ℝ)..Real.pi, apsidalIntegrand M p e θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left (apsidalIntegrand M p e) (2 * Real.pi)
      (a := 0) (b := Real.pi)
    have hleft : (2 * Real.pi - Real.pi) = Real.pi := by ring
    have hright : (2 * Real.pi - 0) = 2 * Real.pi := by ring
    rw [hleft, hright] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr ?_
    intro θ _
    dsimp only
    unfold apsidalIntegrand radDenom
    rw [Real.cos_two_pi_sub]
  rw [hsym]
  ring

/-- **Existence of a global bound geodesic orbit on the tower's metric for ALL `0 ≤ e < 1`:**
Constructs a global `C¹` trajectory `(t, ρ, φ) : ℝ → ℝ` obeying `IsTowerGeodesic` at every
`τ : ℝ`, whose `u_ang(φ) = 1 / arealR M ρ` satisfies the exact Binet ODE
`u'' + u = M/L² + 3M u²` everywhere on `ℝ`, and which completes a full radial revolution from
apoapsis to periapsis and back with exact apsidal angle `apsidalAngle M p e`. -/
theorem exists_tower_orbit_with_apsidal_angle {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e)
    (he1 : e < 1) (hp : (6 + 2 * e) * M < p) :
    let L := Real.sqrt (orbitL_sq M p e)
    let E := Real.sqrt (orbitE_sq M p e)
    ∃ t ρ φ u_ang u_ang' u_ang'' : ℝ → ℝ, ∃ τ₁ τ₂ : ℝ,
      0 < τ₁ ∧ τ₁ < τ₂ ∧
      (∀ τ : ℝ, M / 2 < ρ τ ∧ IsTowerGeodesic M E L t ρ φ τ) ∧
      (∀ τ : ℝ, u_ang (φ τ) = 1 / arealR M (ρ τ)) ∧
      (∀ ψ : ℝ, HasDerivAt u_ang (u_ang' ψ) ψ ∧
        HasDerivAt u_ang' (u_ang'' ψ) ψ ∧
        u_ang'' ψ + u_ang ψ = M / L ^ 2 + 3 * M * u_ang ψ ^ 2) ∧
      arealR M (ρ 0) = p / (1 - e) ∧
      arealR M (ρ τ₁) = p / (1 + e) ∧
      arealR M (ρ τ₂) = p / (1 - e) ∧
      φ τ₂ - φ 0 = apsidalAngle M p e := by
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
  have hphi_ms := strictMono_and_surj_of_deriv_ge zero_lt_one hphi_der
    (apsidalIntegrand_ge_one hM he0 he1 hp)
  set cτ : ℝ := p ^ 2 / (L * (1 + e) ^ 2)
  have hcτ_pos : 0 < cτ := by positivity
  have htau_lb : ∀ θ, cτ ≤ apsidalIntegrand M p e θ / (L * uTheta p e θ ^ 2) := fun θ => by
    have ha := apsidalIntegrand_ge_one hM he0 he1 hp θ
    have hu := uTheta_pos hp_pos he0 he1 θ
    have hLuu : L * uTheta p e θ ^ 2 ≤ L * ((1 + e) / p) ^ 2 := by
      have : uTheta p e θ ^ 2 ≤ ((1 + e) / p) ^ 2 := by
        nlinarith [hu.2.1, hu.2.2]
      exact mul_le_mul_of_nonneg_left this hL_pos.le
    have hLuu_pos : 0 < L * uTheta p e θ ^ 2 := mul_pos hL_pos (sq_pos_of_pos hu.2.2)
    calc cτ = 1 / (L * ((1 + e) / p) ^ 2) := by
            dsimp only [cτ]; field_simp [hp_pos.ne', hL_pos.ne']
      _ ≤ 1 / (L * uTheta p e θ ^ 2) :=
            one_div_le_one_div_of_le hLuu_pos hLuu
      _ ≤ apsidalIntegrand M p e θ / (L * uTheta p e θ ^ 2) :=
            div_le_div_of_nonneg_right ha hLuu_pos.le
  have htau_ms := strictMono_and_surj_of_deriv_ge hcτ_pos htau_der htau_lb
  let e_phi : ℝ ≃o ℝ := hphi_ms.1.orderIsoOfSurjective (phiTheta M p e) hphi_ms.2
  let e_tau : ℝ ≃o ℝ := htau_ms.1.orderIsoOfSurjective (tauTheta M p e) htau_ms.2
  let θ_of_φ : ℝ → ℝ := e_phi.symm
  let θ_of_τ : ℝ → ℝ := e_tau.symm
  have hθφ_cont : Continuous θ_of_φ := e_phi.symm.continuous
  have hθτ_cont : Continuous θ_of_τ := e_tau.symm.continuous
  have hθφ_inv : ∀ ψ, phiTheta M p e (θ_of_φ ψ) = ψ := fun ψ => e_phi.apply_symm_apply ψ
  have hθτ_inv : ∀ τ, tauTheta M p e (θ_of_τ τ) = τ := fun τ => e_tau.apply_symm_apply τ
  have hθφ_left : ∀ θ, θ_of_φ (phiTheta M p e θ) = θ := fun θ => e_phi.symm_apply_apply θ
  have hθτ_left : ∀ θ, θ_of_τ (tauTheta M p e θ) = θ := fun θ => e_tau.symm_apply_apply θ
  have hθφ_der : ∀ ψ, HasDerivAt θ_of_φ (Real.sqrt (radDenom M p e (θ_of_φ ψ))) ψ := fun ψ => by
    have hb := radDenom_bounds hM he0 he1 hp (θ_of_φ ψ)
    have hsr_pos : 0 < Real.sqrt (radDenom M p e (θ_of_φ ψ)) := Real.sqrt_pos.2 hb.2.2.1
    have hne : apsidalIntegrand M p e (θ_of_φ ψ) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (apsidalIntegrand_ge_one hM he0 he1 hp (θ_of_φ ψ))).ne'
    have hinv := (hphi_der (θ_of_φ ψ)).of_local_left_inverse hθφ_cont.continuousAt hne
      (Eventually.of_forall hθφ_inv)
    refine hinv.congr_deriv ?_
    unfold apsidalIntegrand
    field_simp [hsr_pos.ne']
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
  let t : ℝ → ℝ := fun τ => tTheta M p e (θ_of_τ τ)
  let ρ : ℝ → ℝ := fun τ => rhoTheta M p e (θ_of_τ τ)
  let φ : ℝ → ℝ := fun τ => phiTheta M p e (θ_of_τ τ)
  let u_ang : ℝ → ℝ := fun ψ => uTheta p e (θ_of_φ ψ)
  let u_ang' : ℝ → ℝ := fun ψ =>
    (e * Real.sin (θ_of_φ ψ) / p) * Real.sqrt (radDenom M p e (θ_of_φ ψ))
  let u_ang'' : ℝ → ℝ := fun ψ => M / L ^ 2 + 3 * M * u_ang ψ ^ 2 - u_ang ψ
  refine ⟨t, ρ, φ, u_ang, u_ang', u_ang'', tauTheta M p e Real.pi, tauTheta M p e (2 * Real.pi),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : tauTheta M p e 0 = 0 := by unfold tauTheta; simp
    rw [← h0]
    exact htau_ms.1 Real.pi_pos
  · exact htau_ms.1 (by linarith [Real.pi_pos])
  · intro τ
    set s := θ_of_τ τ
    have hR2M : 2 * M < RTheta p e s := RTheta_gt_2M hM he0 he1 hp s
    have hρ_gt : M / 2 < ρ τ := isoRho_gt_half_M hM hR2M
    have hρ_pos : 0 < ρ τ := by linarith
    have hhor : M < 2 * ρ τ := by linarith
    have hR_eq : arealR M (ρ τ) = RTheta p e s := arealR_isoRho hM hR2M
    have hu_pos : 0 < uTheta p e s := (uTheta_pos hp_pos he0 he1 s).2.2
    have hN_pos : 0 < N (M / ρ τ) := N_share_pos hM.le hρ_pos hhor
    have hψ_pos : 0 < psi (M / ρ τ) := psi_share_pos hM.le hρ_pos
    have hrad_pos : 0 < radDenom M p e s := (radDenom_bounds hM he0 he1 hp s).2.2.1
    have hsr_pos : 0 < Real.sqrt (radDenom M p e s) := Real.sqrt_pos.2 hrad_pos
    have ht_comp : HasDerivAt t (E / N (M / ρ τ) ^ 2) τ := by
      have hc := (ht_der s).comp τ (hθτ_der τ)
      refine hc.congr_deriv ?_
      dsimp only [ρ, s, apsidalIntegrand]
      have hN_s : N (M / rhoTheta M p e (θ_of_τ τ)) ≠ 0 := hN_pos.ne'
      have hu_s : uTheta p e (θ_of_τ τ) ≠ 0 := hu_pos.ne'
      have hsr_s : Real.sqrt (radDenom M p e (θ_of_τ τ)) ≠ 0 := hsr_pos.ne'
      field_simp [hN_s, hL_pos.ne', hu_s, hsr_s]
    have hφ_comp : HasDerivAt φ (L * uTheta p e s ^ 2) τ := by
      have hc := (hphi_der s).comp τ (hθτ_der τ)
      refine hc.congr_deriv ?_
      dsimp only [s, apsidalIntegrand]
      have hsr_s : Real.sqrt (radDenom M p e (θ_of_τ τ)) ≠ 0 := hsr_pos.ne'
      field_simp [hsr_s]
    have hu_s_der : HasDerivAt (uTheta p e) (e * Real.sin s / p) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).sub ((Real.hasDerivAt_cos s).const_mul e)
      have h2 := h1.div_const p
      refine h2.congr_deriv ?_; ring
    have hR_s_der : HasDerivAt (RTheta p e) (-(e * Real.sin s / p) / uTheta p e s ^ 2) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).div hu_s_der hu_pos.ne'
      refine h1.congr_deriv ?_; ring
    have hρ_s_der : HasDerivAt (rhoTheta M p e)
        ((1 / (N (M / ρ τ) * psi (M / ρ τ) ^ 2)) * (-(e * Real.sin s / p) / uTheta p e s ^ 2)) s :=
      (isoRho_hasDerivAt hM hR2M).comp s hR_s_der
    have hρ_comp : HasDerivAt ρ
        (-(L * (e * Real.sin s / p) * Real.sqrt (radDenom M p e s)) /
          (N (M / ρ τ) * psi (M / ρ τ) ^ 2)) τ := by
      have hc := hρ_s_der.comp τ (hθτ_der τ)
      refine hc.congr_deriv ?_
      field_simp [hN_pos.ne', hψ_pos.ne', hu_pos.ne']
      ring
    refine ⟨hρ_gt, ht_comp.differentiableAt, hρ_comp.differentiableAt, hφ_comp.differentiableAt,
      ?_, ?_, ?_⟩
    · rw [ht_comp.deriv]; field_simp [hN_pos.ne']
    · rw [hφ_comp.deriv]
      have hRsq : ρ τ ^ 2 * psi (M / ρ τ) ^ 4 = arealR M (ρ τ) ^ 2 := by
        unfold arealR; ring
      rw [hRsq, hR_eq]
      unfold RTheta
      field_simp [hu_pos.ne']
    · rw [ht_comp.deriv, hρ_comp.deriv, hφ_comp.deriv]
      have hRsq : ρ τ ^ 2 * psi (M / ρ τ) ^ 4 = arealR M (ρ τ) ^ 2 := by
        unfold arealR; ring
      have hNsq : N (M / ρ τ) ^ 2 = 1 - 2 * M * uTheta p e s := by
        have h1 := N_sq_areal M (ρ τ) hρ_pos hM.le
        have hR_eq' : ρ τ * psi (M / ρ τ) ^ 2 = RTheta p e s := hR_eq
        rw [hR_eq'] at h1
        unfold RTheta at h1
        rw [h1]
        field_simp [hu_pos.ne']
      have h1_term : -(N (M / ρ τ) ^ 2 * (E / N (M / ρ τ) ^ 2) ^ 2) =
          -(E ^ 2 / N (M / ρ τ) ^ 2) := by
        field_simp [hN_pos.ne']
      have h2_term : psi (M / ρ τ) ^ 4 *
          (-(L * (e * Real.sin s / p) * Real.sqrt (radDenom M p e s)) /
            (N (M / ρ τ) * psi (M / ρ τ) ^ 2)) ^ 2 =
          L ^ 2 * (e * Real.sin s / p) ^ 2 * radDenom M p e s / N (M / ρ τ) ^ 2 := by
        rw [div_pow, neg_sq, mul_pow, mul_pow, Real.sq_sqrt hrad_pos.le]
        field_simp [hN_pos.ne', hψ_pos.ne']
      have h3_term : psi (M / ρ τ) ^ 4 * (ρ τ ^ 2 * (L * uTheta p e s ^ 2) ^ 2) =
          L ^ 2 * uTheta p e s ^ 2 := by
        have htmp : psi (M / ρ τ) ^ 4 * ρ τ ^ 2 = RTheta p e s ^ 2 := by
          rw [← hR_eq]; unfold arealR; ring
        calc psi (M / ρ τ) ^ 4 * (ρ τ ^ 2 * (L * uTheta p e s ^ 2) ^ 2)
            = (psi (M / ρ τ) ^ 4 * ρ τ ^ 2) * (L * uTheta p e s ^ 2) ^ 2 := by ring
          _ = RTheta p e s ^ 2 * (L * uTheta p e s ^ 2) ^ 2 := by rw [htmp]
          _ = L ^ 2 * uTheta p e s ^ 2 := by unfold RTheta; field_simp [hu_pos.ne']
      rw [mul_add, h1_term, h2_term, h3_term]
      have hbin := binet_theta_identity (M := M) (p := p) (e := e) (θ := s) hM hp_pos.ne'
      have hcub := binet_cubic_factor hM he0 he1 hp (u := uTheta p e s)
      have htheta_eq : (e * Real.sin s / p) ^ 2 * radDenom M p e s =
          (2 * M * uTheta p e s ^ 3 - uTheta p e s ^ 2 +
            (2 * M / L ^ 2) * uTheta p e s + (E ^ 2 - 1) / L ^ 2) := by
        rw [← hL_sq, ← hE_sq] at hcub
        rw [hcub]
        unfold radDenom uTheta at *
        exact hbin.symm
      have hrad_val : L ^ 2 * (e * Real.sin s / p) ^ 2 * radDenom M p e s =
          E ^ 2 - N (M / ρ τ) ^ 2 * (1 + L ^ 2 * uTheta p e s ^ 2) := by
        have h1 : L ^ 2 * (e * Real.sin s / p) ^ 2 * radDenom M p e s =
            L ^ 2 * ((e * Real.sin s / p) ^ 2 * radDenom M p e s) := by ring
        rw [h1, htheta_eq]
        have hL2ne : L ^ 2 ≠ 0 := (pow_ne_zero 2 hL_pos.ne')
        rw [hNsq]
        field_simp [hL2ne]
        ring
      rw [hrad_val]
      field_simp [hN_pos.ne']
      ring
  · intro τ
    dsimp only [u_ang, φ]
    rw [hθφ_left (θ_of_τ τ)]
    dsimp only [ρ, rhoTheta]
    rw [arealR_isoRho hM (RTheta_gt_2M hM he0 he1 hp (θ_of_τ τ))]
    unfold RTheta
    rw [one_div_one_div]
  · intro ψ
    set s := θ_of_φ ψ
    have hb := radDenom_bounds hM he0 he1 hp s
    have hrad_pos : 0 < radDenom M p e s := hb.2.2.1
    have hsr_pos : 0 < Real.sqrt (radDenom M p e s) := Real.sqrt_pos.2 hrad_pos
    have hu_s_der : HasDerivAt (uTheta p e) (e * Real.sin s / p) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).sub ((Real.hasDerivAt_cos s).const_mul e)
      have h2 := h1.div_const p
      refine h2.congr_deriv ?_; ring
    have hu_ang_der : HasDerivAt u_ang (u_ang' ψ) ψ := by
      have hc := hu_s_der.comp ψ (hθφ_der ψ)
      refine hc.congr_deriv ?_
      dsimp only [u_ang', s]
    have hsin_der : HasDerivAt (fun x => e * Real.sin x / p) (e * Real.cos s / p) s := by
      have h1 := (Real.hasDerivAt_sin s).const_mul e |>.div_const p
      refine h1.congr_deriv ?_; ring
    have hrad_der : HasDerivAt (radDenom M p e) (-(2 * M * e * Real.sin s / p)) s := by
      have h1 : HasDerivAt (fun x => (2 * M / p) * (3 - e * Real.cos x))
          ((2 * M / p) * (e * Real.sin s)) s := by
        have hcos := ((Real.hasDerivAt_cos s).const_mul e).const_sub 3
        have hc := hcos.const_mul (2 * M / p)
        refine hc.congr_deriv ?_; ring
      have h2 := (hasDerivAt_const s (1 : ℝ)).sub h1
      refine h2.congr_deriv ?_; ring
    have hsr_der : HasDerivAt (fun x => Real.sqrt (radDenom M p e x))
        (-(2 * M * e * Real.sin s / p) / (2 * Real.sqrt (radDenom M p e s))) s :=
      hrad_der.sqrt hrad_pos.ne'
    have hprod_s := hsin_der.mul hsr_der
    have hu_ang'_der : HasDerivAt u_ang' (u_ang'' ψ) ψ := by
      have hc := hprod_s.comp ψ (hθφ_der ψ)
      refine hc.congr_deriv ?_
      have hmul_sr :
          ((e * Real.cos s / p) * Real.sqrt (radDenom M p e s) +
            (e * Real.sin s / p) * (-(2 * M * e * Real.sin s / p) /
              (2 * Real.sqrt (radDenom M p e s)))) *
            Real.sqrt (radDenom M p e s) =
          (e * Real.cos s / p) * radDenom M p e s - M * (e * Real.sin s / p) ^ 2 := by
        have hsq := Real.sq_sqrt hrad_pos.le
        field_simp [hsr_pos.ne']
        rw [hsq]
        ring
      rw [hmul_sr]
      have hsin2 : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
      have hL2_val : M / L ^ 2 = (1 - M * (3 + e ^ 2) / p) / p := by
        rw [hL_sq]
        unfold orbitL_sq
        have hden := (bound_orbit_denom_pos hM he0 he1 hp).ne'
        field_simp [hM.ne', hp_pos.ne', hden]
      dsimp only [u_ang'', u_ang]
      change (e * Real.cos s / p) * radDenom M p e s - M * (e * Real.sin s / p) ^ 2 =
        M / L ^ 2 + 3 * M * uTheta p e s ^ 2 - uTheta p e s
      rw [hL2_val]
      unfold radDenom uTheta
      field_simp [hp_pos.ne']
      rw [hsin2]
      ring
    exact ⟨hu_ang_der, hu_ang'_der, by dsimp only [u_ang'']; ring⟩
  · have h0 : tauTheta M p e 0 = 0 := by unfold tauTheta; simp
    dsimp only [ρ, rhoTheta]
    rw [← h0, hθτ_left 0, arealR_isoRho hM (RTheta_gt_2M hM he0 he1 hp 0)]
    unfold RTheta uTheta
    rw [Real.cos_zero, mul_one, one_div_div]
  · dsimp only [ρ, rhoTheta]
    rw [hθτ_left Real.pi, arealR_isoRho hM (RTheta_gt_2M hM he0 he1 hp Real.pi)]
    unfold RTheta uTheta
    rw [Real.cos_pi, mul_neg_one, sub_neg_eq_add, one_div_div]
  · dsimp only [ρ, rhoTheta]
    rw [hθτ_left (2 * Real.pi), arealR_isoRho hM (RTheta_gt_2M hM he0 he1 hp (2 * Real.pi))]
    unfold RTheta uTheta
    rw [Real.cos_two_pi, mul_one, one_div_div]
  · have h0 : tauTheta M p e 0 = 0 := by unfold tauTheta; simp
    have hphi0 : phiTheta M p e 0 = 0 := by unfold phiTheta; simp
    dsimp only [φ]
    rw [← h0, hθτ_left 0, hθτ_left (2 * Real.pi), hphi0, sub_zero]
    exact phiTheta_two_pi hM he0 he1 hp

lemma apsidalAngle_at_zero {M p : ℝ} (hM : 0 < M) (hp : 6 * M < p) :
    apsidalAngle M p 0 = 2 * Real.pi * (1 - 6 * M / p) ^ (-(1 / 2 : ℝ)) := by
  have hp_pos : 0 < p := by linarith
  have h16 : 0 < 1 - 6 * M / p := by
    rw [sub_pos, div_lt_one hp_pos]; exact hp
  have hc : ∀ θ, apsidalIntegrand M p 0 θ = 1 / Real.sqrt (1 - 6 * M / p) := by
    intro θ
    unfold apsidalIntegrand radDenom
    ring_nf
  unfold apsidalAngle
  simp_rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [Real.rpow_neg h16.le, ← Real.sqrt_eq_rpow, one_div]
  ring

/-! ## 5. Exact `O((M/p)²)` remainder bound for ALL `0 ≤ e < 1` -/

lemma inv_sqrt_sub_linear_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ 1 / Real.sqrt (1 - x) - (1 + x / 2) ∧
    1 / Real.sqrt (1 - x) - (1 + x / 2) ≤ x ^ 2 / Real.sqrt (1 - x) := by
  set s := Real.sqrt (1 - x)
  have h1mx : 0 < 1 - x := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.2 h1mx
  have hs_sq : s ^ 2 = 1 - x := Real.sq_sqrt h1mx.le
  have hnum : 1 - s ^ 2 * (1 + x / 2) ^ 2 = x ^ 2 * (3 + x) / 4 := by
    rw [hs_sq]; ring
  have hid : 1 / s - (1 + x / 2) =
      x ^ 2 * (3 + x) / (4 * s * (1 + (1 + x / 2) * s)) := by
    have hfac : 1 + (1 + x / 2) * s ≠ 0 := by positivity
    have : 1 / s - (1 + x / 2) = (1 - s * (1 + x / 2)) / s := by
      field_simp [hs_pos.ne']
    rw [this]
    have hmul : (1 - s * (1 + x / 2)) * (1 + (1 + x / 2) * s) = 1 - s ^ 2 * (1 + x / 2) ^ 2 := by
      ring
    calc (1 - s * (1 + x / 2)) / s
        = ((1 - s * (1 + x / 2)) * (1 + (1 + x / 2) * s)) / (s * (1 + (1 + x / 2) * s)) := by
            rw [mul_div_mul_right _ _ hfac]
      _ = (x ^ 2 * (3 + x) / 4) / (s * (1 + (1 + x / 2) * s)) := by rw [hmul, hnum]
      _ = x ^ 2 * (3 + x) / (4 * s * (1 + (1 + x / 2) * s)) := by
            rw [div_div]; congr 1; ring
  rw [hid]
  have hden_pos : 0 < 4 * s * (1 + (1 + x / 2) * s) := by positivity
  constructor
  · positivity
  · rw [div_le_div_iff₀ hden_pos hs_pos]
    have h1 : 3 + x ≤ 4 := by linarith
    have h2 : 1 ≤ 1 + (1 + x / 2) * s := by
      linarith [show 0 ≤ (1 + x / 2) * s by positivity]
    have h3 : 4 * s ≤ 4 * s * (1 + (1 + x / 2) * s) := by nlinarith
    have hmul_le : (3 + x) * s ≤ 4 * s * (1 + (1 + x / 2) * s) := by nlinarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul_le (sq_nonneg x)

/-- **Exact `O((M/p)²)` bound on the general-`e` perihelion advance `Δφ = apsidalAngle M p e - 2π`:**
`0 ≤ Δφ - 6π M/p ≤ (128π / √(1 - 2(3 + e)M/p)) (M/p)²` on `(6 + 2e)M < p`, and uniformly
`|Δφ - 6π M/p| ≤ 384π (M/p)²` for `9M ≤ p`. -/
theorem perihelion_remainder_bound {M p e : ℝ} (hM : 0 < M) (he0 : 0 ≤ e) (he1 : e < 1)
    (hp : (6 + 2 * e) * M < p) :
    let Δφ := apsidalAngle M p e - 2 * Real.pi
    0 ≤ Δφ - 6 * Real.pi * M / p ∧
    |Δφ - 6 * Real.pi * M / p| ≤
      (128 * Real.pi / Real.sqrt (1 - 2 * (3 + e) * M / p)) * (M / p) ^ 2 ∧
    (9 * M ≤ p → |Δφ - 6 * Real.pi * M / p| ≤ 384 * Real.pi * (M / p) ^ 2) := by
  have hp_pos : 0 < p := by nlinarith
  have hcont := continuous_apsidalIntegrand hM he0 he1 hp
  let lin : ℝ → ℝ := fun θ => 1 + (M / p) * (3 - e * Real.cos θ)
  have hcont_lin : Continuous lin := by dsimp only [lin]; fun_prop
  have hlin_int : ∫ θ in (0 : ℝ)..Real.pi, lin θ = Real.pi + 3 * Real.pi * M / p := by
    have h1 : ∫ _ in (0 : ℝ)..Real.pi, (1 + 3 * M / p : ℝ) = Real.pi * (1 + 3 * M / p) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h2 : ∫ θ in (0 : ℝ)..Real.pi, (-(e * M / p) * Real.cos θ) = 0 := by
      rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi, Real.sin_zero, sub_self,
        mul_zero]
    have hlin_eq : lin = fun θ => (1 + 3 * M / p) + (-(e * M / p) * Real.cos θ) := by
      funext θ; dsimp only [lin]; ring
    have hint_sum : ∫ θ in (0 : ℝ)..Real.pi, ((1 + 3 * M / p : ℝ) + -(e * M / p) * Real.cos θ) =
        (∫ _ in (0 : ℝ)..Real.pi, (1 + 3 * M / p : ℝ)) +
          ∫ θ in (0 : ℝ)..Real.pi, (-(e * M / p) * Real.cos θ) :=
      intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 Real.pi)
        ((continuous_const.mul Real.continuous_cos).intervalIntegrable 0 Real.pi)
    rw [hlin_eq, hint_sum, h1, h2]
    ring
  set r := 1 - 2 * (3 + e) * M / p
  have hr_pos : 0 < r := (radDenom_bounds hM he0 he1 hp 0).2.1
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.2 hr_pos
  have hpt : ∀ θ : ℝ, 0 ≤ apsidalIntegrand M p e θ - lin θ ∧
      apsidalIntegrand M p e θ - lin θ ≤ (64 / Real.sqrt r) * (M / p) ^ 2 := by
    intro θ
    set x := (2 * M / p) * (3 - e * Real.cos θ)
    have hcos1 := Real.cos_le_one θ
    have hcos2 := Real.neg_one_le_cos θ
    have hx0 : 0 ≤ x := by
      have : 0 ≤ 3 - e * Real.cos θ := by nlinarith
      positivity
    have hx_ub : x ≤ 8 * (M / p) := by
      have : 3 - e * Real.cos θ ≤ 4 := by nlinarith
      dsimp only [x]
      have h2Mp : 0 ≤ 2 * M / p := by positivity
      calc (2 * M / p) * (3 - e * Real.cos θ) ≤ (2 * M / p) * 4 :=
            mul_le_mul_of_nonneg_left this h2Mp
        _ = 8 * (M / p) := by ring
    have hx1 : x < 1 := by
      have hb := radDenom_bounds hM he0 he1 hp θ
      have : radDenom M p e θ = 1 - x := rfl
      linarith [hb.2.2.1]
    have hsub := inv_sqrt_sub_linear_bound hx0 hx1
    have heq : apsidalIntegrand M p e θ - lin θ = 1 / Real.sqrt (1 - x) - (1 + x / 2) := by
      unfold apsidalIntegrand radDenom; dsimp only [lin, x]; ring
    rw [heq]
    refine ⟨hsub.1, ?_⟩
    have hrad_ge : r ≤ 1 - x := (radDenom_bounds hM he0 he1 hp θ).1
    have hsr_le : Real.sqrt r ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt hrad_ge
    have hx2_le : x ^ 2 ≤ 64 * (M / p) ^ 2 := by
      calc x ^ 2 ≤ (8 * (M / p)) ^ 2 := by nlinarith
        _ = 64 * (M / p) ^ 2 := by ring
    calc 1 / Real.sqrt (1 - x) - (1 + x / 2)
        ≤ x ^ 2 / Real.sqrt (1 - x) := hsub.2
      _ ≤ (64 * (M / p) ^ 2) / Real.sqrt (1 - x) :=
          div_le_div_of_nonneg_right hx2_le (Real.sqrt_nonneg _)
      _ ≤ (64 * (M / p) ^ 2) / Real.sqrt r :=
          div_le_div_of_nonneg_left (by positivity) hsr_pos hsr_le
      _ = (64 / Real.sqrt r) * (M / p) ^ 2 := by ring
  have hpi0 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hsub_eq : (apsidalAngle M p e - 2 * Real.pi) - 6 * Real.pi * M / p =
      2 * ∫ θ in (0 : ℝ)..Real.pi, (apsidalIntegrand M p e θ - lin θ) := by
    unfold apsidalAngle
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 Real.pi)
      (hcont_lin.intervalIntegrable 0 Real.pi), hlin_int]
    ring
  have hnonneg : 0 ≤ (apsidalAngle M p e - 2 * Real.pi) - 6 * Real.pi * M / p := by
    rw [hsub_eq]
    have hint : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, (apsidalIntegrand M p e θ - lin θ) :=
      intervalIntegral.integral_nonneg hpi0 (fun θ _ => (hpt θ).1)
    linarith
  have hupper : (apsidalAngle M p e - 2 * Real.pi) - 6 * Real.pi * M / p ≤
      (128 * Real.pi / Real.sqrt r) * (M / p) ^ 2 := by
    have hint : ∫ θ in (0 : ℝ)..Real.pi, (apsidalIntegrand M p e θ - lin θ) ≤
        ∫ _ in (0 : ℝ)..Real.pi, ((64 / Real.sqrt r) * (M / p) ^ 2) :=
      intervalIntegral.integral_mono_on hpi0
        ((hcont.sub hcont_lin).intervalIntegrable 0 Real.pi)
        (continuous_const.intervalIntegrable 0 Real.pi)
        (fun θ _ => (hpt θ).2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    calc (apsidalAngle M p e - 2 * Real.pi) - 6 * Real.pi * M / p
        = 2 * ∫ θ in (0 : ℝ)..Real.pi, (apsidalIntegrand M p e θ - lin θ) := hsub_eq
      _ ≤ 2 * (Real.pi * ((64 / Real.sqrt r) * (M / p) ^ 2)) := by linarith
      _ = (128 * Real.pi / Real.sqrt r) * (M / p) ^ 2 := by ring
  refine ⟨hnonneg, ?_, ?_⟩
  · rw [abs_of_nonneg hnonneg]; exact hupper
  · intro h9
    rw [abs_of_nonneg hnonneg]
    have hr_lb : 1 / 9 ≤ r := by
      have hMp : M / p ≤ 1 / 9 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
      have h3e : 2 * (3 + e) ≤ 8 := by linarith
      dsimp only [r]
      have : 2 * (3 + e) * M / p = (2 * (3 + e)) * (M / p) := by ring
      rw [this]
      nlinarith
    have hsr_lb : 1 / 3 ≤ Real.sqrt r := by
      have : (1 / 3 : ℝ) = Real.sqrt (1 / 9) := by norm_num
      rw [this]
      exact Real.sqrt_le_sqrt hr_lb
    have hconst : 128 * Real.pi / Real.sqrt r ≤ 384 * Real.pi := by
      rw [div_le_iff₀ hsr_pos]
      nlinarith [Real.pi_pos]
    exact hupper.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg _))

/-! ## 6. Collecting theorem -/

/-- **General-eccentricity perihelion advance from the tower's shares (`CRY-144`).**
For any `M > 0`, eccentricity `0 ≤ e < 1`, and semi-latus rectum `(6 + 2e) M < p` (the exact
Schwarzschild bound-orbit domain):
1. **Binet equation from the tower's shares (`TR.N`, `TR.psi`, `TR.N_sq_areal`):** every `C¹`
   trajectory obeying `IsTowerGeodesic` satisfies the Binet first integral and ODE
   `u'' + u = M/L² + 3M u²` for `u = 1 / arealR M ρ`.
2. **Exact apsidal angle for any monotone half-orbit:** for `0 < e < 1`, any `C¹` trajectory
   of `IsTowerGeodesic` with the bound-orbit constants `(E, L)` moving monotonically from apoapsis
   `p/(1 - e)` to periapsis `p/(1 + e)` advances in azimuth by `apsidalAngle M p e / 2`.
3. **Global orbit existence:** for all `0 ≤ e < 1`, there exists a global `C¹` solution
   `(t, ρ, φ)` of `IsTowerGeodesic` on `ℝ` satisfying the Binet ODE everywhere and advancing by
   `apsidalAngle M p e` over one full radial revolution `p/(1 - e) → p/(1 + e) → p/(1 - e)`
   (matching `2π (1 - 6M/p)^(-1/2)` at `e = 0`).
4. **Perihelion advance `Δφ = 6π M / p + O((M/p)²)` for general `e`:**
   `0 ≤ Δφ - 6π M/p ≤ (128π / √(1 - 2(3 + e)M/p)) (M/p)²`, and uniformly
   `|Δφ - 6π M/p| ≤ 384π (M/p)²` whenever `9M ≤ p`. -/
theorem perihelion_from_the_shares (M p e : ℝ) (hM : 0 < M) (he : 0 ≤ e ∧ e < 1)
    (hp : (6 + 2 * e) * M < p) :
    ∃ Δφ : ℝ, Δφ = apsidalAngle M p e - 2 * Real.pi ∧
      -- (1) Binet first integral & ODE for any tower geodesic
      (∀ E' L' (t ρ φ u_ang u_ang' : ℝ → ℝ) τ,
        0 < ρ τ → M < 2 * ρ τ → L' ≠ 0 →
        IsTowerGeodesic M E' L' t ρ φ τ →
        (∀ᶠ s in 𝓝 τ, u_ang (φ s) = 1 / arealR M (ρ s)) →
        HasDerivAt u_ang (u_ang' (φ τ)) (φ τ) →
        u_ang' (φ τ) ^ 2 = 2 * M * u_ang (φ τ) ^ 3 - u_ang (φ τ) ^ 2 +
          (2 * M / L' ^ 2) * u_ang (φ τ) + (E' ^ 2 - 1) / L' ^ 2) ∧
      -- (2) Any monotone apoapsis → periapsis tower geodesic has half-apsidal angle Δφ/2 + π
      (0 < e → ∀ (t ρ φ : ℝ → ℝ) (τ₁ τ₂ : ℝ), τ₁ < τ₂ →
        (∀ τ ∈ Icc τ₁ τ₂, M / 2 < ρ τ) →
        (∀ τ ∈ Icc τ₁ τ₂,
          IsTowerGeodesic M (Real.sqrt (orbitE_sq M p e)) (Real.sqrt (orbitL_sq M p e)) t ρ φ τ) →
        arealR M (ρ τ₁) = p / (1 - e) →
        arealR M (ρ τ₂) = p / (1 + e) →
        (∀ τ ∈ Ioo τ₁ τ₂, p / (1 + e) < arealR M (ρ τ) ∧ arealR M (ρ τ) < p / (1 - e)) →
        (∀ τ ∈ Ioo τ₁ τ₂, deriv (fun s => arealR M (ρ s)) τ < 0) →
        φ τ₂ - φ τ₁ = (Δφ + 2 * Real.pi) / 2) ∧
      -- (3) Existence of a global bound geodesic orbit on the tower's metric with advance Δφ
      (∃ t ρ φ u_ang u_ang' u_ang'' : ℝ → ℝ, ∃ τ₁ τ₂ : ℝ,
        0 < τ₁ ∧ τ₁ < τ₂ ∧
        (∀ τ : ℝ, M / 2 < ρ τ ∧
          IsTowerGeodesic M (Real.sqrt (orbitE_sq M p e)) (Real.sqrt (orbitL_sq M p e)) t ρ φ τ) ∧
        (∀ τ : ℝ, u_ang (φ τ) = 1 / arealR M (ρ τ)) ∧
        (∀ ψ : ℝ, HasDerivAt u_ang (u_ang' ψ) ψ ∧
          HasDerivAt u_ang' (u_ang'' ψ) ψ ∧
          u_ang'' ψ + u_ang ψ = M / orbitL_sq M p e + 3 * M * u_ang ψ ^ 2) ∧
        arealR M (ρ 0) = p / (1 - e) ∧
        arealR M (ρ τ₁) = p / (1 + e) ∧
        arealR M (ρ τ₂) = p / (1 - e) ∧
        φ τ₂ - φ 0 - 2 * Real.pi = Δφ) ∧
      -- (4) Exact O((M/p)²) remainder bound for general e ∈ [0, 1)
      (0 ≤ Δφ - 6 * Real.pi * M / p ∧
       |Δφ - 6 * Real.pi * M / p| ≤
         (128 * Real.pi / Real.sqrt (1 - 2 * (3 + e) * M / p)) * (M / p) ^ 2 ∧
       (9 * M ≤ p → |Δφ - 6 * Real.pi * M / p| ≤ 384 * Real.pi * (M / p) ^ 2)) := by
  refine ⟨apsidalAngle M p e - 2 * Real.pi, rfl, ?_, ?_, ?_, ?_⟩
  · intro E' L' t ρ φ u_ang u_ang' τ hρ hhor hL hGeo hu_eq hu_der
    exact tower_binet_first_integral M E' L' t ρ φ u_ang (u_ang' (φ τ)) τ
      hM.le hρ hhor hL hGeo hu_eq hu_der
  · intro he_pos t ρ φ τ₁ τ₂ hτ hρ_dom hGeo hapo hperi hR_range hR_mono
    have hhalf := half_orbit_apsidal_angle hM he_pos he.2 hp t ρ φ τ₁ τ₂ hτ hρ_dom hGeo
      hapo hperi hR_range hR_mono
    linarith
  · obtain ⟨t, ρ, φ, u_ang, u_ang', u_ang'', τ₁, τ₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_tower_orbit_with_apsidal_angle hM he.1 he.2 hp
    have hLsq : Real.sqrt (orbitL_sq M p e) ^ 2 = orbitL_sq M p e :=
      Real.sq_sqrt (orbitL_sq_pos hM he.1 he.2 hp).le
    refine ⟨t, ρ, φ, u_ang, u_ang', u_ang'', τ₁, τ₂, h1, h2, h3, h4, ?_, h6, h7, h8, ?_⟩
    · intro ψ
      have hψ := h5 ψ
      rw [hLsq] at hψ
      exact hψ
    · linarith
  · exact perihelion_remainder_bound hM he.1 he.2 hp

#print axioms perihelion_from_the_shares

end Physics.Gravity.PerihelionFromTheShares
