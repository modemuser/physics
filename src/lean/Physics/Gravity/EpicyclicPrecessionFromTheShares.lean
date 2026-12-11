import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.GravityTests

/-!
# Epicyclic precession from the model's shares

**Records:** CRY-752
**Shows:**
- Directly from the model's isotropic clock `N(M/ρ) = α(M/ρ)/ω(M/ρ)` and ruler `ψ(M/ρ) = 2ω(M/ρ)` (`TwoRulesGiveSchwarzschild`), with areal radius `R(ρ) = ρ ψ(M/ρ)²` (`arealR M ρ`):
- `arealR_hasDerivAt`: `dR/dρ = N(M/ρ) · ψ(M/ρ)² = 1 - M²/(4ρ²) > 0` outside the horizon `ρ > M/2`.
- `arealR_isoRho` & `arealR_unique`: for every `R > 2M` (in particular `R > 6M`), there is a unique isotropic radius `ρ₀ = isoRho M R > M/2` with `arealR M ρ₀ = R`, satisfying `N(M/ρ₀)² = 1 - 2M/R` (`TR.N_sq_areal`).
- `geodesic_radial_potential`: any `C¹` timelike trajectory `(t, ρ, φ)` satisfying the first integrals of the model's isotropic metric `ds² = -N(M/ρ)² dt² + ψ(M/ρ)⁴ (dρ² + ρ² dφ²)` (`N² ṫ = E`, `ρ² ψ⁴ φ̇ = L`, `-N² ṫ² + ψ⁴ (ρ̇² + ρ² φ̇²) = -1`) obeys `N(M/ρ)² ψ(M/ρ)⁴ ρ̇² + V_iso M L ρ = E²`, where `V_iso M L ρ :=.
- `V_iso_circular_iff` & `V_iso_second_at_circular`: the circular-orbit condition `deriv (V_iso M L) ρ₀ = 0` holds iff `L² = M R₀² / (R₀ - 3M)` (for `R₀ > 3M`), at which `deriv (deriv (V_iso M L)) ρ₀ = (2 M (R₀ - 6M) / (R₀³ (R₀ - 3M))) · (N(M/ρ₀) ψ(M/ρ₀)²)²`.
**Does not show:**
- General eccentric orbits (`e > 0` beyond the near-circular epicyclic regime) and the orbit integral over a full radial libration.
- Derivation of the harmonic share profile `U = M/ρ` from discrete net dynamics (see `RadialHarmonicOnTheShares` / `Gravity Premises On The chain`), or of the two working rules `N = α/ω`, `ψ = 2ω` (`TwoRulesGiveSchwarzschild`).
- Geodesic completeness / existence of perturbed solutions in Lean (the geodesic equation is derived as a conservation-to-potential reduction for any `C¹` trajectory).
- The two working rules `N = α/ω`, `ψ = 2ω` and harmonic profile `U = M/ρ` (built into `TR.N` and `TR.psi` evaluated at `M/ρ`).
**Rests on:** ClockAndRulerRules, HamiltonianMotion, HarmonicShares, RadialHarmonicExcess
-/

namespace Physics.Gravity.EpicyclicPrecessionFromTheShares

open Real Filter Topology Set
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.GravityTests

/-! ## 1. Areal radius from the tower's shares and its derivative -/

/-- The areal radius `R = ρ · ψ(M/ρ)²` built from the tower's ruler `ψ`. -/
noncomputable def arealR (M ρ : ℝ) : ℝ := ρ * psi (M / ρ) ^ 2

/-- Closed algebraic form of `arealR M ρ`. -/
lemma arealR_eq (M ρ : ℝ) (hρ : ρ ≠ 0) :
    arealR M ρ = (2 * ρ + M) ^ 2 / (4 * ρ) := by
  unfold arealR
  rw [psi_isotropic]
  field_simp
  ring

/-- `N(M/ρ) · ψ(M/ρ)² = 1 - M²/(4ρ²)` for `ρ > 0`, `M ≥ 0`. -/
lemma N_mul_psi_sq (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    N (M / ρ) * psi (M / ρ) ^ 2 = 1 - M ^ 2 / (4 * ρ ^ 2) := by
  have hU : -2 < M / ρ := by
    have : 0 ≤ M / ρ := by positivity
    linarith
  rw [N_isotropic M ρ hU, psi_isotropic]
  have h1 : 2 * ρ + M ≠ 0 := by positivity
  field_simp
  ring

/-- Outside the horizon (`M < 2ρ`), `N(M/ρ) · ψ(M/ρ)² > 0`. -/
lemma N_mul_psi_sq_pos (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) (hhor : M < 2 * ρ) :
    0 < N (M / ρ) * psi (M / ρ) ^ 2 := by
  have hU : -2 < M / ρ := by
    have : 0 ≤ M / ρ := by positivity
    linarith
  rw [N_isotropic M ρ hU, psi_isotropic]
  have h1 : 0 < 1 - M / (2 * ρ) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hhor
  have h2 : 0 < 1 + M / (2 * ρ) := by positivity
  positivity

/-- The derivative of `ρ ↦ arealR M ρ` is `N(M/ρ) · ψ(M/ρ)²`. -/
theorem arealR_hasDerivAt (M ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    HasDerivAt (fun r => arealR M r) (N (M / ρ) * psi (M / ρ) ^ 2) ρ := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have h1 : HasDerivAt (fun r : ℝ => (2 * r + M) ^ 2 / (4 * r))
      ((2 * (2 * ρ + M) * 2 * (4 * ρ) - (2 * ρ + M) ^ 2 * 4) / (4 * ρ) ^ 2) ρ := by
    have ha : HasDerivAt (fun r : ℝ => (2 * r + M) ^ 2) (2 * (2 * ρ + M) * 2) ρ := by
      have hlin : HasDerivAt (fun r : ℝ => 2 * r + M) 2 ρ := by
        simpa using ((hasDerivAt_id' ρ).const_mul 2).add_const M
      refine ((hasDerivAt_pow 2 (2 * ρ + M)).comp ρ hlin).congr_deriv ?_
      simp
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

/-- Inverse of `ρ ↦ arealR M ρ` outside the horizon: `ρ₀ = (R - M + √(R(R - 2M))) / 2`. -/
noncomputable def isoRho (M R : ℝ) : ℝ :=
  (R - M + Real.sqrt (R * (R - 2 * M))) / 2

lemma isoRho_gt_half_M (M R : ℝ) (hM : 0 < M) (hR : 2 * M < R) :
    M / 2 < isoRho M R := by
  unfold isoRho
  have hRpos : 0 < R := by linarith
  have hsub : 0 < R - 2 * M := by linarith
  have hpos : 0 < R * (R - 2 * M) := mul_pos hRpos hsub
  have hs : 0 < Real.sqrt (R * (R - 2 * M)) := Real.sqrt_pos.2 hpos
  linarith

theorem arealR_isoRho (M R : ℝ) (hM : 0 < M) (hR : 2 * M < R) :
    arealR M (isoRho M R) = R := by
  set ρ := isoRho M R
  have hρ : M / 2 < ρ := isoRho_gt_half_M M R hM hR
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

theorem arealR_unique (M ρ₁ ρ₂ : ℝ) (hM : 0 ≤ M)
    (h1 : M / 2 < ρ₁) (h2 : M / 2 < ρ₂) (heq : arealR M ρ₁ = arealR M ρ₂) :
    ρ₁ = ρ₂ := by
  have hρ₁ : 0 < ρ₁ := by linarith
  have hρ₂ : 0 < ρ₂ := by linarith
  rw [arealR_eq M ρ₁ hρ₁.ne', arealR_eq M ρ₂ hρ₂.ne'] at heq
  have hcross : (2 * ρ₁ + M) ^ 2 * (4 * ρ₂) = (2 * ρ₂ + M) ^ 2 * (4 * ρ₁) := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at heq
    exact heq
  have hfac : (ρ₁ - ρ₂) * (4 * ρ₁ * ρ₂ - M ^ 2) = 0 := by linarith
  rcases mul_eq_zero.1 hfac with hd | hp
  · linarith
  · exfalso
    have : M ^ 2 < 4 * ρ₁ * ρ₂ := by nlinarith
    linarith

lemma arealR_gt_2M (M ρ : ℝ) (hM : 0 < M) (hρ : M / 2 < ρ) :
    2 * M < arealR M ρ := by
  have hρpos : 0 < ρ := by linarith
  rw [arealR_eq M ρ hρpos.ne', lt_div_iff₀ (by positivity)]
  have hsq : 0 < (2 * ρ - M) ^ 2 := sq_pos_of_ne_zero (by linarith)
  linarith

/-! ## 2. Effective radial potential from the tower's isotropic metric -/

/-- Effective radial potential in the tower's isotropic coordinates:
`V_iso M L ρ = N(M/ρ)² · (1 + L² / (ρ² · ψ(M/ρ)⁴))`. -/
noncomputable def V_iso (M L ρ : ℝ) : ℝ :=
  N (M / ρ) ^ 2 * (1 + L ^ 2 / (ρ ^ 2 * psi (M / ρ) ^ 4))

/-- Areal effective radial potential `V_eff(R) = (1 - 2M/R)(1 + L²/R²)`. -/
noncomputable def V_eff_areal (M L R : ℝ) : ℝ :=
  (1 - 2 * M / R) * (1 + L ^ 2 / R ^ 2)

/-- **Bridge from the tower's shares (`TR.N_sq_areal`):** `V_iso M L ρ = V_eff_areal M L (arealR M ρ)`. -/
theorem V_iso_eq_V_eff_areal (M L ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    V_iso M L ρ = V_eff_areal M L (arealR M ρ) := by
  unfold V_iso V_eff_areal arealR
  rw [N_sq_areal M ρ hρ hM]
  have : (ρ * psi (M / ρ) ^ 2) ^ 2 = ρ ^ 2 * psi (M / ρ) ^ 4 := by ring
  rw [this]

/-- First-integral geodesic equations in the equatorial plane of the tower's isotropic metric
`ds² = -N(M/ρ)² dt² + ψ(M/ρ)⁴ (dρ² + ρ² dφ²)`. -/
def IsTowerGeodesic (M E L : ℝ) (t ρ φ : ℝ → ℝ) (τ : ℝ) : Prop :=
  DifferentiableAt ℝ t τ ∧ DifferentiableAt ℝ ρ τ ∧ DifferentiableAt ℝ φ τ ∧
  N (M / ρ τ) ^ 2 * deriv t τ = E ∧
  ρ τ ^ 2 * psi (M / ρ τ) ^ 4 * deriv φ τ = L ∧
  -(N (M / ρ τ) ^ 2 * deriv t τ ^ 2) +
    psi (M / ρ τ) ^ 4 * (deriv ρ τ ^ 2 + ρ τ ^ 2 * deriv φ τ ^ 2) = -1

/-- **Geodesic reduction to the tower's effective potential:** any `C¹` trajectory obeying
`IsTowerGeodesic` outside the horizon satisfies `(N² ψ⁴) ρ̇² + V_iso M L ρ = E²` and
equivalently `Ṙ² + V_eff_areal M L R = E²` for `R = arealR M ρ`. -/
theorem geodesic_radial_potential (M E L : ℝ) (t ρ φ : ℝ → ℝ) (τ : ℝ)
    (hM : 0 ≤ M) (hρ : 0 < ρ τ) (hhor : M < 2 * ρ τ)
    (hGeo : IsTowerGeodesic M E L t ρ φ τ) :
    N (M / ρ τ) ^ 2 * psi (M / ρ τ) ^ 4 * deriv ρ τ ^ 2 + V_iso M L (ρ τ) = E ^ 2 ∧
    deriv (fun s => arealR M (ρ s)) τ ^ 2 + V_eff_areal M L (arealR M (ρ τ)) = E ^ 2 := by
  rcases hGeo with ⟨_, hρ_diff, _, hE, hL, hnorm⟩
  have hNpos : 0 < N (M / ρ τ) := by
    have hU : -2 < M / ρ τ := by
      have : 0 ≤ M / ρ τ := by positivity
      linarith
    rw [N_isotropic M (ρ τ) hU]
    have h1 : 0 < 1 - M / (2 * ρ τ) := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hhor
    have h2 : 0 < 1 + M / (2 * ρ τ) := by positivity
    positivity
  have hψpos : 0 < psi (M / ρ τ) := by
    rw [psi_isotropic]; positivity
  have hE2 : N (M / ρ τ) ^ 4 * deriv t τ ^ 2 = E ^ 2 := by
    calc N (M / ρ τ) ^ 4 * deriv t τ ^ 2
        = (N (M / ρ τ) ^ 2 * deriv t τ) ^ 2 := by ring
      _ = E ^ 2 := by rw [hE]
  have hL2 : ρ τ ^ 4 * psi (M / ρ τ) ^ 8 * deriv φ τ ^ 2 = L ^ 2 := by
    calc ρ τ ^ 4 * psi (M / ρ τ) ^ 8 * deriv φ τ ^ 2
        = (ρ τ ^ 2 * psi (M / ρ τ) ^ 4 * deriv φ τ) ^ 2 := by ring
      _ = L ^ 2 := by rw [hL]
  have hiso : N (M / ρ τ) ^ 2 * psi (M / ρ τ) ^ 4 * deriv ρ τ ^ 2 + V_iso M L (ρ τ) = E ^ 2 := by
    have hm := congrArg (fun z => N (M / ρ τ) ^ 2 * z) hnorm
    unfold V_iso
    have hφ : N (M / ρ τ) ^ 2 * (psi (M / ρ τ) ^ 4 * (ρ τ ^ 2 * deriv φ τ ^ 2))
        = N (M / ρ τ) ^ 2 * (L ^ 2 / (ρ τ ^ 2 * psi (M / ρ τ) ^ 4)) := by
      rw [← hL2]
      field_simp [hρ.ne', hψpos.ne']
    have ht : N (M / ρ τ) ^ 2 * (N (M / ρ τ) ^ 2 * deriv t τ ^ 2) = E ^ 2 := by
      calc N (M / ρ τ) ^ 2 * (N (M / ρ τ) ^ 2 * deriv t τ ^ 2)
          = N (M / ρ τ) ^ 4 * deriv t τ ^ 2 := by ring
        _ = E ^ 2 := hE2
    linarith [hm, hφ, ht]
  refine ⟨hiso, ?_⟩
  have hRderiv : HasDerivAt (fun s => arealR M (ρ s))
      (N (M / ρ τ) * psi (M / ρ τ) ^ 2 * deriv ρ τ) τ :=
    (arealR_hasDerivAt M (ρ τ) hM hρ).comp τ hρ_diff.hasDerivAt
  rw [hRderiv.deriv, ← V_iso_eq_V_eff_areal M L (ρ τ) hM hρ]
  calc (N (M / ρ τ) * psi (M / ρ τ) ^ 2 * deriv ρ τ) ^ 2 + V_iso M L (ρ τ)
      = N (M / ρ τ) ^ 2 * psi (M / ρ τ) ^ 4 * deriv ρ τ ^ 2 + V_iso M L (ρ τ) := by ring
    _ = E ^ 2 := hiso

/-! ## 3. Derivatives of `V_eff_areal` and `V_iso`, and circular orbits -/

/-- First derivative of `V_eff_areal M L` in `R`: `2 (M R² - L² (R - 3M)) / R⁴`. -/
noncomputable def V_eff_areal_deriv (M L R : ℝ) : ℝ :=
  2 * (M * R ^ 2 - L ^ 2 * (R - 3 * M)) / R ^ 4

/-- Second derivative of `V_eff_areal M L` in `R`: `2 (-2 M R² + 3 L² (R - 4M)) / R⁵`. -/
noncomputable def V_eff_areal_second (M L R : ℝ) : ℝ :=
  2 * (-2 * M * R ^ 2 + 3 * L ^ 2 * (R - 4 * M)) / R ^ 5

lemma V_eff_areal_hasDerivAt (M L R : ℝ) (hR : 0 < R) :
    HasDerivAt (fun r => V_eff_areal M L r) (V_eff_areal_deriv M L R) R := by
  have hR0 : R ≠ 0 := hR.ne'
  have h1 : HasDerivAt (fun r : ℝ => 1 - 2 * M / r) (2 * M / R ^ 2) R := by
    have hd : HasDerivAt (fun r : ℝ => 2 * M / r) (-(2 * M) / R ^ 2) R := by
      have := (hasDerivAt_const R (2 * M)).div (hasDerivAt_id' R) hR0
      refine this.congr_deriv ?_; ring
    exact ((hasDerivAt_const R 1).sub hd).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ => 1 + L ^ 2 / r ^ 2) (-(2 * L ^ 2) / R ^ 3) R := by
    have hd : HasDerivAt (fun r : ℝ => L ^ 2 / r ^ 2) (-(2 * L ^ 2) / R ^ 3) R := by
      have := (hasDerivAt_const R (L ^ 2)).div (hasDerivAt_pow 2 R) (by positivity)
      refine this.congr_deriv ?_; field_simp; ring
    exact ((hasDerivAt_const R 1).add hd).congr_deriv (by ring)
  have hp := h1.mul h2
  unfold V_eff_areal V_eff_areal_deriv
  refine hp.congr_deriv ?_
  field_simp
  ring

lemma V_eff_areal_second_hasDerivAt (M L R : ℝ) (hR : 0 < R) :
    HasDerivAt (fun r => V_eff_areal_deriv M L r) (V_eff_areal_second M L R) R := by
  have hR0 : R ≠ 0 := hR.ne'
  have hnum : HasDerivAt (fun r : ℝ => 2 * (M * r ^ 2 - L ^ 2 * (r - 3 * M)))
      (2 * (2 * M * R - L ^ 2)) R := by
    have hA : HasDerivAt (fun r : ℝ => M * r ^ 2) (2 * M * R) R := by
      have := (hasDerivAt_pow 2 R).const_mul M
      refine this.congr_deriv ?_; ring
    have hB : HasDerivAt (fun r : ℝ => L ^ 2 * (r - 3 * M)) (L ^ 2) R := by
      have := ((hasDerivAt_id' R).sub_const (3 * M)).const_mul (L ^ 2)
      refine this.congr_deriv ?_; ring
    exact (hA.sub hB).const_mul 2
  have hden : HasDerivAt (fun r : ℝ => r ^ 4) (4 * R ^ 3) R := by
    simpa using hasDerivAt_pow 4 R
  have hd := hnum.div hden (by positivity)
  unfold V_eff_areal_deriv V_eff_areal_second
  refine hd.congr_deriv ?_
  field_simp
  ring

/-- First derivative of `V_iso M L` at `ρ > 0` (`M ≥ 0`), via the chain rule through `arealR`. -/
theorem V_iso_hasDerivAt (M L ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    HasDerivAt (fun r => V_iso M L r)
      (V_eff_areal_deriv M L (arealR M ρ) * (N (M / ρ) * psi (M / ρ) ^ 2)) ρ := by
  have hRpos : 0 < arealR M ρ := by
    rw [arealR_eq M ρ hρ.ne']
    have : 0 < 2 * ρ + M := by positivity
    positivity
  have hc := (V_eff_areal_hasDerivAt M L (arealR M ρ) hRpos).comp ρ (arealR_hasDerivAt M ρ hM hρ)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hρ] with r hr
  exact V_iso_eq_V_eff_areal M L r hM hr

/-- Circular orbit condition on `V_iso`: for `R₀ = arealR M ρ₀ > 3M` and `ρ₀ > M/2`,
`deriv (V_iso M L) ρ₀ = 0` iff `L² = M R₀² / (R₀ - 3M)`. -/
theorem V_iso_circular_iff (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hR3 : 3 * M < arealR M ρ₀) :
    deriv (V_iso M L) ρ₀ = 0 ↔ L ^ 2 = M * arealR M ρ₀ ^ 2 / (arealR M ρ₀ - 3 * M) := by
  have hρpos : 0 < ρ₀ := by linarith
  have hRpos : 0 < arealR M ρ₀ := by linarith
  have hjac : N (M / ρ₀) * psi (M / ρ₀) ^ 2 ≠ 0 :=
    (N_mul_psi_sq_pos M ρ₀ hM.le hρpos (by linarith)).ne'
  rw [(V_iso_hasDerivAt M L ρ₀ hM.le hρpos).deriv]
  rw [mul_eq_zero, or_iff_left hjac]
  unfold V_eff_areal_deriv
  have hR0 : arealR M ρ₀ ≠ 0 := hRpos.ne'
  have hsub : arealR M ρ₀ - 3 * M ≠ 0 := by linarith
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 4 hR0)]
  constructor
  · intro h
    have : L ^ 2 * (arealR M ρ₀ - 3 * M) = M * arealR M ρ₀ ^ 2 := by linarith
    exact (eq_div_iff hsub).2 this
  · intro h
    have : L ^ 2 * (arealR M ρ₀ - 3 * M) = M * arealR M ρ₀ ^ 2 := (eq_div_iff hsub).1 h
    linarith

/-- Second derivative of `V_iso M L` at a circular orbit `ρ₀`, obtained directly by
differentiating `deriv (V_iso M L)` around `ρ₀`. -/
theorem V_iso_second_at_circular (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hR3 : 3 * M < arealR M ρ₀) (hcirc : deriv (V_iso M L) ρ₀ = 0) :
    HasDerivAt (fun r => deriv (V_iso M L) r)
      ((2 * M * (arealR M ρ₀ - 6 * M) / (arealR M ρ₀ ^ 3 * (arealR M ρ₀ - 3 * M))) *
        (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ^ 2) ρ₀ := by
  have hρpos : 0 < ρ₀ := by linarith
  set R₀ := arealR M ρ₀
  have hRpos : 0 < R₀ := by linarith
  have hL2 : L ^ 2 = M * R₀ ^ 2 / (R₀ - 3 * M) :=
    (V_iso_circular_iff M L ρ₀ hM hρ₀ hR3).1 hcirc
  have hV_ev : ∀ᶠ r in nhds ρ₀,
      deriv (V_iso M L) r =
        V_eff_areal_deriv M L (arealR M r) * (N (M / r) * psi (M / r) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hρpos] with r hr
    exact (V_iso_hasDerivAt M L r hM.le hr).deriv
  have hd1 : HasDerivAt (fun r => V_eff_areal_deriv M L (arealR M r))
      (V_eff_areal_second M L R₀ * (N (M / ρ₀) * psi (M / ρ₀) ^ 2)) ρ₀ :=
    (V_eff_areal_second_hasDerivAt M L (arealR M ρ₀) hRpos).comp ρ₀
      (arealR_hasDerivAt M ρ₀ hM.le hρpos)
  have hd2 : HasDerivAt (fun r => N (M / r) * psi (M / r) ^ 2)
      (M ^ 2 / (2 * ρ₀ ^ 3)) ρ₀ := by
    have haux : HasDerivAt (fun r : ℝ => 1 - M ^ 2 / (4 * r ^ 2)) (M ^ 2 / (2 * ρ₀ ^ 3)) ρ₀ := by
      have hp : HasDerivAt (fun r : ℝ => 4 * r ^ 2) (8 * ρ₀) ρ₀ := by
        have := (hasDerivAt_pow 2 ρ₀).const_mul 4
        refine this.congr_deriv ?_; ring
      have hdiv : HasDerivAt (fun r : ℝ => M ^ 2 / (4 * r ^ 2))
          (-(M ^ 2 * (8 * ρ₀)) / (4 * ρ₀ ^ 2) ^ 2) ρ₀ :=
        ((hasDerivAt_const ρ₀ (M ^ 2)).div hp (by positivity)).congr_deriv (by ring)
      have hsub := (hasDerivAt_const ρ₀ 1).sub hdiv
      refine hsub.congr_deriv ?_
      field_simp
      ring
    refine haux.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hρpos] with r hr
    exact N_mul_psi_sq M r hM.le hr
  have hprod := hd1.mul hd2
  have hVder0 : V_eff_areal_deriv M L R₀ = 0 := by
    have hjac : N (M / ρ₀) * psi (M / ρ₀) ^ 2 ≠ 0 :=
      (N_mul_psi_sq_pos M ρ₀ hM.le hρpos (by linarith)).ne'
    rw [(V_iso_hasDerivAt M L ρ₀ hM.le hρpos).deriv] at hcirc
    exact (mul_eq_zero.1 hcirc).resolve_right hjac
  have h2nd_val : V_eff_areal_second M L R₀ =
      2 * M * (R₀ - 6 * M) / (R₀ ^ 3 * (R₀ - 3 * M)) := by
    unfold V_eff_areal_second
    rw [hL2]
    set d := R₀ - 3 * M
    have hsub : d ≠ 0 := by linarith
    have hRne : R₀ ≠ 0 := hRpos.ne'
    change 2 * (-2 * M * R₀ ^ 2 + 3 * (M * R₀ ^ 2 / d) * (R₀ - 4 * M)) / R₀ ^ 5 =
      2 * M * (R₀ - 6 * M) / (R₀ ^ 3 * d)
    field_simp
    ring
  refine (hprod.congr_of_eventuallyEq hV_ev).congr_deriv ?_
  rw [hVder0, zero_mul, add_zero, h2nd_val]
  ring

/-! ## 4. Epicyclic and orbital frequencies and exact ratio `1 - 6M/R` -/

/-- Squared proper-time epicyclic radial frequency from `V_iso''`:
`ω_r² = V_iso''(ρ₀) / (2 · N(M/ρ₀)² · ψ(M/ρ₀)⁴)`. -/
noncomputable def omegaRsq (M L ρ₀ : ℝ) : ℝ :=
  deriv (deriv (V_iso M L)) ρ₀ / (2 * N (M / ρ₀) ^ 2 * psi (M / ρ₀) ^ 4)

/-- Squared proper-time orbital angular frequency from `L = ρ₀² ψ(M/ρ₀)⁴ φ̇`:
`ω_φ² = L² / (ρ₀⁴ ψ(M/ρ₀)⁸)`. -/
noncomputable def omegaPhiSq (M L ρ₀ : ℝ) : ℝ :=
  L ^ 2 / (ρ₀ ^ 4 * psi (M / ρ₀) ^ 8)

/-- Squared coordinate-time radial epicyclic frequency `Ω_r² = ω_r² / ṫ²` where
`ṫ² = E² / N⁴ = V_iso / N⁴`. -/
noncomputable def OmegaRsq (M L ρ₀ : ℝ) : ℝ :=
  omegaRsq M L ρ₀ / (V_iso M L ρ₀ / N (M / ρ₀) ^ 4)

/-- Squared coordinate-time orbital angular frequency `Ω_φ² = ω_φ² / ṫ²`. -/
noncomputable def OmegaPhiSq (M L ρ₀ : ℝ) : ℝ :=
  omegaPhiSq M L ρ₀ / (V_iso M L ρ₀ / N (M / ρ₀) ^ 4)

/-- **Exact circular-orbit frequencies and ratio `1 - 6M/R`** derived from `TR.N` and `TR.psi`. -/
theorem epicyclic_ratio_from_shares (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hR6 : 6 * M < arealR M ρ₀) (hcirc : deriv (V_iso M L) ρ₀ = 0) :
    let R₀ := arealR M ρ₀
    omegaRsq M L ρ₀ = M * (R₀ - 6 * M) / (R₀ ^ 3 * (R₀ - 3 * M)) ∧
    omegaPhiSq M L ρ₀ = M / (R₀ ^ 2 * (R₀ - 3 * M)) ∧
    OmegaRsq M L ρ₀ = (M / R₀ ^ 3) * (1 - 6 * M / R₀) ∧
    OmegaPhiSq M L ρ₀ = M / R₀ ^ 3 ∧
    omegaRsq M L ρ₀ / omegaPhiSq M L ρ₀ = 1 - 6 * M / R₀ ∧
    OmegaRsq M L ρ₀ / OmegaPhiSq M L ρ₀ = 1 - 6 * M / R₀ := by
  set R₀ := arealR M ρ₀
  have hρpos : 0 < ρ₀ := by linarith
  have hR3 : 3 * M < R₀ := by linarith
  have hRpos : 0 < R₀ := by linarith
  have hL2 : L ^ 2 = M * R₀ ^ 2 / (R₀ - 3 * M) :=
    (V_iso_circular_iff M L ρ₀ hM hρ₀ hR3).1 hcirc
  have hjac : 0 < N (M / ρ₀) * psi (M / ρ₀) ^ 2 :=
    N_mul_psi_sq_pos M ρ₀ hM.le hρpos (by linarith)
  have h2nd : deriv (deriv (V_iso M L)) ρ₀ =
      (2 * M * (R₀ - 6 * M) / (R₀ ^ 3 * (R₀ - 3 * M))) *
        (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ^ 2 :=
    (V_iso_second_at_circular M L ρ₀ hM hρ₀ hR3 hcirc).deriv
  set d := R₀ - 3 * M with hd
  have hd_pos : 0 < d := by linarith
  have hd0 : d ≠ 0 := hd_pos.ne'
  have hRne : R₀ ≠ 0 := hRpos.ne'
  have hMne : M ≠ 0 := hM.ne'
  have hωr : omegaRsq M L ρ₀ = M * (R₀ - 6 * M) / (R₀ ^ 3 * d) := by
    unfold omegaRsq
    rw [h2nd]
    have hsq : 2 * N (M / ρ₀) ^ 2 * psi (M / ρ₀) ^ 4 =
        2 * (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ^ 2 := by ring
    rw [hsq]
    have hj : (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hjac.ne'
    rw [div_eq_iff (mul_ne_zero two_ne_zero hj)]
    change 2 * M * (R₀ - 6 * M) / (R₀ ^ 3 * d) * (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ^ 2 =
      M * (R₀ - 6 * M) / (R₀ ^ 3 * d) * (2 * (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ^ 2)
    ring
  have hωφ : omegaPhiSq M L ρ₀ = M / (R₀ ^ 2 * d) := by
    unfold omegaPhiSq
    have hR4 : R₀ ^ 4 = ρ₀ ^ 4 * psi (M / ρ₀) ^ 8 := by
      unfold R₀ arealR; ring
    rw [← hR4, hL2]
    change M * R₀ ^ 2 / d / R₀ ^ 4 = M / (R₀ ^ 2 * d)
    field_simp
  have hVval : V_iso M L ρ₀ = (R₀ - 2 * M) ^ 2 / (R₀ * d) := by
    rw [V_iso_eq_V_eff_areal M L ρ₀ hM.le hρpos]
    change V_eff_areal M L R₀ = _
    unfold V_eff_areal
    rw [hL2]
    change (1 - 2 * M / R₀) * (1 + M * R₀ ^ 2 / d / R₀ ^ 2) = (R₀ - 2 * M) ^ 2 / (R₀ * d)
    field_simp
    rw [hd]; ring
  have hN2 : N (M / ρ₀) ^ 2 = (R₀ - 2 * M) / R₀ := by
    have hsq := N_sq_areal M ρ₀ hρpos hM.le
    change N (M / ρ₀) ^ 2 = 1 - 2 * M / R₀ at hsq
    rw [hsq]
    field_simp
  have htdot : V_iso M L ρ₀ / N (M / ρ₀) ^ 4 = R₀ / d := by
    have hN4 : N (M / ρ₀) ^ 4 = ((R₀ - 2 * M) / R₀) ^ 2 := by
      calc N (M / ρ₀) ^ 4 = (N (M / ρ₀) ^ 2) ^ 2 := by ring
        _ = ((R₀ - 2 * M) / R₀) ^ 2 := by rw [hN2]
    rw [hVval, hN4]
    have hsub2 : R₀ - 2 * M ≠ 0 := by linarith
    field_simp
  have hΩφ : OmegaPhiSq M L ρ₀ = M / R₀ ^ 3 := by
    unfold OmegaPhiSq
    rw [hωφ, htdot]
    field_simp
  have hΩr : OmegaRsq M L ρ₀ = (M / R₀ ^ 3) * (1 - 6 * M / R₀) := by
    unfold OmegaRsq
    rw [hωr, htdot]
    field_simp
  refine ⟨hωr, hωφ, hΩr, hΩφ, ?_, ?_⟩
  · rw [hωr, hωφ]
    field_simp
  · rw [hΩr, hΩφ]
    field_simp

/-! ## 5. Perihelion advance `Δφ = 2π ((1 - 6M/R)^(-1/2) - 1) = 6πM/R + O(M²/R²)` -/

/-- Exact remainder bound on the entire domain `0 < M`, `6 * M < R`:
`0 < 2π ((1 - 6M/R)^(-1/2) - 1) - 6π M / R ≤ (27π / (1 - 6M/R)) (M/R)²`. -/
theorem precession_remainder_bound (M R : ℝ) (hM : 0 < M) (hR : 6 * M < R) :
    0 < 2 * Real.pi * ((1 - 6 * M / R) ^ (-(1 / 2 : ℝ)) - 1) - 6 * Real.pi * M / R ∧
    |2 * Real.pi * ((1 - 6 * M / R) ^ (-(1 / 2 : ℝ)) - 1) - 6 * Real.pi * M / R| ≤
      (27 * Real.pi / (1 - 6 * M / R)) * (M / R) ^ 2 := by
  set x := M / R
  have hRpos : 0 < R := by linarith
  have hxpos : 0 < x := div_pos hM hRpos
  have hxlt : 6 * x < 1 := by
    unfold x
    rw [← mul_div_assoc, div_lt_one hRpos]
    exact hR
  have h16pos : 0 < 1 - 6 * x := by linarith
  set s := Real.sqrt (1 - 6 * x)
  have hspos : 0 < s := Real.sqrt_pos.2 h16pos
  have hs_sq : s ^ 2 = 1 - 6 * x := Real.sq_sqrt h16pos.le
  have hslt1 : s < 1 := by
    have : s ^ 2 < 1 ^ 2 := by linarith
    nlinarith
  set u := 1 / s
  have hu_gt1 : 1 < u := by
    unfold u
    rw [one_lt_div hspos]
    exact hslt1
  have hrpow : (1 - 6 * x) ^ (-(1 / 2 : ℝ)) = u := by
    unfold u
    rw [Real.rpow_neg h16pos.le, ← Real.sqrt_eq_rpow, one_div]
  have hx_u : 6 * x = (u ^ 2 - 1) / u ^ 2 := by
    have hu2 : u ^ 2 = 1 / (1 - 6 * x) := by
      unfold u
      rw [div_pow, one_pow, hs_sq]
    have : u ^ 2 * (1 - 6 * x) = 1 := by
      rw [hu2]; field_simp [h16pos.ne']
    have hu0 : u ^ 2 ≠ 0 := by positivity
    field_simp
    linarith
  have hid1 : u - 1 - 3 * x = (u - 1) ^ 2 * (2 * u + 1) / (2 * u ^ 2) := by
    have h3x : 3 * x = (u ^ 2 - 1) / (2 * u ^ 2) := by
      calc 3 * x = (6 * x) / 2 := by ring
        _ = ((u ^ 2 - 1) / u ^ 2) / 2 := by rw [hx_u]
        _ = (u ^ 2 - 1) / (2 * u ^ 2) := by ring
    rw [h3x]
    have hu0 : u ≠ 0 := by linarith
    field_simp
    ring
  have hid2 : u - 1 - 3 * x = 18 * x ^ 2 * u ^ 2 * ((2 * u + 1) / (u + 1) ^ 2) := by
    have hu1 : u - 1 = 6 * x * u ^ 2 / (u + 1) := by
      have : (u - 1) * (u + 1) = u ^ 2 - 1 := by ring
      have h6 : u ^ 2 - 1 = 6 * x * u ^ 2 := by
        rw [hx_u]
        have hu0 : u ^ 2 ≠ 0 := by positivity
        field_simp
      have hu1_pos : u + 1 ≠ 0 := by linarith
      field_simp
      linarith
    rw [hid1, hu1]
    have hu0 : u ≠ 0 := by linarith
    have hu1_pos : u + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hpos_diff : 0 < u - 1 - 3 * x := by
    rw [hid1]
    have : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrewrite : 2 * Real.pi * ((1 - 6 * M / R) ^ (-(1 / 2 : ℝ)) - 1) - 6 * Real.pi * M / R =
      2 * Real.pi * (u - 1 - 3 * x) := by
    have : 6 * M / R = 6 * x := by unfold x; ring
    have h6r : 6 * Real.pi * M / R = 2 * Real.pi * (3 * x) := by
      unfold x; ring
    rw [show 6 * M / R = 6 * x from by unfold x; ring, hrpow, h6r]
    ring
  have hpos_final : 0 < 2 * Real.pi * ((1 - 6 * M / R) ^ (-(1 / 2 : ℝ)) - 1) - 6 * Real.pi * M / R := by
    rw [hrewrite]; positivity
  refine ⟨hpos_final, ?_⟩
  rw [abs_of_pos hpos_final, hrewrite, hid2]
  have hfrac : (2 * u + 1) / (u + 1) ^ 2 ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hu_gt1]
  have hu2_eq : u ^ 2 = 1 / (1 - 6 * x) := by
    unfold u
    rw [div_pow, one_pow, hs_sq]
  have hbound : 2 * Real.pi * (18 * x ^ 2 * u ^ 2 * ((2 * u + 1) / (u + 1) ^ 2)) ≤
      2 * Real.pi * (18 * x ^ 2 * u ^ 2 * (3 / 4)) := by
    gcongr
  have heq : 2 * Real.pi * (18 * x ^ 2 * u ^ 2 * (3 / 4)) =
      (27 * Real.pi / (1 - 6 * M / R)) * (M / R) ^ 2 := by
    rw [hu2_eq]
    have : 6 * M / R = 6 * x := by unfold x; ring
    rw [this]
    unfold x
    ring
  exact hbound.trans_eq heq

/-- Uniform `O((M/R)²)` constant `C = 27π c / (c - 6)` for any `c > 6` with `c M ≤ R`. -/
theorem precession_uniform_bound (c M R : ℝ) (hc : 6 < c) (hM : 0 < M) (hcR : c * M ≤ R) :
    |2 * Real.pi * ((1 - 6 * M / R) ^ (-(1 / 2 : ℝ)) - 1) - 6 * Real.pi * M / R| ≤
      (27 * Real.pi * c / (c - 6)) * (M / R) ^ 2 := by
  have hR6 : 6 * M < R := by nlinarith
  have hRpos : 0 < R := by linarith
  have hb := (precession_remainder_bound M R hM hR6).2
  have h16pos : 0 < 1 - 6 * M / R := by
    rw [sub_pos, div_lt_one hRpos]; linarith
  have h16_lb : (c - 6) / c ≤ 1 - 6 * M / R := by
    have hc0 : c ≠ 0 := by linarith
    have hMR : M / R ≤ 1 / c := by
      rw [div_le_div_iff₀ hRpos (by linarith)]
      linarith
    have h6MR : 6 * (M / R) ≤ 6 * (1 / c) := by linarith
    have h6c : 6 * (1 / c) = 6 / c := by ring
    have h6mr : 6 * M / R = 6 * (M / R) := by ring
    have hcc : 1 - 6 / c = (c - 6) / c := by field_simp [hc0]
    linarith
  have hinv : 27 * Real.pi / (1 - 6 * M / R) ≤ 27 * Real.pi * c / (c - 6) := by
    rw [div_le_div_iff₀ h16pos (by linarith)]
    have hc0 : c ≠ 0 := by linarith
    have hmul : c - 6 ≤ c * (1 - 6 * M / R) := by
      have htmp := mul_le_mul_of_nonneg_left h16_lb (by linarith : 0 ≤ c)
      rwa [mul_div_cancel₀ _ hc0] at htmp
    have hpi : 0 ≤ 27 * Real.pi := by positivity
    calc 27 * Real.pi * (c - 6) ≤ 27 * Real.pi * (c * (1 - 6 * M / R)) :=
          mul_le_mul_of_nonneg_left hmul hpi
      _ = 27 * Real.pi * c * (1 - 6 * M / R) := by ring
  have hx2 : 0 ≤ (M / R) ^ 2 := sq_nonneg _
  exact hb.trans (mul_le_mul_of_nonneg_right hinv hx2)

/-! ## 6. Collecting theorem -/

/-- **Epicyclic precession from the tower's shares (CRY-144, near-circular orbits).**
For any `M > 0` and areal radius `R > 6M`:
1. There exists a unique isotropic radius `ρ₀ > M/2` with `arealR M ρ₀ = R`, at which
   `N(M/ρ₀)² = 1 - 2M/R` (`TR.N_sq_areal`).
2. Along any `C¹` trajectory obeying the tower's geodesic first integrals `IsTowerGeodesic`,
   radial motion is governed by `N² ψ⁴ ρ̇² + V_iso M L ρ = E²` (equivalently `Ṙ² + V_eff_areal M L R = E²`).
3. At the circular orbit `L² = M R² / (R - 3M)` (`deriv (V_iso M L) ρ₀ = 0`), the squared
   epicyclic-to-orbital frequency ratio computed directly from `V_iso''` and `N, ψ` is
   `ω_r² / ω_φ² = Ω_r² / Ω_φ² = 1 - 6M/R` (with `Ω_φ² = M / R³`).
4. The perihelion advance per revolution `Δφ = 2π ((1 - 6M/R)^(-1/2) - 1)` satisfies the exact
   remainder bound `|Δφ - 6π M / R| ≤ (27π / (1 - 6M/R)) (M/R)²` for all `R > 6M`, and the
   uniform bound `|Δφ - 6π M / R| ≤ 54π (M/R)²` for `12M ≤ R`. -/
theorem epicyclic_precession (M R : ℝ) (hM : 0 < M) (hR : 6 * M < R) :
    ∃! ρ₀ : ℝ, M / 2 < ρ₀ ∧ arealR M ρ₀ = R ∧
      N (M / ρ₀) ^ 2 = 1 - 2 * M / R ∧
      (∀ E L t ρ φ τ, 0 < ρ τ → M < 2 * ρ τ → IsTowerGeodesic M E L t ρ φ τ →
        N (M / ρ τ) ^ 2 * psi (M / ρ τ) ^ 4 * deriv ρ τ ^ 2 + V_iso M L (ρ τ) = E ^ 2) ∧
      (let L := Real.sqrt (M * R ^ 2 / (R - 3 * M))
       deriv (V_iso M L) ρ₀ = 0 ∧
       omegaRsq M L ρ₀ / omegaPhiSq M L ρ₀ = 1 - 6 * M / R ∧
       OmegaRsq M L ρ₀ / OmegaPhiSq M L ρ₀ = 1 - 6 * M / R ∧
       OmegaPhiSq M L ρ₀ = M / R ^ 3) ∧
      |2 * Real.pi * ((1 - 6 * M / R) ^ (-(1 / 2 : ℝ)) - 1) - 6 * Real.pi * M / R| ≤
        (27 * Real.pi / (1 - 6 * M / R)) * (M / R) ^ 2 ∧
      (12 * M ≤ R →
        |2 * Real.pi * ((1 - 6 * M / R) ^ (-(1 / 2 : ℝ)) - 1) - 6 * Real.pi * M / R| ≤
          54 * Real.pi * (M / R) ^ 2) := by
  refine ⟨isoRho M R, ?_, ?_⟩
  · have h2M : 2 * M < R := by linarith
    have hρ₀ : M / 2 < isoRho M R := isoRho_gt_half_M M R hM h2M
    have hρpos : 0 < isoRho M R := by linarith
    have hareal : arealR M (isoRho M R) = R := arealR_isoRho M R hM h2M
    have hNsq : N (M / isoRho M R) ^ 2 = 1 - 2 * M / R := by
      have := N_sq_areal M (isoRho M R) hρpos hM.le
      change N (M / isoRho M R) ^ 2 = 1 - 2 * M / arealR M (isoRho M R) at this
      rwa [hareal] at this
    have hR3 : 3 * M < arealR M (isoRho M R) := by rw [hareal]; linarith
    have hR6 : 6 * M < arealR M (isoRho M R) := by rw [hareal]; exact hR
    set L := Real.sqrt (M * R ^ 2 / (R - 3 * M))
    have hL2 : L ^ 2 = M * arealR M (isoRho M R) ^ 2 / (arealR M (isoRho M R) - 3 * M) := by
      rw [hareal]
      have hRsub : 0 < R - 3 * M := by linarith
      have hRpos : 0 < R := by linarith
      exact Real.sq_sqrt (by positivity)
    have hcirc : deriv (V_iso M L) (isoRho M R) = 0 :=
      (V_iso_circular_iff M L (isoRho M R) hM hρ₀ hR3).2 hL2
    have hratio := epicyclic_ratio_from_shares M L (isoRho M R) hM hρ₀ hR6 hcirc
    rw [hareal] at hratio
    refine ⟨hρ₀, hareal, hNsq, ?_, ⟨hcirc, hratio.2.2.2.2.1, hratio.2.2.2.2.2, hratio.2.2.2.1⟩,
      (precession_remainder_bound M R hM hR).2, ?_⟩
    · intro E L' t ρ φ τ hρτ hhor hGeo
      exact (geodesic_radial_potential M E L' t ρ φ τ hM.le hρτ hhor hGeo).1
    · intro h12
      have hu := precession_uniform_bound 12 M R (by norm_num) hM h12
      have hc54 : 27 * Real.pi * 12 / (12 - 6 : ℝ) = 54 * Real.pi := by ring
      rwa [hc54] at hu
  · intro ρ' ⟨hρ', hareal', _⟩
    exact arealR_unique M ρ' (isoRho M R) hM.le hρ'
      (isoRho_gt_half_M M R hM (by linarith))
      (hareal'.trans (arealR_isoRho M R hM (by linarith)).symm)

#print axioms epicyclic_precession

end Physics.Gravity.EpicyclicPrecessionFromTheShares
