import Mathlib
import Mixed.Gravity.EinsteinAtRestWithSource

/-!
# Reissner-Nordström electrovacuum at rest

**Records:** CRY-873
**Shows:**
- **Algebraic and areal identities (`one_add_N_mul_psiSq`, `N_sq_areal_RN`, `AtR_eq_Q_div_areal`):**
- `(1 + N) ψ² = 2 (1 + u)` wherever `ψ² ≠ 0`.
- With areal radius `R = ρ ψ²`, `N² = 1 - 2M/R + Q²/R²` and `A_t = Q/R` wherever `ρ ≠ 0` and `ψ² ≠ 0`.
- Reduction to `EinsteinAtRestWithSource.psiF`, `NF`, `g4` when `Q = 0` (`Q_zero_reduces_to_shares`).
- **All 16 Einstein-Maxwell equations (`einstein_maxwell_RN`, `scalarCurv4_RN`, `einstein4_00_RN`):**
**Does not show:**
- Derivation of `ψ² = (1 + u)² - τ²`, `N ψ² = 1 - u² + τ²`, or `A_t = 2τ / ψ²` from the model's counts and turns (put in as definitions here, following `CRY-859`).
- Two-body charged solutions (Majumdar-Papapetrou `Q_i = ±M_i`, proportional `Q_i/M_i`, or flux integrals for generic pairs).
- Horizon regularity / maximal analytic extension across `N = 0` or `ψ² = 0`, uniqueness (Birkhoff), or thermodynamics.
- Non-degeneracy hypotheses: `x ≠ 0`, `0 < psiSqR M Q (r3 x)`, and `NpsiSqR M Q (r3 x) ≠ 0` (so `ρ > 0`, `ψ > 0`, `N ≠ 0`, `R ≠ 0`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.ReissnerNordstromAtRest

open Real Filter Topology Finset
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Mixed.Gravity.EinsteinAtRestFromTheShares
open Mixed.Gravity.EinsteinAtRestWithSource

/-! ## §1. Radial Reissner-Nordström functions and areal identities -/

/-- Gravitational excess half-potential `u = M / (2ρ)`. -/
noncomputable def uR (M ρ : ℝ) : ℝ := M / (2 * ρ)

/-- Electrostatic turn potential `τ = Q / (2ρ)`. -/
noncomputable def tauR (Q ρ : ℝ) : ℝ := Q / (2 * ρ)

/-- Conformal factor squared `ψ² = (1 + u)² - τ²`. -/
noncomputable def psiSqR (M Q ρ : ℝ) : ℝ := (1 + uR M ρ) ^ 2 - tauR Q ρ ^ 2

/-- Clock times conformal factor squared `N ψ² = 1 - u² + τ²`. -/
noncomputable def NpsiSqR (M Q ρ : ℝ) : ℝ := 1 - uR M ρ ^ 2 + tauR Q ρ ^ 2

/-- Clock `N = (1 - u² + τ²) / ψ²`. -/
noncomputable def NR (M Q ρ : ℝ) : ℝ := NpsiSqR M Q ρ / psiSqR M Q ρ

/-- Conformal factor `ψ = √(ψ²)`. -/
noncomputable def psiR (M Q ρ : ℝ) : ℝ := Real.sqrt (psiSqR M Q ρ)

/-- Electrostatic scalar potential `A_t = 2 τ / ψ²`. -/
noncomputable def AtR (M Q ρ : ℝ) : ℝ := 2 * tauR Q ρ / psiSqR M Q ρ

/-- Areal radius `R = ρ ψ²`. -/
noncomputable def arealR (M Q ρ : ℝ) : ℝ := ρ * psiSqR M Q ρ

lemma four_rho_sq_mul_psiSqR (M Q ρ : ℝ) (hρ : ρ ≠ 0) :
    4 * ρ ^ 2 * psiSqR M Q ρ = (2 * ρ + M) ^ 2 - Q ^ 2 := by
  unfold psiSqR uR tauR
  field_simp [hρ]
  ring

lemma psiSqR_laurent (M Q ρ : ℝ) (hρ : ρ ≠ 0) :
    psiSqR M Q ρ = 1 + M / ρ + (M ^ 2 - Q ^ 2) / (4 * ρ ^ 2) := by
  unfold psiSqR uR tauR
  field_simp [hρ]
  ring

lemma NpsiSqR_laurent (M Q ρ : ℝ) (hρ : ρ ≠ 0) :
    NpsiSqR M Q ρ = 1 - (M ^ 2 - Q ^ 2) / (4 * ρ ^ 2) := by
  unfold NpsiSqR uR tauR
  field_simp [hρ]
  ring

lemma AtR_eq (M Q ρ : ℝ) (hρ : ρ ≠ 0) :
    AtR M Q ρ = Q / (ρ * psiSqR M Q ρ) := by
  unfold AtR tauR
  field_simp [hρ]

lemma arealR_ne_zero {M Q ρ : ℝ} (hρ : ρ ≠ 0) (hP : psiSqR M Q ρ ≠ 0) :
    arealR M Q ρ ≠ 0 :=
  mul_ne_zero hρ hP

/-- **(c1)** `(1 + N) ψ² = 2 (1 + u)` wherever `ψ² ≠ 0`. -/
theorem one_add_N_mul_psiSq {M Q ρ : ℝ} (hP : psiSqR M Q ρ ≠ 0) :
    (1 + NR M Q ρ) * psiSqR M Q ρ = 2 * (1 + uR M ρ) := by
  unfold NR
  rw [add_mul, one_mul, div_mul_cancel₀ _ hP]
  unfold psiSqR NpsiSqR
  ring

/-- **(c2)** Reissner-Nordström areal lapse identity `N² = 1 - 2M/R + Q²/R²` for `R = ρ ψ²`. -/
theorem N_sq_areal_RN {M Q ρ : ℝ} (hρ : ρ ≠ 0) (hP : psiSqR M Q ρ ≠ 0) :
    NR M Q ρ ^ 2 = 1 - 2 * M / arealR M Q ρ + Q ^ 2 / arealR M Q ρ ^ 2 := by
  have hid : NpsiSqR M Q ρ ^ 2 = psiSqR M Q ρ ^ 2 - 2 * M * psiSqR M Q ρ / ρ + Q ^ 2 / ρ ^ 2 := by
    unfold NpsiSqR psiSqR uR tauR
    field_simp [hρ]
    ring
  unfold NR arealR
  field_simp [hρ, hP]
  rw [hid]
  field_simp [hρ]

/-- `A_t = Q / R` with areal radius `R = ρ ψ²`. -/
theorem AtR_eq_Q_div_areal {M Q ρ : ℝ} (hρ : ρ ≠ 0) :
    AtR M Q ρ = Q / arealR M Q ρ :=
  AtR_eq M Q ρ hρ

/-- At `Q = 0`, `psiR`, `psiSqR`, and `NR` reduce to `TR.psi` and `TR.N` on `M / ρ`. -/
lemma Q_zero_shares {M ρ : ℝ} (hρ : ρ ≠ 0) (hu : 0 < 1 + M / (2 * ρ)) :
    psiSqR M 0 ρ = psi (M / ρ) ^ 2 ∧
    psiR M 0 ρ = psi (M / ρ) ∧
    NR M 0 ρ = N (M / ρ) := by
  have hpsi : psi (M / ρ) = 1 + M / (2 * ρ) := psi_isotropic M ρ
  have hP : psiSqR M 0 ρ = (1 + M / (2 * ρ)) ^ 2 := by
    unfold psiSqR uR tauR; simp
  have hNP : NpsiSqR M 0 ρ = (1 - M / (2 * ρ)) * (1 + M / (2 * ρ)) := by
    unfold NpsiSqR uR tauR; simp; ring
  have hN : N (M / ρ) = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) := by
    apply N_isotropic
    have hdiv : M / (2 * ρ) = (M / ρ) / 2 := by ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hP, hpsi]
  · unfold psiR
    rw [hP, Real.sqrt_sq hu.le, hpsi]
  · unfold NR
    rw [hP, hNP, hN]
    field_simp [hu.ne']

/-! ## §2. Radial derivatives and 1D Einstein-Maxwell / spherical Maxwell identities -/

/-- Radial derivative `d(ψ²)/dρ`. -/
noncomputable def dpsiSqR (M Q ρ : ℝ) : ℝ :=
  -(M ^ 2 + 2 * M * ρ - Q ^ 2) / (2 * ρ ^ 3)

/-- Radial second derivative `d²(ψ²)/dρ²`. -/
noncomputable def ddpsiSqR (M Q ρ : ℝ) : ℝ :=
  (3 * M ^ 2 + 4 * M * ρ - 3 * Q ^ 2) / (2 * ρ ^ 4)

/-- Radial derivative `d(N ψ²)/dρ`. -/
noncomputable def dNpsiSqR (M Q ρ : ℝ) : ℝ :=
  (M ^ 2 - Q ^ 2) / (2 * ρ ^ 3)

/-- Radial second derivative `d²(N ψ²)/dρ²`. -/
noncomputable def ddNpsiSqR (M Q ρ : ℝ) : ℝ :=
  -3 * (M ^ 2 - Q ^ 2) / (2 * ρ ^ 4)

/-- Radial derivative `dN/dρ`. -/
noncomputable def dNR (M Q ρ : ℝ) : ℝ :=
  (dNpsiSqR M Q ρ * psiSqR M Q ρ - NpsiSqR M Q ρ * dpsiSqR M Q ρ) / psiSqR M Q ρ ^ 2

/-- Radial second derivative `d²N/dρ²`. -/
noncomputable def ddNR (M Q ρ : ℝ) : ℝ :=
  (ddNpsiSqR M Q ρ * psiSqR M Q ρ ^ 2 -
    2 * dNpsiSqR M Q ρ * dpsiSqR M Q ρ * psiSqR M Q ρ +
    2 * NpsiSqR M Q ρ * dpsiSqR M Q ρ ^ 2 -
    NpsiSqR M Q ρ * psiSqR M Q ρ * ddpsiSqR M Q ρ) / psiSqR M Q ρ ^ 3

/-- Radial derivative `dψ/dρ = (d(ψ²)/dρ) / (2 ψ)`. -/
noncomputable def dpsiR (M Q ρ : ℝ) : ℝ :=
  dpsiSqR M Q ρ / (2 * psiR M Q ρ)

/-- Radial second derivative `d²ψ/dρ²`. -/
noncomputable def ddpsiR (M Q ρ : ℝ) : ℝ :=
  ddpsiSqR M Q ρ / (2 * psiR M Q ρ) - dpsiSqR M Q ρ ^ 2 / (4 * psiR M Q ρ ^ 3)

/-- Radial derivative `dA_t/dρ = -Q N / (ρ² ψ²)`. -/
noncomputable def dAtR (M Q ρ : ℝ) : ℝ :=
  -Q * NR M Q ρ / (ρ ^ 2 * psiSqR M Q ρ)

lemma hasDerivAt_psiSqR {M Q ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (psiSqR M Q) (dpsiSqR M Q ρ) ρ := by
  have hev : psiSqR M Q =ᶠ[𝓝 ρ]
      (fun r => 1 + M / r + (M ^ 2 - Q ^ 2) / (4 * r ^ 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hρ] with r hr
    exact psiSqR_laurent M Q r hr
  have h1 : HasDerivAt (fun r => M / r) (-M / ρ ^ 2) ρ := by
    have h := (hasDerivAt_const ρ M).fun_div (hasDerivAt_id' ρ) hρ
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun r => (M ^ 2 - Q ^ 2) / (4 * r ^ 2))
      (-(M ^ 2 - Q ^ 2) / (2 * ρ ^ 3)) ρ := by
    have h := (hasDerivAt_const ρ (M ^ 2 - Q ^ 2)).fun_div ((hasDerivAt_pow 2 ρ).const_mul 4)
      (by positivity [hρ] : 4 * ρ ^ 2 ≠ 0)
    refine h.congr_deriv ?_
    field_simp [hρ]
    ring
  have hsum := ((hasDerivAt_const ρ (1 : ℝ)).fun_add h1).fun_add h2
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold dpsiSqR
  field_simp [hρ]
  ring

lemma hasDerivAt_dpsiSqR {M Q ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (dpsiSqR M Q) (ddpsiSqR M Q ρ) ρ := by
  have hfun : dpsiSqR M Q = fun r => -(M ^ 2 - Q ^ 2) / (2 * r ^ 3) + (-M) / r ^ 2 := by
    ext r
    unfold dpsiSqR
    by_cases hr : r = 0
    · simp [hr]
    · field_simp [hr]; ring
  rw [hfun]
  have h1 := (hasDerivAt_const ρ (-(M ^ 2 - Q ^ 2))).fun_div ((hasDerivAt_pow 3 ρ).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hρ))
  have h2 := (hasDerivAt_const ρ (-M)).fun_div (hasDerivAt_pow 2 ρ) (pow_ne_zero 2 hρ)
  refine (h1.fun_add h2).congr_deriv ?_
  unfold ddpsiSqR
  field_simp [hρ]
  ring

lemma hasDerivAt_NpsiSqR {M Q ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (NpsiSqR M Q) (dNpsiSqR M Q ρ) ρ := by
  have hev : NpsiSqR M Q =ᶠ[𝓝 ρ]
      (fun r => 1 - (M ^ 2 - Q ^ 2) / (4 * r ^ 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hρ] with r hr
    exact NpsiSqR_laurent M Q r hr
  have h2 : HasDerivAt (fun r => (M ^ 2 - Q ^ 2) / (4 * r ^ 2))
      (-(M ^ 2 - Q ^ 2) / (2 * ρ ^ 3)) ρ := by
    have h := (hasDerivAt_const ρ (M ^ 2 - Q ^ 2)).fun_div ((hasDerivAt_pow 2 ρ).const_mul 4)
      (by positivity [hρ] : 4 * ρ ^ 2 ≠ 0)
    refine h.congr_deriv ?_
    field_simp [hρ]
    ring
  have hsub := (hasDerivAt_const ρ (1 : ℝ)).fun_sub h2
  refine (hsub.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold dNpsiSqR
  ring

lemma hasDerivAt_dNpsiSqR {M Q ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (dNpsiSqR M Q) (ddNpsiSqR M Q ρ) ρ := by
  have h := (hasDerivAt_const ρ (M ^ 2 - Q ^ 2)).fun_div ((hasDerivAt_pow 3 ρ).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hρ))
  refine h.congr_deriv ?_
  unfold ddNpsiSqR
  field_simp [hρ]
  ring

lemma hasDerivAt_NR {M Q ρ : ℝ} (hρ : ρ ≠ 0) (hP : psiSqR M Q ρ ≠ 0) :
    HasDerivAt (NR M Q) (dNR M Q ρ) ρ := by
  unfold NR dNR
  exact (hasDerivAt_NpsiSqR hρ).fun_div (hasDerivAt_psiSqR hρ) hP

lemma hasDerivAt_dNR {M Q ρ : ℝ} (hρ : ρ ≠ 0) (hP : psiSqR M Q ρ ≠ 0) :
    HasDerivAt (dNR M Q) (ddNR M Q ρ) ρ := by
  have hnum : HasDerivAt (fun r => dNpsiSqR M Q r * psiSqR M Q r - NpsiSqR M Q r * dpsiSqR M Q r)
      (ddNpsiSqR M Q ρ * psiSqR M Q ρ + dNpsiSqR M Q ρ * dpsiSqR M Q ρ -
        (dNpsiSqR M Q ρ * dpsiSqR M Q ρ + NpsiSqR M Q ρ * ddpsiSqR M Q ρ)) ρ :=
    ((hasDerivAt_dNpsiSqR (M := M) (Q := Q) hρ).fun_mul
      (hasDerivAt_psiSqR (M := M) (Q := Q) hρ)).fun_sub
      ((hasDerivAt_NpsiSqR (M := M) (Q := Q) hρ).fun_mul
        (hasDerivAt_dpsiSqR (M := M) (Q := Q) hρ))
  have hden := (hasDerivAt_psiSqR (M := M) (Q := Q) hρ).fun_pow 2
  have hq := hnum.fun_div hden (pow_ne_zero 2 hP)
  refine hq.congr_deriv ?_
  unfold ddNR
  field_simp [hP]
  ring

lemma hasDerivAt_psiR {M Q ρ : ℝ} (hρ : ρ ≠ 0) (hP : 0 < psiSqR M Q ρ) :
    HasDerivAt (psiR M Q) (dpsiR M Q ρ) ρ := by
  have h := (hasDerivAt_psiSqR (M := M) (Q := Q) hρ).sqrt hP.ne'
  refine h.congr_deriv ?_
  unfold dpsiR psiR
  ring

lemma hasDerivAt_dpsiR {M Q ρ : ℝ} (hρ : ρ ≠ 0) (hP : 0 < psiSqR M Q ρ) :
    HasDerivAt (dpsiR M Q) (ddpsiR M Q ρ) ρ := by
  have hψ : psiR M Q ρ ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hden : HasDerivAt (fun r => 2 * psiR M Q r) (2 * dpsiR M Q ρ) ρ :=
    (hasDerivAt_psiR (M := M) (Q := Q) hρ hP).const_mul 2
  have hq := (hasDerivAt_dpsiSqR (M := M) (Q := Q) hρ).fun_div hden
    (mul_ne_zero (by norm_num) hψ)
  refine hq.congr_deriv ?_
  unfold ddpsiR dpsiR
  field_simp [hψ]
  ring

lemma psiSqR_add_mul_dpsiSqR {M Q ρ : ℝ} (hρ : ρ ≠ 0) :
    psiSqR M Q ρ + ρ * dpsiSqR M Q ρ = NpsiSqR M Q ρ := by
  unfold psiSqR NpsiSqR dpsiSqR uR tauR
  field_simp [hρ]
  ring

lemma hasDerivAt_AtR {M Q ρ : ℝ} (hρ : ρ ≠ 0) (hP : psiSqR M Q ρ ≠ 0) :
    HasDerivAt (AtR M Q) (dAtR M Q ρ) ρ := by
  have hev : AtR M Q =ᶠ[𝓝 ρ] (fun r => Q / (r * psiSqR M Q r)) := by
    filter_upwards [isOpen_ne.mem_nhds hρ] with r hr
    exact AtR_eq M Q r hr
  have hden := (hasDerivAt_id' ρ).fun_mul (hasDerivAt_psiSqR (M := M) (Q := Q) hρ)
  have hq := (hasDerivAt_const ρ Q).fun_div hden (mul_ne_zero hρ hP)
  refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
  have hNP := psiSqR_add_mul_dpsiSqR (M := M) (Q := Q) hρ
  unfold dAtR NR
  field_simp [hρ, hP]
  rw [← hNP]
  ring

/-- **Spherical Maxwell flux identity:** `ρ² ψ² N⁻¹ ∂_ρ A_t = -Q` (constant). -/
lemma spherical_maxwell_flux {M Q ρ : ℝ} (hρ : ρ ≠ 0) (hP : psiSqR M Q ρ ≠ 0)
    (hNP : NpsiSqR M Q ρ ≠ 0) :
    ρ ^ 2 * psiSqR M Q ρ / NR M Q ρ * dAtR M Q ρ = -Q := by
  have hN : NR M Q ρ ≠ 0 := div_ne_zero hNP hP
  unfold dAtR
  field_simp [hρ, hP, hN]

/-- **(b, spherical)** Radial Maxwell equation `∂_ρ (ρ² ψ² N⁻¹ ∂_ρ A_t) = 0`. -/
theorem maxwell_spherical_RN {M Q ρ : ℝ} (hρ : 0 < ρ) (hP : 0 < psiSqR M Q ρ)
    (hNP : NpsiSqR M Q ρ ≠ 0) :
    ρ ^ 2 * psiSqR M Q ρ / NR M Q ρ * dAtR M Q ρ = -Q ∧
    HasDerivAt (fun r => r ^ 2 * psiSqR M Q r / NR M Q r * dAtR M Q r) 0 ρ := by
  refine ⟨spherical_maxwell_flux hρ.ne' hP.ne' hNP, ?_⟩
  have hcP : ContinuousAt (psiSqR M Q) ρ :=
    (hasDerivAt_psiSqR (M := M) (Q := Q) hρ.ne').continuousAt
  have hcNP : ContinuousAt (NpsiSqR M Q) ρ :=
    (hasDerivAt_NpsiSqR (M := M) (Q := Q) hρ.ne').continuousAt
  have hev : (fun r => r ^ 2 * psiSqR M Q r / NR M Q r * dAtR M Q r) =ᶠ[𝓝 ρ]
      fun _ => -Q := by
    filter_upwards [Ioi_mem_nhds hρ, hcP.preimage_mem_nhds (isOpen_Ioi.mem_nhds hP),
      hcNP.preimage_mem_nhds (isOpen_ne.mem_nhds hNP)] with r hr hrP hrNP
    exact spherical_maxwell_flux hr.ne' hrP.ne' hrNP
  exact (hasDerivAt_const ρ (-Q)).congr_of_eventuallyEq hev

/-! ### Reduced 1D curvature identities -/

private lemma poly_id1 (M Q r : ℝ) (hr : r ≠ 0) :
    -(2 * NpsiSqR M Q r * psiSqR M Q r * dpsiSqR M Q r +
      NpsiSqR M Q r * psiSqR M Q r * ddpsiSqR M Q r * r -
      NpsiSqR M Q r * dpsiSqR M Q r ^ 2 * r -
      2 * dNpsiSqR M Q r * psiSqR M Q r ^ 2 +
      dNpsiSqR M Q r * psiSqR M Q r * dpsiSqR M Q r * r -
      ddNpsiSqR M Q r * psiSqR M Q r ^ 2 * r) * r ^ 3 = Q ^ 2 * NpsiSqR M Q r := by
  unfold psiSqR dpsiSqR ddpsiSqR NpsiSqR dNpsiSqR ddNpsiSqR uR tauR
  field_simp [hr]
  ring

private lemma poly_id2 (M Q r : ℝ) (hr : r ≠ 0) :
    -(2 * NpsiSqR M Q r * dpsiSqR M Q r ^ 2 * r -
      dNpsiSqR M Q r * psiSqR M Q r ^ 2 -
      4 * dNpsiSqR M Q r * psiSqR M Q r * dpsiSqR M Q r * r +
      ddNpsiSqR M Q r * psiSqR M Q r ^ 2 * r) * r ^ 3 = -2 * Q ^ 2 * NpsiSqR M Q r := by
  unfold psiSqR dpsiSqR NpsiSqR dNpsiSqR ddNpsiSqR uR tauR
  field_simp [hr]
  ring

private lemma poly_id3 (M Q r : ℝ) (hr : r ≠ 0) :
    -(2 * NpsiSqR M Q r * psiSqR M Q r * dpsiSqR M Q r +
      NpsiSqR M Q r * psiSqR M Q r * ddpsiSqR M Q r * r -
      NpsiSqR M Q r * dpsiSqR M Q r ^ 2 * r +
      dNpsiSqR M Q r * psiSqR M Q r ^ 2 +
      dNpsiSqR M Q r * psiSqR M Q r * dpsiSqR M Q r * r) * r ^ 3 =
      Q ^ 2 * NpsiSqR M Q r := by
  unfold psiSqR dpsiSqR ddpsiSqR NpsiSqR dNpsiSqR uR tauR
  field_simp [hr]
  ring

private lemma poly_id4 (M Q r : ℝ) (hr : r ≠ 0) :
    -(4 * psiSqR M Q r * dpsiSqR M Q r +
      2 * r * psiSqR M Q r * ddpsiSqR M Q r - r * dpsiSqR M Q r ^ 2) * r ^ 3 = Q ^ 2 := by
  unfold psiSqR dpsiSqR ddpsiSqR uR tauR
  field_simp [hr]
  ring

private lemma radial_ricci00_id {M Q r : ℝ} (hr : r ≠ 0) (hP : 0 < psiSqR M Q r) :
    (NR M Q r / psiR M Q r ^ 5) *
      (psiR M Q r * (ddNR M Q r + 2 * dNR M Q r / r) + 2 * dNR M Q r * dpsiR M Q r) =
      Q ^ 2 * NR M Q r ^ 2 / (r ^ 4 * psiSqR M Q r ^ 4) := by
  have hψpos : 0 < psiR M Q r := Real.sqrt_pos.mpr hP
  have hψ : psiR M Q r ≠ 0 := hψpos.ne'
  have hψ2 : psiR M Q r ^ 2 = psiSqR M Q r := Real.sq_sqrt hP.le
  have hP0 : psiSqR M Q r ≠ 0 := hP.ne'
  have hred :
      (NR M Q r / psiR M Q r ^ 5) *
        (psiR M Q r * (ddNR M Q r + 2 * dNR M Q r / r) + 2 * dNR M Q r * dpsiR M Q r) =
      NpsiSqR M Q r * (-(2 * NpsiSqR M Q r * psiSqR M Q r * dpsiSqR M Q r +
          NpsiSqR M Q r * psiSqR M Q r * ddpsiSqR M Q r * r -
          NpsiSqR M Q r * dpsiSqR M Q r ^ 2 * r -
          2 * dNpsiSqR M Q r * psiSqR M Q r ^ 2 +
          dNpsiSqR M Q r * psiSqR M Q r * dpsiSqR M Q r * r -
          ddNpsiSqR M Q r * psiSqR M Q r ^ 2 * r) * r ^ 3) /
        (psiSqR M Q r ^ 6 * r ^ 4) := by
    unfold NR dNR ddNR dpsiR
    field_simp [hr, hψ, hP0]
    rw [show psiR M Q r ^ 6 = (psiR M Q r ^ 2) ^ 3 by ring, hψ2]
    ring
  rw [hred, poly_id1 M Q r hr]
  unfold NR
  field_simp [hr, hP0]

private lemma radial_ricci_aniso_id {M Q r : ℝ} (hr : r ≠ 0) (hP : 0 < psiSqR M Q r)
    (hNP : NpsiSqR M Q r ≠ 0) :
    -(ddNR M Q r - dNR M Q r / r) / NR M Q r +
      4 * dNR M Q r * dpsiR M Q r / (NR M Q r * psiR M Q r) -
      2 * (ddpsiR M Q r - dpsiR M Q r / r) / psiR M Q r +
      6 * dpsiR M Q r ^ 2 / psiR M Q r ^ 2 =
      -2 * Q ^ 2 / (r ^ 4 * psiSqR M Q r ^ 2) := by
  have hψpos : 0 < psiR M Q r := Real.sqrt_pos.mpr hP
  have hψ : psiR M Q r ≠ 0 := hψpos.ne'
  have hψ2 : psiR M Q r ^ 2 = psiSqR M Q r := Real.sq_sqrt hP.le
  have hP0 : psiSqR M Q r ≠ 0 := hP.ne'
  have hN : NR M Q r ≠ 0 := div_ne_zero hNP hP0
  have hred :
      -(ddNR M Q r - dNR M Q r / r) / NR M Q r +
        4 * dNR M Q r * dpsiR M Q r / (NR M Q r * psiR M Q r) -
        2 * (ddpsiR M Q r - dpsiR M Q r / r) / psiR M Q r +
        6 * dpsiR M Q r ^ 2 / psiR M Q r ^ 2 =
      (-(2 * NpsiSqR M Q r * dpsiSqR M Q r ^ 2 * r -
        dNpsiSqR M Q r * psiSqR M Q r ^ 2 -
        4 * dNpsiSqR M Q r * psiSqR M Q r * dpsiSqR M Q r * r +
        ddNpsiSqR M Q r * psiSqR M Q r ^ 2 * r) * r ^ 3) /
        (NpsiSqR M Q r * psiSqR M Q r ^ 2 * r ^ 4) := by
    unfold NR dNR ddNR dpsiR ddpsiR
    field_simp [hr, hψ, hP0, hNP, hN]
    rw [show psiR M Q r ^ 4 = (psiR M Q r ^ 2) ^ 2 by ring, hψ2]
    ring
  rw [hred, poly_id2 M Q r hr]
  field_simp [hr, hP0, hNP]

private lemma radial_ricci_iso_id {M Q r : ℝ} (hr : r ≠ 0) (hP : 0 < psiSqR M Q r)
    (hNP : NpsiSqR M Q r ≠ 0) :
    -(dNR M Q r / r) / NR M Q r - 2 * (dpsiR M Q r / r) / psiR M Q r -
      (2 * dNR M Q r * dpsiR M Q r / (NR M Q r * psiR M Q r) +
        2 * (ddpsiR M Q r + 2 * dpsiR M Q r / r) / psiR M Q r +
        2 * dpsiR M Q r ^ 2 / psiR M Q r ^ 2) =
      Q ^ 2 / (r ^ 4 * psiSqR M Q r ^ 2) := by
  have hψpos : 0 < psiR M Q r := Real.sqrt_pos.mpr hP
  have hψ : psiR M Q r ≠ 0 := hψpos.ne'
  have hψ2 : psiR M Q r ^ 2 = psiSqR M Q r := Real.sq_sqrt hP.le
  have hP0 : psiSqR M Q r ≠ 0 := hP.ne'
  have hN : NR M Q r ≠ 0 := div_ne_zero hNP hP0
  have hred :
      -(dNR M Q r / r) / NR M Q r - 2 * (dpsiR M Q r / r) / psiR M Q r -
        (2 * dNR M Q r * dpsiR M Q r / (NR M Q r * psiR M Q r) +
          2 * (ddpsiR M Q r + 2 * dpsiR M Q r / r) / psiR M Q r +
          2 * dpsiR M Q r ^ 2 / psiR M Q r ^ 2) =
      (-(2 * NpsiSqR M Q r * psiSqR M Q r * dpsiSqR M Q r +
        NpsiSqR M Q r * psiSqR M Q r * ddpsiSqR M Q r * r -
        NpsiSqR M Q r * dpsiSqR M Q r ^ 2 * r +
        dNpsiSqR M Q r * psiSqR M Q r ^ 2 +
        dNpsiSqR M Q r * psiSqR M Q r * dpsiSqR M Q r * r) * r ^ 3) /
        (NpsiSqR M Q r * psiSqR M Q r ^ 2 * r ^ 4) := by
    unfold NR dNR dpsiR ddpsiR
    field_simp [hr, hψ, hP0, hNP, hN]
    rw [show psiR M Q r ^ 4 = (psiR M Q r ^ 2) ^ 2 by ring, hψ2]
    ring
  rw [hred, poly_id3 M Q r hr]
  field_simp [hr, hP0, hNP]

private lemma radial_scalarCurv3_id {M Q r : ℝ} (hr : r ≠ 0) (hP : 0 < psiSqR M Q r) :
    -8 * (ddpsiR M Q r + 2 * dpsiR M Q r / r) / psiR M Q r ^ 5 =
      2 * Q ^ 2 / (r ^ 4 * psiSqR M Q r ^ 4) := by
  have hψpos : 0 < psiR M Q r := Real.sqrt_pos.mpr hP
  have hψ : psiR M Q r ≠ 0 := hψpos.ne'
  have hψ2 : psiR M Q r ^ 2 = psiSqR M Q r := Real.sq_sqrt hP.le
  have hP0 : psiSqR M Q r ≠ 0 := hP.ne'
  have hred :
      -8 * (ddpsiR M Q r + 2 * dpsiR M Q r / r) / psiR M Q r ^ 5 =
      2 * (-(4 * psiSqR M Q r * dpsiSqR M Q r +
        2 * r * psiSqR M Q r * ddpsiSqR M Q r - r * dpsiSqR M Q r ^ 2) * r ^ 3) /
        (r ^ 4 * psiSqR M Q r ^ 4) := by
    unfold dpsiR ddpsiR
    field_simp [hr, hψ, hP0]
    rw [show psiR M Q r ^ 8 = (psiR M Q r ^ 2) ^ 4 by ring, hψ2]
    ring
  rw [hred, poly_id4 M Q r hr]

/-! ## §3. 3D fields, radial chain rule, and 4D metric `gRN` on `W_RN M Q` -/

/-- Open non-degenerate domain away from the origin, `ψ² ≤ 0`, and `N = 0`. -/
def W_RN (M Q : ℝ) : Set (Fin 3 → ℝ) :=
  {y : Fin 3 → ℝ | y ≠ 0 ∧ 0 < psiSqR M Q (r3 y) ∧ NpsiSqR M Q (r3 y) ≠ 0}

/-- 3D conformal factor `ψ(x) = √(ψ²(r3 x))`. -/
noncomputable def psi_RN (M Q : ℝ) (x : Fin 3 → ℝ) : ℝ := psiR M Q (r3 x)

/-- 3D clock `N(x) = NR M Q (r3 x)`. -/
noncomputable def N_RN (M Q : ℝ) (x : Fin 3 → ℝ) : ℝ := NR M Q (r3 x)

/-- 3D electrostatic potential `A_t(x) = AtR M Q (r3 x)`. -/
noncomputable def At_RN (M Q : ℝ) (x : Fin 3 → ℝ) : ℝ := AtR M Q (r3 x)

/-- 4D static isotropic Reissner-Nordström metric `diag(-N², ψ⁴, ψ⁴, ψ⁴)`. -/
noncomputable def gRN (M Q : ℝ) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  static4 (N_RN M Q) (psi_RN M Q)

/-- Inverse 4D metric `gRNInv M Q`. -/
noncomputable def gRNInv (M Q : ℝ) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  static4Inv (N_RN M Q) (psi_RN M Q)

/-- 4D electromagnetic potential `A = (A_t, 0, 0, 0)`. -/
noncomputable def A_RN (M Q : ℝ) (X : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Fin.cases (At_RN M Q (space4 X)) (fun _ => 0)

/-- Radial first coordinate derivative `∂_a (F(r3 x)) = F'(r3 x) x_a / r3 x`. -/
noncomputable def dRad (F' : ℝ → ℝ) (x : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  F' (r3 x) * (x a / r3 x)

/-- Radial second coordinate derivative `∂_a ∂_b (F(r3 x))`. -/
noncomputable def ddRad (F' F'' : ℝ → ℝ) (x : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  (F'' (r3 x) - F' (r3 x) / r3 x) * (x a * x b / r3 x ^ 2) +
    (if a = b then F' (r3 x) / r3 x else 0)

lemma isOpen_W_RN (M Q : ℝ) : IsOpen (W_RN M Q) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rcases hy with ⟨hy0, hyP, hyNP⟩
  have hr : r3 y ≠ 0 := (r3_pos hy0).ne'
  have hcP : ContinuousAt (fun z : Fin 3 → ℝ => psiSqR M Q (r3 z)) y :=
    (hasDerivAt_psiSqR (M := M) (Q := Q) hr).continuousAt.comp continuous_r3.continuousAt
  have hcNP : ContinuousAt (fun z : Fin 3 → ℝ => NpsiSqR M Q (r3 z)) y :=
    (hasDerivAt_NpsiSqR (M := M) (Q := Q) hr).continuousAt.comp continuous_r3.continuousAt
  have h1 : ∀ᶠ z in 𝓝 y, z ≠ 0 := isOpen_ne.mem_nhds hy0
  have h2 : ∀ᶠ z in 𝓝 y, 0 < psiSqR M Q (r3 z) :=
    hcP.preimage_mem_nhds (isOpen_Ioi.mem_nhds hyP)
  have h3 : ∀ᶠ z in 𝓝 y, NpsiSqR M Q (r3 z) ≠ 0 :=
    hcNP.preimage_mem_nhds (isOpen_ne.mem_nhds hyNP)
  filter_upwards [h1, h2, h3] with z hz0 hzP hzNP
  exact ⟨hz0, hzP, hzNP⟩

private lemma hasDerivAt_rad1 {F F' : ℝ → ℝ} {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (hF : HasDerivAt F (F' (r3 x)) (r3 x)) (a : Fin 3) :
    HasDerivAt (fun s => F (r3 (update3 x a s))) (dRad F' x a) (x a) := by
  have hF_u : HasDerivAt F (F' (r3 x)) (r3 (update3 x a (x a))) := by
    simpa only [update3_eq_self] using hF
  exact hF_u.comp (x a) (hasDerivAt_r3 hx a)

private lemma hasDerivAt_rad2 {F' F'' : ℝ → ℝ} {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (hF' : HasDerivAt F' (F'' (r3 x)) (r3 x)) (a b : Fin 3) :
    HasDerivAt (fun s => dRad F' (update3 x a s) b) (ddRad F' F'' x a b) (x a) := by
  have hrpos : 0 < r3 x := r3_pos hx
  have hr : r3 x ≠ 0 := hrpos.ne'
  have hF'_u : HasDerivAt F' (F'' (r3 x)) (r3 (update3 x a (x a))) := by
    simpa only [update3_eq_self] using hF'
  have hF1 : HasDerivAt (fun s => F' (r3 (update3 x a s))) (F'' (r3 x) * (x a / r3 x)) (x a) :=
    hF'_u.comp (x a) (hasDerivAt_r3 hx a)
  have hcoord : HasDerivAt (fun s => update3 x a s b) (if b = a then 1 else 0) (x a) := by
    by_cases hba : b = a
    · subst hba
      have hfun : (fun s => update3 x b s b) = id := by ext s; simp
      rw [hfun]; simpa using hasDerivAt_id (x b)
    · have hfun : (fun s => update3 x a s b) = fun _ => x b := by
        ext s; simp [update3_of_ne x hba]
      rw [hfun]; simpa [hba] using hasDerivAt_const (x a) (x b)
  have hratio := hcoord.fun_div (hasDerivAt_r3 hx a) (by simpa [update3_eq_self] using hr)
  have hfun : (fun s => dRad F' (update3 x a s) b) =
      fun s => F' (r3 (update3 x a s)) * (update3 x a s b / r3 (update3 x a s)) := rfl
  rw [hfun]
  have hmul := hF1.fun_mul hratio
  refine hmul.congr_deriv ?_
  unfold ddRad
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, update3_eq_self]
    field_simp [hr]
    ring
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ite_false, update3_eq_self]
    field_simp [hr]
    ring

private lemma ddRad_symm (F' F'' : ℝ → ℝ) (x : Fin 3 → ℝ) (a b : Fin 3) :
    ddRad F' F'' x a b = ddRad F' F'' x b a := by
  unfold ddRad
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ite_false]
    ring

lemma psi_RN_pos {M Q : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ W_RN M Q) : 0 < psi_RN M Q x :=
  Real.sqrt_pos.mpr hx.2.1

lemma psi_RN_ne {M Q : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ W_RN M Q) : psi_RN M Q x ≠ 0 :=
  (psi_RN_pos hx).ne'

lemma psi_RN_sq {M Q : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ W_RN M Q) :
    psi_RN M Q x ^ 2 = psiSqR M Q (r3 x) :=
  Real.sq_sqrt hx.2.1.le

lemma N_RN_ne {M Q : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ W_RN M Q) : N_RN M Q x ≠ 0 :=
  div_ne_zero hx.2.2 hx.2.1.ne'

lemma gRN_mul_inv {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    gRN M Q X * gRNInv M Q X = 1 :=
  static4_mul_inv (N_RN_ne hx) (psi_RN_ne hx)

private lemma gRN_zero_zero (M Q : ℝ) (X : Fin 4 → ℝ) :
    gRN M Q X 0 0 = -(N_RN M Q (space4 X) ^ 2) := by
  simp [gRN, static4]

private lemma gRN_zero_succ (M Q : ℝ) (X : Fin 4 → ℝ) (j : Fin 3) :
    gRN M Q X 0 j.succ = 0 := by
  fin_cases j <;> simp [gRN, static4]

private lemma gRN_succ_zero (M Q : ℝ) (X : Fin 4 → ℝ) (i : Fin 3) :
    gRN M Q X i.succ 0 = 0 := by
  fin_cases i <;> simp [gRN, static4]

private lemma gRN_succ_succ (M Q : ℝ) (X : Fin 4 → ℝ) (i j : Fin 3) :
    gRN M Q X i.succ j.succ = if i = j then psi_RN M Q (space4 X) ^ 4 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [gRN, static4]

private lemma gRNInv_zero_zero (M Q : ℝ) (X : Fin 4 → ℝ) :
    gRNInv M Q X 0 0 = -(N_RN M Q (space4 X) ^ 2)⁻¹ := by
  simp [gRNInv, static4Inv]

private lemma gRNInv_zero_succ (M Q : ℝ) (X : Fin 4 → ℝ) (j : Fin 3) :
    gRNInv M Q X 0 j.succ = 0 := by
  fin_cases j <;> simp [gRNInv, static4Inv]

private lemma gRNInv_succ_zero (M Q : ℝ) (X : Fin 4 → ℝ) (i : Fin 3) :
    gRNInv M Q X i.succ 0 = 0 := by
  fin_cases i <;> simp [gRNInv, static4Inv]

private lemma gRNInv_succ_succ (M Q : ℝ) (X : Fin 4 → ℝ) (i j : Fin 3) :
    gRNInv M Q X i.succ j.succ = if i = j then (psi_RN M Q (space4 X) ^ 4)⁻¹ else 0 := by
  fin_cases i <;> fin_cases j <;> simp [gRNInv, static4Inv]

private lemma sum4 {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    (∑ x : Fin 4, f x) = f 0 + ∑ i : Fin 3, f i.succ :=
  Fin.sum_univ_succ f

private lemma gRN_symm (M Q : ℝ) (Y : Fin 4 → ℝ) (μ ν : Fin 4) :
    gRN M Q Y μ ν = gRN M Q Y ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [gRN, static4]

private lemma lap_ddRad {F' F'' : ℝ → ℝ} {x : Fin 3 → ℝ} (hr : r3 x ≠ 0) :
    ddRad F' F'' x 0 0 + ddRad F' F'' x 1 1 + ddRad F' F'' x 2 2 =
      F'' (r3 x) + 2 * F' (r3 x) / r3 x := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r3 x ^ 2 := r3_sq.symm
  calc ddRad F' F'' x 0 0 + ddRad F' F'' x 1 1 + ddRad F' F'' x 2 2
      = (F'' (r3 x) - F' (r3 x) / r3 x) * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / r3 x ^ 2) +
          3 * (F' (r3 x) / r3 x) := by
        unfold ddRad; simp only [ite_true]; ring
    _ = F'' (r3 x) + 2 * F' (r3 x) / r3 x := by
        rw [hsq, div_self (pow_ne_zero 2 hr)]; ring

private lemma dot_dRad {F' G' : ℝ → ℝ} {x : Fin 3 → ℝ} (hr : r3 x ≠ 0) :
    dRad F' x 0 * dRad G' x 0 + dRad F' x 1 * dRad G' x 1 + dRad F' x 2 * dRad G' x 2 =
      F' (r3 x) * G' (r3 x) := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r3 x ^ 2 := r3_sq.symm
  calc dRad F' x 0 * dRad G' x 0 + dRad F' x 1 * dRad G' x 1 + dRad F' x 2 * dRad G' x 2
      = F' (r3 x) * G' (r3 x) * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / r3 x ^ 2) := by
        unfold dRad; ring
    _ = F' (r3 x) * G' (r3 x) := by
        rw [hsq, div_self (pow_ne_zero 2 hr), mul_one]

/-! ### Ricci, scalar curvature, and Einstein tensor of `gRN` -/

lemma scalarCurv3_RN {M Q : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ W_RN M Q) :
    scalarCurv3 (conf3 (psi_RN M Q)) (conf3Inv (psi_RN M Q)) x =
      2 * Q ^ 2 / (r3 x ^ 4 * psiSqR M Q (r3 x) ^ 4) := by
  have hr : r3 x ≠ 0 := (r3_pos hx.1).ne'
  have hsc := scalarCurv3_conf3 (φ := psi_RN M Q) (dφ := dRad (dpsiR M Q))
    (ddφ := ddRad (dpsiR M Q) (ddpsiR M Q)) (isOpen_W_RN M Q) hx
    (fun _ hy => psi_RN_ne hy)
    (fun y hy a => hasDerivAt_rad1 hy.1 (hasDerivAt_psiR (r3_pos hy.1).ne' hy.2.1) a)
    (fun y hy a b => hasDerivAt_rad2 hy.1 (hasDerivAt_dpsiR (r3_pos hy.1).ne' hy.2.1) a b)
    (ddRad_symm (dpsiR M Q) (ddpsiR M Q) x)
  rw [hsc, lap_ddRad hr]
  exact radial_scalarCurv3_id hr hx.2.1

lemma ricci4_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    let x := space4 X
    let r := r3 x
    ricci4 (gRN M Q) (gRNInv M Q) X 0 0 =
      Q ^ 2 * NR M Q r ^ 2 / (r ^ 4 * psiSqR M Q r ^ 4) ∧
    (∀ j : Fin 3, ricci4 (gRN M Q) (gRNInv M Q) X 0 j.succ = 0) ∧
    (∀ i : Fin 3, ricci4 (gRN M Q) (gRNInv M Q) X i.succ 0 = 0) ∧
    (∀ i j : Fin 3, ricci4 (gRN M Q) (gRNInv M Q) X i.succ j.succ =
      (-2 * Q ^ 2 / (r ^ 4 * psiSqR M Q r ^ 2)) * (x i * x j / r ^ 2) +
        (if i = j then Q ^ 2 / (r ^ 4 * psiSqR M Q r ^ 2) else 0)) := by
  dsimp only
  have hr : r3 (space4 X) ≠ 0 := (r3_pos hx.1).ne'
  have hψ : psi_RN M Q (space4 X) ≠ 0 := psi_RN_ne hx
  have hN : N_RN M Q (space4 X) ≠ 0 := N_RN_ne hx
  have key := fun μ ν => ricci4_static4 (Nfn := N_RN M Q) (ψfn := psi_RN M Q)
    (dN := dRad (dNR M Q)) (dψ := dRad (dpsiR M Q))
    (ddN := ddRad (dNR M Q) (ddNR M Q)) (ddψ := ddRad (dpsiR M Q) (ddpsiR M Q))
    (isOpen_W_RN M Q) hx (fun _ hy => N_RN_ne hy) (fun _ hy => psi_RN_ne hy)
    (fun y hy a => hasDerivAt_rad1 hy.1 (hasDerivAt_NR (r3_pos hy.1).ne' hy.2.1.ne') a)
    (fun y hy a => hasDerivAt_rad1 hy.1 (hasDerivAt_psiR (r3_pos hy.1).ne' hy.2.1) a)
    (fun y hy a b => hasDerivAt_rad2 hy.1 (hasDerivAt_dNR (r3_pos hy.1).ne' hy.2.1.ne') a b)
    (fun y hy a b => hasDerivAt_rad2 hy.1 (hasDerivAt_dpsiR (r3_pos hy.1).ne' hy.2.1) a b)
    (ddRad_symm (dNR M Q) (ddNR M Q) (space4 X))
    (ddRad_symm (dpsiR M Q) (ddpsiR M Q) (space4 X)) μ ν
  have hlapN := lap_ddRad (F' := dNR M Q) (F'' := ddNR M Q) hr
  have hlapψ := lap_ddRad (F' := dpsiR M Q) (F'' := ddpsiR M Q) hr
  have hdot := dot_dRad (F' := dNR M Q) (G' := dpsiR M Q) hr
  have hgradψ : dRad (dpsiR M Q) (space4 X) 0 ^ 2 + dRad (dpsiR M Q) (space4 X) 1 ^ 2 +
      dRad (dpsiR M Q) (space4 X) 2 ^ 2 = dpsiR M Q (r3 (space4 X)) ^ 2 := by
    simpa [sq] using dot_dRad (F' := dpsiR M Q) (G' := dpsiR M Q) hr
  unfold gRN gRNInv
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h00 := key 0 0
    simp only [Fin.cases_zero] at h00
    rw [h00, hlapN, hdot]
    unfold N_RN psi_RN
    simpa only [mul_assoc] using radial_ricci00_id hr hx.2.1
  · intro j
    have h0j := key 0 j.succ
    simpa only [Fin.cases_zero, Fin.cases_succ] using h0j
  · intro i
    have hi0 := key i.succ 0
    simpa only [Fin.cases_zero, Fin.cases_succ] using hi0
  · intro i j
    have hij := key i.succ j.succ
    simp only [Fin.cases_succ] at hij
    rw [hij, hdot, hlapψ, hgradψ]
    have haniso := radial_ricci_aniso_id hr hx.2.1 hx.2.2
    have hiso := radial_ricci_iso_id hr hx.2.1 hx.2.2
    have hsplit :
        (-ddRad (dNR M Q) (ddNR M Q) (space4 X) i j / N_RN M Q (space4 X) +
          2 * (dRad (dNR M Q) (space4 X) i * dRad (dpsiR M Q) (space4 X) j +
            dRad (dNR M Q) (space4 X) j * dRad (dpsiR M Q) (space4 X) i) /
            (N_RN M Q (space4 X) * psi_RN M Q (space4 X)) -
          2 * ddRad (dpsiR M Q) (ddpsiR M Q) (space4 X) i j / psi_RN M Q (space4 X) +
          6 * dRad (dpsiR M Q) (space4 X) i * dRad (dpsiR M Q) (space4 X) j /
            psi_RN M Q (space4 X) ^ 2) -
        (if i = j then
          2 * (dNR M Q (r3 (space4 X)) * dpsiR M Q (r3 (space4 X))) /
            (N_RN M Q (space4 X) * psi_RN M Q (space4 X)) +
          2 * (ddpsiR M Q (r3 (space4 X)) + 2 * dpsiR M Q (r3 (space4 X)) / r3 (space4 X)) /
            psi_RN M Q (space4 X) +
          2 * dpsiR M Q (r3 (space4 X)) ^ 2 / psi_RN M Q (space4 X) ^ 2
        else 0) =
        (-(ddNR M Q (r3 (space4 X)) - dNR M Q (r3 (space4 X)) / r3 (space4 X)) /
            NR M Q (r3 (space4 X)) +
          4 * dNR M Q (r3 (space4 X)) * dpsiR M Q (r3 (space4 X)) /
            (NR M Q (r3 (space4 X)) * psiR M Q (r3 (space4 X))) -
          2 * (ddpsiR M Q (r3 (space4 X)) - dpsiR M Q (r3 (space4 X)) / r3 (space4 X)) /
            psiR M Q (r3 (space4 X)) +
          6 * dpsiR M Q (r3 (space4 X)) ^ 2 / psiR M Q (r3 (space4 X)) ^ 2) *
          (space4 X i * space4 X j / r3 (space4 X) ^ 2) +
        (if i = j then
          -(dNR M Q (r3 (space4 X)) / r3 (space4 X)) / NR M Q (r3 (space4 X)) -
          2 * (dpsiR M Q (r3 (space4 X)) / r3 (space4 X)) / psiR M Q (r3 (space4 X)) -
          (2 * dNR M Q (r3 (space4 X)) * dpsiR M Q (r3 (space4 X)) /
              (NR M Q (r3 (space4 X)) * psiR M Q (r3 (space4 X))) +
            2 * (ddpsiR M Q (r3 (space4 X)) + 2 * dpsiR M Q (r3 (space4 X)) / r3 (space4 X)) /
              psiR M Q (r3 (space4 X)) +
            2 * dpsiR M Q (r3 (space4 X)) ^ 2 / psiR M Q (r3 (space4 X)) ^ 2)
        else 0) := by
      have hψR : psiR M Q (r3 (space4 X)) ≠ 0 := hψ
      have hNR : NR M Q (r3 (space4 X)) ≠ 0 := hN
      unfold dRad ddRad N_RN psi_RN
      by_cases heq : i = j
      · subst heq
        simp only [ite_true]
        field_simp [hr, hψR, hNR]
        all_goals ring
      · simp only [heq, ite_false]
        field_simp [hr, hψR, hNR]
        all_goals ring
    rw [hsplit, haniso, hiso]

/-- The 4D Ricci scalar curvature vanishes everywhere on `W_RN M Q` (`R⁽⁴⁾ = 0`). -/
theorem scalarCurv4_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    scalarCurv4 (gRN M Q) (gRNInv M Q) X = 0 := by
  obtain ⟨h00, -, -, hij⟩ := ricci4_RN hx
  have hr : r3 (space4 X) ≠ 0 := (r3_pos hx.1).ne'
  have hP : psiSqR M Q (r3 (space4 X)) ≠ 0 := hx.2.1.ne'
  have hN : NR M Q (r3 (space4 X)) ≠ 0 := N_RN_ne hx
  have hψ2 : psi_RN M Q (space4 X) ^ 2 = psiSqR M Q (r3 (space4 X)) := psi_RN_sq hx
  have hψ4 : psi_RN M Q (space4 X) ^ 4 = psiSqR M Q (r3 (space4 X)) ^ 2 := by
    calc psi_RN M Q (space4 X) ^ 4 = (psi_RN M Q (space4 X) ^ 2) ^ 2 := by ring
      _ = psiSqR M Q (r3 (space4 X)) ^ 2 := by rw [hψ2]
  have hsq : space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2 = r3 (space4 X) ^ 2 := r3_sq.symm
  unfold scalarCurv4
  simp only [sum4, gRNInv_zero_zero, gRNInv_zero_succ, gRNInv_succ_zero, gRNInv_succ_succ,
    h00, hij, zero_mul, ite_mul, Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_three]
  simp only [N_RN, hψ4]
  trans -(NR M Q (r3 (space4 X)) ^ 2)⁻¹ *
        (Q ^ 2 * NR M Q (r3 (space4 X)) ^ 2 /
          (r3 (space4 X) ^ 4 * psiSqR M Q (r3 (space4 X)) ^ 4)) +
      (psiSqR M Q (r3 (space4 X)) ^ 2)⁻¹ *
        ((-2 * Q ^ 2 / (r3 (space4 X) ^ 4 * psiSqR M Q (r3 (space4 X)) ^ 2)) *
            ((space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2) / r3 (space4 X) ^ 2) +
          3 * (Q ^ 2 / (r3 (space4 X) ^ 4 * psiSqR M Q (r3 (space4 X)) ^ 2)))
  · ring
  · rw [hsq, div_self (pow_ne_zero 2 hr)]
    field_simp [hr, hP, hN]
    all_goals ring

/-- All 16 components of `einstein4` on `W_RN M Q` (equals `ricci4` since `R⁽⁴⁾ = 0`). -/
lemma einstein4_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    let x := space4 X
    let r := r3 x
    einstein4 (gRN M Q) (gRNInv M Q) X 0 0 =
      Q ^ 2 * NR M Q r ^ 2 / (r ^ 4 * psiSqR M Q r ^ 4) ∧
    (∀ j : Fin 3, einstein4 (gRN M Q) (gRNInv M Q) X 0 j.succ = 0 ∧
      einstein4 (gRN M Q) (gRNInv M Q) X j.succ 0 = 0) ∧
    (∀ i j : Fin 3, einstein4 (gRN M Q) (gRNInv M Q) X i.succ j.succ =
      (-2 * Q ^ 2 / (r ^ 4 * psiSqR M Q r ^ 2)) * (x i * x j / r ^ 2) +
        (if i = j then Q ^ 2 / (r ^ 4 * psiSqR M Q r ^ 2) else 0)) := by
  obtain ⟨h00, h0j, hi0, hij⟩ := ricci4_RN hx
  have hR := scalarCurv4_RN hx
  refine ⟨?_, ?_, ?_⟩
  · unfold einstein4; rw [h00, hR]; ring
  · intro j; unfold einstein4; rw [h0j j, hi0 j, hR]; simp
  · intro i j; unfold einstein4; rw [hij i j, hR]; ring

/-- `G₀₀ = N² R⁽³⁾ / 2` for Reissner-Nordström, matching `EinsteinAtRestWithSource.einstein4_00`. -/
theorem einstein4_00_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    einstein4 (gRN M Q) (gRNInv M Q) X 0 0 =
      N_RN M Q (space4 X) ^ 2 *
        scalarCurv3 (conf3 (psi_RN M Q)) (conf3Inv (psi_RN M Q)) (space4 X) / 2 := by
  rw [(einstein4_RN hx).1, scalarCurv3_RN hx]
  unfold N_RN
  ring

/-! ## §4. Maxwell field strength, stress-energy tensor, and Einstein-Maxwell equations -/

/-- Covariant electromagnetic field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ`. -/
noncomputable def fieldStrength4 (A : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (X : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  partialS4 (fun Y => A Y ν) μ X - partialS4 (fun Y => A Y μ) ν X

/-- Contravariant electromagnetic field strength `F^{μν} = g^{μα} g^{νβ} F_{αβ}`. -/
noncomputable def fieldStrengthUp4 (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (X : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, gInv X μ α * gInv X ν β * fieldStrength4 A X α β

/-- Scalar invariant `F² = F_{αβ} F^{αβ}`. -/
noncomputable def fieldSq4 (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (X : Fin 4 → ℝ) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, fieldStrength4 A X α β * fieldStrengthUp4 gInv A X α β

/-- Maxwell stress-energy tensor in Gaussian units (`G = 1`, matching `sims/run1791/d_rn.py`):
`T^{EM}_{μν} = (g^{αβ} F_{μα} F_{νβ} - ¼ g_{μν} F²) / (4π)`. -/
noncomputable def maxwellStress4 (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (X : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (∑ α : Fin 4, ∑ β : Fin 4, gInv X α β * fieldStrength4 A X μ α * fieldStrength4 A X ν β -
    (1 / 4) * g X μ ν * fieldSq4 gInv A X) / (4 * π)

lemma fieldStrength4_antisymm (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (X : Fin 4 → ℝ) (μ ν : Fin 4) :
    fieldStrength4 A X ν μ = -fieldStrength4 A X μ ν := by
  unfold fieldStrength4; ring

lemma fieldStrengthUp4_antisymm (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (X : Fin 4 → ℝ) (μ ν : Fin 4) :
    fieldStrengthUp4 gInv A X ν μ = -fieldStrengthUp4 gInv A X μ ν := by
  unfold fieldStrengthUp4
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [fieldStrength4_antisymm A X α β]
  ring

private lemma partialS4_A_RN_succ_0 {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q)
    (a : Fin 3) :
    partialS4 (fun Y => A_RN M Q Y 0) a.succ X = dRad (dAtR M Q) (space4 X) a := by
  unfold partialS4 A_RN
  simp only [Fin.cases_zero, space4_update4_succ, At_RN]
  have hd := hasDerivAt_rad1 hx.1 (hasDerivAt_AtR (M := M) (Q := Q) (r3_pos hx.1).ne' hx.2.1.ne') a
  exact hd.deriv

private lemma partialS4_A_RN_spatial (M Q : ℝ) (X : Fin 4 → ℝ) (μ : Fin 4) (j : Fin 3) :
    partialS4 (fun Y => A_RN M Q Y j.succ) μ X = 0 := by
  unfold partialS4 A_RN
  simp [deriv_const]

lemma fieldStrength4_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    let x := space4 X
    let r := r3 x
    fieldStrength4 (A_RN M Q) X 0 0 = 0 ∧
    (∀ j : Fin 3, fieldStrength4 (A_RN M Q) X 0 j.succ = -(dAtR M Q r * (x j / r))) ∧
    (∀ i : Fin 3, fieldStrength4 (A_RN M Q) X i.succ 0 = dAtR M Q r * (x i / r)) ∧
    (∀ i j : Fin 3, fieldStrength4 (A_RN M Q) X i.succ j.succ = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fieldStrength4; ring
  · intro j
    unfold fieldStrength4
    rw [partialS4_A_RN_spatial, partialS4_A_RN_succ_0 hx j]
    simp [dRad]
  · intro i
    unfold fieldStrength4
    rw [partialS4_A_RN_succ_0 hx i, partialS4_A_RN_spatial]
    simp [dRad]
  · intro i j
    unfold fieldStrength4
    rw [partialS4_A_RN_spatial, partialS4_A_RN_spatial]
    ring

lemma fieldStrengthUp4_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    let x := space4 X
    let r := r3 x
    fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) X 0 0 = 0 ∧
    (∀ j : Fin 3, fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) X 0 j.succ =
      -(Q * x j / (NR M Q r * psiSqR M Q r ^ 3 * r ^ 3))) ∧
    (∀ i : Fin 3, fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) X i.succ 0 =
      Q * x i / (NR M Q r * psiSqR M Q r ^ 3 * r ^ 3)) ∧
    (∀ i j : Fin 3, fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) X i.succ j.succ = 0) := by
  dsimp only
  obtain ⟨h00, h0j, hi0, hij⟩ := fieldStrength4_RN hx
  have hr : r3 (space4 X) ≠ 0 := (r3_pos hx.1).ne'
  have hP : psiSqR M Q (r3 (space4 X)) ≠ 0 := hx.2.1.ne'
  have hN : NR M Q (r3 (space4 X)) ≠ 0 := N_RN_ne hx
  have hψ2 : psi_RN M Q (space4 X) ^ 2 = psiSqR M Q (r3 (space4 X)) := psi_RN_sq hx
  have hψ4 : psi_RN M Q (space4 X) ^ 4 = psiSqR M Q (r3 (space4 X)) ^ 2 := by
    calc psi_RN M Q (space4 X) ^ 4 = (psi_RN M Q (space4 X) ^ 2) ^ 2 := by ring
      _ = psiSqR M Q (r3 (space4 X)) ^ 2 := by rw [hψ2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fieldStrengthUp4
    simp only [sum4, gRNInv_zero_succ, h00, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  · intro j
    unfold fieldStrengthUp4
    simp only [sum4, gRNInv_zero_zero, gRNInv_zero_succ, gRNInv_succ_zero, gRNInv_succ_succ,
      h0j, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_ite, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [N_RN, hψ4, dAtR]
    field_simp [hr, hP, hN]
  · intro i
    unfold fieldStrengthUp4
    simp only [sum4, gRNInv_zero_zero, gRNInv_zero_succ, gRNInv_succ_zero, gRNInv_succ_succ,
      hi0, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [N_RN, hψ4, dAtR]
    field_simp [hr, hP, hN]
  · intro i j
    unfold fieldStrengthUp4
    simp only [sum4, gRNInv_succ_zero, hij, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

lemma fieldSq4_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    let r := r3 (space4 X)
    fieldSq4 (gRNInv M Q) (A_RN M Q) X = -2 * Q ^ 2 / (r ^ 4 * psiSqR M Q r ^ 4) := by
  dsimp only
  obtain ⟨h00, h0j, hi0, hij⟩ := fieldStrength4_RN hx
  obtain ⟨u00, u0j, ui0, uij⟩ := fieldStrengthUp4_RN hx
  have hr : r3 (space4 X) ≠ 0 := (r3_pos hx.1).ne'
  have hP : psiSqR M Q (r3 (space4 X)) ≠ 0 := hx.2.1.ne'
  have hN : NR M Q (r3 (space4 X)) ≠ 0 := N_RN_ne hx
  have hsq : space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2 = r3 (space4 X) ^ 2 := r3_sq.symm
  unfold fieldSq4
  simp only [sum4, h00, h0j, hi0, hij, u00, u0j, ui0, uij,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  trans (2 * dAtR M Q (r3 (space4 X)) * Q /
        (NR M Q (r3 (space4 X)) * psiSqR M Q (r3 (space4 X)) ^ 3 * r3 (space4 X) ^ 2)) *
      ((space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2) / r3 (space4 X) ^ 2)
  · ring
  · rw [hsq, div_self (pow_ne_zero 2 hr), mul_one]
    unfold dAtR
    field_simp [hr, hP, hN]

lemma maxwellStress4_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    let x := space4 X
    let r := r3 x
    8 * π * maxwellStress4 (gRN M Q) (gRNInv M Q) (A_RN M Q) X 0 0 =
      Q ^ 2 * NR M Q r ^ 2 / (r ^ 4 * psiSqR M Q r ^ 4) ∧
    (∀ j : Fin 3,
      8 * π * maxwellStress4 (gRN M Q) (gRNInv M Q) (A_RN M Q) X 0 j.succ = 0 ∧
      8 * π * maxwellStress4 (gRN M Q) (gRNInv M Q) (A_RN M Q) X j.succ 0 = 0) ∧
    (∀ i j : Fin 3,
      8 * π * maxwellStress4 (gRN M Q) (gRNInv M Q) (A_RN M Q) X i.succ j.succ =
        (-2 * Q ^ 2 / (r ^ 4 * psiSqR M Q r ^ 2)) * (x i * x j / r ^ 2) +
          (if i = j then Q ^ 2 / (r ^ 4 * psiSqR M Q r ^ 2) else 0)) := by
  dsimp only
  obtain ⟨h00, h0j, hi0, hij⟩ := fieldStrength4_RN hx
  have hF2 := fieldSq4_RN hx
  dsimp only at hF2
  have hr : r3 (space4 X) ≠ 0 := (r3_pos hx.1).ne'
  have hP : psiSqR M Q (r3 (space4 X)) ≠ 0 := hx.2.1.ne'
  have hN : NR M Q (r3 (space4 X)) ≠ 0 := N_RN_ne hx
  have hψ2 : psi_RN M Q (space4 X) ^ 2 = psiSqR M Q (r3 (space4 X)) := psi_RN_sq hx
  have hψ4 : psi_RN M Q (space4 X) ^ 4 = psiSqR M Q (r3 (space4 X)) ^ 2 := by
    calc psi_RN M Q (space4 X) ^ 4 = (psi_RN M Q (space4 X) ^ 2) ^ 2 := by ring
      _ = psiSqR M Q (r3 (space4 X)) ^ 2 := by rw [hψ2]
  have hsq : space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2 = r3 (space4 X) ^ 2 := r3_sq.symm
  refine ⟨?_, ?_, ?_⟩
  · unfold maxwellStress4
    simp only [sum4, gRNInv_succ_succ, gRN_zero_zero, h00, h0j, zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, ite_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [hF2, Fin.sum_univ_three]
    simp only [N_RN, hψ4]
    trans 8 * π * (((psiSqR M Q (r3 (space4 X)) ^ 2)⁻¹ * dAtR M Q (r3 (space4 X)) ^ 2 *
          ((space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2) / r3 (space4 X) ^ 2) -
        (1 / 4) * -(NR M Q (r3 (space4 X)) ^ 2) *
          (-2 * Q ^ 2 / (r3 (space4 X) ^ 4 * psiSqR M Q (r3 (space4 X)) ^ 4))) / (4 * π))
    · ring
    · rw [hsq, div_self (pow_ne_zero 2 hr), mul_one]
      unfold dAtR
      field_simp [Real.pi_ne_zero, hr, hP, hN]
      all_goals ring
  · intro j
    refine ⟨?_, ?_⟩
    · unfold maxwellStress4
      simp [sum4, gRNInv_succ_zero, gRN_zero_succ, h00, hij]
    · unfold maxwellStress4
      simp [sum4, gRNInv_zero_succ, gRN_succ_zero, h00, hij]
  · intro i j
    unfold maxwellStress4
    simp only [sum4, gRNInv_zero_zero, gRN_succ_succ, hi0, hij,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hF2]
    simp only [N_RN, dAtR]
    by_cases heq : i = j
    · subst heq
      simp only [ite_true, hψ4]
      field_simp [Real.pi_ne_zero, hr, hP, hN]
      all_goals ring
    · simp only [heq, ite_false]
      field_simp [Real.pi_ne_zero, hr, hP, hN]
      all_goals ring

/-- **(a) All 16 Einstein-Maxwell equations `G_{μν} = 8π T^{EM}_{μν}` on `W_RN M Q`.** -/
theorem einstein_maxwell_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    gRN M Q X * gRNInv M Q X = 1 ∧
    scalarCurv4 (gRN M Q) (gRNInv M Q) X = 0 ∧
    (∀ μ ν : Fin 4,
      einstein4 (gRN M Q) (gRNInv M Q) X μ ν =
        8 * π * maxwellStress4 (gRN M Q) (gRNInv M Q) (A_RN M Q) X μ ν) := by
  obtain ⟨hE00, hE0i, hEij⟩ := einstein4_RN hx
  obtain ⟨hT00, hT0i, hTij⟩ := maxwellStress4_RN hx
  refine ⟨gRN_mul_inv hx, scalarCurv4_RN hx, fun μ ν => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · rw [hE00, hT00]
  · rw [(hE0i j).1, (hT0i j).1]
  · rw [(hE0i i).2, (hT0i i).2]
  · rw [hEij i j, hTij i j]

/-! ## §5. Maxwell's equations `∇_μ F^{μν} = 0` and weighted divergence -/

/-- Full 4D Levi-Civita covariant divergence `∇_μ F^{μν}` of `F^{μν}`. -/
noncomputable def maxwellDiv4 (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (X : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  ∑ μ : Fin 4, partialS4 (fun Y => fieldStrengthUp4 gInv A Y μ ν) μ X +
  ∑ μ : Fin 4, ∑ α : Fin 4,
    (christoffel4 g gInv X μ μ α * fieldStrengthUp4 gInv A X α ν +
      christoffel4 g gInv X ν μ α * fieldStrengthUp4 gInv A X μ α)

/-- Weighted coordinate divergence `∑_μ ∂_μ (√(-det g) F^{μν})` (as in `sims/run1791/d_rn.py`). -/
noncomputable def maxwellWeightedDiv4 (sqrtNegDet : (Fin 4 → ℝ) → ℝ)
    (gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (X : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  ∑ μ : Fin 4, partialS4 (fun Y => sqrtNegDet Y * fieldStrengthUp4 gInv A Y μ ν) μ X

private lemma christoffel4_gRN_symm (M Q : ℝ) (X : Fin 4 → ℝ) (κ μ α : Fin 4) :
    christoffel4 (gRN M Q) (gRNInv M Q) X κ μ α =
      christoffel4 (gRN M Q) (gRNInv M Q) X κ α μ := by
  unfold christoffel4
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  have hsym : partial4 (gRN M Q) lam X μ α = partial4 (gRN M Q) lam X α μ := by
    unfold partial4
    congr 1; ext s
    exact gRN_symm M Q (update4 X lam s) μ α
  rw [hsym]
  ring

private lemma partial4_gRN_zero (M Q : ℝ) (X : Fin 4 → ℝ) (μ ν : Fin 4) :
    partial4 (gRN M Q) 0 X μ ν = 0 := by
  unfold partial4 gRN static4
  simp [space4_update4_zero, deriv_const]

private lemma partial4_gRN_succ_diag {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q)
    (a : Fin 3) :
    partial4 (gRN M Q) a.succ X 0 0 =
      -(2 * N_RN M Q (space4 X) * dRad (dNR M Q) (space4 X) a) ∧
    (∀ k : Fin 3, partial4 (gRN M Q) a.succ X k.succ k.succ =
      4 * psi_RN M Q (space4 X) ^ 3 * dRad (dpsiR M Q) (space4 X) a) := by
  have hr : r3 (space4 X) ≠ 0 := (r3_pos hx.1).ne'
  have hN1 := hasDerivAt_rad1 hx.1 (hasDerivAt_NR (M := M) (Q := Q) hr hx.2.1.ne') a
  have hψ1 := hasDerivAt_rad1 hx.1 (hasDerivAt_psiR (M := M) (Q := Q) hr hx.2.1) a
  refine ⟨?_, ?_⟩
  · unfold partial4
    have hfun : (fun s => gRN M Q (update4 X a.succ s) 0 0) =
        fun s => -(N_RN M Q (update3 (space4 X) a s) ^ 2) := by
      ext s; simp [gRN, static4, space4_update4_succ]
    rw [hfun]
    have hder := (hN1.fun_pow 2).fun_neg
    have heq : X a.succ = space4 X a := rfl
    rw [heq]
    refine (hder.congr_deriv ?_).deriv
    simp [update3_eq_self, N_RN]
  · intro k
    unfold partial4
    have hfun : (fun s => gRN M Q (update4 X a.succ s) k.succ k.succ) =
        fun s => psi_RN M Q (update3 (space4 X) a s) ^ 4 := by
      ext s; simp [gRN_succ_succ, space4_update4_succ]
    rw [hfun]
    have hder := hψ1.fun_pow 4
    have heq : X a.succ = space4 X a := rfl
    rw [heq]
    refine (hder.congr_deriv ?_).deriv
    simp [update3_eq_self, psi_RN]

private lemma christoffel4_trace_gRN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    (∑ μ : Fin 4, christoffel4 (gRN M Q) (gRNInv M Q) X μ μ 0) = 0 ∧
    (∀ a : Fin 3,
      (∑ μ : Fin 4, christoffel4 (gRN M Q) (gRNInv M Q) X μ μ a.succ) =
        dRad (dNR M Q) (space4 X) a / N_RN M Q (space4 X) +
        6 * dRad (dpsiR M Q) (space4 X) a / psi_RN M Q (space4 X)) := by
  have hterm : ∀ μ α : Fin 4,
      christoffel4 (gRN M Q) (gRNInv M Q) X μ μ α =
        (1 / 2) * gRNInv M Q X μ μ * partial4 (gRN M Q) α X μ μ := by
    intro μ α
    unfold christoffel4
    have hsum : (∑ lam : Fin 4, gRNInv M Q X μ lam *
        (partial4 (gRN M Q) μ X α lam + partial4 (gRN M Q) α X μ lam -
          partial4 (gRN M Q) lam X μ α)) =
        gRNInv M Q X μ μ * partial4 (gRN M Q) α X μ μ := by
      induction μ using Fin.cases with
      | zero =>
        have h00 : partial4 (gRN M Q) 0 X α 0 = partial4 (gRN M Q) 0 X 0 α := by
          unfold partial4; congr 1; ext s; exact gRN_symm M Q (update4 X 0 s) α 0
        simp only [sum4, gRNInv_zero_succ, zero_mul, Finset.sum_const_zero, add_zero, h00]
        ring
      | succ i =>
        have hii : ∀ j : Fin 3, partial4 (gRN M Q) i.succ X α j.succ =
            partial4 (gRN M Q) i.succ X j.succ α := by
          intro j; unfold partial4; congr 1; ext s; exact gRN_symm M Q (update4 X i.succ s) α j.succ
        simp only [sum4, gRNInv_succ_zero, gRNInv_succ_succ, zero_mul, zero_add, ite_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, hii]
        ring
    rw [hsum]; ring
  refine ⟨?_, ?_⟩
  · simp_rw [hterm, partial4_gRN_zero, mul_zero, Finset.sum_const_zero]
  · intro a
    have hN : N_RN M Q (space4 X) ≠ 0 := N_RN_ne hx
    have hψ : psi_RN M Q (space4 X) ≠ 0 := psi_RN_ne hx
    obtain ⟨hd0, hdk⟩ := partial4_gRN_succ_diag hx a
    simp_rw [hterm]
    rw [Fin.sum_univ_succ, Fin.sum_univ_three]
    simp only [gRNInv_zero_zero, gRNInv_succ_succ, ite_true, hd0, hdk]
    field_simp [hN, hψ]
    ring

private lemma nhds_update4_mem_W_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q)
    (a : Fin 3) :
    ∀ᶠ s in 𝓝 (X a.succ), space4 (update4 X a.succ s) ∈ W_RN M Q := by
  have heq : space4 X a = X a.succ := rfl
  have hmem : ∀ᶠ s in 𝓝 (X a.succ), update3 (space4 X) a s ∈ W_RN M Q := by
    rw [← heq]
    exact (continuous_update3 (space4 X) a).continuousAt.preimage_mem_nhds
      ((isOpen_W_RN M Q).mem_nhds (by simpa [update3_eq_self] using hx))
  filter_upwards [hmem] with s hs
  simpa [space4_update4_succ] using hs

/-- **(b, weighted 4D divergence)** `∑_μ ∂_μ (N ψ⁶ F^{μν}) = 0` on `W_RN M Q`. -/
theorem maxwellWeightedDiv4_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q)
    (ν : Fin 4) :
    maxwellWeightedDiv4 (fun Y => NR M Q (r3 (space4 Y)) * psiSqR M Q (r3 (space4 Y)) ^ 3)
      (gRNInv M Q) (A_RN M Q) X ν = 0 := by
  have hr : r3 (space4 X) ≠ 0 := (r3_pos hx.1).ne'
  have hsq : space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2 = r3 (space4 X) ^ 2 := r3_sq.symm
  unfold maxwellWeightedDiv4
  induction ν using Fin.cases with
  | zero =>
    rw [sum4]
    have h0 : partialS4 (fun Y => NR M Q (r3 (space4 Y)) * psiSqR M Q (r3 (space4 Y)) ^ 3 *
        fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) Y 0 0) 0 X = 0 := by
      unfold partialS4
      have hzero : (fun s => NR M Q (r3 (space4 (update4 X 0 s))) *
          psiSqR M Q (r3 (space4 (update4 X 0 s))) ^ 3 *
          fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) (update4 X 0 s) 0 0) = fun _ => 0 := by
        ext s
        have hs : space4 (update4 X 0 s) ∈ W_RN M Q := by simpa [space4_update4_zero] using hx
        rw [(fieldStrengthUp4_RN hs).1, mul_zero]
      rw [hzero, deriv_const]
    have hi : ∀ i : Fin 3,
        partialS4 (fun Y => NR M Q (r3 (space4 Y)) * psiSqR M Q (r3 (space4 Y)) ^ 3 *
          fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) Y i.succ 0) i.succ X =
          Q * (r3 (space4 X) ^ 2 - 3 * space4 X i ^ 2) / r3 (space4 X) ^ 5 := by
      intro i
      unfold partialS4
      have hev : (fun s => NR M Q (r3 (space4 (update4 X i.succ s))) *
          psiSqR M Q (r3 (space4 (update4 X i.succ s))) ^ 3 *
          fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) (update4 X i.succ s) i.succ 0) =ᶠ[𝓝 (X i.succ)]
          (fun s => Q * update3 (space4 X) i s i / r3 (update3 (space4 X) i s) ^ 3) := by
        filter_upwards [nhds_update4_mem_W_RN hx i] with s hs
        have hF := (fieldStrengthUp4_RN hs).2.2.1 i
        rw [space4_update4_succ] at hs
        simp only [space4_update4_succ] at hF ⊢
        rw [hF]
        have hr_s : r3 (update3 (space4 X) i s) ≠ 0 := (r3_pos hs.1).ne'
        have hP_s : psiSqR M Q (r3 (update3 (space4 X) i s)) ≠ 0 := hs.2.1.ne'
        have hN_s : NR M Q (r3 (update3 (space4 X) i s)) ≠ 0 := N_RN_ne hs
        field_simp [hr_s, hP_s, hN_s]
      rw [Filter.EventuallyEq.deriv_eq hev]
      have hnum : HasDerivAt (fun s => Q * update3 (space4 X) i s i) Q (X i.succ) := by
        have hfun : (fun s => Q * update3 (space4 X) i s i) = fun s => Q * s := by ext s; simp
        rw [hfun]
        have heq : X i.succ = space4 X i := rfl
        rw [heq]
        simpa using (hasDerivAt_id' (space4 X i)).const_mul Q
      have hden : HasDerivAt (fun s => r3 (update3 (space4 X) i s) ^ 3)
          (3 * r3 (space4 X) ^ 2 * (space4 X i / r3 (space4 X))) (X i.succ) := by
        have heq : X i.succ = space4 X i := rfl
        rw [heq]
        have h := (hasDerivAt_r3 hx.1 i).fun_pow 3
        refine h.congr_deriv ?_
        simp [update3_eq_self]
      have hq := hnum.fun_div hden
        (by simpa [show X i.succ = space4 X i from rfl, update3_eq_self] using pow_ne_zero 3 hr)
      refine (hq.congr_deriv ?_).deriv
      simp only [show X i.succ = space4 X i from rfl, update3_eq_self]
      field_simp [hr]
    rw [h0, zero_add]
    simp_rw [hi]
    rw [Fin.sum_univ_three]
    trans Q * (3 * r3 (space4 X) ^ 2 - 3 * (space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2)) /
        r3 (space4 X) ^ 5
    · ring
    · rw [hsq]; ring
  | succ j =>
    rw [sum4]
    have h0 : partialS4 (fun Y => NR M Q (r3 (space4 Y)) * psiSqR M Q (r3 (space4 Y)) ^ 3 *
        fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) Y 0 j.succ) 0 X = 0 := by
      unfold partialS4
      have hconst : (fun s => NR M Q (r3 (space4 (update4 X 0 s))) *
          psiSqR M Q (r3 (space4 (update4 X 0 s))) ^ 3 *
          fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) (update4 X 0 s) 0 j.succ) =
          fun _ => -(Q * space4 X j / r3 (space4 X) ^ 3) := by
        ext s
        have hs : space4 (update4 X 0 s) ∈ W_RN M Q := by simpa [space4_update4_zero] using hx
        have hF := (fieldStrengthUp4_RN hs).2.1 j
        simp only [space4_update4_zero] at hF ⊢
        rw [hF]
        have hP : psiSqR M Q (r3 (space4 X)) ≠ 0 := hx.2.1.ne'
        have hN : NR M Q (r3 (space4 X)) ≠ 0 := N_RN_ne hx
        field_simp [hr, hP, hN]
      rw [hconst, deriv_const]
    have hi : ∀ i : Fin 3,
        partialS4 (fun Y => NR M Q (r3 (space4 Y)) * psiSqR M Q (r3 (space4 Y)) ^ 3 *
          fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) Y i.succ j.succ) i.succ X = 0 := by
      intro i
      unfold partialS4
      have hev : (fun s => NR M Q (r3 (space4 (update4 X i.succ s))) *
          psiSqR M Q (r3 (space4 (update4 X i.succ s))) ^ 3 *
          fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) (update4 X i.succ s) i.succ j.succ) =ᶠ[𝓝 (X i.succ)]
          fun _ => (0 : ℝ) := by
        filter_upwards [nhds_update4_mem_W_RN hx i] with s hs
        rw [(fieldStrengthUp4_RN hs).2.2.2 i j, mul_zero]
      rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
    simp_rw [h0, hi, Finset.sum_const_zero, add_zero]

/-- **(b, 4D covariant)** Full Levi-Civita Maxwell equation `∇_μ F^{μν} = 0` on `W_RN M Q`. -/
theorem maxwellDiv4_RN {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) (ν : Fin 4) :
    maxwellDiv4 (gRN M Q) (gRNInv M Q) (A_RN M Q) X ν = 0 := by
  have hr : r3 (space4 X) ≠ 0 := (r3_pos hx.1).ne'
  have hP : psiSqR M Q (r3 (space4 X)) ≠ 0 := hx.2.1.ne'
  have hN : NR M Q (r3 (space4 X)) ≠ 0 := N_RN_ne hx
  have hψ : psi_RN M Q (space4 X) ≠ 0 := psi_RN_ne hx
  have hsq : space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2 = r3 (space4 X) ^ 2 := r3_sq.symm
  have hanti : ∀ ν' : Fin 4,
      (∑ μ : Fin 4, ∑ α : Fin 4,
        christoffel4 (gRN M Q) (gRNInv M Q) X ν' μ α *
          fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) X μ α) = 0 := by
    intro ν'
    set S := ∑ μ : Fin 4, ∑ α : Fin 4,
      christoffel4 (gRN M Q) (gRNInv M Q) X ν' μ α *
        fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) X μ α
    have hS : S = -S := by
      calc S = ∑ α : Fin 4, ∑ μ : Fin 4,
              christoffel4 (gRN M Q) (gRNInv M Q) X ν' μ α *
                fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) X μ α := Finset.sum_comm
        _ = ∑ α : Fin 4, ∑ μ : Fin 4,
              -(christoffel4 (gRN M Q) (gRNInv M Q) X ν' α μ *
                fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) X α μ) := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => ?_
            rw [christoffel4_gRN_symm M Q X ν' μ α,
              fieldStrengthUp4_antisymm (gRNInv M Q) (A_RN M Q) X α μ]
            ring
        _ = -S := by simp only [S, Finset.sum_neg_distrib]
    linarith
  obtain ⟨htr0, htra⟩ := christoffel4_trace_gRN hx
  obtain ⟨u00, u0j, ui0, uij⟩ := fieldStrengthUp4_RN hx
  unfold maxwellDiv4
  have hsum_anti : (∑ μ : Fin 4, ∑ α : Fin 4,
      (christoffel4 (gRN M Q) (gRNInv M Q) X μ μ α *
          fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) X α ν +
        christoffel4 (gRN M Q) (gRNInv M Q) X ν μ α *
          fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) X μ α)) =
      ∑ α : Fin 4, (∑ μ : Fin 4, christoffel4 (gRN M Q) (gRNInv M Q) X μ μ α) *
        fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) X α ν := by
    simp_rw [Finset.sum_add_distrib, hanti ν, add_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
  rw [hsum_anti]
  induction ν using Fin.cases with
  | zero =>
    rw [sum4, sum4]
    have hp0 : partialS4 (fun Y => fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) Y 0 0) 0 X = 0 := by
      unfold partialS4
      have hzero : (fun s => fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) (update4 X 0 s) 0 0) =
          fun _ => 0 := by
        ext s
        have hs : space4 (update4 X 0 s) ∈ W_RN M Q := by simpa [space4_update4_zero] using hx
        exact (fieldStrengthUp4_RN hs).1
      rw [hzero, deriv_const]
    have hpi : ∀ i : Fin 3,
        partialS4 (fun Y => fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) Y i.succ 0) i.succ X =
          Q * (r3 (space4 X) ^ 2 - 3 * space4 X i ^ 2) /
            (NR M Q (r3 (space4 X)) * psiSqR M Q (r3 (space4 X)) ^ 3 * r3 (space4 X) ^ 5) -
          (dRad (dNR M Q) (space4 X) i / N_RN M Q (space4 X) +
              6 * dRad (dpsiR M Q) (space4 X) i / psi_RN M Q (space4 X)) *
            (Q * space4 X i /
              (NR M Q (r3 (space4 X)) * psiSqR M Q (r3 (space4 X)) ^ 3 * r3 (space4 X) ^ 3)) := by
      intro i
      unfold partialS4
      have hev : (fun s => fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) (update4 X i.succ s) i.succ 0) =ᶠ[𝓝 (X i.succ)]
          (fun s => (Q * update3 (space4 X) i s i / r3 (update3 (space4 X) i s) ^ 3) /
            (NR M Q (r3 (update3 (space4 X) i s)) * psiSqR M Q (r3 (update3 (space4 X) i s)) ^ 3)) := by
        filter_upwards [nhds_update4_mem_W_RN hx i] with s hs
        have hF := (fieldStrengthUp4_RN hs).2.2.1 i
        simp only [space4_update4_succ] at hF ⊢
        rw [hF]
        ring
      rw [Filter.EventuallyEq.deriv_eq hev]
      have hnum : HasDerivAt (fun s => Q * update3 (space4 X) i s i / r3 (update3 (space4 X) i s) ^ 3)
          (Q * (r3 (space4 X) ^ 2 - 3 * space4 X i ^ 2) / r3 (space4 X) ^ 5) (X i.succ) := by
        have hq1 : HasDerivAt (fun s => Q * update3 (space4 X) i s i) Q (X i.succ) := by
          have hfun : (fun s => Q * update3 (space4 X) i s i) = fun s => Q * s := by ext s; simp
          rw [hfun]
          have heq : X i.succ = space4 X i := rfl
          rw [heq]; simpa using (hasDerivAt_id' (space4 X i)).const_mul Q
        have hq2 : HasDerivAt (fun s => r3 (update3 (space4 X) i s) ^ 3)
            (3 * r3 (space4 X) ^ 2 * (space4 X i / r3 (space4 X))) (X i.succ) := by
          have heq : X i.succ = space4 X i := rfl
          rw [heq]
          have h := (hasDerivAt_r3 hx.1 i).fun_pow 3
          refine h.congr_deriv ?_; simp [update3_eq_self]
        have hq := hq1.fun_div hq2
          (by simpa [show X i.succ = space4 X i from rfl, update3_eq_self] using pow_ne_zero 3 hr)
        refine hq.congr_deriv ?_
        simp only [show X i.succ = space4 X i from rfl, update3_eq_self]
        field_simp [hr]
      have hNR1 : HasDerivAt (fun s => NR M Q (r3 (update3 (space4 X) i s)))
          (dRad (dNR M Q) (space4 X) i) (X i.succ) := by
        have heq : X i.succ = space4 X i := rfl
        rw [heq]; exact hasDerivAt_rad1 hx.1 (hasDerivAt_NR (M := M) (Q := Q) hr hP) i
      have hP1 : HasDerivAt (fun s => psiSqR M Q (r3 (update3 (space4 X) i s)))
          (dRad (dpsiSqR M Q) (space4 X) i) (X i.succ) := by
        have heq : X i.succ = space4 X i := rfl
        rw [heq]; exact hasDerivAt_rad1 hx.1 (hasDerivAt_psiSqR (M := M) (Q := Q) hr) i
      have hden := hNR1.fun_mul (hP1.fun_pow 3)
      have hq := hnum.fun_div hden
        (by simpa [show X i.succ = space4 X i from rfl, update3_eq_self] using
          mul_ne_zero hN (pow_ne_zero 3 hP))
      refine (hq.congr_deriv ?_).deriv
      simp only [show X i.succ = space4 X i from rfl, update3_eq_self]
      have hdP : dRad (dpsiSqR M Q) (space4 X) i =
          2 * psi_RN M Q (space4 X) * dRad (dpsiR M Q) (space4 X) i := by
        have hψR : psiR M Q (r3 (space4 X)) ≠ 0 := hψ
        unfold dRad dpsiR psi_RN
        field_simp [hr, hψR]
      rw [hdP]
      unfold N_RN
      field_simp [hr, hP, hN, hψ]
      ring_nf
      rw [psi_RN_sq hx]
      ring
    rw [hp0, zero_add, htr0, zero_mul, zero_add]
    simp_rw [hpi, htra, ui0]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    trans Q * (3 * r3 (space4 X) ^ 2 - 3 * (space4 X 0 ^ 2 + space4 X 1 ^ 2 + space4 X 2 ^ 2)) /
        (NR M Q (r3 (space4 X)) * psiSqR M Q (r3 (space4 X)) ^ 3 * r3 (space4 X) ^ 5)
    · ring
    · rw [hsq]; ring
  | succ j =>
    rw [sum4, sum4]
    have hp0 : partialS4 (fun Y => fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) Y 0 j.succ) 0 X = 0 := by
      unfold partialS4
      have hconst : (fun s => fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) (update4 X 0 s) 0 j.succ) =
          fun _ => -(Q * space4 X j /
            (NR M Q (r3 (space4 X)) * psiSqR M Q (r3 (space4 X)) ^ 3 * r3 (space4 X) ^ 3)) := by
        ext s
        have hs : space4 (update4 X 0 s) ∈ W_RN M Q := by simpa [space4_update4_zero] using hx
        have hF := (fieldStrengthUp4_RN hs).2.1 j
        simpa only [space4_update4_zero] using hF
      rw [hconst, deriv_const]
    have hpi : ∀ i : Fin 3,
        partialS4 (fun Y => fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) Y i.succ j.succ) i.succ X = 0 := by
      intro i
      unfold partialS4
      have hev : (fun s => fieldStrengthUp4 (gRNInv M Q) (A_RN M Q) (update4 X i.succ s) i.succ j.succ) =ᶠ[𝓝 (X i.succ)]
          fun _ => (0 : ℝ) := by
        filter_upwards [nhds_update4_mem_W_RN hx i] with s hs
        exact (fieldStrengthUp4_RN hs).2.2.2 i j
      rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
    rw [hp0, zero_add, htr0, zero_mul, zero_add]
    simp_rw [hpi, uij, mul_zero, Finset.sum_const_zero]
    ring

/-! ## §6. Reduction to `EinsteinAtRestWithSource` (`Q = 0`) and collecting theorem -/

/-- When `Q = 0` and `0 < 1 + M / (2 * r3 x)` (away from `x = 0` and `N = 0`), `gRN M 0`
is identical to `EinsteinAtRestWithSource.g4 (fun y => M / r3 y)`. -/
theorem Q_zero_reduces_to_shares {M : ℝ} {X : Fin 4 → ℝ} (hx0 : space4 X ≠ 0)
    (hu : 0 < 1 + M / (2 * r3 (space4 X))) :
    psi_RN M 0 (space4 X) = psiF (fun y => M / r3 y) (space4 X) ∧
    N_RN M 0 (space4 X) = NF (fun y => M / r3 y) (space4 X) ∧
    gRN M 0 X = g4 (fun y => M / r3 y) X := by
  have hr : r3 (space4 X) ≠ 0 := (r3_pos hx0).ne'
  obtain ⟨-, hψ, hN⟩ := Q_zero_shares hr hu
  refine ⟨hψ, hN, ?_⟩
  unfold gRN g4
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [static4, psi_RN, N_RN, psiF, NF, hψ, hN]

/-- **Collecting theorem (`Reissner-Nordström at rest`, `CRY-859`).**
For any mass `M`, charge `Q`, and spacetime point `X` with `space4 X ∈ W_RN M Q` (i.e. `x ≠ 0`,
`ψ² > 0`, `N ≠ 0`):
1. `(1 + N) ψ² = 2 (1 + u)`, `N² = 1 - 2M/R + Q²/R²`, and `A_t = Q/R` with `R = ρ ψ²`.
2. `gRN * gRNInv = 1`, `R⁽⁴⁾ = 0`, `G₀₀ = N² R⁽³⁾ / 2` with `R⁽³⁾ = 2 Q² / (ρ⁴ ψ⁸)`, and
   all 16 Einstein-Maxwell equations `G_{μν} = 8π T^{EM}_{μν}` hold.
3. Maxwell's equations hold in 4D covariant form (`∇_μ F^{μν} = 0`), weighted density form
   (`∑_μ ∂_μ (N ψ⁶ F^{μν}) = 0`), and spherical radial form (`∂_ρ (ρ² ψ² N⁻¹ ∂_ρ A_t) = 0`). -/
theorem reissner_nordstrom_at_rest {M Q : ℝ} {X : Fin 4 → ℝ} (hx : space4 X ∈ W_RN M Q) :
    let x := space4 X
    let ρ := r3 x
    -- 1. Algebraic and areal Reissner-Nordström identities
    ((1 + NR M Q ρ) * psiSqR M Q ρ = 2 * (1 + uR M ρ) ∧
      NR M Q ρ ^ 2 = 1 - 2 * M / arealR M Q ρ + Q ^ 2 / arealR M Q ρ ^ 2 ∧
      AtR M Q ρ = Q / arealR M Q ρ) ∧
    -- 2. All 16 Einstein-Maxwell equations and curvature identities
    (gRN M Q X * gRNInv M Q X = 1 ∧
      scalarCurv4 (gRN M Q) (gRNInv M Q) X = 0 ∧
      scalarCurv3 (conf3 (psi_RN M Q)) (conf3Inv (psi_RN M Q)) x =
        2 * Q ^ 2 / (ρ ^ 4 * psiSqR M Q ρ ^ 4) ∧
      einstein4 (gRN M Q) (gRNInv M Q) X 0 0 =
        N_RN M Q x ^ 2 *
          scalarCurv3 (conf3 (psi_RN M Q)) (conf3Inv (psi_RN M Q)) x / 2 ∧
      ∀ μ ν : Fin 4,
        einstein4 (gRN M Q) (gRNInv M Q) X μ ν =
          8 * π * maxwellStress4 (gRN M Q) (gRNInv M Q) (A_RN M Q) X μ ν) ∧
    -- 3. Maxwell's equations (4D covariant, weighted density, and spherical radial)
    ((∀ ν : Fin 4, maxwellDiv4 (gRN M Q) (gRNInv M Q) (A_RN M Q) X ν = 0) ∧
      (∀ ν : Fin 4,
        maxwellWeightedDiv4 (fun Y => NR M Q (r3 (space4 Y)) * psiSqR M Q (r3 (space4 Y)) ^ 3)
          (gRNInv M Q) (A_RN M Q) X ν = 0) ∧
      ρ ^ 2 * psiSqR M Q ρ / NR M Q ρ * dAtR M Q ρ = -Q ∧
      HasDerivAt (fun r => r ^ 2 * psiSqR M Q r / NR M Q r * dAtR M Q r) 0 ρ) := by
  have hρpos : 0 < r3 (space4 X) := r3_pos hx.1
  have hρ : r3 (space4 X) ≠ 0 := hρpos.ne'
  have hP : psiSqR M Q (r3 (space4 X)) ≠ 0 := hx.2.1.ne'
  obtain ⟨hg, hR4, hEM⟩ := einstein_maxwell_RN hx
  obtain ⟨hflux, hsph⟩ := maxwell_spherical_RN hρpos hx.2.1 hx.2.2
  refine ⟨⟨one_add_N_mul_psiSq hP, N_sq_areal_RN hρ hP, AtR_eq_Q_div_areal hρ⟩,
    ⟨hg, hR4, scalarCurv3_RN hx, einstein4_00_RN hx, hEM⟩,
    ⟨maxwellDiv4_RN hx, maxwellWeightedDiv4_RN hx, hflux, hsph⟩⟩

#print axioms reissner_nordstrom_at_rest

end Mixed.Gravity.ReissnerNordstromAtRest
