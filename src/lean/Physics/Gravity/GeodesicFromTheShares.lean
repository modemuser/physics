import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.GravityTests

/-!
# The geodesic equation from the model's shares

**Records:** CRY-076, CRY-751
**Shows:**
- For the model's static isotropic 1+1 metric built from the tick share `α(U)` and bit share `ω(U)` (`TwoRulesGiveSchwarzschild.N`, `TwoRulesGiveSchwarzschild.psi`) at harmonic potential `U = M / ρ` (`ρ > 0`, `M ≥ 0`, `M < 2ρ`), namely `g = diag(-N(M/ρ)², ψ(M/ρ)⁴)`:
- `hasDerivAt_N_share`, `hasDerivAt_psi_share`, `hasDerivAt_g_tt`, `hasDerivAt_g_rr`: exact radial derivatives of `N(M/·)` (`4M / (2ρ + M)²`, from `GravityTests.hasDerivAt_N_radial`), `ψ(M/·)` (`-M / (2ρ²)`), `g_{tt} = -N(M/·)²`, and `g_{ρρ} = ψ(M/·)⁴`.
- `Gamma_t_tr_eq`, `Gamma_r_tt_eq`, `Gamma_r_rr_eq`: the Christoffel symbols defined from the metric components via `Γ^μ_{αβ} = ½ g^{μσ}(∂_α g_{βσ} + ∂_β g_{ασ} - ∂_σ g_{αβ})` equal `Γ^t_{tρ} = N'/N = 4M / (4ρ² - M²)`, `Γ^ρ_{tt} = N N' / ψ⁴`, and `Γ^ρ_{ρρ} = 2 ψ'/ψ = -2M / (ρ(2ρ + M))`.
- `hasDerivAt_H_cov_*`, `covariant_hamilton_iff_geodesic`: for every `C²` trajectory `(t(τ), ρ(τ))` outside the horizon with canonical momenta `p_t = -N(M/ρ)² ṫ` and `p_ρ = ψ(M/ρ)⁴ ρ̇`, Hamilton's equations for `H_cov = ½ (-p_t² / N(M/ρ)² + p_ρ² / ψ(M/ρ)⁴)` hold IF AND ONLY IF the geodesic ODEs `ẗ + 2 Γ^t_{tρ} ṫ ρ̇ =.
- `geodesic_conserved_shares`: every solution of the geodesic ODE conserves the Killing energy `E_K = N(M/ρ)² ṫ` and the metric norm `-N(M/ρ)² ṫ² + ψ(M/ρ)⁴ ρ̇²`.
**Does not show:**
- Derivation of the two working rules (`N = α/ω`, `ψ = 2ω`) or of the harmonic share profile `U = M/ρ` (taken from `TwoRulesGiveSchwarzschild`; see `RadialHarmonicOnTheShares` for the harmonic profile from Laplace's ODE).
- That a physical body or lattice wavepacket on the model's discrete net follows these continuum geodesic equations (the continuum ray/particle identification is carried).
- Angular coordinates `(θ, φ)` (1+1 radial/time slice only; isotropic spherical symmetry suppresses angular variables for radial trajectories).
- `hM : 0 ≤ M`, `hρ : ∀ τ, 0 < ρ τ ∧ M < 2 * ρ τ` (outside the Schwarzschild horizon `U = 2`), `hder` (`t, ρ` twice differentiable with `HasDerivAt`), and the two working rules / harmonic potential `U = M/ρ` inside `TR.N`, `TR.psi`.
**Rests on:** ClockAndRulerRules, HamiltonianMotion, HarmonicShares, RadialHarmonicExcess, RaySpeedRule
-/

namespace Physics.Gravity.GeodesicFromTheShares

open Real Filter Topology
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.GravityTests

/-! ## Metric components, radial derivatives, and Christoffel symbols from `TR.N`, `TR.psi` -/

/-- Radial derivative of `N (M / ·)` at `r` (`4M / (2r + M)²`). -/
noncomputable def N_share' (M r : ℝ) : ℝ := 4 * M / (2 * r + M) ^ 2

/-- Radial derivative of `psi (M / ·)` at `r` (`-M / (2r²)`). -/
noncomputable def psi_share' (M r : ℝ) : ℝ := -(M / (2 * r ^ 2))

/-- Metric component `g_{tt}(r) = -N(M/r)²`. -/
noncomputable def g_tt (M r : ℝ) : ℝ := -(N (M / r) ^ 2)

/-- Metric component `g_{ρρ}(r) = ψ(M/r)⁴`. -/
noncomputable def g_rr (M r : ℝ) : ℝ := psi (M / r) ^ 4

/-- Radial derivative `∂_ρ g_{tt} = -2 N(M/r) N'(M/r)`. -/
noncomputable def g_tt' (M r : ℝ) : ℝ := -(2 * N (M / r) * N_share' M r)

/-- Radial derivative `∂_ρ g_{ρρ} = 4 ψ(M/r)³ ψ'(M/r)`. -/
noncomputable def g_rr' (M r : ℝ) : ℝ := 4 * psi (M / r) ^ 3 * psi_share' M r

/-- Christoffel symbol `Γ^t_{tρ} = ½ g^{tt} ∂_ρ g_{tt}`. -/
noncomputable def Gamma_t_tr (M r : ℝ) : ℝ := (1 / 2) * (1 / g_tt M r) * g_tt' M r

/-- Christoffel symbol `Γ^ρ_{tt} = -½ g^{ρρ} ∂_ρ g_{tt}`. -/
noncomputable def Gamma_r_tt (M r : ℝ) : ℝ := (1 / 2) * (1 / g_rr M r) * (-(g_tt' M r))

/-- Christoffel symbol `Γ^ρ_{ρρ} = ½ g^{ρρ} ∂_ρ g_{ρρ}`. -/
noncomputable def Gamma_r_rr (M r : ℝ) : ℝ := (1 / 2) * (1 / g_rr M r) * g_rr' M r

lemma N_share_pos {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hMr : M < 2 * r) :
    0 < N (M / r) := by
  have hU : -2 < M / r := by
    have : 0 ≤ M / r := by positivity
    linarith
  rw [N_isotropic M r hU]
  have h1 : 0 < 1 - M / (2 * r) := by
    have : M / (2 * r) < 1 := (div_lt_one (by positivity)).mpr hMr
    linarith
  have h2 : 0 < 1 + M / (2 * r) := by positivity
  exact div_pos h1 h2

lemma psi_share_pos {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    0 < psi (M / r) := by
  rw [psi_isotropic]
  positivity

lemma hasDerivAt_N_share {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => N (M / s)) (N_share' M r) r :=
  hasDerivAt_N_radial M r hM hr

lemma hasDerivAt_psi_share (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => psi (M / s)) (psi_share' M r) r := by
  have h1 : HasDerivAt (fun s : ℝ => M / s) (-M / r ^ 2) r := by
    have h := (hasDerivAt_const r M).div (hasDerivAt_id' r) hr
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s : ℝ => 1 + (M / s) / 2) ((-M / r ^ 2) / 2) r :=
    (h1.div_const 2).const_add 1
  have hfun : (fun s : ℝ => 1 + (M / s) / 2) = fun s : ℝ => psi (M / s) := by
    funext s; rw [psi_form]
  rw [hfun] at h2
  refine h2.congr_deriv ?_
  unfold psi_share'
  ring

lemma hasDerivAt_g_tt {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    HasDerivAt (g_tt M) (g_tt' M r) r := by
  have hN := hasDerivAt_N_share hM hr
  have hN2 : HasDerivAt (fun s : ℝ => N (M / s) ^ 2) (2 * N (M / r) * N_share' M r) r := by
    have e : (fun s : ℝ => N (M / s) ^ 2) = (fun s => N (M / s) * N (M / s)) := by
      funext s; ring
    rw [e]
    exact (hN.mul hN).congr_deriv (by ring)
  have hneg := hN2.fun_neg
  have e2 : (fun s : ℝ => -(N (M / s) ^ 2)) = g_tt M := rfl
  rw [e2] at hneg
  exact hneg

lemma hasDerivAt_g_rr (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (g_rr M) (g_rr' M r) r := by
  have hp := hasDerivAt_psi_share M hr
  have hp4 : HasDerivAt (fun s : ℝ => psi (M / s) ^ 4)
      (4 * psi (M / r) ^ (4 - 1) * psi_share' M r) r :=
    hp.pow 4
  have e : (fun s : ℝ => psi (M / s) ^ 4) = g_rr M := rfl
  rw [e] at hp4
  refine hp4.congr_deriv ?_
  unfold g_rr'
  ring

theorem Gamma_t_tr_eq {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hMr : M < 2 * r) :
    Gamma_t_tr M r = N_share' M r / N (M / r) ∧
    Gamma_t_tr M r = 4 * M / (4 * r ^ 2 - M ^ 2) := by
  have hNpos : 0 < N (M / r) := N_share_pos hM hr hMr
  have hN0 : N (M / r) ≠ 0 := hNpos.ne'
  have h1 : Gamma_t_tr M r = N_share' M r / N (M / r) := by
    unfold Gamma_t_tr g_tt g_tt'
    field_simp [hN0]
  have hU : -2 < M / r := by
    have : 0 ≤ M / r := by positivity
    linarith
  have hNval : N (M / r) = (2 * r - M) / (2 * r + M) := by
    rw [N_form hU]
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
  have h2 : Gamma_t_tr M r = 4 * M / (4 * r ^ 2 - M ^ 2) := by
    rw [h1, hNval]
    unfold N_share'
    have h2rM_pos : 0 < 2 * r + M := by positivity
    have h2rM_sub : 0 < 2 * r - M := by linarith
    have h4r2M2 : 4 * r ^ 2 - M ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  exact ⟨h1, h2⟩

theorem Gamma_r_tt_eq {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    Gamma_r_tt M r = N (M / r) * N_share' M r / psi (M / r) ^ 4 := by
  have hp0 : psi (M / r) ≠ 0 := (psi_share_pos hM hr).ne'
  unfold Gamma_r_tt g_rr g_tt'
  field_simp [hp0]

theorem Gamma_r_rr_eq {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    Gamma_r_rr M r = 2 * psi_share' M r / psi (M / r) ∧
    Gamma_r_rr M r = -(2 * M / (r * (2 * r + M))) := by
  have hp0 : psi (M / r) ≠ 0 := (psi_share_pos hM hr).ne'
  have h1 : Gamma_r_rr M r = 2 * psi_share' M r / psi (M / r) := by
    unfold Gamma_r_rr g_rr g_rr'
    field_simp [hp0]
    ring
  have h2 : Gamma_r_rr M r = -(2 * M / (r * (2 * r + M))) := by
    rw [h1, psi_isotropic]
    unfold psi_share'
    have hr0 : r ≠ 0 := hr.ne'
    have h2rM : 2 * r + M ≠ 0 := by positivity
    field_simp
  exact ⟨h1, h2⟩

/-! ## Covariant 1+1 Hamiltonian `H_cov` and its partial derivatives -/

/-- Covariant 1+1 geodesic Hamiltonian `½ (-p_t² / N(M/r)² + p_ρ² / ψ(M/r)⁴)`. -/
noncomputable def H_cov (M r pt pr : ℝ) : ℝ :=
  (-(pt ^ 2) / N (M / r) ^ 2 + pr ^ 2 / psi (M / r) ^ 4) / 2

/-- `∂H_cov/∂p_t = -p_t / N(M/r)²`. -/
noncomputable def dH_cov_dpt (M r pt : ℝ) : ℝ := -(pt / N (M / r) ^ 2)

/-- `∂H_cov/∂p_ρ = p_ρ / ψ(M/r)⁴`. -/
noncomputable def dH_cov_dpr (M r pr : ℝ) : ℝ := pr / psi (M / r) ^ 4

/-- `∂H_cov/∂ρ = p_t² N'(M/r) / N(M/r)³ - 2 p_ρ² ψ'(M/r) / ψ(M/r)⁵`. -/
noncomputable def dH_cov_dr (M r pt pr : ℝ) : ℝ :=
  pt ^ 2 * N_share' M r / N (M / r) ^ 3 - 2 * pr ^ 2 * psi_share' M r / psi (M / r) ^ 5

lemma hasDerivAt_H_cov_pt (M r pt pr : ℝ) :
    HasDerivAt (fun q => H_cov M r q pr) (dH_cov_dpt M r pt) pt := by
  have h1 : HasDerivAt (fun q : ℝ => (-(q ^ 2)) / N (M / r) ^ 2 + pr ^ 2 / psi (M / r) ^ 4)
      ((-(2 * pt)) / N (M / r) ^ 2) pt := by
    have hsq : HasDerivAt (fun q : ℝ => q ^ 2) (2 * pt) pt := by
      simpa using hasDerivAt_pow 2 pt
    exact ((hsq.neg).div_const (N (M / r) ^ 2)).add_const (pr ^ 2 / psi (M / r) ^ 4)
  have h2 := h1.div_const 2
  refine h2.congr_deriv ?_
  unfold dH_cov_dpt
  ring

lemma hasDerivAt_H_cov_pr (M r pt pr : ℝ) :
    HasDerivAt (fun q => H_cov M r pt q) (dH_cov_dpr M r pr) pr := by
  have h1 : HasDerivAt (fun q : ℝ => -(pt ^ 2) / N (M / r) ^ 2 + q ^ 2 / psi (M / r) ^ 4)
      ((2 * pr) / psi (M / r) ^ 4) pr := by
    have hsq : HasDerivAt (fun q : ℝ => q ^ 2) (2 * pr) pr := by
      simpa using hasDerivAt_pow 2 pr
    exact (hsq.div_const (psi (M / r) ^ 4)).const_add (-(pt ^ 2) / N (M / r) ^ 2)
  have h2 := h1.div_const 2
  refine h2.congr_deriv ?_
  unfold dH_cov_dpr
  ring

lemma hasDerivAt_H_cov_r {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hMr : M < 2 * r) (pt pr : ℝ) :
    HasDerivAt (fun s => H_cov M s pt pr) (dH_cov_dr M r pt pr) r := by
  have hN0 : N (M / r) ≠ 0 := (N_share_pos hM hr hMr).ne'
  have hp0 : psi (M / r) ≠ 0 := (psi_share_pos hM hr).ne'
  have hN2 : HasDerivAt (fun s : ℝ => N (M / s) ^ 2) (2 * N (M / r) * N_share' M r) r := by
    have := (hasDerivAt_N_share hM hr).pow 2
    refine this.congr_deriv ?_
    ring
  have hp4 : HasDerivAt (fun s : ℝ => psi (M / s) ^ 4) (4 * psi (M / r) ^ 3 * psi_share' M r) r := by
    have := (hasDerivAt_psi_share M hr.ne').pow 4
    refine this.congr_deriv ?_
    ring
  have hA : HasDerivAt (fun s : ℝ => -(pt ^ 2) / N (M / s) ^ 2)
      ((0 * N (M / r) ^ 2 - (-(pt ^ 2)) * (2 * N (M / r) * N_share' M r)) / (N (M / r) ^ 2) ^ 2) r :=
    (hasDerivAt_const r (-(pt ^ 2))).div hN2 (pow_ne_zero 2 hN0)
  have hB : HasDerivAt (fun s : ℝ => pr ^ 2 / psi (M / s) ^ 4)
      ((0 * psi (M / r) ^ 4 - pr ^ 2 * (4 * psi (M / r) ^ 3 * psi_share' M r)) / (psi (M / r) ^ 4) ^ 2) r :=
    (hasDerivAt_const r (pr ^ 2)).div hp4 (pow_ne_zero 4 hp0)
  have hC := (hA.add hB).div_const 2
  refine hC.congr_deriv ?_
  unfold dH_cov_dr
  field_simp [hN0, hp0]
  ring

/-! ## Covariant Hamilton ↔ Geodesic ODE equivalence (both ways) -/

/-- Canonical momenta along a trajectory `(t, ρ)` in the tower's metric. -/
noncomputable def pt_of (M : ℝ) (ρ t' : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -(N (M / ρ τ) ^ 2 * t' τ)

/-- Canonical radial momentum `p_ρ = ψ(M/ρ)⁴ ρ̇`. -/
noncomputable def pr_of (M : ℝ) (ρ ρ' : ℝ → ℝ) (τ : ℝ) : ℝ :=
  psi (M / ρ τ) ^ 4 * ρ' τ

lemma hasDerivAt_pt_of {M : ℝ} (hM : 0 ≤ M) {ρ ρ' t' t'' : ℝ → ℝ}
    (hρ : ∀ τ, 0 < ρ τ)
    (hder : ∀ τ, HasDerivAt t' (t'' τ) τ ∧ HasDerivAt ρ (ρ' τ) τ) (τ : ℝ) :
    HasDerivAt (pt_of M ρ t')
      (-(2 * N (M / ρ τ) * N_share' M (ρ τ) * ρ' τ * t' τ + N (M / ρ τ) ^ 2 * t'' τ)) τ := by
  have hN := (hasDerivAt_N_share hM (hρ τ)).comp τ (hder τ).2
  have hN2 := hN.fun_pow 2
  have hmul := ((hN2.fun_mul (hder τ).1).fun_neg).congr_of_eventuallyEq
    (show pt_of M ρ t' =ᶠ[𝓝 τ] _ from Filter.Eventually.of_forall fun _ => rfl)
  refine hmul.congr_deriv ?_
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

lemma hasDerivAt_pr_of (M : ℝ) {ρ ρ' ρ'' : ℝ → ℝ}
    (hρ : ∀ τ, 0 < ρ τ)
    (hder : ∀ τ, HasDerivAt ρ (ρ' τ) τ ∧ HasDerivAt ρ' (ρ'' τ) τ) (τ : ℝ) :
    HasDerivAt (pr_of M ρ ρ')
      (4 * psi (M / ρ τ) ^ 3 * psi_share' M (ρ τ) * ρ' τ ^ 2 + psi (M / ρ τ) ^ 4 * ρ'' τ) τ := by
  have hp := (hasDerivAt_psi_share M (hρ τ).ne').comp τ (hder τ).1
  have hp4 := hp.fun_pow 4
  have hmul := (hp4.fun_mul (hder τ).2).congr_of_eventuallyEq
    (show pr_of M ρ ρ' =ᶠ[𝓝 τ] _ from Filter.Eventually.of_forall fun _ => rfl)
  refine hmul.congr_deriv ?_
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one]
  ring

/-- **Both-ways equivalence between Hamilton's equations for `H_cov` and the geodesic ODEs.**
Holds for every `C²` trajectory `(t, ρ)` outside the horizon with no mass or timelike condition. -/
theorem covariant_hamilton_iff_geodesic {M : ℝ} (hM : 0 ≤ M)
    (ρ ρ' ρ'' t t' t'' : ℝ → ℝ)
    (hρ : ∀ τ, 0 < ρ τ ∧ M < 2 * ρ τ)
    (hder : ∀ τ, HasDerivAt t (t' τ) τ ∧ HasDerivAt t' (t'' τ) τ ∧
      HasDerivAt ρ (ρ' τ) τ ∧ HasDerivAt ρ' (ρ'' τ) τ) :
    let pt := pt_of M ρ t'
    let pr := pr_of M ρ ρ'
    (∀ τ, t' τ = dH_cov_dpt M (ρ τ) (pt τ) ∧
      ρ' τ = dH_cov_dpr M (ρ τ) (pr τ) ∧
      HasDerivAt pt 0 τ ∧
      HasDerivAt pr (-dH_cov_dr M (ρ τ) (pt τ) (pr τ)) τ) ↔
    (∀ τ, t'' τ + 2 * Gamma_t_tr M (ρ τ) * t' τ * ρ' τ = 0 ∧
      ρ'' τ + Gamma_r_tt M (ρ τ) * t' τ ^ 2 + Gamma_r_rr M (ρ τ) * ρ' τ ^ 2 = 0) := by
  intro pt pr
  constructor
  · intro hHam τ
    obtain ⟨_, _, hpt_d, hpr_d⟩ := hHam τ
    have hN0 : N (M / ρ τ) ≠ 0 := (N_share_pos hM (hρ τ).1 (hρ τ).2).ne'
    have hp0 : psi (M / ρ τ) ≠ 0 := (psi_share_pos hM (hρ τ).1).ne'
    have hpt_calc := hasDerivAt_pt_of hM (fun s => (hρ s).1)
      (fun s => ⟨(hder s).2.1, (hder s).2.2.1⟩) τ
    have hpt_eq : -(2 * N (M / ρ τ) * N_share' M (ρ τ) * ρ' τ * t' τ +
        N (M / ρ τ) ^ 2 * t'' τ) = 0 :=
      hpt_calc.unique hpt_d
    have hpr_calc := hasDerivAt_pr_of M (fun s => (hρ s).1)
      (fun s => ⟨(hder s).2.2.1, (hder s).2.2.2⟩) τ
    have hpr_eq : 4 * psi (M / ρ τ) ^ 3 * psi_share' M (ρ τ) * ρ' τ ^ 2 +
        psi (M / ρ τ) ^ 4 * ρ'' τ = -dH_cov_dr M (ρ τ) (pt τ) (pr τ) :=
      hpr_calc.unique hpr_d
    have hGt := (Gamma_t_tr_eq hM (hρ τ).1 (hρ τ).2).1
    have hGtt := Gamma_r_tt_eq hM (hρ τ).1
    have hGrr := (Gamma_r_rr_eq hM (hρ τ).1).1
    constructor
    · rw [hGt]
      have h1 : N (M / ρ τ) ^ 2 * (t'' τ + 2 * (N_share' M (ρ τ) / N (M / ρ τ)) * t' τ * ρ' τ) = 0 := by
        calc N (M / ρ τ) ^ 2 * (t'' τ + 2 * (N_share' M (ρ τ) / N (M / ρ τ)) * t' τ * ρ' τ)
            = 2 * N (M / ρ τ) * N_share' M (ρ τ) * ρ' τ * t' τ + N (M / ρ τ) ^ 2 * t'' τ := by
                field_simp [hN0]; ring
          _ = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hN0)
    · rw [hGtt, hGrr]
      unfold dH_cov_dr pt pr pt_of pr_of at hpr_eq
      have h2 : psi (M / ρ τ) ^ 4 * (ρ'' τ + N (M / ρ τ) * N_share' M (ρ τ) / psi (M / ρ τ) ^ 4 * t' τ ^ 2 +
          2 * psi_share' M (ρ τ) / psi (M / ρ τ) * ρ' τ ^ 2) = 0 := by
        have hsub : -((-(N (M / ρ τ) ^ 2 * t' τ)) ^ 2 * N_share' M (ρ τ) / N (M / ρ τ) ^ 3 -
            2 * (psi (M / ρ τ) ^ 4 * ρ' τ) ^ 2 * psi_share' M (ρ τ) / psi (M / ρ τ) ^ 5) =
            -(N (M / ρ τ) * N_share' M (ρ τ) * t' τ ^ 2) +
              2 * psi (M / ρ τ) ^ 3 * psi_share' M (ρ τ) * ρ' τ ^ 2 := by
          field_simp [hN0, hp0]
          ring
        rw [hsub] at hpr_eq
        calc psi (M / ρ τ) ^ 4 * (ρ'' τ + N (M / ρ τ) * N_share' M (ρ τ) / psi (M / ρ τ) ^ 4 * t' τ ^ 2 +
              2 * psi_share' M (ρ τ) / psi (M / ρ τ) * ρ' τ ^ 2)
            = psi (M / ρ τ) ^ 4 * ρ'' τ + N (M / ρ τ) * N_share' M (ρ τ) * t' τ ^ 2 +
                2 * psi (M / ρ τ) ^ 3 * psi_share' M (ρ τ) * ρ' τ ^ 2 := by
                  field_simp [hp0]
          _ = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 4 hp0)
  · intro hGeo τ
    have hN0 : N (M / ρ τ) ≠ 0 := (N_share_pos hM (hρ τ).1 (hρ τ).2).ne'
    have hp0 : psi (M / ρ τ) ≠ 0 := (psi_share_pos hM (hρ τ).1).ne'
    obtain ⟨ht_geo, hr_geo⟩ := hGeo τ
    rw [(Gamma_t_tr_eq hM (hρ τ).1 (hρ τ).2).1] at ht_geo
    rw [Gamma_r_tt_eq hM (hρ τ).1, (Gamma_r_rr_eq hM (hρ τ).1).1] at hr_geo
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold dH_cov_dpt pt pt_of
      field_simp [hN0]
    · unfold dH_cov_dpr pr pr_of
      field_simp [hp0]
    · have hpt_calc := hasDerivAt_pt_of hM (fun s => (hρ s).1)
        (fun s => ⟨(hder s).2.1, (hder s).2.2.1⟩) τ
      refine hpt_calc.congr_deriv ?_
      have ht''_eq : t'' τ = -(2 * (N_share' M (ρ τ) / N (M / ρ τ)) * t' τ * ρ' τ) := by linarith
      rw [ht''_eq]
      field_simp [hN0]
      ring
    · have hpr_calc := hasDerivAt_pr_of M (fun s => (hρ s).1)
        (fun s => ⟨(hder s).2.2.1, (hder s).2.2.2⟩) τ
      refine hpr_calc.congr_deriv ?_
      have hr''_eq : ρ'' τ = -(N (M / ρ τ) * N_share' M (ρ τ) / psi (M / ρ τ) ^ 4 * t' τ ^ 2) -
          2 * psi_share' M (ρ τ) / psi (M / ρ τ) * ρ' τ ^ 2 := by linarith
      rw [hr''_eq]
      unfold dH_cov_dr pt pr pt_of pr_of
      field_simp [hN0, hp0]
      ring

/-! ## Conservation laws along geodesics of the shares -/

/-- Killing energy `E_K = N(M/ρ)² ṫ` along a trajectory. -/
noncomputable def E_killing_shares (M : ℝ) (ρ t' : ℝ → ℝ) (τ : ℝ) : ℝ :=
  N (M / ρ τ) ^ 2 * t' τ

/-- Metric norm `g_{μν} ẋ^μ ẋ^ν = -N(M/ρ)² ṫ² + ψ(M/ρ)⁴ ρ̇²`. -/
noncomputable def metricNorm_shares (M : ℝ) (ρ t' ρ' : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -(N (M / ρ τ) ^ 2) * t' τ ^ 2 + psi (M / ρ τ) ^ 4 * ρ' τ ^ 2

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ τ, HasDerivAt f 0 τ) (τ τ₀ : ℝ) :
    f τ = f τ₀ := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  rcases le_total τ₀ τ with hle | hle
  · exact constant_of_has_deriv_right_zero hcont.continuousOn
      (fun s _ => (hf s).hasDerivWithinAt) τ ⟨hle, le_rfl⟩
  · exact (constant_of_has_deriv_right_zero hcont.continuousOn
      (fun s _ => (hf s).hasDerivWithinAt) τ₀ ⟨hle, le_rfl⟩).symm

theorem geodesic_conserved_shares {M : ℝ} (hM : 0 ≤ M)
    (ρ ρ' ρ'' t' t'' : ℝ → ℝ)
    (hρ : ∀ τ, 0 < ρ τ ∧ M < 2 * ρ τ)
    (hder : ∀ τ, HasDerivAt t' (t'' τ) τ ∧ HasDerivAt ρ (ρ' τ) τ ∧ HasDerivAt ρ' (ρ'' τ) τ)
    (hgeo_t : ∀ τ, t'' τ + 2 * Gamma_t_tr M (ρ τ) * t' τ * ρ' τ = 0)
    (hgeo_r : ∀ τ, ρ'' τ + Gamma_r_tt M (ρ τ) * t' τ ^ 2 +
      Gamma_r_rr M (ρ τ) * ρ' τ ^ 2 = 0) :
    ∀ τ, HasDerivAt (E_killing_shares M ρ t') 0 τ ∧
      E_killing_shares M ρ t' τ = E_killing_shares M ρ t' 0 ∧
      HasDerivAt (metricNorm_shares M ρ t' ρ') 0 τ ∧
      metricNorm_shares M ρ t' ρ' τ = metricNorm_shares M ρ t' ρ' 0 := by
  have hEK : ∀ τ, HasDerivAt (E_killing_shares M ρ t') 0 τ := fun τ => by
    have hpt := hasDerivAt_pt_of hM (fun s => (hρ s).1)
      (fun s => ⟨(hder s).1, (hder s).2.1⟩) τ
    have hE := hpt.fun_neg.congr_of_eventuallyEq
      (show E_killing_shares M ρ t' =ᶠ[𝓝 τ] _ from
        Filter.Eventually.of_forall fun _ => by unfold pt_of E_killing_shares; ring)
    refine hE.congr_deriv ?_
    have hN0 : N (M / ρ τ) ≠ 0 := (N_share_pos hM (hρ τ).1 (hρ τ).2).ne'
    have hgt := hgeo_t τ
    rw [(Gamma_t_tr_eq hM (hρ τ).1 (hρ τ).2).1] at hgt
    have ht'' : t'' τ = -(2 * (N_share' M (ρ τ) / N (M / ρ τ)) * t' τ * ρ' τ) := by linarith
    rw [ht'']
    field_simp [hN0]
    ring
  have hMN : ∀ τ, HasDerivAt (metricNorm_shares M ρ t' ρ') 0 τ := fun τ => by
    have hN := (hasDerivAt_N_share hM (hρ τ).1).comp τ (hder τ).2.1
    have hp := (hasDerivAt_psi_share M (hρ τ).1.ne').comp τ (hder τ).2.1
    have hsum := (((hN.fun_pow 2).fun_neg).fun_mul ((hder τ).1.fun_pow 2)).fun_add
      ((hp.fun_pow 4).fun_mul ((hder τ).2.2.fun_pow 2))
    have hsum' := hsum.congr_of_eventuallyEq
      (show metricNorm_shares M ρ t' ρ' =ᶠ[𝓝 τ] _ from Filter.Eventually.of_forall fun _ => rfl)
    refine hsum'.congr_deriv ?_
    have hN0 : N (M / ρ τ) ≠ 0 := (N_share_pos hM (hρ τ).1 (hρ τ).2).ne'
    have hp0 : psi (M / ρ τ) ≠ 0 := (psi_share_pos hM (hρ τ).1).ne'
    have hgt := hgeo_t τ
    have hgr := hgeo_r τ
    rw [(Gamma_t_tr_eq hM (hρ τ).1 (hρ τ).2).1] at hgt
    rw [Gamma_r_tt_eq hM (hρ τ).1, (Gamma_r_rr_eq hM (hρ τ).1).1] at hgr
    have ht'' : t'' τ = -(2 * (N_share' M (ρ τ) / N (M / ρ τ)) * t' τ * ρ' τ) := by linarith
    have hr'' : ρ'' τ = -(N (M / ρ τ) * N_share' M (ρ τ) / psi (M / ρ τ) ^ 4 * t' τ ^ 2) -
        2 * psi_share' M (ρ τ) / psi (M / ρ τ) * ρ' τ ^ 2 := by linarith
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ht'', hr'']
    field_simp [hN0, hp0]
    ring
  intro τ
  exact ⟨hEK τ, const_of_hasDerivAt_zero hEK τ 0, hMN τ, const_of_hasDerivAt_zero hMN τ 0⟩

/-! ## Relativistic ray / dispersion Hamiltonian `H_ray` ↔ Geodesic ODE -/

/-- Relativistic dispersion Hamiltonian `H_ray = N(M/r) √(m² + p_ρ² / ψ(M/r)⁴)`
(matches `Targets.GeodesicEquation.H_geo (N (M/·)) (psi (M/·)²)`). -/
noncomputable def H_ray (M m r pr : ℝ) : ℝ :=
  N (M / r) * Real.sqrt (m ^ 2 + pr ^ 2 / psi (M / r) ^ 4)

/-- `∂H_ray/∂p_ρ = N(M/r) (p_ρ / ψ(M/r)⁴) / √(m² + p_ρ² / ψ(M/r)⁴)`. -/
noncomputable def dH_ray_dpr (M m r pr : ℝ) : ℝ :=
  N (M / r) * (pr / psi (M / r) ^ 4) / Real.sqrt (m ^ 2 + pr ^ 2 / psi (M / r) ^ 4)

/-- `∂H_ray/∂ρ = N'(M/r) √(...) - N(M/r) (2 p_ρ² ψ'(M/r) / ψ(M/r)⁵) / √(...)`. -/
noncomputable def dH_ray_dr (M m r pr : ℝ) : ℝ :=
  N_share' M r * Real.sqrt (m ^ 2 + pr ^ 2 / psi (M / r) ^ 4) -
    N (M / r) * (2 * pr ^ 2 * psi_share' M r / psi (M / r) ^ 5) /
      Real.sqrt (m ^ 2 + pr ^ 2 / psi (M / r) ^ 4)

lemma hasDerivAt_H_ray_pr {M m r pr : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hsq : 0 < m ^ 2 + pr ^ 2 / psi (M / r) ^ 4) :
    HasDerivAt (fun q => H_ray M m r q) (dH_ray_dpr M m r pr) pr := by
  have hp0 : psi (M / r) ≠ 0 := (psi_share_pos hM hr).ne'
  have hs0 : 0 < Real.sqrt (m ^ 2 + pr ^ 2 / psi (M / r) ^ 4) := Real.sqrt_pos.mpr hsq
  have hq : HasDerivAt (fun q : ℝ => m ^ 2 + q ^ 2 / psi (M / r) ^ 4)
      ((2 * pr) / psi (M / r) ^ 4) pr := by
    have hsqd : HasDerivAt (fun q : ℝ => q ^ 2) (2 * pr) pr := by
      simpa using hasDerivAt_pow 2 pr
    exact (hsqd.div_const (psi (M / r) ^ 4)).const_add (m ^ 2)
  have hmul := (hq.sqrt hsq.ne').const_mul (N (M / r))
  have e : (fun q => N (M / r) * Real.sqrt (m ^ 2 + q ^ 2 / psi (M / r) ^ 4)) =
      fun q => H_ray M m r q := rfl
  rw [e] at hmul
  refine hmul.congr_deriv ?_
  unfold dH_ray_dpr
  field_simp [hp0, hs0.ne']

lemma hasDerivAt_H_ray_r {M m r pr : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hsq : 0 < m ^ 2 + pr ^ 2 / psi (M / r) ^ 4) :
    HasDerivAt (fun s => H_ray M m s pr) (dH_ray_dr M m r pr) r := by
  have hp0 : psi (M / r) ≠ 0 := (psi_share_pos hM hr).ne'
  have hs0 : 0 < Real.sqrt (m ^ 2 + pr ^ 2 / psi (M / r) ^ 4) := Real.sqrt_pos.mpr hsq
  have hp4 : HasDerivAt (fun s : ℝ => psi (M / s) ^ 4) (4 * psi (M / r) ^ 3 * psi_share' M r) r := by
    have := (hasDerivAt_psi_share M hr.ne').pow 4
    refine this.congr_deriv ?_
    ring
  have hdiv : HasDerivAt (fun s : ℝ => pr ^ 2 / psi (M / s) ^ 4)
      ((0 * psi (M / r) ^ 4 - pr ^ 2 * (4 * psi (M / r) ^ 3 * psi_share' M r)) / (psi (M / r) ^ 4) ^ 2) r :=
    (hasDerivAt_const r (pr ^ 2)).div hp4 (pow_ne_zero 4 hp0)
  have harg := hdiv.const_add (m ^ 2)
  have hmul := (hasDerivAt_N_share hM hr).fun_mul (harg.sqrt hsq.ne')
  have e : (fun s => N (M / s) * Real.sqrt (m ^ 2 + pr ^ 2 / psi (M / s) ^ 4)) =
      fun s => H_ray M m s pr := rfl
  rw [e] at hmul
  refine hmul.congr_deriv ?_
  unfold dH_ray_dr
  field_simp [hp0, hs0.ne']
  ring

/-- **Both-ways equivalence between Hamilton's equations for `H_ray` and the geodesic ODEs**
for timelike (`m > 0`) and null (`m = 0`) trajectories with affine parameter `α > 0`, `ṫ > 0`,
and metric norm `-(m/α)²`. -/
theorem ray_hamilton_iff_geodesic {M m α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (ρ ρ' ρ'' t t' t'' : ℝ → ℝ)
    (hρ : ∀ τ, 0 < ρ τ ∧ M < 2 * ρ τ)
    (hder : ∀ τ, HasDerivAt t (t' τ) τ ∧ HasDerivAt t' (t'' τ) τ ∧
      HasDerivAt ρ (ρ' τ) τ ∧ HasDerivAt ρ' (ρ'' τ) τ)
    (ht_pos : ∀ τ, 0 < t' τ)
    (hnorm : ∀ τ, metricNorm_shares M ρ t' ρ' τ = -(m / α) ^ 2) :
    let pr : ℝ → ℝ := fun τ => α * psi (M / ρ τ) ^ 4 * ρ' τ
    (∀ τ, 0 < m ^ 2 + pr τ ^ 2 / psi (M / ρ τ) ^ 4 ∧
      t' τ = H_ray M m (ρ τ) (pr τ) / (α * N (M / ρ τ) ^ 2) ∧
      ρ' τ = dH_ray_dpr M m (ρ τ) (pr τ) * t' τ ∧
      HasDerivAt pr (-dH_ray_dr M m (ρ τ) (pr τ) * t' τ) τ) ↔
    (∀ τ, t'' τ + 2 * Gamma_t_tr M (ρ τ) * t' τ * ρ' τ = 0 ∧
      ρ'' τ + Gamma_r_tt M (ρ τ) * t' τ ^ 2 + Gamma_r_rr M (ρ τ) * ρ' τ ^ 2 = 0) := by
  intro pr
  have hpr_der : ∀ τ, HasDerivAt pr
      (α * (4 * psi (M / ρ τ) ^ 3 * psi_share' M (ρ τ) * ρ' τ ^ 2 +
        psi (M / ρ τ) ^ 4 * ρ'' τ)) τ := fun τ => by
    have hc := (hasDerivAt_pr_of M (fun s => (hρ s).1)
      (fun s => ⟨(hder s).2.2.1, (hder s).2.2.2⟩) τ).const_mul α
    have e : (fun s => α * pr_of M ρ ρ' s) = pr := by
      funext s; unfold pr_of; dsimp only [pr]; ring
    rw [e] at hc
    exact hc
  have harg_eq : ∀ τ, m ^ 2 + pr τ ^ 2 / psi (M / ρ τ) ^ 4 =
      (α * N (M / ρ τ) * t' τ) ^ 2 := fun τ => by
    have hp0 : psi (M / ρ τ) ≠ 0 := (psi_share_pos hM (hρ τ).1).ne'
    have hn := hnorm τ
    unfold metricNorm_shares at hn
    dsimp only [pr]
    have h1 : (α * psi (M / ρ τ) ^ 4 * ρ' τ) ^ 2 / psi (M / ρ τ) ^ 4 =
        α ^ 2 * (psi (M / ρ τ) ^ 4 * ρ' τ ^ 2) := by
      field_simp [hp0]
    have h2 : psi (M / ρ τ) ^ 4 * ρ' τ ^ 2 = N (M / ρ τ) ^ 2 * t' τ ^ 2 - (m / α) ^ 2 := by
      linarith
    rw [h1, h2]
    field_simp [hα.ne']
    ring
  have hsq_pos : ∀ τ, 0 < m ^ 2 + pr τ ^ 2 / psi (M / ρ τ) ^ 4 := fun τ => by
    rw [harg_eq τ]
    have haNt : 0 < α * N (M / ρ τ) * t' τ :=
      mul_pos (mul_pos hα (N_share_pos hM (hρ τ).1 (hρ τ).2)) (ht_pos τ)
    exact sq_pos_of_pos haNt
  have hrt_eq : ∀ τ, Real.sqrt (m ^ 2 + pr τ ^ 2 / psi (M / ρ τ) ^ 4) =
      α * N (M / ρ τ) * t' τ := fun τ => by
    have haNt : 0 < α * N (M / ρ τ) * t' τ :=
      mul_pos (mul_pos hα (N_share_pos hM (hρ τ).1 (hρ τ).2)) (ht_pos τ)
    rw [harg_eq τ, Real.sqrt_sq haNt.le]
  constructor
  · intro hHam τ
    have hN0 : N (M / ρ τ) ≠ 0 := (N_share_pos hM (hρ τ).1 (hρ τ).2).ne'
    have hp0 : psi (M / ρ τ) ≠ 0 := (psi_share_pos hM (hρ τ).1).ne'
    have hpr_ham := (hHam τ).2.2.2
    have hpr_eq : α * (4 * psi (M / ρ τ) ^ 3 * psi_share' M (ρ τ) * ρ' τ ^ 2 +
        psi (M / ρ τ) ^ 4 * ρ'' τ) = -dH_ray_dr M m (ρ τ) (pr τ) * t' τ :=
      (hpr_der τ).unique hpr_ham
    have hr_geo : ρ'' τ + Gamma_r_tt M (ρ τ) * t' τ ^ 2 +
        Gamma_r_rr M (ρ τ) * ρ' τ ^ 2 = 0 := by
      rw [Gamma_r_tt_eq hM (hρ τ).1, (Gamma_r_rr_eq hM (hρ τ).1).1]
      unfold dH_ray_dr at hpr_eq
      rw [hrt_eq τ] at hpr_eq
      dsimp only [pr] at hpr_eq
      have hsub : -(N_share' M (ρ τ) * (α * N (M / ρ τ) * t' τ) -
          N (M / ρ τ) * (2 * (α * psi (M / ρ τ) ^ 4 * ρ' τ) ^ 2 * psi_share' M (ρ τ) /
            psi (M / ρ τ) ^ 5) / (α * N (M / ρ τ) * t' τ)) * t' τ =
          -(α * N (M / ρ τ) * N_share' M (ρ τ) * t' τ ^ 2) +
            2 * α * psi (M / ρ τ) ^ 3 * psi_share' M (ρ τ) * ρ' τ ^ 2 := by
        field_simp [hN0, hp0, hα.ne', (ht_pos τ).ne']
        ring
      rw [hsub] at hpr_eq
      have hmul : α * psi (M / ρ τ) ^ 4 * (ρ'' τ +
          N (M / ρ τ) * N_share' M (ρ τ) / psi (M / ρ τ) ^ 4 * t' τ ^ 2 +
          2 * psi_share' M (ρ τ) / psi (M / ρ τ) * ρ' τ ^ 2) = 0 := by
        calc α * psi (M / ρ τ) ^ 4 * (ρ'' τ +
            N (M / ρ τ) * N_share' M (ρ τ) / psi (M / ρ τ) ^ 4 * t' τ ^ 2 +
            2 * psi_share' M (ρ τ) / psi (M / ρ τ) * ρ' τ ^ 2)
            = α * (4 * psi (M / ρ τ) ^ 3 * psi_share' M (ρ τ) * ρ' τ ^ 2 +
                psi (M / ρ τ) ^ 4 * ρ'' τ) -
              (-(α * N (M / ρ τ) * N_share' M (ρ τ) * t' τ ^ 2) +
                2 * α * psi (M / ρ τ) ^ 3 * psi_share' M (ρ τ) * ρ' τ ^ 2) := by
                  field_simp [hp0]; ring
          _ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hα.ne' (pow_ne_zero 4 hp0))
    -- From constant metricNorm_shares and hr_geo, derive ht_geo!
    have hMN_zero : HasDerivAt (metricNorm_shares M ρ t' ρ') 0 τ := by
      have hconst : metricNorm_shares M ρ t' ρ' = fun _ => -(m / α) ^ 2 :=
        funext hnorm
      rw [hconst]
      exact hasDerivAt_const τ (-(m / α) ^ 2)
    have hN := (hasDerivAt_N_share hM (hρ τ).1).comp τ (hder τ).2.2.1
    have hp := (hasDerivAt_psi_share M (hρ τ).1.ne').comp τ (hder τ).2.2.1
    have hMN_calc := ((((hN.fun_pow 2).fun_neg).fun_mul ((hder τ).2.1.fun_pow 2)).fun_add
      ((hp.fun_pow 4).fun_mul ((hder τ).2.2.2.fun_pow 2))).congr_of_eventuallyEq
      (show metricNorm_shares M ρ t' ρ' =ᶠ[𝓝 τ] _ from Filter.Eventually.of_forall fun _ => rfl)
    have hMN_eq : -(2 * N (M / ρ τ) ^ (2 - 1) * (N_share' M (ρ τ) * ρ' τ)) * t' τ ^ 2 +
        -(N (M / ρ τ) ^ 2) * (2 * t' τ ^ (2 - 1) * t'' τ) +
        (4 * psi (M / ρ τ) ^ (4 - 1) * (psi_share' M (ρ τ) * ρ' τ) * ρ' τ ^ 2 +
          psi (M / ρ τ) ^ 4 * (2 * ρ' τ ^ (2 - 1) * ρ'' τ)) = 0 := by
      have h := hMN_calc.unique hMN_zero
      simpa only [Function.comp_apply, Nat.cast_ofNat] using h
    have hr_geo' := hr_geo
    rw [Gamma_r_tt_eq hM (hρ τ).1, (Gamma_r_rr_eq hM (hρ τ).1).1] at hr_geo'
    have hr''_eq : ρ'' τ = -(N (M / ρ τ) * N_share' M (ρ τ) / psi (M / ρ τ) ^ 4 * t' τ ^ 2) -
        2 * psi_share' M (ρ τ) / psi (M / ρ τ) * ρ' τ ^ 2 := by linarith
    simp only [Nat.add_one_sub_one, pow_one] at hMN_eq
    rw [hr''_eq] at hMN_eq
    have ht_geo : t'' τ + 2 * Gamma_t_tr M (ρ τ) * t' τ * ρ' τ = 0 := by
      rw [(Gamma_t_tr_eq hM (hρ τ).1 (hρ τ).2).1]
      have hmul : -(2 * N (M / ρ τ) ^ 2 * t' τ) *
          (t'' τ + 2 * (N_share' M (ρ τ) / N (M / ρ τ)) * t' τ * ρ' τ) = 0 := by
        calc -(2 * N (M / ρ τ) ^ 2 * t' τ) *
              (t'' τ + 2 * (N_share' M (ρ τ) / N (M / ρ τ)) * t' τ * ρ' τ)
            = -(2 * N (M / ρ τ) * (N_share' M (ρ τ) * ρ' τ)) * t' τ ^ 2 +
              -(N (M / ρ τ) ^ 2) * (2 * t' τ * t'' τ) +
              (4 * psi (M / ρ τ) ^ 3 * (psi_share' M (ρ τ) * ρ' τ) * ρ' τ ^ 2 +
                psi (M / ρ τ) ^ 4 * (2 * ρ' τ *
                  (-(N (M / ρ τ) * N_share' M (ρ τ) / psi (M / ρ τ) ^ 4 * t' τ ^ 2) -
                    2 * psi_share' M (ρ τ) / psi (M / ρ τ) * ρ' τ ^ 2))) := by
                  field_simp [hN0, hp0]; ring
          _ = 0 := hMN_eq
      have hne : -(2 * N (M / ρ τ) ^ 2 * t' τ) ≠ 0 := by
        have : 0 < 2 * N (M / ρ τ) ^ 2 * t' τ :=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (N_share_pos hM (hρ τ).1 (hρ τ).2))) (ht_pos τ)
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hne
    exact ⟨ht_geo, hr_geo⟩
  · intro hGeo τ
    have hN0 : N (M / ρ τ) ≠ 0 := (N_share_pos hM (hρ τ).1 (hρ τ).2).ne'
    have hp0 : psi (M / ρ τ) ≠ 0 := (psi_share_pos hM (hρ τ).1).ne'
    obtain ⟨_, hr_geo⟩ := hGeo τ
    rw [Gamma_r_tt_eq hM (hρ τ).1, (Gamma_r_rr_eq hM (hρ τ).1).1] at hr_geo
    refine ⟨hsq_pos τ, ?_, ?_, ?_⟩
    · unfold H_ray
      rw [hrt_eq τ]
      field_simp [hN0, hα.ne']
    · unfold dH_ray_dpr
      rw [hrt_eq τ]
      dsimp only [pr]
      field_simp [hN0, hp0, hα.ne', (ht_pos τ).ne']
    · refine (hpr_der τ).congr_deriv ?_
      have hr''_eq : ρ'' τ = -(N (M / ρ τ) * N_share' M (ρ τ) / psi (M / ρ τ) ^ 4 * t' τ ^ 2) -
          2 * psi_share' M (ρ τ) / psi (M / ρ τ) * ρ' τ ^ 2 := by linarith
      rw [hr''_eq]
      unfold dH_ray_dr
      rw [hrt_eq τ]
      dsimp only [pr]
      field_simp [hN0, hp0, hα.ne', (ht_pos τ).ne']
      ring

/-! ## Collecting theorem -/

/-- **The geodesic equation from the tower's shares (`CRY-076`).**
For the static isotropic 1+1 metric `g = diag(-N(M/ρ)², ψ(M/ρ)⁴)` built from `TR.N` and `TR.psi`
at `U = M/ρ` (`M ≥ 0`, `0 < ρ`, `M < 2ρ`):
1. The Christoffel symbols computed from `g_{tt} = -N(M/ρ)²` and `g_{ρρ} = ψ(M/ρ)⁴` satisfy
   `Γ^t_{tρ} = N'/N = 4M/(4ρ² - M²)`, `Γ^ρ_{tt} = N N'/ψ⁴`, and `Γ^ρ_{ρρ} = 2ψ'/ψ = -2M/(ρ(2ρ + M))`.
2. Partial derivatives of the covariant Hamiltonian `H_cov = ½(-p_t²/N(M/ρ)² + p_ρ²/ψ(M/ρ)⁴)`
   match `dH_cov_dpt`, `dH_cov_dpr`, `dH_cov_dr`.
3. For every `C²` trajectory `(t, ρ)` outside the horizon with `p_t = -N(M/ρ)² ṫ` and
   `p_ρ = ψ(M/ρ)⁴ ρ̇`, Hamilton's equations for `H_cov` hold IF AND ONLY IF the geodesic ODEs hold.
4. Every solution of the geodesic ODE conserves the Killing energy `N(M/ρ)² ṫ` and the metric norm
   `-N(M/ρ)² ṫ² + ψ(M/ρ)⁴ ρ̇²`.
5. For any `m ≥ 0`, `α > 0`, `ṫ > 0` with constant norm `-(m/α)²`, Hamilton's equations for
   `H_ray = N(M/ρ) √(m² + p_ρ²/ψ(M/ρ)⁴)` hold IF AND ONLY IF the geodesic ODEs hold. -/
theorem geodesic_from_the_shares (M : ℝ) (hM : 0 ≤ M)
    (ρ ρ' ρ'' t t' t'' : ℝ → ℝ)
    (hρ : ∀ τ, 0 < ρ τ ∧ M < 2 * ρ τ)
    (hder : ∀ τ, HasDerivAt t (t' τ) τ ∧ HasDerivAt t' (t'' τ) τ ∧
      HasDerivAt ρ (ρ' τ) τ ∧ HasDerivAt ρ' (ρ'' τ) τ) :
    (∀ r : ℝ, 0 < r → M < 2 * r →
      HasDerivAt (fun s => N (M / s)) (N_share' M r) r ∧
      HasDerivAt (fun s => psi (M / s)) (psi_share' M r) r ∧
      Gamma_t_tr M r = N_share' M r / N (M / r) ∧
      Gamma_t_tr M r = 4 * M / (4 * r ^ 2 - M ^ 2) ∧
      Gamma_r_tt M r = N (M / r) * N_share' M r / psi (M / r) ^ 4 ∧
      Gamma_r_rr M r = 2 * psi_share' M r / psi (M / r) ∧
      Gamma_r_rr M r = -(2 * M / (r * (2 * r + M)))) ∧
    (∀ r pt pr : ℝ, 0 < r → M < 2 * r →
      HasDerivAt (fun q => H_cov M r q pr) (dH_cov_dpt M r pt) pt ∧
      HasDerivAt (fun q => H_cov M r pt q) (dH_cov_dpr M r pr) pr ∧
      HasDerivAt (fun s => H_cov M s pt pr) (dH_cov_dr M r pt pr) r) ∧
    (let pt := pt_of M ρ t'
     let pr := pr_of M ρ ρ'
     (∀ τ, t' τ = dH_cov_dpt M (ρ τ) (pt τ) ∧
       ρ' τ = dH_cov_dpr M (ρ τ) (pr τ) ∧
       HasDerivAt pt 0 τ ∧
       HasDerivAt pr (-dH_cov_dr M (ρ τ) (pt τ) (pr τ)) τ) ↔
     (∀ τ, t'' τ + 2 * Gamma_t_tr M (ρ τ) * t' τ * ρ' τ = 0 ∧
       ρ'' τ + Gamma_r_tt M (ρ τ) * t' τ ^ 2 + Gamma_r_rr M (ρ τ) * ρ' τ ^ 2 = 0)) ∧
    ((∀ τ, t'' τ + 2 * Gamma_t_tr M (ρ τ) * t' τ * ρ' τ = 0 ∧
        ρ'' τ + Gamma_r_tt M (ρ τ) * t' τ ^ 2 + Gamma_r_rr M (ρ τ) * ρ' τ ^ 2 = 0) →
      ∀ τ, HasDerivAt (E_killing_shares M ρ t') 0 τ ∧
        E_killing_shares M ρ t' τ = E_killing_shares M ρ t' 0 ∧
        HasDerivAt (metricNorm_shares M ρ t' ρ') 0 τ ∧
        metricNorm_shares M ρ t' ρ' τ = metricNorm_shares M ρ t' ρ' 0) ∧
    (∀ m α : ℝ, 0 < α → (∀ τ, 0 < t' τ) →
      (∀ τ, metricNorm_shares M ρ t' ρ' τ = -(m / α) ^ 2) →
      let pr : ℝ → ℝ := fun τ => α * psi (M / ρ τ) ^ 4 * ρ' τ
      (∀ τ, 0 < m ^ 2 + pr τ ^ 2 / psi (M / ρ τ) ^ 4 ∧
        t' τ = H_ray M m (ρ τ) (pr τ) / (α * N (M / ρ τ) ^ 2) ∧
        ρ' τ = dH_ray_dpr M m (ρ τ) (pr τ) * t' τ ∧
        HasDerivAt pr (-dH_ray_dr M m (ρ τ) (pr τ) * t' τ) τ) ↔
      (∀ τ, t'' τ + 2 * Gamma_t_tr M (ρ τ) * t' τ * ρ' τ = 0 ∧
        ρ'' τ + Gamma_r_tt M (ρ τ) * t' τ ^ 2 + Gamma_r_rr M (ρ τ) * ρ' τ ^ 2 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr hMr
    have hGt := Gamma_t_tr_eq hM hr hMr
    have hGrr := Gamma_r_rr_eq hM hr
    exact ⟨hasDerivAt_N_share hM hr, hasDerivAt_psi_share M hr.ne',
      hGt.1, hGt.2, Gamma_r_tt_eq hM hr, hGrr.1, hGrr.2⟩
  · intro r pt pr hr hMr
    exact ⟨hasDerivAt_H_cov_pt M r pt pr, hasDerivAt_H_cov_pr M r pt pr,
      hasDerivAt_H_cov_r hM hr hMr pt pr⟩
  · exact covariant_hamilton_iff_geodesic hM ρ ρ' ρ'' t t' t'' hρ hder
  · intro hGeo
    exact geodesic_conserved_shares hM ρ ρ' ρ'' t' t'' hρ
      (fun τ => ⟨(hder τ).2.1, (hder τ).2.2.1, (hder τ).2.2.2⟩)
      (fun τ => (hGeo τ).1) (fun τ => (hGeo τ).2)
  · intro m α hα ht_pos hnorm
    exact ray_hamilton_iff_geodesic hM hα ρ ρ' ρ'' t t' t'' hρ hder ht_pos hnorm

#print axioms geodesic_from_the_shares

end Physics.Gravity.GeodesicFromTheShares
