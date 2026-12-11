import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.GravityTests
import TopDown.Statics.Light.LightBending
import Mixed.Gravity.GravityPremisesOnTheTower
import Physics.Gravity.PerihelionFromTheShares

/-!
# Light bending from the actual ray of index `n = 1/C = ψ²/N`

**Records:** CRY-815
**Shows:**
- For the model's optical index `n chain M r = 1 / C (M / r) = ψ(M / r)² / N(M / r)` built from `TwoRulesGiveSchwarzschild.C`, `N`, `psi` (`U = M / r`, `M > 0`, outside the horizon `M / 2 < r`):
- **Index, Fermat ray equation, model ray Hamiltonian, and null geodesic (`n chain eq`, `fermat_angular_momentum_conserved`, `fermat_polar_first_integral`, `polar_fermat_binet_first_integral`, `null_ray_binet_first_integral`, `light_hamiltonian_of_fermat_ray`):**
- `n chain M r = ψ(M/r)² / N(M/r) = (2r + M)³ / (4 r² (2r - M))`, with `n chain M r ≥ 1` and `n chain M r → 1` as `r → ∞`.
- Any `C²` ray `(X, Y)` solving the 2D Eikonal/Fermat ray ODE `d/dσ (n ẋ) = ∇n` with unit Euclidean speed `|ẋ| = 1` (`IsFermatRay M X Y σ`) conserves the optical angular momentum `n(r) (X Y' - Y X') = b`, satisfies Bouguer's law `n(ρ) ρ² φ' = b`, and obeys the exact null Binet first integral `(du/dφ)² = 2M u³ - u² +.
- Any `C¹` null geodesic of the model's metric `Is chain Null Ray M 1 b t ρ φ τ` obeys the same exact Binet first integral `(du/dφ)² = 2M u³ - u² + 1/b²`.
**Does not show:**
- Derivation of the two working rules (`N = α/ω`, `ψ = 2ω`), the harmonic share profile `U = M / ρ`, or that physical light on the discrete net follows `n = 1/C` / `GP.chain H` (taken from `TwoRulesGiveSchwarzschild` and `Gravity Premises On The chain`).
- Ray trajectories plunging into the photon sphere (`b² ≤ 27 M²`).
- `hM : 0 < M` (positive source mass in units `G = c = 1`).
- `hb_pos : 0 < b` and `hb : 27 * M ^ 2 < b ^ 2` (impact parameter outside the photon sphere `3√3 M`).
**Rests on:** ClockAndRulerRules, HarmonicShares, RadialHarmonicExcess, RaySpeedRule
-/

namespace Mixed.Gravity.LightBendingFromTheRay

open Real Filter Topology Set MeasureTheory
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.GravityTests
open TopDown.Statics.Light.LightBending
open Mixed.Gravity.GravityPremisesOnTheTower
open Physics.Gravity.PerihelionFromTheShares

noncomputable section

/-! ## 1. Optical index `n = 1/C = ψ²/N`, radial derivatives, and `towerH` -/

/-- Optical refractive index of the tower's two rules: `n = 1 / C(M/r)`. -/
def n_tower (M r : ℝ) : ℝ := 1 / C (M / r)

/-- Radial derivative of `n_tower M`: `-(M (4r - M) (2r + M)²) / (2 r³ (2r - M)²)`. -/
def n_tower' (M r : ℝ) : ℝ :=
  -(M * (4 * r - M) * (2 * r + M) ^ 2) / (2 * r ^ 3 * (2 * r - M) ^ 2)

/-- Radial derivative of `r ↦ C (M / r)`: `8 M r (4r - M) / (2r + M)⁴`. -/
def C_share' (M r : ℝ) : ℝ :=
  8 * M * r * (4 * r - M) / (2 * r + M) ^ 4

lemma n_tower_eq_psi_sq_div_N {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hhor : M < 2 * r) :
    n_tower M r = psi (M / r) ^ 2 / N (M / r) := by
  have hU_lb : -2 < M / r := by
    have : 0 ≤ M / r := by positivity
    linarith
  have hU_ub : M / r < 2 := (div_lt_iff₀ hr).2 hhor
  unfold n_tower
  rw [C_eq_N_div hU_lb hU_ub, one_div_div]

lemma n_tower_eq_rational {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hhor : M < 2 * r) :
    n_tower M r = (2 * r + M) ^ 3 / (4 * r ^ 2 * (2 * r - M)) := by
  rw [n_tower_eq_psi_sq_div_N hM hr hhor]
  have hU_lb : -2 < M / r := by
    have : 0 ≤ M / r := by positivity
    linarith
  rw [N_isotropic M r hU_lb, psi_isotropic]
  have h1 : 2 * r - M ≠ 0 := by linarith
  have h2 : 2 * r + M ≠ 0 := by positivity
  field_simp [hr.ne', h1, h2]
  ring

lemma n_tower_ge_one {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hhor : M < 2 * r) :
    1 ≤ n_tower M r := by
  rw [n_tower_eq_rational hM hr hhor, one_le_div (by nlinarith [sq_pos_of_pos hr])]
  have : 0 ≤ r ^ 2 := sq_nonneg r
  nlinarith [sq_nonneg M]

lemma n_tower_pos {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hhor : M < 2 * r) :
    0 < n_tower M r :=
  lt_of_lt_of_le zero_lt_one (n_tower_ge_one hM hr hhor)

lemma C_share_pos {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hhor : M < 2 * r) :
    0 < C (M / r) := by
  have hU_lb : -2 < M / r := by
    have : 0 ≤ M / r := by positivity
    linarith
  have hU_ub : M / r < 2 := (div_lt_iff₀ hr).2 hhor
  rw [C_eq_N_div hU_lb hU_ub]
  exact div_pos (N_share_pos hM hr hhor) (sq_pos_of_pos (psi_share_pos hM hr))

lemma n_tower_mul_C {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hhor : M < 2 * r) :
    n_tower M r * C (M / r) = 1 := by
  unfold n_tower
  exact one_div_mul_cancel (C_share_pos hM hr hhor).ne'

lemma n_tower_hasDerivAt {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hhor : M < 2 * r) :
    HasDerivAt (n_tower M) (n_tower' M r) r := by
  have h1 : HasDerivAt (fun s : ℝ => (2 * s + M) ^ 3) (3 * (2 * r + M) ^ 2 * 2) r := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * s + M) 2 r := by
      simpa using ((hasDerivAt_id' r).const_mul 2).add_const M
    exact (hlin.pow 3).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => 4 * s ^ 2 * (2 * s - M))
      (8 * r * (2 * r - M) + 4 * r ^ 2 * 2) r := by
    have ha : HasDerivAt (fun s : ℝ => 4 * s ^ 2) (8 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul 4).congr_deriv (by ring)
    have hb : HasDerivAt (fun s : ℝ => 2 * s - M) 2 r := by
      simpa using ((hasDerivAt_id' r).const_mul 2).sub_const M
    exact (ha.mul hb).congr_deriv (by ring)
  have hden_ne : 4 * r ^ 2 * (2 * r - M) ≠ 0 := by nlinarith [sq_pos_of_pos hr]
  have hquot := h1.div h2 hden_ne
  have hev : n_tower M =ᶠ[𝓝 r] fun s : ℝ => (2 * s + M) ^ 3 / (4 * s ^ 2 * (2 * s - M)) := by
    have hopen : IsOpen {s : ℝ | M / 2 < s} := isOpen_Ioi
    have hmem : r ∈ {s : ℝ | M / 2 < s} := by show M / 2 < r; linarith
    filter_upwards [hopen.mem_nhds hmem] with s hs
    have hs0 : 0 < s := by linarith
    have hs_hor : M < 2 * s := by linarith
    exact n_tower_eq_rational hM hs0 hs_hor
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold n_tower'
  have h2rm : 2 * r - M ≠ 0 := by linarith
  field_simp [hr.ne', h2rm]
  ring

lemma C_share_hasDerivAt {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hhor : M < 2 * r) :
    HasDerivAt (fun s => C (M / s)) (C_share' M r) r := by
  have hn := n_tower_hasDerivAt hM hr hhor
  have hnpos : n_tower M r ≠ 0 := (n_tower_pos hM hr hhor).ne'
  have hdiv := (hasDerivAt_const r (1 : ℝ)).div hn hnpos
  have hev : (fun s => C (M / s)) =ᶠ[𝓝 r] (fun s => 1 / n_tower M s) := by
    have hopen : IsOpen {s : ℝ | M / 2 < s} := isOpen_Ioi
    have hmem : r ∈ {s : ℝ | M / 2 < s} := by show M / 2 < r; linarith
    filter_upwards [hopen.mem_nhds hmem] with s hs
    unfold n_tower
    rw [one_div_one_div]
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [n_tower_eq_rational hM hr hhor]
  unfold n_tower' C_share'
  have h2rm : 2 * r - M ≠ 0 := by linarith
  have h2rp : 2 * r + M ≠ 0 := by positivity
  field_simp [hr.ne', h2rm, h2rp]
  ring

lemma C_share'_eq_neg_n_tower' {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hhor : M < 2 * r) :
    C_share' M r = -(n_tower' M r / n_tower M r ^ 2) := by
  rw [n_tower_eq_rational hM hr hhor]
  unfold n_tower' C_share'
  have h2rm : 2 * r - M ≠ 0 := by linarith
  have h2rp : 2 * r + M ≠ 0 := by positivity
  rw [div_pow, mul_pow, mul_pow, ← pow_mul]
  field_simp [hr.ne', h2rm, h2rp]
  rw [mul_div_cancel_right₀ _ (by linarith : r * 2 - M ≠ 0)]
  ring

lemma n_tower_tendsto_one (M : ℝ) (hM : 0 ≤ M) :
    Tendsto (n_tower M) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => (2 + M / r) ^ 3 / (4 * (2 - M / r))) atTop
      (𝓝 ((2 + 0) ^ 3 / (4 * (2 - 0)))) := by
    have hm : Tendsto (fun r : ℝ => M / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine (((tendsto_const_nhds.add hm).pow 3).div
      ((tendsto_const_nhds.sub hm).const_mul 4) (by norm_num))
  have hlim : (2 + (0 : ℝ)) ^ 3 / (4 * (2 - 0)) = 1 := by norm_num
  rw [hlim] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (max M 1)] with r hr
  have hr0 : 0 < r := by linarith [le_max_right M 1]
  have hhor : M < 2 * r := by linarith [le_max_left M 1]
  rw [n_tower_eq_rational hM hr0 hhor]
  have h2rm : 2 * r - M ≠ 0 := by linarith
  field_simp [hr0.ne', h2rm]

lemma towerH_light_eq {M X Y P Q : ℝ} (hM : 0 ≤ M) (hr : 0 < rad X Y) (hhor : M < 2 * rad X Y) :
    towerH (Erel 0) M X Y P Q = C (M / rad X Y) * rad P Q := by
  unfold towerH Erel
  have hψpos : 0 < psi (M / rad X Y) := psi_share_pos hM hr
  have hrad_nonneg : 0 ≤ rad P Q := Real.sqrt_nonneg _
  have hdiv_nonneg : 0 ≤ rad P Q / psi (M / rad X Y) ^ 2 := by positivity
  rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq hdiv_nonneg]
  have hU_lb : -2 < M / rad X Y := by
    have : 0 ≤ M / rad X Y := by positivity
    linarith
  have hU_ub : M / rad X Y < 2 := (div_lt_iff₀ hr).2 hhor
  rw [C_eq_N_div hU_lb hU_ub]
  ring

lemma towerH_light_eq_div_n {M X Y P Q : ℝ} (hM : 0 ≤ M) (hr : 0 < rad X Y) (hhor : M < 2 * rad X Y) :
    towerH (Erel 0) M X Y P Q = rad P Q / n_tower M (rad X Y) := by
  rw [towerH_light_eq hM hr hhor]
  have hC := n_tower_mul_C hM hr hhor
  have hnpos : n_tower M (rad X Y) ≠ 0 := (n_tower_pos hM hr hhor).ne'
  field_simp [hnpos]
  calc C (M / rad X Y) * rad P Q * n_tower M (rad X Y)
      = rad P Q * (n_tower M (rad X Y) * C (M / rad X Y)) := by ring
    _ = rad P Q * 1 := by rw [hC]
    _ = rad P Q := by ring

/-! ## 2. Ray equations (`IsFermatRay`, `IsTowerLightHamiltonian`, `IsTowerNullRay`) & Binet first integral -/

/-- **2D Eikonal / Fermat ray equation** in Euclidean arc-length `σ` for refractive index
`n_tower M r = 1 / C(M/r) = ψ(M/r)² / N(M/r)`. -/
def IsFermatRay (M : ℝ) (X Y : ℝ → ℝ) (σ : ℝ) : Prop :=
  DifferentiableAt ℝ X σ ∧ DifferentiableAt ℝ Y σ ∧
  DifferentiableAt ℝ (deriv X) σ ∧ DifferentiableAt ℝ (deriv Y) σ ∧
  M / 2 < rad (X σ) (Y σ) ∧
  deriv X σ ^ 2 + deriv Y σ ^ 2 = 1 ∧
  HasDerivAt (fun s => n_tower M (rad (X s) (Y s)) * deriv X s)
    (n_tower' M (rad (X σ) (Y σ)) * (X σ / rad (X σ) (Y σ))) σ ∧
  HasDerivAt (fun s => n_tower M (rad (X s) (Y s)) * deriv Y s)
    (n_tower' M (rad (X σ) (Y σ)) * (Y σ / rad (X σ) (Y σ))) σ

/-- **Hamilton's equations for the tower's light Hamiltonian** `GP.towerH (Erel 0) M`
(`H = C(M/r)|p| = |p|/n_tower(M/r)`). -/
def IsTowerLightHamiltonian (M : ℝ) (X Y P Q : ℝ → ℝ) (t : ℝ) : Prop :=
  M / 2 < rad (X t) (Y t) ∧ 0 < rad (P t) (Q t) ∧
  HasDerivAt X (deriv (fun p => towerH (Erel 0) M (X t) (Y t) p (Q t)) (P t)) t ∧
  HasDerivAt Y (deriv (fun q => towerH (Erel 0) M (X t) (Y t) (P t) q) (Q t)) t ∧
  HasDerivAt P (-deriv (fun x => towerH (Erel 0) M x (Y t) (P t) (Q t)) (X t)) t ∧
  HasDerivAt Q (-deriv (fun y => towerH (Erel 0) M (X t) y (P t) (Q t)) (Y t)) t

/-- **Null geodesic first integrals** in the equatorial plane of the tower's isotropic metric
`ds² = -N(M/ρ)² dt² + ψ(M/ρ)⁴ (dρ² + ρ² dφ²)`. -/
def IsTowerNullRay (M E L : ℝ) (t ρ φ : ℝ → ℝ) (τ : ℝ) : Prop :=
  DifferentiableAt ℝ t τ ∧ DifferentiableAt ℝ ρ τ ∧ DifferentiableAt ℝ φ τ ∧
  N (M / ρ τ) ^ 2 * deriv t τ = E ∧
  ρ τ ^ 2 * psi (M / ρ τ) ^ 4 * deriv φ τ = L ∧
  -(N (M / ρ τ) ^ 2 * deriv t τ ^ 2) +
    psi (M / ρ τ) ^ 4 * (deriv ρ τ ^ 2 + ρ τ ^ 2 * deriv φ τ ^ 2) = 0

/-- **Optical angular momentum conservation** along ANY Fermat ray:
`L_ray(σ) = n_tower M (rad (X σ) (Y σ)) * (X σ * Y' σ - Y σ * X' σ)` has derivative `0`. -/
theorem fermat_angular_momentum_conserved (M : ℝ) (X Y : ℝ → ℝ) (σ : ℝ)
    (hRay : IsFermatRay M X Y σ) :
    HasDerivAt (fun s => n_tower M (rad (X s) (Y s)) * (X s * deriv Y s - Y s * deriv X s)) 0 σ := by
  rcases hRay with ⟨hX, hY, _, _, _, _, hPX, hPY⟩
  have heq : (fun s => n_tower M (rad (X s) (Y s)) * (X s * deriv Y s - Y s * deriv X s)) =
      fun s => X s * (n_tower M (rad (X s) (Y s)) * deriv Y s) -
        Y s * (n_tower M (rad (X s) (Y s)) * deriv X s) := by
    funext s; ring
  rw [heq]
  have h1 := hX.hasDerivAt.mul hPY
  have h2 := hY.hasDerivAt.mul hPX
  refine (h1.sub h2).congr_deriv ?_
  ring

/-- **Polar reduction of ANY Fermat ray:** if `X = ρ cos φ`, `Y = ρ sin φ` solves
`IsFermatRay M X Y σ` with `M / 2 < ρ σ` and conserved optical angular momentum `b`, then
Bouguer's law `n_tower M (ρ σ) * ρ σ ^ 2 * deriv φ σ = b` and unit arc-length speed
`deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2 = 1` hold. -/
theorem fermat_polar_first_integral (M b : ℝ) (X Y ρ φ : ℝ → ℝ) (σ : ℝ)
    (hM : 0 ≤ M) (hρ_pos : 0 < ρ σ)
    (hX_diff : DifferentiableAt ℝ X σ) (hY_diff : DifferentiableAt ℝ Y σ)
    (hρ_diff : DifferentiableAt ℝ ρ σ) (hφ_diff : DifferentiableAt ℝ φ σ)
    (hX_eq : ∀ s, X s = ρ s * Real.cos (φ s))
    (hY_eq : ∀ s, Y s = ρ s * Real.sin (φ s))
    (hSpeed : deriv X σ ^ 2 + deriv Y σ ^ 2 = 1)
    (hAng : n_tower M (rad (X σ) (Y σ)) * (X σ * deriv Y σ - Y σ * deriv X σ) = b) :
    n_tower M (ρ σ) * ρ σ ^ 2 * deriv φ σ = b ∧
    deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2 = 1 := by
  have hX_der : HasDerivAt X
      (deriv ρ σ * Real.cos (φ σ) - ρ σ * Real.sin (φ σ) * deriv φ σ) σ := by
    have hcos : HasDerivAt (fun s => Real.cos (φ s)) (-Real.sin (φ σ) * deriv φ σ) σ :=
      (Real.hasDerivAt_cos (φ σ)).comp σ hφ_diff.hasDerivAt
    have hmul := hρ_diff.hasDerivAt.fun_mul hcos
    have hfun : X =ᶠ[𝓝 σ] fun s => ρ s * Real.cos (φ s) :=
      Eventually.of_forall hX_eq
    exact (hmul.congr_of_eventuallyEq hfun).congr_deriv (by ring)
  have hY_der : HasDerivAt Y
      (deriv ρ σ * Real.sin (φ σ) + ρ σ * Real.cos (φ σ) * deriv φ σ) σ := by
    have hsin : HasDerivAt (fun s => Real.sin (φ s)) (Real.cos (φ σ) * deriv φ σ) σ :=
      (Real.hasDerivAt_sin (φ σ)).comp σ hφ_diff.hasDerivAt
    have hmul := hρ_diff.hasDerivAt.fun_mul hsin
    have hfun : Y =ᶠ[𝓝 σ] fun s => ρ s * Real.sin (φ s) :=
      Eventually.of_forall hY_eq
    exact (hmul.congr_of_eventuallyEq hfun).congr_deriv (by ring)
  have hXd : deriv X σ = deriv ρ σ * Real.cos (φ σ) - ρ σ * Real.sin (φ σ) * deriv φ σ :=
    hX_der.deriv
  have hYd : deriv Y σ = deriv ρ σ * Real.sin (φ σ) + ρ σ * Real.cos (φ σ) * deriv φ σ :=
    hY_der.deriv
  have hrad_eq : rad (X σ) (Y σ) = ρ σ := by
    unfold rad
    rw [hX_eq σ, hY_eq σ]
    have hsq : (ρ σ * Real.cos (φ σ)) ^ 2 + (ρ σ * Real.sin (φ σ)) ^ 2 = ρ σ ^ 2 := by
      calc (ρ σ * Real.cos (φ σ)) ^ 2 + (ρ σ * Real.sin (φ σ)) ^ 2
          = ρ σ ^ 2 * (Real.cos (φ σ) ^ 2 + Real.sin (φ σ) ^ 2) := by ring
        _ = ρ σ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = ρ σ ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hρ_pos.le]
  have htrig : Real.cos (φ σ) ^ 2 + Real.sin (φ σ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ σ)
  have hXY_cross : X σ * deriv Y σ - Y σ * deriv X σ = ρ σ ^ 2 * deriv φ σ := by
    rw [hX_eq σ, hY_eq σ, hXd, hYd]
    calc (ρ σ * Real.cos (φ σ)) * (deriv ρ σ * Real.sin (φ σ) + ρ σ * Real.cos (φ σ) * deriv φ σ) -
          (ρ σ * Real.sin (φ σ)) * (deriv ρ σ * Real.cos (φ σ) - ρ σ * Real.sin (φ σ) * deriv φ σ)
        = ρ σ ^ 2 * deriv φ σ * (Real.cos (φ σ) ^ 2 + Real.sin (φ σ) ^ 2) := by ring
      _ = ρ σ ^ 2 * deriv φ σ := by rw [htrig, mul_one]
  have hSpeed_pol : deriv X σ ^ 2 + deriv Y σ ^ 2 = deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2 := by
    rw [hXd, hYd]
    calc (deriv ρ σ * Real.cos (φ σ) - ρ σ * Real.sin (φ σ) * deriv φ σ) ^ 2 +
          (deriv ρ σ * Real.sin (φ σ) + ρ σ * Real.cos (φ σ) * deriv φ σ) ^ 2
        = (deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2) * (Real.cos (φ σ) ^ 2 + Real.sin (φ σ) ^ 2) := by ring
      _ = deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2 := by rw [htrig, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hrad_eq, hXY_cross] at hAng
    linarith
  · linarith [hSpeed, hSpeed_pol]

/-- **Null Binet first integral from a polar Fermat ray** of index `n_tower`:
`(du/dφ)² = 2M u³ - u² + 1/b²` for `u = 1 / arealR M ρ`. -/
theorem polar_fermat_binet_first_integral (M b : ℝ) (ρ φ u_ang : ℝ → ℝ) (u' σ : ℝ)
    (hM : 0 ≤ M) (hρ : 0 < ρ σ) (hhor : M < 2 * ρ σ) (hb : b ≠ 0)
    (hρ_diff : DifferentiableAt ℝ ρ σ) (hφ_diff : DifferentiableAt ℝ φ σ)
    (hAng : n_tower M (ρ σ) * ρ σ ^ 2 * deriv φ σ = b)
    (hSpeed : deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2 = 1)
    (hu_eq : ∀ᶠ s in 𝓝 σ, u_ang (φ s) = 1 / arealR M (ρ s))
    (hu_der : HasDerivAt u_ang u' (φ σ)) :
    let u := u_ang (φ σ)
    u' ^ 2 = 2 * M * u ^ 3 - u ^ 2 + 1 / b ^ 2 := by
  have hψpos : 0 < psi (M / ρ σ) := psi_share_pos hM hρ
  have hNpos : 0 < N (M / ρ σ) := N_share_pos hM hρ hhor
  have hRpos : 0 < arealR M (ρ σ) := by unfold arealR; positivity
  have hR_der : HasDerivAt (fun s => arealR M (ρ s))
      (deriv (fun s => arealR M (ρ s)) σ) σ := by
    have hc := (arealR_hasDerivAt M (ρ σ) hM hρ).comp σ hρ_diff.hasDerivAt
    exact hc.congr_deriv hc.deriv.symm
  have hinv_der : HasDerivAt (fun s => 1 / arealR M (ρ s))
      (-deriv (fun s => arealR M (ρ s)) σ / arealR M (ρ σ) ^ 2) σ := by
    have := (hasDerivAt_const σ (1 : ℝ)).div hR_der hRpos.ne'
    refine this.congr_deriv ?_; ring
  have hcomp_der : HasDerivAt (fun s => u_ang (φ s)) (u' * deriv φ σ) σ :=
    hu_der.comp σ hφ_diff.hasDerivAt
  have hu_deriv_eq : u' * deriv φ σ =
      -deriv (fun s => arealR M (ρ s)) σ / arealR M (ρ σ) ^ 2 :=
    (hcomp_der.congr_of_eventuallyEq (EventuallyEq.symm hu_eq)).unique hinv_der
  have hR_dot_eq : deriv (fun s => arealR M (ρ s)) σ =
      N (M / ρ σ) * psi (M / ρ σ) ^ 2 * deriv ρ σ :=
    ((arealR_hasDerivAt M (ρ σ) hM hρ).comp σ hρ_diff.hasDerivAt).deriv
  have hn_eq : n_tower M (ρ σ) = psi (M / ρ σ) ^ 2 / N (M / ρ σ) :=
    n_tower_eq_psi_sq_div_N hM hρ hhor
  have hφ_eq : deriv φ σ = b * N (M / ρ σ) * psi (M / ρ σ) ^ 2 / arealR M (ρ σ) ^ 2 := by
    have hRsq : arealR M (ρ σ) ^ 2 = ρ σ ^ 2 * psi (M / ρ σ) ^ 4 := by unfold arealR; ring
    rw [hn_eq] at hAng
    rw [hRsq]
    have : psi (M / ρ σ) ^ 2 / N (M / ρ σ) * ρ σ ^ 2 * deriv φ σ = b := hAng
    field_simp [hNpos.ne', hψpos.ne', hρ.ne'] at this ⊢
    linarith
  have hρ_dot_eq : deriv ρ σ = -b * u' := by
    have h1 : N (M / ρ σ) * psi (M / ρ σ) ^ 2 * deriv ρ σ =
        -(u' * deriv φ σ * arealR M (ρ σ) ^ 2) := by
      rw [← hR_dot_eq, hu_deriv_eq]
      field_simp [hRpos.ne']
    rw [hφ_eq] at h1
    have h2 : N (M / ρ σ) * psi (M / ρ σ) ^ 2 * (deriv ρ σ + b * u') = 0 := by
      have : -(u' * (b * N (M / ρ σ) * psi (M / ρ σ) ^ 2 / arealR M (ρ σ) ^ 2) * arealR M (ρ σ) ^ 2) =
          -(N (M / ρ σ) * psi (M / ρ σ) ^ 2 * (b * u')) := by
        field_simp [hRpos.ne']
      linarith
    have hjac : N (M / ρ σ) * psi (M / ρ σ) ^ 2 ≠ 0 :=
      (N_mul_psi_sq_pos M (ρ σ) hM hρ hhor).ne'
    linarith [(mul_eq_zero.mp h2).resolve_left hjac]
  have hρφ_sq : ρ σ ^ 2 * deriv φ σ ^ 2 = b ^ 2 * N (M / ρ σ) ^ 2 / arealR M (ρ σ) ^ 2 := by
    rw [hφ_eq]
    have hRsq : arealR M (ρ σ) ^ 2 = ρ σ ^ 2 * psi (M / ρ σ) ^ 4 := by unfold arealR; ring
    have hR4 : arealR M (ρ σ) ^ 4 = arealR M (ρ σ) ^ 2 * (ρ σ ^ 2 * psi (M / ρ σ) ^ 4) := by
      rw [← hRsq]; ring
    field_simp [hRpos.ne', hρ.ne', hψpos.ne']
    rw [← hRsq]
  have hNsq : N (M / ρ σ) ^ 2 = 1 - 2 * M / arealR M (ρ σ) := by
    unfold arealR
    exact N_sq_areal M (ρ σ) hρ hM
  have hu_val : u_ang (φ σ) = 1 / arealR M (ρ σ) := hu_eq.self_of_nhds
  rw [hu_val]
  set R := arealR M (ρ σ)
  have hR0 : R ≠ 0 := hRpos.ne'
  rw [hρ_dot_eq, hρφ_sq, hNsq] at hSpeed
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  field_simp [hR0, hb2] at hSpeed ⊢
  linarith

/-- **Null geodesic reduction to the areal potential** for `IsTowerNullRay`:
`Ṙ² + (1 - 2M/R)(L²/R²) = E²`. -/
theorem null_ray_areal_potential (M E L : ℝ) (t ρ φ : ℝ → ℝ) (τ : ℝ)
    (hM : 0 ≤ M) (hρ : 0 < ρ τ) (_hhor : M < 2 * ρ τ)
    (hRay : IsTowerNullRay M E L t ρ φ τ) :
    deriv (fun s => arealR M (ρ s)) τ ^ 2 +
      (1 - 2 * M / arealR M (ρ τ)) * (L ^ 2 / arealR M (ρ τ) ^ 2) = E ^ 2 := by
  rcases hRay with ⟨_, hρ_diff, _, hE, hL, hnull⟩
  have hψpos : 0 < psi (M / ρ τ) := psi_share_pos hM hρ
  have hE2 : N (M / ρ τ) ^ 4 * deriv t τ ^ 2 = E ^ 2 := by
    calc N (M / ρ τ) ^ 4 * deriv t τ ^ 2 = (N (M / ρ τ) ^ 2 * deriv t τ) ^ 2 := by ring
      _ = E ^ 2 := by rw [hE]
  have hL2 : ρ τ ^ 4 * psi (M / ρ τ) ^ 8 * deriv φ τ ^ 2 = L ^ 2 := by
    calc ρ τ ^ 4 * psi (M / ρ τ) ^ 8 * deriv φ τ ^ 2 =
          (ρ τ ^ 2 * psi (M / ρ τ) ^ 4 * deriv φ τ) ^ 2 := by ring
      _ = L ^ 2 := by rw [hL]
  have hm := congrArg (fun z => N (M / ρ τ) ^ 2 * z) hnull
  have hφ : N (M / ρ τ) ^ 2 * (psi (M / ρ τ) ^ 4 * (ρ τ ^ 2 * deriv φ τ ^ 2)) =
      N (M / ρ τ) ^ 2 * (L ^ 2 / (ρ τ ^ 2 * psi (M / ρ τ) ^ 4)) := by
    rw [← hL2]
    field_simp [hρ.ne', hψpos.ne']
  have ht : N (M / ρ τ) ^ 2 * (N (M / ρ τ) ^ 2 * deriv t τ ^ 2) = E ^ 2 := by
    calc N (M / ρ τ) ^ 2 * (N (M / ρ τ) ^ 2 * deriv t τ ^ 2) =
          N (M / ρ τ) ^ 4 * deriv t τ ^ 2 := by ring
      _ = E ^ 2 := hE2
  have hiso : N (M / ρ τ) ^ 2 * psi (M / ρ τ) ^ 4 * deriv ρ τ ^ 2 +
      N (M / ρ τ) ^ 2 * (L ^ 2 / (ρ τ ^ 2 * psi (M / ρ τ) ^ 4)) = E ^ 2 := by
    linarith [hm, hφ, ht]
  have hRderiv : HasDerivAt (fun s => arealR M (ρ s))
      (N (M / ρ τ) * psi (M / ρ τ) ^ 2 * deriv ρ τ) τ :=
    (arealR_hasDerivAt M (ρ τ) hM hρ).comp τ hρ_diff.hasDerivAt
  rw [hRderiv.deriv]
  have hNsq : N (M / ρ τ) ^ 2 = 1 - 2 * M / arealR M (ρ τ) :=
    N_sq_areal M (ρ τ) hρ hM
  have hRsq : arealR M (ρ τ) ^ 2 = ρ τ ^ 2 * psi (M / ρ τ) ^ 4 := by unfold arealR; ring
  rw [← hNsq, hRsq]
  calc (N (M / ρ τ) * psi (M / ρ τ) ^ 2 * deriv ρ τ) ^ 2 +
        N (M / ρ τ) ^ 2 * (L ^ 2 / (ρ τ ^ 2 * psi (M / ρ τ) ^ 4))
      = N (M / ρ τ) ^ 2 * psi (M / ρ τ) ^ 4 * deriv ρ τ ^ 2 +
        N (M / ρ τ) ^ 2 * (L ^ 2 / (ρ τ ^ 2 * psi (M / ρ τ) ^ 4)) := by ring
    _ = E ^ 2 := hiso

/-- **Null Binet first integral from `IsTowerNullRay`:** for `E = 1`, `L = b ≠ 0`,
`(du/dφ)² = 2M u³ - u² + 1/b²`. -/
theorem null_ray_binet_first_integral (M E L : ℝ) (t ρ φ u_ang : ℝ → ℝ) (u' τ : ℝ)
    (hM : 0 ≤ M) (hρ : 0 < ρ τ) (hhor : M < 2 * ρ τ) (hL : L ≠ 0)
    (hRay : IsTowerNullRay M E L t ρ φ τ)
    (hu_eq : ∀ᶠ s in 𝓝 τ, u_ang (φ s) = 1 / arealR M (ρ s))
    (hu_der : HasDerivAt u_ang u' (φ τ)) :
    let u := u_ang (φ τ)
    u' ^ 2 = 2 * M * u ^ 3 - u ^ 2 + (E / L) ^ 2 := by
  have hRay' := hRay
  rcases hRay with ⟨_, hρ_diff, hφ_diff, _, hL_eq, _⟩
  have hpot := null_ray_areal_potential M E L t ρ φ τ hM hρ hhor hRay'
  have hRpos : 0 < arealR M (ρ τ) := by
    have hψpos : 0 < psi (M / ρ τ) := psi_share_pos hM hρ
    unfold arealR; positivity
  have hR_der : HasDerivAt (fun s => arealR M (ρ s))
      (deriv (fun s => arealR M (ρ s)) τ) τ := by
    have hc := (arealR_hasDerivAt M (ρ τ) hM hρ).comp τ hρ_diff.hasDerivAt
    exact hc.congr_deriv hc.deriv.symm
  have hinv_der : HasDerivAt (fun s => 1 / arealR M (ρ s))
      (-deriv (fun s => arealR M (ρ s)) τ / arealR M (ρ τ) ^ 2) τ := by
    have := (hasDerivAt_const τ (1 : ℝ)).div hR_der hRpos.ne'
    refine this.congr_deriv ?_; ring
  have hcomp_der : HasDerivAt (fun s => u_ang (φ s)) (u' * deriv φ τ) τ :=
    hu_der.comp τ hφ_diff.hasDerivAt
  have hu_deriv_eq : u' * deriv φ τ =
      -deriv (fun s => arealR M (ρ s)) τ / arealR M (ρ τ) ^ 2 :=
    (hcomp_der.congr_of_eventuallyEq (EventuallyEq.symm hu_eq)).unique hinv_der
  have hRsq : arealR M (ρ τ) ^ 2 = ρ τ ^ 2 * psi (M / ρ τ) ^ 4 := by unfold arealR; ring
  have hL_R : arealR M (ρ τ) ^ 2 * deriv φ τ = L := by rw [hRsq]; exact hL_eq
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
  have hpot' : L ^ 2 * u' ^ 2 + (1 - 2 * M / R) * (L ^ 2 / R ^ 2) = E ^ 2 := by
    have hpot_rw : (-L * u') ^ 2 + (1 - 2 * M / R) * (L ^ 2 / R ^ 2) = E ^ 2 := by
      rw [← hRdot]; exact hpot
    linarith [show L ^ 2 * u' ^ 2 = (-L * u') ^ 2 by ring]
  field_simp [hL, hR0] at hpot' ⊢
  linarith

/-- **Reparameterization of ANY Fermat ray into Hamilton's equations for `GP.towerH (Erel 0)`:**
given `X_σ, Y_σ` solving `IsFermatRay M X_σ Y_σ σ` everywhere on `ℝ` and a coordinate-time map
`t_of_σ : ℝ ≃o ℝ` with `dt/dσ = n_tower M (rad (X_σ σ) (Y_σ σ))`, the time-parameterized
trajectory `(X_t, Y_t, P_t, Q_t)` solves `IsTowerLightHamiltonian M` everywhere on `ℝ` with
conserved energy `towerH (Erel 0) M = 1`. -/
theorem light_hamiltonian_of_fermat_ray {M : ℝ} (hM : 0 ≤ M)
    (X_σ Y_σ : ℝ → ℝ) (t_of_σ : ℝ ≃o ℝ)
    (hRay : ∀ σ : ℝ, IsFermatRay M X_σ Y_σ σ)
    (ht_der : ∀ σ : ℝ, HasDerivAt t_of_σ (n_tower M (rad (X_σ σ) (Y_σ σ))) σ) :
    let σ_of_t : ℝ → ℝ := t_of_σ.symm
    let X_t : ℝ → ℝ := fun t => X_σ (σ_of_t t)
    let Y_t : ℝ → ℝ := fun t => Y_σ (σ_of_t t)
    let P_t : ℝ → ℝ := fun t => n_tower M (rad (X_t t) (Y_t t)) * deriv X_σ (σ_of_t t)
    let Q_t : ℝ → ℝ := fun t => n_tower M (rad (X_t t) (Y_t t)) * deriv Y_σ (σ_of_t t)
    ∀ t : ℝ, IsTowerLightHamiltonian M X_t Y_t P_t Q_t t ∧
      towerH (Erel 0) M (X_t t) (Y_t t) (P_t t) (Q_t t) = 1 := by
  intro σ_of_t X_t Y_t P_t Q_t t
  set σ := σ_of_t t
  have hR := hRay σ
  rcases hR with ⟨hX_diff, hY_diff, _, _, hhor', hSpeed, hPX, hPY⟩
  have hr_pos : 0 < rad (X_σ σ) (Y_σ σ) := by linarith
  have hhor : M < 2 * rad (X_σ σ) (Y_σ σ) := by linarith
  have hn_pos : 0 < n_tower M (rad (X_σ σ) (Y_σ σ)) := n_tower_pos hM hr_pos hhor
  have hC_pos : 0 < C (M / rad (X_σ σ) (Y_σ σ)) := C_share_pos hM hr_pos hhor
  have hσ_cont : Continuous σ_of_t := t_of_σ.symm.continuous
  have hσ_inv : ∀ s, t_of_σ (σ_of_t s) = s := fun s => t_of_σ.apply_symm_apply s
  have hσ_der : HasDerivAt σ_of_t (C (M / rad (X_σ σ) (Y_σ σ))) t := by
    have hinv := (ht_der σ).of_local_left_inverse hσ_cont.continuousAt hn_pos.ne'
      (Eventually.of_forall hσ_inv)
    refine hinv.congr_deriv ?_
    have hC := n_tower_mul_C hM hr_pos hhor
    have hn_ne : n_tower M (rad (X_σ σ) (Y_σ σ)) ≠ 0 := hn_pos.ne'
    calc (n_tower M (rad (X_σ σ) (Y_σ σ)))⁻¹
        = (n_tower M (rad (X_σ σ) (Y_σ σ)))⁻¹ *
            (n_tower M (rad (X_σ σ) (Y_σ σ)) * C (M / rad (X_σ σ) (Y_σ σ))) := by
          rw [hC, mul_one]
      _ = C (M / rad (X_σ σ) (Y_σ σ)) := by field_simp [hn_ne]
  have hXt : X_t t = X_σ σ := rfl
  have hYt : Y_t t = Y_σ σ := rfl
  have hp_rad : rad (P_t t) (Q_t t) = n_tower M (rad (X_σ σ) (Y_σ σ)) := by
    have hsq : P_t t ^ 2 + Q_t t ^ 2 = n_tower M (rad (X_σ σ) (Y_σ σ)) ^ 2 := by
      dsimp only [P_t, Q_t]
      rw [hXt, hYt]
      calc (n_tower M (rad (X_σ σ) (Y_σ σ)) * deriv X_σ σ) ^ 2 +
            (n_tower M (rad (X_σ σ) (Y_σ σ)) * deriv Y_σ σ) ^ 2
          = n_tower M (rad (X_σ σ) (Y_σ σ)) ^ 2 * (deriv X_σ σ ^ 2 + deriv Y_σ σ ^ 2) := by ring
        _ = n_tower M (rad (X_σ σ) (Y_σ σ)) ^ 2 * 1 := by rw [hSpeed]
        _ = n_tower M (rad (X_σ σ) (Y_σ σ)) ^ 2 := by ring
    change Real.sqrt (P_t t ^ 2 + Q_t t ^ 2) = n_tower M (rad (X_σ σ) (Y_σ σ))
    rw [hsq, Real.sqrt_sq hn_pos.le]
  have hp_pos : 0 < rad (P_t t) (Q_t t) := by rw [hp_rad]; exact hn_pos
  have hH_val : towerH (Erel 0) M (X_t t) (Y_t t) (P_t t) (Q_t t) = 1 := by
    rw [towerH_light_eq hM hr_pos hhor, hp_rad]
    exact mul_comm (C (M / rad (X_σ σ) (Y_σ σ))) (n_tower M (rad (X_σ σ) (Y_σ σ))) ▸
      n_tower_mul_C hM hr_pos hhor
  have hHP : HasDerivAt (fun p => towerH (Erel 0) M (X_t t) (Y_t t) p (Q_t t))
      (C (M / rad (X_t t) (Y_t t)) * (P_t t / rad (P_t t) (Q_t t))) (P_t t) := by
    have hp_sq_pos : 0 < P_t t ^ 2 + Q_t t ^ 2 := by
      unfold rad at hp_pos
      exact (Real.sqrt_pos.1 hp_pos)
    have hrad_p : HasDerivAt (fun p => rad p (Q_t t)) (P_t t / rad (P_t t) (Q_t t)) (P_t t) := by
      have h1 : HasDerivAt (fun p : ℝ => p ^ 2 + Q_t t ^ 2) (2 * P_t t) (P_t t) := by
        simpa using (hasDerivAt_pow 2 (P_t t)).add_const (Q_t t ^ 2)
      have h2 := h1.sqrt hp_sq_pos.ne'
      refine h2.congr_deriv ?_
      unfold rad
      field_simp [hp_pos.ne']
    have hev : (fun p => towerH (Erel 0) M (X_t t) (Y_t t) p (Q_t t)) =ᶠ[𝓝 (P_t t)]
        (fun p => C (M / rad (X_t t) (Y_t t)) * rad p (Q_t t)) :=
      Eventually.of_forall fun p => towerH_light_eq hM hr_pos hhor
    exact (hrad_p.const_mul (C (M / rad (X_t t) (Y_t t)))).congr_of_eventuallyEq hev
  have hHQ : HasDerivAt (fun q => towerH (Erel 0) M (X_t t) (Y_t t) (P_t t) q)
      (C (M / rad (X_t t) (Y_t t)) * (Q_t t / rad (P_t t) (Q_t t))) (Q_t t) := by
    have hp_sq_pos : 0 < P_t t ^ 2 + Q_t t ^ 2 := by
      unfold rad at hp_pos
      exact (Real.sqrt_pos.1 hp_pos)
    have hrad_q : HasDerivAt (fun q => rad (P_t t) q) (Q_t t / rad (P_t t) (Q_t t)) (Q_t t) := by
      have h1 : HasDerivAt (fun q : ℝ => P_t t ^ 2 + q ^ 2) (2 * Q_t t) (Q_t t) := by
        simpa using (hasDerivAt_pow 2 (Q_t t)).const_add (P_t t ^ 2)
      have h2 := h1.sqrt hp_sq_pos.ne'
      refine h2.congr_deriv ?_
      unfold rad
      field_simp [hp_pos.ne']
    have hev : (fun q => towerH (Erel 0) M (X_t t) (Y_t t) (P_t t) q) =ᶠ[𝓝 (Q_t t)]
        (fun q => C (M / rad (X_t t) (Y_t t)) * rad (P_t t) q) :=
      Eventually.of_forall fun q => towerH_light_eq hM hr_pos hhor
    exact (hrad_q.const_mul (C (M / rad (X_t t) (Y_t t)))).congr_of_eventuallyEq hev
  have hHX : HasDerivAt (fun x => towerH (Erel 0) M x (Y_t t) (P_t t) (Q_t t))
      (C_share' M (rad (X_t t) (Y_t t)) * (X_t t / rad (X_t t) (Y_t t)) * rad (P_t t) (Q_t t)) (X_t t) := by
    have hrad_sq_pos : 0 < X_t t ^ 2 + Y_t t ^ 2 := by
      unfold rad at hr_pos; exact Real.sqrt_pos.1 hr_pos
    have hrad_x : HasDerivAt (fun x => rad x (Y_t t)) (X_t t / rad (X_t t) (Y_t t)) (X_t t) := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + Y_t t ^ 2) (2 * X_t t) (X_t t) := by
        simpa using (hasDerivAt_pow 2 (X_t t)).add_const (Y_t t ^ 2)
      have h2 := h1.sqrt hrad_sq_pos.ne'
      refine h2.congr_deriv ?_
      unfold rad
      field_simp [hr_pos.ne']
    have hCx : HasDerivAt (fun x => C (M / rad x (Y_t t)))
        (C_share' M (rad (X_t t) (Y_t t)) * (X_t t / rad (X_t t) (Y_t t))) (X_t t) :=
      (C_share_hasDerivAt hM (by simpa [hXt, hYt] using hr_pos)
        (by simpa [hXt, hYt] using hhor)).comp (X_t t) hrad_x
    have hmul := hCx.mul_const (rad (P_t t) (Q_t t))
    have hev : (fun x => towerH (Erel 0) M x (Y_t t) (P_t t) (Q_t t)) =ᶠ[𝓝 (X_t t)]
        (fun x => C (M / rad x (Y_t t)) * rad (P_t t) (Q_t t)) := by
      have hcont_r : Continuous (fun x => rad x (Y_t t)) := by unfold rad; fun_prop
      have hopen : IsOpen {x : ℝ | M / 2 < rad x (Y_t t)} := isOpen_Ioi.preimage hcont_r
      filter_upwards [hopen.mem_nhds hhor'] with x hx
      have hxr : 0 < rad x (Y_t t) := by linarith
      have hxhor : M < 2 * rad x (Y_t t) := by linarith
      exact towerH_light_eq hM hxr hxhor
    exact hmul.congr_of_eventuallyEq hev
  have hHY : HasDerivAt (fun y => towerH (Erel 0) M (X_t t) y (P_t t) (Q_t t))
      (C_share' M (rad (X_t t) (Y_t t)) * (Y_t t / rad (X_t t) (Y_t t)) * rad (P_t t) (Q_t t)) (Y_t t) := by
    have hrad_sq_pos : 0 < X_t t ^ 2 + Y_t t ^ 2 := by
      unfold rad at hr_pos; exact Real.sqrt_pos.1 hr_pos
    have hrad_y : HasDerivAt (fun y => rad (X_t t) y) (Y_t t / rad (X_t t) (Y_t t)) (Y_t t) := by
      have h1 : HasDerivAt (fun y : ℝ => X_t t ^ 2 + y ^ 2) (2 * Y_t t) (Y_t t) := by
        simpa using (hasDerivAt_pow 2 (Y_t t)).const_add (X_t t ^ 2)
      have h2 := h1.sqrt hrad_sq_pos.ne'
      refine h2.congr_deriv ?_
      unfold rad
      field_simp [hr_pos.ne']
    have hCy : HasDerivAt (fun y => C (M / rad (X_t t) y))
        (C_share' M (rad (X_t t) (Y_t t)) * (Y_t t / rad (X_t t) (Y_t t))) (Y_t t) :=
      (C_share_hasDerivAt hM (by simpa [hXt, hYt] using hr_pos)
        (by simpa [hXt, hYt] using hhor)).comp (Y_t t) hrad_y
    have hmul := hCy.mul_const (rad (P_t t) (Q_t t))
    have hev : (fun y => towerH (Erel 0) M (X_t t) y (P_t t) (Q_t t)) =ᶠ[𝓝 (Y_t t)]
        (fun y => C (M / rad (X_t t) y) * rad (P_t t) (Q_t t)) := by
      have hcont_r : Continuous (fun y => rad (X_t t) y) := by unfold rad; fun_prop
      have hopen : IsOpen {y : ℝ | M / 2 < rad (X_t t) y} := isOpen_Ioi.preimage hcont_r
      filter_upwards [hopen.mem_nhds hhor'] with y hy
      have hyr : 0 < rad (X_t t) y := by linarith
      have hyhor : M < 2 * rad (X_t t) y := by linarith
      exact towerH_light_eq hM hyr hyhor
    exact hmul.congr_of_eventuallyEq hev
  have hX_t_der : HasDerivAt X_t (deriv X_σ σ * C (M / rad (X_σ σ) (Y_σ σ))) t :=
    hX_diff.hasDerivAt.comp t hσ_der
  have hY_t_der : HasDerivAt Y_t (deriv Y_σ σ * C (M / rad (X_σ σ) (Y_σ σ))) t :=
    hY_diff.hasDerivAt.comp t hσ_der
  have hP_t_der : HasDerivAt P_t
      (n_tower' M (rad (X_σ σ) (Y_σ σ)) * (X_σ σ / rad (X_σ σ) (Y_σ σ)) *
        C (M / rad (X_σ σ) (Y_σ σ))) t :=
    hPX.comp t hσ_der
  have hQ_t_der : HasDerivAt Q_t
      (n_tower' M (rad (X_σ σ) (Y_σ σ)) * (Y_σ σ / rad (X_σ σ) (Y_σ σ)) *
        C (M / rad (X_σ σ) (Y_σ σ))) t :=
    hPY.comp t hσ_der
  refine ⟨⟨hhor', hp_pos, ?_, ?_, ?_, ?_⟩, hH_val⟩
  · rw [hHP.deriv]
    refine hX_t_der.congr_deriv ?_
    rw [hp_rad]
    change deriv X_σ σ * C (M / rad (X_σ σ) (Y_σ σ)) =
      C (M / rad (X_σ σ) (Y_σ σ)) * (n_tower M (rad (X_σ σ) (Y_σ σ)) * deriv X_σ σ /
        n_tower M (rad (X_σ σ) (Y_σ σ)))
    field_simp [hn_pos.ne']
  · rw [hHQ.deriv]
    refine hY_t_der.congr_deriv ?_
    rw [hp_rad]
    change deriv Y_σ σ * C (M / rad (X_σ σ) (Y_σ σ)) =
      C (M / rad (X_σ σ) (Y_σ σ)) * (n_tower M (rad (X_σ σ) (Y_σ σ)) * deriv Y_σ σ /
        n_tower M (rad (X_σ σ) (Y_σ σ)))
    field_simp [hn_pos.ne']
  · rw [hHX.deriv]
    refine hP_t_der.congr_deriv ?_
    rw [hp_rad, hXt, hYt, C_share'_eq_neg_n_tower' hM hr_pos hhor]
    have hmulC : n_tower M (rad (X_σ σ) (Y_σ σ)) * C (M / rad (X_σ σ) (Y_σ σ)) = 1 :=
      n_tower_mul_C hM hr_pos hhor
    change n_tower' M (rad (X_σ σ) (Y_σ σ)) * (X_σ σ / rad (X_σ σ) (Y_σ σ)) *
        C (M / rad (X_σ σ) (Y_σ σ)) =
      -(-(n_tower' M (rad (X_σ σ) (Y_σ σ)) / n_tower M (rad (X_σ σ) (Y_σ σ)) ^ 2) *
        (X_σ σ / rad (X_σ σ) (Y_σ σ)) * n_tower M (rad (X_σ σ) (Y_σ σ)))
    field_simp [hn_pos.ne']
    have h1 : n_tower' M (rad (X_σ σ) (Y_σ σ)) * X_σ σ * C (M / rad (X_σ σ) (Y_σ σ)) *
        n_tower M (rad (X_σ σ) (Y_σ σ)) =
      n_tower' M (rad (X_σ σ) (Y_σ σ)) * X_σ σ *
        (n_tower M (rad (X_σ σ) (Y_σ σ)) * C (M / rad (X_σ σ) (Y_σ σ))) := by ring
    rw [h1, hmulC, mul_one]
  · rw [hHY.deriv]
    refine hQ_t_der.congr_deriv ?_
    rw [hp_rad, hXt, hYt, C_share'_eq_neg_n_tower' hM hr_pos hhor]
    have hmulC : n_tower M (rad (X_σ σ) (Y_σ σ)) * C (M / rad (X_σ σ) (Y_σ σ)) = 1 :=
      n_tower_mul_C hM hr_pos hhor
    change n_tower' M (rad (X_σ σ) (Y_σ σ)) * (Y_σ σ / rad (X_σ σ) (Y_σ σ)) *
        C (M / rad (X_σ σ) (Y_σ σ)) =
      -(-(n_tower' M (rad (X_σ σ) (Y_σ σ)) / n_tower M (rad (X_σ σ) (Y_σ σ)) ^ 2) *
        (Y_σ σ / rad (X_σ σ) (Y_σ σ)) * n_tower M (rad (X_σ σ) (Y_σ σ)))
    field_simp [hn_pos.ne']
    have h1 : n_tower' M (rad (X_σ σ) (Y_σ σ)) * Y_σ σ * C (M / rad (X_σ σ) (Y_σ σ)) *
        n_tower M (rad (X_σ σ) (Y_σ σ)) =
      n_tower' M (rad (X_σ σ) (Y_σ σ)) * Y_σ σ *
        (n_tower M (rad (X_σ σ) (Y_σ σ)) * C (M / rad (X_σ σ) (Y_σ σ))) := by ring
    rw [h1, hmulC, mul_one]

/-! ## 3. Turning-point cubic outside the photon sphere (`27 M² < b²`) -/

lemma ray_mu_poly_strictMono : StrictMonoOn (fun μ : ℝ => μ ^ 2 * (1 - 2 * μ)) (Icc 0 (1 / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 3)) ?_ ?_
  · exact ((continuous_pow 2).mul (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
  · intro μ hμ
    rw [interior_Icc] at hμ
    have hd : HasDerivAt (fun x : ℝ => x ^ 2 * (1 - 2 * x)) (2 * μ * (1 - 3 * μ)) μ := by
      have h1 := hasDerivAt_pow 2 μ
      have h2 := ((hasDerivAt_id' μ).const_mul 2).const_sub 1
      refine (h1.mul h2).congr_deriv ?_; ring
    rw [hd.deriv]
    have h1 : 0 < μ := hμ.1
    have h2 : 0 < 1 - 3 * μ := by linarith [hμ.2]
    positivity

/-- Existence and uniqueness of the turning parameter `μ ∈ (0, 1/3)` solving
`μ² (1 - 2μ) = (M / b)²` for any `M > 0`, `b > 0`, `27 M² < b²`. -/
theorem exists_unique_rayMu {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2) :
    ∃! μ : ℝ, 0 < μ ∧ μ < 1 / 3 ∧ μ ^ 2 * (1 - 2 * μ) = (M / b) ^ 2 := by
  set f : ℝ → ℝ := fun μ => μ ^ 2 * (1 - 2 * μ)
  have hf_cont : ContinuousOn f (Icc 0 (1 / 3)) := by
    dsimp only [f]; fun_prop
  have hf0 : f 0 = 0 := by dsimp only [f]; ring
  have hf13 : f (1 / 3) = 1 / 27 := by dsimp only [f]; norm_num
  have ha_pos : 0 < (M / b) ^ 2 := by positivity
  have ha_lt : (M / b) ^ 2 < 1 / 27 := by
    rw [div_pow, div_lt_div_iff₀ (pow_pos hb_pos 2) (by norm_num)]
    linarith
  have hivt := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 3) hf_cont
  have hmem : (M / b) ^ 2 ∈ Ioo (f 0) (f (1 / 3)) := ⟨by linarith, by linarith⟩
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := hivt hmem
  refine ⟨μ, ⟨hμ_mem.1, hμ_mem.2, hμ_eq⟩, ?_⟩
  intro μ' ⟨h1, h2, heq⟩
  have h_eq : f μ' = f μ := heq.trans hμ_eq.symm
  exact ray_mu_poly_strictMono.injOn ⟨h1.le, h2.le⟩ ⟨hμ_mem.1.le, hμ_mem.2.le⟩ h_eq

/-- The dimensionless turning parameter `μ = M u₀ ∈ (0, 1/3)` outside the photon sphere. -/
def rayMu (M b : ℝ) : ℝ :=
  if h : 0 < M ∧ 0 < b ∧ 27 * M ^ 2 < b ^ 2 then
    Classical.choose (exists_unique_rayMu h.1 h.2.1 h.2.2)
  else 0

/-- The closest-approach areal inverse radius `u₀ = μ / M = 1 / R_min` solving
`2M u₀³ - u₀² + 1/b² = 0` with `0 < u₀ < 1/(3M)`. -/
def rayU0 (M b : ℝ) : ℝ := rayMu M b / M

lemma rayMu_spec {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2) :
    0 < rayMu M b ∧ rayMu M b < 1 / 3 ∧ rayMu M b ^ 2 * (1 - 2 * rayMu M b) = (M / b) ^ 2 := by
  have hcond : 0 < M ∧ 0 < b ∧ 27 * M ^ 2 < b ^ 2 := ⟨hM, hb_pos, hb⟩
  have h := (Classical.choose_spec (exists_unique_rayMu hM hb_pos hb)).1
  simpa [rayMu, hcond] using h

lemma rayU0_spec {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2) :
    0 < rayU0 M b ∧
    M * rayU0 M b < 1 / 3 ∧
    2 * M * rayU0 M b ^ 3 - rayU0 M b ^ 2 + 1 / b ^ 2 = 0 ∧
    1 / b = rayU0 M b * Real.sqrt (1 - 2 * M * rayU0 M b) := by
  obtain ⟨hμ0, hμ13, hμeq⟩ := rayMu_spec hM hb_pos hb
  have hMμ : M * rayU0 M b = rayMu M b := by unfold rayU0; field_simp [hM.ne']
  have hu0_pos : 0 < rayU0 M b := by unfold rayU0; positivity
  have h1m2 : 0 < 1 - 2 * M * rayU0 M b := by linarith
  have hsq : rayU0 M b ^ 2 * (1 - 2 * M * rayU0 M b) = 1 / b ^ 2 := by
    have h1 : (M * rayU0 M b) ^ 2 * (1 - 2 * (M * rayU0 M b)) = (M / b) ^ 2 := by
      rw [hMμ]; exact hμeq
    have h2 : M ^ 2 * (rayU0 M b ^ 2 * (1 - 2 * M * rayU0 M b)) = M ^ 2 * (1 / b ^ 2) := by
      calc M ^ 2 * (rayU0 M b ^ 2 * (1 - 2 * M * rayU0 M b))
          = (M * rayU0 M b) ^ 2 * (1 - 2 * (M * rayU0 M b)) := by ring
        _ = (M / b) ^ 2 := h1
        _ = M ^ 2 * (1 / b ^ 2) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hM.ne') h2
  refine ⟨hu0_pos, by linarith, by linarith, ?_⟩
  have hrhs_pos : 0 ≤ rayU0 M b * Real.sqrt (1 - 2 * M * rayU0 M b) := by positivity
  have hlhs_pos : 0 ≤ 1 / b := by positivity
  have hsq' : (1 / b) ^ 2 = (rayU0 M b * Real.sqrt (1 - 2 * M * rayU0 M b)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1m2.le, div_pow, one_pow, hsq]
  exact (sq_eq_sq₀ hlhs_pos hrhs_pos).1 hsq'

lemma rayU0_unique {M b u : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2)
    (hu0 : 0 < u) (hu13 : M * u < 1 / 3) (heq : 2 * M * u ^ 3 - u ^ 2 + 1 / b ^ 2 = 0) :
    u = rayU0 M b := by
  have hspec := (Classical.choose_spec (exists_unique_rayMu hM hb_pos hb)).2 (M * u)
  have hμeq : (M * u) ^ 2 * (1 - 2 * (M * u)) = (M / b) ^ 2 := by
    have h1 : u ^ 2 * (1 - 2 * M * u) = 1 / b ^ 2 := by linarith
    calc (M * u) ^ 2 * (1 - 2 * (M * u)) = M ^ 2 * (u ^ 2 * (1 - 2 * M * u)) := by ring
      _ = M ^ 2 * (1 / b ^ 2) := by rw [h1]
      _ = (M / b) ^ 2 := by ring
  have hMu : M * u = rayMu M b := by
    have hcond : 0 < M ∧ 0 < b ∧ 27 * M ^ 2 < b ^ 2 := ⟨hM, hb_pos, hb⟩
    have hch := hspec ⟨by positivity, hu13, hμeq⟩
    simpa [rayMu, hcond] using hch
  unfold rayU0
  rw [← hMu]
  field_simp [hM.ne']

/-- **Exact factorization of the null Binet cubic:**
`2M u³ - u² + u₀²(1 - 2M u₀) = (u₀² - u²) (1 - 2M (u₀² + u₀ u + u²) / (u₀ + u))`. -/
theorem null_cubic_factor {M u₀ u : ℝ} (hu : u₀ + u ≠ 0) :
    2 * M * u ^ 3 - u ^ 2 + u₀ ^ 2 * (1 - 2 * M * u₀) =
      (u₀ ^ 2 - u ^ 2) * (1 - 2 * M * (u₀ ^ 2 + u₀ * u + u ^ 2) / (u₀ + u)) := by
  field_simp [hu]
  ring

/-! ## 4. Exact apsidal integral, antiderivative at first order, and universal half-ray angle -/

/-- Dimensionless angular denominator `1 - 2 μ (1 + sin θ + sin² θ) / (1 + sin θ)`. -/
def rayDenom (μ θ : ℝ) : ℝ :=
  1 - 2 * μ * (1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)

/-- Exact integrand `1 / √(rayDenom μ θ)`. -/
def rayIntegrand (μ θ : ℝ) : ℝ :=
  1 / Real.sqrt (rayDenom μ θ)

/-- Total angular sweep `2 ∫₀^{π/2} dθ / √(rayDenom μ θ)` from infinity to infinity. -/
def rayTotalAngle (μ : ℝ) : ℝ :=
  2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), rayIntegrand μ θ

/-- Total bending angle `Δφ = rayTotalAngle μ - π`. -/
def rayDeflection (μ : ℝ) : ℝ :=
  rayTotalAngle μ - Real.pi

lemma rayWeight_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 ≤ (1 + s + s ^ 2) / (1 + s) ∧ (1 + s + s ^ 2) / (1 + s) ≤ 3 / 2 := by
  have h1ps : 0 < 1 + s := by linarith
  constructor
  · rw [le_div_iff₀ h1ps]; nlinarith [sq_nonneg s]
  · rw [div_le_iff₀ h1ps]; nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1)]

lemma rayDenom_bounds {μ θ : ℝ} (hμ0 : 0 ≤ μ) (hμ13 : μ < 1 / 3)
    (hsin0 : 0 ≤ Real.sin θ) :
    1 - 3 * μ ≤ rayDenom μ θ ∧
    0 < 1 - 3 * μ ∧
    0 < rayDenom μ θ ∧
    rayDenom μ θ ≤ 1 - 2 * μ ∧
    rayDenom μ θ ≤ 1 := by
  have hsin1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hw := rayWeight_bounds hsin0 hsin1
  have h1ps : 0 < 1 + Real.sin θ := by linarith
  have h1 : 1 - 3 * μ ≤ rayDenom μ θ := by
    unfold rayDenom
    have : 2 * μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)) ≤ 3 * μ := by
      nlinarith [hw.2]
    linarith [show 2 * μ * (1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ) =
      2 * μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)) by ring]
  have h2 : 0 < 1 - 3 * μ := by linarith
  have h3 : 0 < rayDenom μ θ := lt_of_lt_of_le h2 h1
  have h4 : rayDenom μ θ ≤ 1 - 2 * μ := by
    unfold rayDenom
    have : 2 * μ ≤ 2 * μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)) := by
      nlinarith [hw.1]
    linarith [show 2 * μ * (1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ) =
      2 * μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)) by ring]
  have h5 : rayDenom μ θ ≤ 1 := by linarith
  exact ⟨h1, h2, h3, h4, h5⟩

lemma rayDenom_at_zero (μ : ℝ) : rayDenom μ 0 = 1 - 2 * μ := by
  unfold rayDenom
  simp

lemma rayDenom_symm (μ θ : ℝ) : rayDenom μ (Real.pi - θ) = rayDenom μ θ := by
  unfold rayDenom
  rw [Real.sin_pi_sub]

lemma rayIntegrand_symm (μ θ : ℝ) : rayIntegrand μ (Real.pi - θ) = rayIntegrand μ θ := by
  unfold rayIntegrand
  rw [rayDenom_symm]

lemma continuousOn_rayDenom (μ : ℝ) : ContinuousOn (rayDenom μ) (Icc 0 Real.pi) := by
  unfold rayDenom
  refine continuousOn_const.sub (ContinuousOn.div ?_ ?_ ?_)
  · exact (continuousOn_const.mul ((continuousOn_const.add Real.continuous_sin.continuousOn).add
      ((Real.continuous_sin.pow 2).continuousOn)))
  · exact continuousOn_const.add Real.continuous_sin.continuousOn
  · intro θ hθ
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    linarith

lemma continuousOn_rayIntegrand {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ13 : μ < 1 / 3) :
    ContinuousOn (rayIntegrand μ) (Icc 0 Real.pi) := by
  unfold rayIntegrand
  refine continuousOn_const.div (continuousOn_rayDenom μ).sqrt ?_
  intro θ hθ
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  exact (Real.sqrt_pos.2 (rayDenom_bounds hμ0 hμ13 hs).2.2.1).ne'

lemma sin_gt_neg_quarter_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4)) :
    -1 / 4 < Real.sin θ := by
  rcases lt_or_ge θ 0 with hneg | hnn
  · have habs : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
    rw [abs_of_neg hneg] at habs
    have hlow : -Real.sin θ ≤ |Real.sin θ| := neg_le_abs (Real.sin θ)
    linarith [hθ.1]
  · rcases le_or_gt θ Real.pi with hle | hgt
    · have h0 := Real.sin_nonneg_of_nonneg_of_le_pi hnn hle
      linarith
    · have habs : |Real.sin (θ - Real.pi)| ≤ |θ - Real.pi| := Real.abs_sin_le_abs
      rw [Real.sin_sub_pi, abs_neg, abs_of_pos (sub_pos.2 hgt)] at habs
      have hlow : -Real.sin θ ≤ |Real.sin θ| := neg_le_abs (Real.sin θ)
      linarith [hθ.2]

lemma rayDenom_pos_Ioo {μ θ : ℝ} (hμ0 : 0 ≤ μ) (hμ13 : μ < 1 / 3)
    (hθ : θ ∈ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4)) :
    0 < rayDenom μ θ := by
  have hsin_gt : -1 / 4 < Real.sin θ := sin_gt_neg_quarter_Ioo hθ
  have h1ps : 0 < 1 + Real.sin θ := by linarith
  unfold rayDenom
  have hnum : (1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ) ≤ 3 / 2 := by
    rw [div_le_iff₀ h1ps]
    rcases le_or_gt 0 (Real.sin θ) with hs0 | hsneg
    · have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
      nlinarith [mul_nonneg (sub_nonneg.2 hsin_le) (by linarith : 0 ≤ 1 + 2 * Real.sin θ)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ -Real.sin θ) h1ps.le]
  have hterm : 2 * μ * (1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ) ≤ 3 * μ := by
    calc 2 * μ * (1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)
        = 2 * μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)) := by ring
      _ ≤ 2 * μ * (3 / 2) := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 3 * μ := by ring
  linarith

lemma continuousOn_rayIntegrand_Ioo {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ13 : μ < 1 / 3) :
    ContinuousOn (rayIntegrand μ) (Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4)) := by
  unfold rayIntegrand
  refine continuousOn_const.div (ContinuousOn.sqrt ?_) ?_
  · unfold rayDenom
    refine continuousOn_const.sub (ContinuousOn.div ?_ ?_ ?_)
    · exact continuousOn_const.mul ((continuousOn_const.add Real.continuous_sin.continuousOn).add
        ((Real.continuous_sin.pow 2).continuousOn))
    · exact continuousOn_const.add Real.continuous_sin.continuousOn
    · intro θ hθ; linarith [sin_gt_neg_quarter_Ioo hθ]
  · intro θ hθ
    exact (Real.sqrt_pos.2 (rayDenom_pos_Ioo hμ0 hμ13 hθ)).ne'

lemma continuousAt_rayIntegrand_Ioo {μ θ : ℝ} (hμ0 : 0 ≤ μ) (hμ13 : μ < 1 / 3)
    (hθ : θ ∈ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4)) :
    ContinuousAt (rayIntegrand μ) θ :=
  (continuousOn_rayIntegrand_Ioo hμ0 hμ13).continuousAt (isOpen_Ioo.mem_nhds hθ)

lemma rayTotalAngle_eq_pi_integral {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ13 : μ < 1 / 3) :
    rayTotalAngle μ = ∫ θ in (0 : ℝ)..Real.pi, rayIntegrand μ θ := by
  have hcont := continuousOn_rayIntegrand hμ0 hμ13
  have h1 : IntervalIntegrable (rayIntegrand μ) volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])]
    exact (hcont.mono (Icc_subset_Icc_right (by linarith [Real.pi_pos]))).integrableOn_Icc
  have h2 : IntervalIntegrable (rayIntegrand μ) volume (Real.pi / 2) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])]
    exact (hcont.mono (Icc_subset_Icc_left (by linarith [Real.pi_pos]))).integrableOn_Icc
  have hsym : ∫ θ in (Real.pi / 2)..Real.pi, rayIntegrand μ θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), rayIntegrand μ θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left (rayIntegrand μ) Real.pi
      (a := 0) (b := Real.pi / 2)
    have hl : (Real.pi - Real.pi / 2) = Real.pi / 2 := by ring
    have hr : (Real.pi - 0) = Real.pi := by ring
    rw [hl, hr] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr ?_
    intro θ _
    exact rayIntegrand_symm μ θ
  unfold rayTotalAngle
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hsym]
  ring

/-- **Smooth antiderivative** `F(θ) = -cos θ (1 + 1/(1 + sin θ))` of the first-order weight
`(1 + sin θ + sin² θ) / (1 + sin θ)` on `[0, π/2]`. -/
def rayFirstOrderAnti (θ : ℝ) : ℝ :=
  -Real.cos θ * (1 + 1 / (1 + Real.sin θ))

lemma rayFirstOrderAnti_hasDerivAt {θ : ℝ} (hsin : 1 + Real.sin θ ≠ 0) :
    HasDerivAt rayFirstOrderAnti ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)) θ := by
  have hcos : HasDerivAt (fun x => -Real.cos x) (Real.sin θ) θ := by
    have h := (Real.hasDerivAt_cos θ).fun_neg
    refine h.congr_deriv (by ring)
  have h1ps : HasDerivAt (fun x => 1 + Real.sin x) (Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).const_add 1
  have hinv : HasDerivAt (fun x => 1 + 1 / (1 + Real.sin x))
      (-Real.cos θ / (1 + Real.sin θ) ^ 2) θ := by
    have hdiv := (hasDerivAt_const θ (1 : ℝ)).div h1ps hsin
    refine (hdiv.const_add 1).congr_deriv ?_; ring
  have hmul := hcos.fun_mul hinv
  have hfun : (fun x => -Real.cos x * (1 + 1 / (1 + Real.sin x))) = rayFirstOrderAnti := rfl
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hsin]
  rw [hcos2]
  ring

theorem rayWeight_integral_eq_two :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ) = 2 := by
  have hcont : ContinuousOn (fun θ => (1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ))
      (Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.div ?_ (continuousOn_const.add Real.continuous_sin.continuousOn) ?_
    · exact (continuousOn_const.add Real.continuous_sin.continuousOn).add
        ((Real.continuous_sin.pow 2).continuousOn)
    · intro θ hθ
      have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      linarith
  have hd : ∀ θ ∈ uIcc 0 (Real.pi / 2),
      HasDerivAt rayFirstOrderAnti ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)) θ := by
    intro θ hθ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    exact rayFirstOrderAnti_hasDerivAt (by linarith)
  have hint : IntervalIntegrable (fun θ => (1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ))
      volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])]
    exact hcont.integrableOn_Icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  unfold rayFirstOrderAnti
  rw [Real.cos_pi_div_two, Real.cos_zero, Real.sin_zero]
  norm_num

private lemma null_cubic_factor_rayDenom {M u₀ u_val θ_val : ℝ} (hu₀ : 0 < u₀)
    (hu_nonneg : 0 ≤ u_val) (hsin : Real.sin θ_val = u_val / u₀) :
    2 * M * u_val ^ 3 - u_val ^ 2 + u₀ ^ 2 * (1 - 2 * M * u₀) =
      (u₀ ^ 2 - u_val ^ 2) * rayDenom (M * u₀) θ_val := by
  have hsum : u₀ + u_val ≠ 0 := by linarith
  have h1p : 1 + u_val / u₀ ≠ 0 := by positivity
  rw [null_cubic_factor hsum]
  congr 1
  unfold rayDenom
  rw [hsin]
  field_simp [hu₀.ne', hsum, h1p]

/-- **Universal half-ray turning angle** for ANY polar Fermat ray coming monotonically from
infinity to closest approach `1 / rayU0 M b`:
`φ σ₀ - φ_in = rayTotalAngle (M * rayU0 M b) / 2`. -/
theorem half_ray_angle_of_polar {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2)
    (ρ φ : ℝ → ℝ) (σ₀ φ_in : ℝ)
    (hρ_dom : ∀ σ ≤ σ₀, M / 2 < ρ σ)
    (hρ_diff : ∀ σ ≤ σ₀, DifferentiableAt ℝ ρ σ)
    (hφ_diff : ∀ σ ≤ σ₀, DifferentiableAt ℝ φ σ)
    (hAng : ∀ σ ≤ σ₀, n_tower M (ρ σ) * ρ σ ^ 2 * deriv φ σ = b)
    (hSpeed : ∀ σ ≤ σ₀, deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2 = 1)
    (hperi : arealR M (ρ σ₀) = 1 / rayU0 M b)
    (hR_range : ∀ σ < σ₀, 1 / rayU0 M b < arealR M (ρ σ))
    (hR_mono : ∀ σ < σ₀, deriv (fun s => arealR M (ρ s)) σ < 0)
    (hinf_R : Tendsto (fun σ => arealR M (ρ σ)) atBot atTop)
    (hinf_φ : Tendsto φ atBot (𝓝 φ_in)) :
    φ σ₀ - φ_in = rayTotalAngle (M * rayU0 M b) / 2 := by
  set u₀ := rayU0 M b
  set μ := M * u₀
  obtain ⟨hu₀_pos, hμ13, _, _⟩ := rayU0_spec hM hb_pos hb
  have hμ0 : 0 ≤ μ := by positivity
  let G : ℝ → ℝ := fun θ => ∫ s in (0 : ℝ)..θ, rayIntegrand μ s
  let u : ℝ → ℝ := fun σ => 1 / arealR M (ρ σ)
  let θ : ℝ → ℝ := fun σ => Real.arcsin (u σ / u₀)
  have hcont_f : ContinuousOn (rayIntegrand μ) (Icc 0 Real.pi) := continuousOn_rayIntegrand hμ0 hμ13
  have hcont_f_Ioo := continuousOn_rayIntegrand_Ioo hμ0 hμ13
  have hG_der : ∀ x ∈ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4),
      HasDerivAt G (rayIntegrand μ x) x := fun x hx => by
    have hcont_at := continuousAt_rayIntegrand_Ioo hμ0 hμ13 hx
    have hint : IntervalIntegrable (rayIntegrand μ) volume 0 x := by
      have hsub : uIcc 0 x ⊆ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4) := by
        intro y hy
        rcases le_total 0 x with h0x | hx0
        · rw [uIcc_of_le h0x] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
        · rw [uIcc_of_ge hx0] at hy; exact ⟨by linarith [hy.1, hx.1], by linarith [hy.2, Real.pi_pos]⟩
      rcases le_total 0 x with h0x | hx0
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0x]
        exact (hcont_f_Ioo.mono (by rw [uIcc_of_le h0x] at hsub; exact hsub)).integrableOn_Icc
      · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hx0).2
          ((hcont_f_Ioo.mono (by rw [uIcc_of_ge hx0] at hsub; exact hsub)).integrableOn_Icc)).symm
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hcont_f_Ioo.stronglyMeasurableAtFilter isOpen_Ioo x hx) hcont_at
  have hG_cont : ContinuousOn G (Icc 0 (Real.pi / 2)) := by
    intro x hx
    exact (hG_der x ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩).continuousAt.continuousWithinAt
  have hconst_sub : ∀ σ₁ < σ₀, (G (θ σ₀) - φ σ₀) - (G (θ σ₁) - φ σ₁) = 0 := by
    intro σ₁ hσ₁
    have hρ_cont : ContinuousOn ρ (Icc σ₁ σ₀) := fun σ hσ =>
      (hρ_diff σ hσ.2).continuousAt.continuousWithinAt
    have hφ_cont : ContinuousOn φ (Icc σ₁ σ₀) := fun σ hσ =>
      (hφ_diff σ hσ.2).continuousAt.continuousWithinAt
    have hR_pos_on : ∀ σ ∈ Icc σ₁ σ₀, 0 < arealR M (ρ σ) := fun σ hσ => by
      have hρp : 0 < ρ σ := by linarith [hρ_dom σ hσ.2]
      unfold arealR; positivity [psi_share_pos hM.le hρp]
    have hR_cont : ContinuousOn (fun σ => arealR M (ρ σ)) (Icc σ₁ σ₀) := by
      refine ContinuousOn.mul hρ_cont (ContinuousOn.pow ?_ 2)
      have hEq : Set.EqOn (fun σ => psi (M / ρ σ)) (fun σ => 1 + M / (2 * ρ σ)) (Icc σ₁ σ₀) :=
        fun σ _ => psi_isotropic M (ρ σ)
      refine ContinuousOn.congr ?_ hEq
      exact continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul hρ_cont)
        (fun σ hσ => (by linarith [hρ_dom σ hσ.2] : 2 * ρ σ ≠ 0)))
    have hu_cont : ContinuousOn u (Icc σ₁ σ₀) :=
      continuousOn_const.div hR_cont (fun σ hσ => (hR_pos_on σ hσ).ne')
    have hθ_cont : ContinuousOn θ (Icc σ₁ σ₀) :=
      Real.continuous_arcsin.continuousOn.comp (hu_cont.div_const u₀) (mapsTo_univ _ _)
    have hθ_maps : Set.MapsTo θ (Icc σ₁ σ₀) (Icc 0 (Real.pi / 2)) := by
      intro σ hσ
      have hR_pos : 0 < arealR M (ρ σ) := hR_pos_on σ hσ
      have hu_pos : 0 < u σ := one_div_pos.2 hR_pos
      have hu_le : u σ ≤ u₀ := by
        dsimp only [u]
        rcases eq_or_lt_of_le hσ.2 with rfl | hlt
        · rw [hperi, one_div_one_div]
        · have h1 := hR_range σ hlt
          rw [one_div_lt (by positivity) hR_pos] at h1
          exact h1.le
      have hratio0 : 0 ≤ u σ / u₀ := by positivity
      have hratio1 : u σ / u₀ ≤ 1 := (div_le_one hu₀_pos).2 hu_le
      exact ⟨Real.arcsin_nonneg.2 hratio0, Real.arcsin_le_pi_div_two _⟩
    have hdiff_cont : ContinuousOn (fun σ => G (θ σ) - φ σ) (Icc σ₁ σ₀) :=
      (hG_cont.comp hθ_cont hθ_maps).sub hφ_cont
    have hdiff_der : ∀ σ ∈ Ioo σ₁ σ₀, HasDerivAt (fun s => G (θ s) - φ s) 0 σ := by
      intro σ hσ
      have hσ_le : σ ≤ σ₀ := hσ.2.le
      have hρp : 0 < ρ σ := by linarith [hρ_dom σ hσ_le]
      have hhor : M < 2 * ρ σ := by linarith [hρ_dom σ hσ_le]
      have hR_pos : 0 < arealR M (ρ σ) := hR_pos_on σ (Ioo_subset_Icc_self hσ)
      have hR_der : HasDerivAt (fun s => arealR M (ρ s))
          (deriv (fun s => arealR M (ρ s)) σ) σ := by
        have hc := (arealR_hasDerivAt M (ρ σ) hM.le hρp).comp σ (hρ_diff σ hσ_le).hasDerivAt
        exact hc.congr_deriv hc.deriv.symm
      have hu_der : HasDerivAt u (-deriv (fun s => arealR M (ρ s)) σ / arealR M (ρ σ) ^ 2) σ := by
        have := (hasDerivAt_const σ (1 : ℝ)).div hR_der hR_pos.ne'
        refine this.congr_deriv ?_; ring
      set Rσ := arealR M (ρ σ)
      set Rdot := deriv (fun s => arealR M (ρ s)) σ
      set uσ := u σ
      have hRdot_neg : Rdot < 0 := hR_mono σ hσ.2
      have hu_dot_pos : 0 < -Rdot / Rσ ^ 2 := by
        have : 0 < -Rdot := by linarith
        positivity
      have hu_pos : 0 < uσ := one_div_pos.2 hR_pos
      have hu_lt : uσ < u₀ := by
        dsimp only [uσ, u]
        have h1 := hR_range σ hσ.2
        rwa [one_div_lt hu₀_pos hR_pos] at h1
      have hratio_bds : -1 < uσ / u₀ ∧ uσ / u₀ < 1 :=
        ⟨by linarith [show 0 < uσ / u₀ by positivity], (div_lt_one hu₀_pos).2 hu_lt⟩
      have hθ_der : HasDerivAt θ
          ((1 / Real.sqrt (1 - (uσ / u₀) ^ 2)) * ((-Rdot / Rσ ^ 2) / u₀)) σ := by
        have h1 := (Real.hasDerivAt_arcsin hratio_bds.1.ne' hratio_bds.2.ne).comp σ (hu_der.div_const u₀)
        exact h1
      have hsinθ : Real.sin (θ σ) = uσ / u₀ :=
        Real.sin_arcsin hratio_bds.1.le hratio_bds.2.le
      have hθ_mem : θ σ ∈ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4) := by
        have h0 : 0 < θ σ := Real.arcsin_pos.2 (by positivity)
        have hpi2 : θ σ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hratio_bds.2
        exact ⟨by linarith, by linarith [Real.pi_pos]⟩
      have hψ_pos : 0 < psi (M / ρ σ) := psi_share_pos hM.le hρp
      have hN_pos : 0 < N (M / ρ σ) := N_share_pos hM.le hρp hhor
      have hn_pos : 0 < n_tower M (ρ σ) := n_tower_pos hM.le hρp hhor
      have hφdot_pos : 0 < deriv φ σ := by
        have ha := hAng σ hσ_le
        have hmul : 0 < n_tower M (ρ σ) * ρ σ ^ 2 := by positivity
        have : deriv φ σ = b / (n_tower M (ρ σ) * ρ σ ^ 2) := by
          field_simp [hn_pos.ne', hρp.ne']; linarith
        rw [this]; positivity
      have hφ_eq : deriv φ σ = b * N (M / ρ σ) * psi (M / ρ σ) ^ 2 / Rσ ^ 2 := by
        have ha := hAng σ hσ_le
        rw [n_tower_eq_psi_sq_div_N hM.le hρp hhor] at ha
        have hRsq : Rσ ^ 2 = ρ σ ^ 2 * psi (M / ρ σ) ^ 4 := by unfold Rσ arealR; ring
        rw [hRsq]
        field_simp [hN_pos.ne', hψ_pos.ne', hρp.ne'] at ha ⊢
        linarith
      have hRdot_eq : Rdot = N (M / ρ σ) * psi (M / ρ σ) ^ 2 * deriv ρ σ :=
        ((arealR_hasDerivAt M (ρ σ) hM.le hρp).comp σ (hρ_diff σ hσ_le).hasDerivAt).deriv
      have hρφ_sq : ρ σ ^ 2 * deriv φ σ ^ 2 = b ^ 2 * N (M / ρ σ) ^ 2 / Rσ ^ 2 := by
        rw [hφ_eq]
        have hRsq : Rσ ^ 2 = ρ σ ^ 2 * psi (M / ρ σ) ^ 4 := by unfold Rσ arealR; ring
        field_simp [hR_pos.ne', hρp.ne', hψ_pos.ne']
        rw [← hRsq]
      have hNsq : N (M / ρ σ) ^ 2 = 1 - 2 * M * uσ := by
        have h1 : N (M / ρ σ) ^ 2 = 1 - 2 * M / Rσ := by unfold Rσ arealR; exact N_sq_areal M (ρ σ) hρp hM.le
        rw [h1]; dsimp only [uσ, u]; ring
      have hRdot_sq : (-Rdot / Rσ ^ 2) ^ 2 = deriv φ σ ^ 2 * (2 * M * uσ ^ 3 - uσ ^ 2 + 1 / b ^ 2) := by
        have hsp := hSpeed σ hσ_le
        rw [hρφ_sq, hNsq] at hsp
        have hρd : deriv ρ σ = -Rdot / (-(N (M / ρ σ) * psi (M / ρ σ) ^ 2)) := by
          have hnp := (N_mul_psi_sq_pos M (ρ σ) hM.le hρp hhor).ne'
          field_simp [hnp]; linarith [hRdot_eq]
        have h1 : deriv ρ σ ^ 2 = Rdot ^ 2 / (N (M / ρ σ) ^ 2 * psi (M / ρ σ) ^ 4) := by
          rw [hρd]; ring
        have h2 : (-Rdot / Rσ ^ 2) ^ 2 = (deriv ρ σ ^ 2) * (N (M / ρ σ) ^ 2 * psi (M / ρ σ) ^ 4) / Rσ ^ 4 := by
          rw [h1]; field_simp [hN_pos.ne', hψ_pos.ne', hR_pos.ne']
        rw [h2]
        have hsp' : deriv ρ σ ^ 2 = 1 - b ^ 2 * (1 - 2 * M * uσ) / Rσ ^ 2 := by linarith
        rw [hsp', hφ_eq]
        have hu_def : uσ = 1 / Rσ := rfl
        rw [hu_def]
        field_simp [hR_pos.ne', hb_pos.ne', hN_pos.ne', hψ_pos.ne']
        ring
      have hcub : 2 * M * uσ ^ 3 - uσ ^ 2 + 1 / b ^ 2 =
          (u₀ ^ 2 - uσ ^ 2) * rayDenom μ (θ σ) := by
        have h1b : 1 / b ^ 2 = u₀ ^ 2 * (1 - 2 * M * u₀) := by
          have hsp := (rayU0_spec hM hb_pos hb).2.2.1
          linarith
        rw [h1b]
        exact null_cubic_factor_rayDenom hu₀_pos hu_pos.le hsinθ
      have hu2_pos : 0 < u₀ ^ 2 - uσ ^ 2 := by
        have : uσ ^ 2 < u₀ ^ 2 := by nlinarith [hu_pos, hu_lt]
        linarith
      have hrad_pos : 0 < rayDenom μ (θ σ) := rayDenom_pos_Ioo hμ0 hμ13 hθ_mem
      have hsr_rad_pos : 0 < Real.sqrt (rayDenom μ (θ σ)) := Real.sqrt_pos.2 hrad_pos
      have hsr_1mc2 : Real.sqrt (1 - (uσ / u₀) ^ 2) =
          Real.sqrt (u₀ ^ 2 - uσ ^ 2) / u₀ := by
        have he : 1 - (uσ / u₀) ^ 2 = (u₀ ^ 2 - uσ ^ 2) / u₀ ^ 2 := by
          rw [div_pow, sub_div, div_self (pow_ne_zero 2 hu₀_pos.ne')]
        rw [he, Real.sqrt_div hu2_pos.le, Real.sqrt_sq hu₀_pos.le]
      have hsq_u : (-Rdot / Rσ ^ 2) =
          deriv φ σ * Real.sqrt (u₀ ^ 2 - uσ ^ 2) * Real.sqrt (rayDenom μ (θ σ)) := by
        have hsq_eq : (-Rdot / Rσ ^ 2) ^ 2 =
            (deriv φ σ * Real.sqrt (u₀ ^ 2 - uσ ^ 2) * Real.sqrt (rayDenom μ (θ σ))) ^ 2 := by
          rw [hRdot_sq, hcub, mul_pow, mul_pow, Real.sq_sqrt hu2_pos.le, Real.sq_sqrt hrad_pos.le]
          ring
        exact (sq_eq_sq₀ hu_dot_pos.le (by positivity)).1 hsq_eq
      have hθ_simp : (1 / Real.sqrt (1 - (uσ / u₀) ^ 2)) * ((-Rdot / Rσ ^ 2) / u₀) =
          deriv φ σ * Real.sqrt (rayDenom μ (θ σ)) := by
        rw [hsr_1mc2, hsq_u]
        have hsf_pos : 0 < Real.sqrt (u₀ ^ 2 - uσ ^ 2) := Real.sqrt_pos.2 hu2_pos
        calc (1 / (Real.sqrt (u₀ ^ 2 - uσ ^ 2) / u₀)) *
              (deriv φ σ * Real.sqrt (u₀ ^ 2 - uσ ^ 2) * Real.sqrt (rayDenom μ (θ σ)) / u₀)
            = (u₀ / Real.sqrt (u₀ ^ 2 - uσ ^ 2)) *
                (deriv φ σ * Real.sqrt (u₀ ^ 2 - uσ ^ 2) * Real.sqrt (rayDenom μ (θ σ)) / u₀) := by
              rw [one_div_div]
          _ = (u₀ / u₀) * (Real.sqrt (u₀ ^ 2 - uσ ^ 2) / Real.sqrt (u₀ ^ 2 - uσ ^ 2)) *
                (deriv φ σ * Real.sqrt (rayDenom μ (θ σ))) := by ring
          _ = deriv φ σ * Real.sqrt (rayDenom μ (θ σ)) := by
              rw [div_self hu₀_pos.ne', div_self hsf_pos.ne', one_mul, one_mul]
      have hGθ_der : HasDerivAt (fun s => G (θ s))
          (rayIntegrand μ (θ σ) * (deriv φ σ * Real.sqrt (rayDenom μ (θ σ)))) σ :=
        (hG_der (θ σ) hθ_mem).comp σ (hθ_der.congr_deriv hθ_simp)
      have hGθ_val : rayIntegrand μ (θ σ) * (deriv φ σ * Real.sqrt (rayDenom μ (θ σ))) = deriv φ σ := by
        unfold rayIntegrand
        field_simp [hsr_rad_pos.ne']
      exact ((hGθ_der.congr_deriv hGθ_val).sub (hφ_diff σ hσ_le).hasDerivAt).congr_deriv (sub_self _)
    obtain ⟨σ_m, _, hσ_m⟩ := exists_hasDerivAt_eq_slope (fun σ => G (θ σ) - φ σ) (fun _ => 0)
      hσ₁ hdiff_cont hdiff_der
    exact (div_eq_zero_iff.1 hσ_m.symm).resolve_right (sub_ne_zero.2 hσ₁.ne')
  have hθ₀ : θ σ₀ = Real.pi / 2 := by
    dsimp only [θ, u]
    rw [hperi, one_div_one_div, div_self hu₀_pos.ne', Real.arcsin_one]
  have hG_pi2 : G (Real.pi / 2) = rayTotalAngle μ / 2 := by
    unfold rayTotalAngle; dsimp only [G]; ring
  have h_eq_at : ∀ σ₁ < σ₀, rayTotalAngle μ / 2 - φ σ₀ = G (θ σ₁) - φ σ₁ := by
    intro σ₁ hσ₁
    have hc := hconst_sub σ₁ hσ₁
    rw [hθ₀, hG_pi2] at hc
    linarith
  have hu_tend : Tendsto u atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop hinf_R
  have hθ_tend : Tendsto θ atBot (𝓝 0) := by
    have h0 : (0 : ℝ) / u₀ = 0 := zero_div u₀
    have h := Real.continuous_arcsin.continuousAt.tendsto.comp (h0 ▸ hu_tend.div_const u₀)
    simpa only [θ, Function.comp_def, Real.arcsin_zero] using h
  have hG_at_0 : ContinuousAt G 0 :=
    (hG_der 0 ⟨by norm_num, by linarith [Real.pi_pos]⟩).continuousAt
  have hG_tend : Tendsto (fun σ => G (θ σ)) atBot (𝓝 0) := by
    have hG0 : G 0 = 0 := by dsimp only [G]; simp
    have h := hG_at_0.tendsto.comp hθ_tend
    simpa only [Function.comp_def, hG0] using h
  have h_rhs_tend : Tendsto (fun σ => G (θ σ) - φ σ) atBot (𝓝 (0 - φ_in)) :=
    hG_tend.sub hinf_φ
  have h_lhs_tend : Tendsto (fun σ => G (θ σ) - φ σ) atBot (𝓝 (rayTotalAngle μ / 2 - φ σ₀)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot σ₀] with σ₁ hσ₁
    exact h_eq_at σ₁ hσ₁
  have heq := tendsto_nhds_unique h_lhs_tend h_rhs_tend
  linarith

/-! ## 5. Existence of an actual global ray coming from infinity with impact parameter `b` -/

private def thetaXi (ξ : ℝ) : ℝ := Real.pi / 2 + Real.arctan ξ

private def uXi (u₀ ξ : ℝ) : ℝ := u₀ / Real.sqrt (1 + ξ ^ 2)

private def RXi (u₀ ξ : ℝ) : ℝ := Real.sqrt (1 + ξ ^ 2) / u₀

private def rhoXi (M u₀ ξ : ℝ) : ℝ := isoRho M (RXi u₀ ξ)

private def phiXi (μ ξ : ℝ) : ℝ := ∫ s in (0 : ℝ)..(thetaXi ξ), rayIntegrand μ s

private def sigmaDerivXi (M b u₀ μ ξ : ℝ) : ℝ :=
  1 / (b * u₀ ^ 2 * N (M / rhoXi M u₀ ξ) * psi (M / rhoXi M u₀ ξ) ^ 2 *
    Real.sqrt (rayDenom μ (thetaXi ξ)))

private def sigmaXi (M b u₀ μ ξ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..ξ, sigmaDerivXi M b u₀ μ y

private def tDerivXi (M b u₀ μ ξ : ℝ) : ℝ :=
  n_tower M (rhoXi M u₀ ξ) * sigmaDerivXi M b u₀ μ ξ

private def tXi (M b u₀ μ ξ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..ξ, tDerivXi M b u₀ μ y

private def lambdaDerivXi (M b u₀ μ ξ : ℝ) : ℝ :=
  1 / (b * u₀ ^ 2 * Real.sqrt (rayDenom μ (thetaXi ξ)))

private def lambdaXi (M b u₀ μ ξ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..ξ, lambdaDerivXi M b u₀ μ y

private lemma thetaXi_mem_Ioo (ξ : ℝ) : thetaXi ξ ∈ Ioo 0 Real.pi := by
  unfold thetaXi
  have ha := Real.arctan_lt_pi_div_two ξ
  have hb := Real.neg_pi_div_two_lt_arctan ξ
  exact ⟨by linarith, by linarith⟩

private lemma sin_thetaXi (ξ : ℝ) : Real.sin (thetaXi ξ) = 1 / Real.sqrt (1 + ξ ^ 2) := by
  unfold thetaXi
  rw [add_comm, Real.sin_add_pi_div_two, Real.cos_arctan]

private lemma cos_thetaXi (ξ : ℝ) : Real.cos (thetaXi ξ) = -(ξ / Real.sqrt (1 + ξ ^ 2)) := by
  unfold thetaXi
  rw [add_comm, Real.cos_add_pi_div_two, Real.sin_arctan]

private lemma thetaXi_hasDerivAt (ξ : ℝ) : HasDerivAt thetaXi (1 / (1 + ξ ^ 2)) ξ := by
  unfold thetaXi
  have h := (Real.hasDerivAt_arctan ξ).const_add (Real.pi / 2)
  refine h.congr_deriv ?_; ring

private lemma RXi_gt_3M {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2) (ξ : ℝ) :
    3 * M < RXi (rayU0 M b) ξ := by
  obtain ⟨hu₀_pos, hμ13, _, _⟩ := rayU0_spec hM hb_pos hb
  have hsq : 1 ≤ Real.sqrt (1 + ξ ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ξ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ])
  have h3M : 3 * M < 1 / rayU0 M b := by
    rw [lt_div_iff₀ hu₀_pos]
    linarith [hμ13]
  unfold RXi
  have : 1 / rayU0 M b ≤ Real.sqrt (1 + ξ ^ 2) / rayU0 M b :=
    div_le_div_of_nonneg_right hsq hu₀_pos.le
  linarith

private lemma rhoXi_ge_peri {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2) (ξ : ℝ) :
    rhoXi M (rayU0 M b) 0 ≤ rhoXi M (rayU0 M b) ξ := by
  obtain ⟨hu₀_pos, _, _, _⟩ := rayU0_spec hM hb_pos hb
  have hR0 : 2 * M < RXi (rayU0 M b) 0 := by linarith [RXi_gt_3M hM hb_pos hb 0]
  have hR_le : RXi (rayU0 M b) 0 ≤ RXi (rayU0 M b) ξ := by
    unfold RXi
    apply div_le_div_of_nonneg_right _ hu₀_pos.le
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ])
  have hsub_le : RXi (rayU0 M b) 0 * (RXi (rayU0 M b) 0 - 2 * M) ≤
      RXi (rayU0 M b) ξ * (RXi (rayU0 M b) ξ - 2 * M) := by
    nlinarith
  unfold rhoXi isoRho
  linarith [Real.sqrt_le_sqrt hsub_le]

private lemma continuous_rhoXi {M b : ℝ} (_hM : 0 < M) (_hb_pos : 0 < b) (_hb : 27 * M ^ 2 < b ^ 2) :
    Continuous (rhoXi M (rayU0 M b)) := by
  have hR_cont : Continuous (RXi (rayU0 M b)) := by unfold RXi; fun_prop
  unfold rhoXi isoRho
  refine Continuous.div_const ?_ 2
  refine (hR_cont.sub continuous_const).add (Continuous.sqrt ?_)
  exact hR_cont.mul (hR_cont.sub continuous_const)

private lemma continuous_sigmaDerivXi {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2) :
    Continuous (sigmaDerivXi M b (rayU0 M b) (M * rayU0 M b)) := by
  obtain ⟨hu₀_pos, hμ13, _, _⟩ := rayU0_spec hM hb_pos hb
  set u₀ := rayU0 M b
  set μ := M * u₀
  have hμ0 : 0 ≤ μ := by positivity
  have hρ_cont := continuous_rhoXi hM hb_pos hb
  have hN_cont : Continuous (fun ξ => N (M / rhoXi M u₀ ξ)) := by
    have heq : (fun ξ => N (M / rhoXi M u₀ ξ)) =
        fun ξ => (1 - M / (2 * rhoXi M u₀ ξ)) / (1 + M / (2 * rhoXi M u₀ ξ)) := by
      funext ξ
      have hρ := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
      have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
      have hU : -2 < M / rhoXi M u₀ ξ := by
        have : 0 ≤ M / rhoXi M u₀ ξ := by positivity
        linarith
      exact N_isotropic M (rhoXi M u₀ ξ) hU
    rw [heq]
    refine (continuous_const.sub (continuous_const.div (continuous_const.mul hρ_cont) ?_)).div
      (continuous_const.add (continuous_const.div (continuous_const.mul hρ_cont) ?_)) ?_
    · intro ξ
      have hρ := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
      have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
      change (2 : ℝ) * rhoXi M u₀ ξ ≠ 0
      positivity
    · intro ξ
      have hρ := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
      have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
      change (2 : ℝ) * rhoXi M u₀ ξ ≠ 0
      positivity
    · intro ξ
      have hρ := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
      have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
      change 1 + M / ((2 : ℝ) * rhoXi M u₀ ξ) ≠ 0
      positivity
  have hψ_cont : Continuous (fun ξ => psi (M / rhoXi M u₀ ξ)) := by
    have heq : (fun ξ => psi (M / rhoXi M u₀ ξ)) = fun ξ => 1 + M / (2 * rhoXi M u₀ ξ) := by
      funext ξ; exact psi_isotropic M (rhoXi M u₀ ξ)
    rw [heq]
    refine continuous_const.add (continuous_const.div (continuous_const.mul hρ_cont) ?_)
    intro ξ
    have hρ := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
    have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
    change (2 : ℝ) * rhoXi M u₀ ξ ≠ 0
    positivity
  have hs_cont : Continuous (fun ξ : ℝ => 1 / Real.sqrt (1 + ξ ^ 2)) :=
    continuous_const.div (Continuous.sqrt (by fun_prop))
      (fun ξ => (Real.sqrt_pos.2 (by positivity)).ne')
  have hden_cont : Continuous (fun ξ => rayDenom μ (thetaXi ξ)) := by
    have heq : (fun ξ => rayDenom μ (thetaXi ξ)) =
        fun ξ => 1 - 2 * μ * (1 + (1 / Real.sqrt (1 + ξ ^ 2)) + (1 / Real.sqrt (1 + ξ ^ 2)) ^ 2) /
          (1 + 1 / Real.sqrt (1 + ξ ^ 2)) := by
      funext ξ; unfold rayDenom; rw [sin_thetaXi]
    rw [heq]
    refine continuous_const.sub (Continuous.div ?_ ?_ ?_)
    · exact continuous_const.mul ((continuous_const.add hs_cont).add (hs_cont.pow 2))
    · exact continuous_const.add hs_cont
    · intro ξ; positivity
  unfold sigmaDerivXi
  refine continuous_const.div ?_ ?_
  · exact (((continuous_const.mul hN_cont).mul (hψ_cont.pow 2)).mul hden_cont.sqrt)
  · intro ξ
    have hρ := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
    have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
    have hhor : M < 2 * rhoXi M u₀ ξ := by unfold rhoXi; linarith
    have hN := N_share_pos hM.le hρp hhor
    have hψ := psi_share_pos hM.le hρp
    have hsin : 0 ≤ Real.sin (thetaXi ξ) := by rw [sin_thetaXi]; positivity
    have hrad := (rayDenom_bounds hμ0 hμ13 hsin).2.2.1
    have hsr : 0 < Real.sqrt (rayDenom μ (thetaXi ξ)) := Real.sqrt_pos.2 hrad
    change b * u₀ ^ 2 * N (M / rhoXi M u₀ ξ) * psi (M / rhoXi M u₀ ξ) ^ 2 *
      Real.sqrt (rayDenom μ (thetaXi ξ)) ≠ 0
    positivity

private lemma sigmaDerivXi_ge_const {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2) :
    let u₀ := rayU0 M b
    let μ := M * u₀
    let cσ := 1 / (b * u₀ ^ 2 * psi (M / rhoXi M u₀ 0) ^ 2)
    0 < cσ ∧ ∀ ξ : ℝ, cσ ≤ sigmaDerivXi M b u₀ μ ξ := by
  obtain ⟨hu₀_pos, hμ13, _, _⟩ := rayU0_spec hM hb_pos hb
  set u₀ := rayU0 M b
  set μ := M * u₀
  have hμ0 : 0 ≤ μ := by positivity
  have hρ0 := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb 0] : 2 * M < RXi u₀ 0)
  have hρ0_pos : 0 < rhoXi M u₀ 0 := by unfold rhoXi; linarith
  have hψ0_pos : 0 < psi (M / rhoXi M u₀ 0) := psi_share_pos hM.le hρ0_pos
  set cσ := 1 / (b * u₀ ^ 2 * psi (M / rhoXi M u₀ 0) ^ 2)
  refine ⟨by positivity, fun ξ => ?_⟩
  have hρ := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
  have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
  have hhor : M < 2 * rhoXi M u₀ ξ := by unfold rhoXi; linarith
  have hNpos : 0 < N (M / rhoXi M u₀ ξ) := N_share_pos hM.le hρp hhor
  have hNle : N (M / rhoXi M u₀ ξ) ≤ 1 := by
    have hU : -2 < M / rhoXi M u₀ ξ := by
      have : 0 ≤ M / rhoXi M u₀ ξ := by positivity
      linarith
    rw [N_isotropic M (rhoXi M u₀ ξ) hU, div_le_one (by positivity)]
    have : 0 ≤ M / (2 * rhoXi M u₀ ξ) := by positivity
    linarith
  have hψ_le : psi (M / rhoXi M u₀ ξ) ≤ psi (M / rhoXi M u₀ 0) := by
    rw [psi_isotropic, psi_isotropic]
    have hle := rhoXi_ge_peri hM hb_pos hb ξ
    have hdiv : M / (2 * rhoXi M u₀ ξ) ≤ M / (2 * rhoXi M u₀ 0) :=
      div_le_div_of_nonneg_left hM.le (by positivity) (by linarith)
    linarith
  have hψpos : 0 < psi (M / rhoXi M u₀ ξ) := psi_share_pos hM.le hρp
  have hψsq_le : psi (M / rhoXi M u₀ ξ) ^ 2 ≤ psi (M / rhoXi M u₀ 0) ^ 2 := by nlinarith
  have hsin : 0 ≤ Real.sin (thetaXi ξ) := by rw [sin_thetaXi]; positivity
  have hrad := rayDenom_bounds hμ0 hμ13 hsin
  have hsr_pos : 0 < Real.sqrt (rayDenom μ (thetaXi ξ)) := Real.sqrt_pos.2 hrad.2.2.1
  have hsr_le : Real.sqrt (rayDenom μ (thetaXi ξ)) ≤ 1 := Real.sqrt_le_one.2 hrad.2.2.2.2
  have hden_pos : 0 < b * u₀ ^ 2 * N (M / rhoXi M u₀ ξ) * psi (M / rhoXi M u₀ ξ) ^ 2 *
      Real.sqrt (rayDenom μ (thetaXi ξ)) := by positivity
  have hden_le : b * u₀ ^ 2 * N (M / rhoXi M u₀ ξ) * psi (M / rhoXi M u₀ ξ) ^ 2 *
      Real.sqrt (rayDenom μ (thetaXi ξ)) ≤ b * u₀ ^ 2 * psi (M / rhoXi M u₀ 0) ^ 2 := by
    have h1 : N (M / rhoXi M u₀ ξ) * psi (M / rhoXi M u₀ ξ) ^ 2 ≤ psi (M / rhoXi M u₀ 0) ^ 2 := by
      nlinarith
    have h2 : N (M / rhoXi M u₀ ξ) * psi (M / rhoXi M u₀ ξ) ^ 2 * Real.sqrt (rayDenom μ (thetaXi ξ)) ≤
        psi (M / rhoXi M u₀ 0) ^ 2 := by
      calc N (M / rhoXi M u₀ ξ) * psi (M / rhoXi M u₀ ξ) ^ 2 * Real.sqrt (rayDenom μ (thetaXi ξ))
          ≤ N (M / rhoXi M u₀ ξ) * psi (M / rhoXi M u₀ ξ) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hsr_le (by positivity)
        _ ≤ psi (M / rhoXi M u₀ 0) ^ 2 := by linarith
    nlinarith [show 0 < b * u₀ ^ 2 by positivity]
  unfold sigmaDerivXi
  exact one_div_le_one_div_of_le hden_pos hden_le

private lemma continuous_tDerivXi {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2) :
    Continuous (tDerivXi M b (rayU0 M b) (M * rayU0 M b)) := by
  set u₀ := rayU0 M b
  set μ := M * u₀
  have hρ_cont := continuous_rhoXi hM hb_pos hb
  have hn_cont : Continuous (fun ξ => n_tower M (rhoXi M u₀ ξ)) := by
    have heq : (fun ξ => n_tower M (rhoXi M u₀ ξ)) =
        fun ξ => (2 * rhoXi M u₀ ξ + M) ^ 3 / (4 * rhoXi M u₀ ξ ^ 2 * (2 * rhoXi M u₀ ξ - M)) := by
      funext ξ
      have hρ := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
      have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
      have hhor : M < 2 * rhoXi M u₀ ξ := by unfold rhoXi; linarith
      exact n_tower_eq_rational hM.le hρp hhor
    rw [heq]
    refine (((hρ_cont.const_mul 2).add continuous_const).pow 3).div
      (((hρ_cont.pow 2).const_mul 4).mul ((hρ_cont.const_mul 2).sub continuous_const)) ?_
    intro ξ
    have hρ := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
    have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
    unfold rhoXi at hρ hρp ⊢
    nlinarith [sq_pos_of_pos hρp]
  exact hn_cont.mul (continuous_sigmaDerivXi hM hb_pos hb)

private lemma continuous_lambdaDerivXi {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2) :
    Continuous (lambdaDerivXi M b (rayU0 M b) (M * rayU0 M b)) := by
  obtain ⟨_, hμ13, _, _⟩ := rayU0_spec hM hb_pos hb
  set u₀ := rayU0 M b
  set μ := M * u₀
  have hμ0 : 0 ≤ μ := by positivity
  have hs_cont : Continuous (fun ξ : ℝ => 1 / Real.sqrt (1 + ξ ^ 2)) :=
    continuous_const.div (Continuous.sqrt (by fun_prop))
      (fun ξ => (Real.sqrt_pos.2 (by positivity)).ne')
  have hden_cont : Continuous (fun ξ => rayDenom μ (thetaXi ξ)) := by
    have heq : (fun ξ => rayDenom μ (thetaXi ξ)) =
        fun ξ => 1 - 2 * μ * (1 + (1 / Real.sqrt (1 + ξ ^ 2)) + (1 / Real.sqrt (1 + ξ ^ 2)) ^ 2) /
          (1 + 1 / Real.sqrt (1 + ξ ^ 2)) := by
      funext ξ; unfold rayDenom; rw [sin_thetaXi]
    rw [heq]
    refine continuous_const.sub (Continuous.div ?_ ?_ ?_)
    · exact continuous_const.mul ((continuous_const.add hs_cont).add (hs_cont.pow 2))
    · exact continuous_const.add hs_cont
    · intro ξ; positivity
  unfold lambdaDerivXi
  refine continuous_const.div (continuous_const.mul hden_cont.sqrt) ?_
  intro ξ
  have hu₀_pos := (rayU0_spec hM hb_pos hb).1
  have hsin : 0 ≤ Real.sin (thetaXi ξ) := by rw [sin_thetaXi]; positivity
  have hsr : 0 < Real.sqrt (rayDenom μ (thetaXi ξ)) :=
    Real.sqrt_pos.2 (rayDenom_bounds hμ0 hμ13 hsin).2.2.1
  change b * u₀ ^ 2 * Real.sqrt (rayDenom μ (thetaXi ξ)) ≠ 0
  positivity

private lemma hasDerivAt_rho_vel_xi {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2)
    (ξ : ℝ) :
    let u₀ := rayU0 M b
    let μ := M * u₀
    HasDerivAt (fun x => b * u₀ * (x / Real.sqrt (1 + x ^ 2)) * Real.sqrt (rayDenom μ (thetaXi x)))
      (b * uXi u₀ ξ * (1 - 3 * M * uXi u₀ ξ) /
        ((1 + ξ ^ 2) * Real.sqrt (rayDenom μ (thetaXi ξ)))) ξ := by
  obtain ⟨hu₀_pos, hμ13, _, _⟩ := rayU0_spec hM hb_pos hb
  set u₀ := rayU0 M b
  set μ := M * u₀
  have hμ0 : 0 ≤ μ := by positivity
  have h1x : 0 < 1 + ξ ^ 2 := by positivity
  have hsr1 : 0 < Real.sqrt (1 + ξ ^ 2) := Real.sqrt_pos.2 h1x
  have hsq1 : Real.sqrt (1 + ξ ^ 2) ^ 2 = 1 + ξ ^ 2 := Real.sq_sqrt h1x.le
  have hs_der : HasDerivAt (fun x : ℝ => 1 / Real.sqrt (1 + x ^ 2))
      (-(ξ / (Real.sqrt (1 + ξ ^ 2) ^ 3))) ξ := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * ξ) ξ := by
      simpa using (hasDerivAt_pow 2 ξ).const_add 1
    have h2 := h1.sqrt h1x.ne'
    have h3 := (hasDerivAt_const ξ (1 : ℝ)).div h2 hsr1.ne'
    refine h3.congr_deriv ?_
    field_simp [hsr1.ne']
    rw [hsq1]
    ring
  have hc_der : HasDerivAt (fun x : ℝ => x / Real.sqrt (1 + x ^ 2))
      (1 / Real.sqrt (1 + ξ ^ 2) ^ 3) ξ := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * ξ) ξ := by
      simpa using (hasDerivAt_pow 2 ξ).const_add 1
    have h2 := h1.sqrt h1x.ne'
    have h3 := (hasDerivAt_id' ξ).div h2 hsr1.ne'
    refine h3.congr_deriv ?_
    field_simp [hsr1.ne']
    rw [hsq1]
    ring
  set s := 1 / Real.sqrt (1 + ξ ^ 2)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have h1ps : 0 < 1 + s := by linarith
  have hw_der : HasDerivAt (fun y : ℝ => (1 + y + y ^ 2) / (1 + y))
      (s * (2 + s) / (1 + s) ^ 2) s := by
    have hnum : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2) (1 + 2 * s) s := by
      have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 s := by
        simpa using (hasDerivAt_id' s).const_add 1
      have hb : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s)
      exact (ha.fun_add hb).congr_deriv (by ring)
    have hden : HasDerivAt (fun y : ℝ => 1 + y) 1 s := by
      simpa using (hasDerivAt_id' s).const_add 1
    refine (hnum.fun_div hden h1ps.ne').congr_deriv ?_
    field_simp [h1ps.ne']
    ring
  have hw_comp : HasDerivAt ((fun y : ℝ => (1 + y + y ^ 2) / (1 + y)) ∘
      (fun x : ℝ => 1 / Real.sqrt (1 + x ^ 2)))
      ((s * (2 + s) / (1 + s) ^ 2) * (-(ξ / Real.sqrt (1 + ξ ^ 2) ^ 3))) ξ :=
    hw_der.comp ξ hs_der
  have hden_eq : (fun x => 1 - 2 * μ * ((fun y : ℝ => (1 + y + y ^ 2) / (1 + y))
      (1 / Real.sqrt (1 + x ^ 2)))) =
      (fun x => rayDenom μ (thetaXi x)) := by
    funext x; unfold rayDenom; rw [sin_thetaXi]; ring
  have hden_der : HasDerivAt (fun x => rayDenom μ (thetaXi x))
      (-(2 * μ * (s * (2 + s) / (1 + s) ^ 2) * (-(ξ / Real.sqrt (1 + ξ ^ 2) ^ 3)))) ξ := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * μ * ((fun y : ℝ => (1 + y + y ^ 2) / (1 + y))
        (1 / Real.sqrt (1 + x ^ 2))))
        (-(2 * μ * (s * (2 + s) / (1 + s) ^ 2) * (-(ξ / Real.sqrt (1 + ξ ^ 2) ^ 3)))) ξ := by
      refine ((hw_comp.const_mul (2 * μ)).const_sub 1).congr_deriv ?_
      ring
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x => (congrFun hden_eq x).symm)
  have hsin : 0 ≤ Real.sin (thetaXi ξ) := by rw [sin_thetaXi]; positivity
  have hrad_pos : 0 < rayDenom μ (thetaXi ξ) := (rayDenom_bounds hμ0 hμ13 hsin).2.2.1
  have hsr_rad_pos : 0 < Real.sqrt (rayDenom μ (thetaXi ξ)) := Real.sqrt_pos.2 hrad_pos
  have hsr_den_der := hden_der.sqrt hrad_pos.ne'
  have hprod := (hc_der.const_mul (b * u₀)).fun_mul hsr_den_der
  refine hprod.congr_deriv ?_
  have hsq_rad : Real.sqrt (rayDenom μ (thetaXi ξ)) ^ 2 = rayDenom μ (thetaXi ξ) :=
    Real.sq_sqrt hrad_pos.le
  have hrad_val : rayDenom μ (thetaXi ξ) = 1 - 2 * μ * (1 + s + s ^ 2) / (1 + s) := by
    unfold rayDenom; rw [sin_thetaXi]
  have hs_sq : s ^ 2 * (1 + ξ ^ 2) = 1 := by
    dsimp only [s]; rw [div_pow, one_pow, hsq1]; field_simp [h1x.ne']
  have hsr3 : Real.sqrt (1 + ξ ^ 2) ^ 3 = (1 + ξ ^ 2) * Real.sqrt (1 + ξ ^ 2) := by
    calc Real.sqrt (1 + ξ ^ 2) ^ 3 = Real.sqrt (1 + ξ ^ 2) ^ 2 * Real.sqrt (1 + ξ ^ 2) := by ring
      _ = (1 + ξ ^ 2) * Real.sqrt (1 + ξ ^ 2) := by rw [hsq1]
  have hMμ : μ = M * u₀ := rfl
  have hξ2_eq : ξ ^ 2 = (1 - s ^ 2) / s ^ 2 := by
    field_simp [hs_pos.ne']; linarith [hs_sq]
  have hsr_eq : Real.sqrt (1 + ξ ^ 2) = 1 / s := by
    dsimp only [s]; rw [one_div_one_div]
  unfold uXi
  change b * u₀ * (1 / Real.sqrt (1 + ξ ^ 2) ^ 3) * Real.sqrt (rayDenom μ (thetaXi ξ)) +
      b * u₀ * (ξ / Real.sqrt (1 + ξ ^ 2)) *
        (-(2 * μ * (s * (2 + s) / (1 + s) ^ 2) * (-(ξ / Real.sqrt (1 + ξ ^ 2) ^ 3))) /
          (2 * Real.sqrt (rayDenom μ (thetaXi ξ)))) =
    b * (u₀ / Real.sqrt (1 + ξ ^ 2)) * (1 - 3 * M * (u₀ / Real.sqrt (1 + ξ ^ 2))) /
      ((1 + ξ ^ 2) * Real.sqrt (rayDenom μ (thetaXi ξ)))
  rw [hsr3]
  field_simp [hsr_rad_pos.ne', h1x.ne', hsr1.ne', h1ps.ne']
  rw [hsq_rad, hrad_val, hsr_eq, hξ2_eq, hMμ]
  field_simp [hs_pos.ne', h1ps.ne']
  ring

private lemma ray_binet_inverse {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2) :
    let u₀ := rayU0 M b
    let μ := M * u₀
    let Δφ := rayDeflection μ
    ∃ u_ang u_ang' u_ang'' : ℝ → ℝ,
      (∀ ψ ∈ Ioo 0 (Real.pi + Δφ),
        HasDerivAt u_ang (u_ang' ψ) ψ ∧
        HasDerivAt u_ang' (u_ang'' ψ) ψ ∧
        u_ang'' ψ + u_ang ψ = 3 * M * u_ang ψ ^ 2) ∧
      (∀ θ ∈ Ioo 0 Real.pi, u_ang (∫ s in (0 : ℝ)..θ, rayIntegrand μ s) = u₀ * Real.sin θ) := by
  obtain ⟨hu₀_pos, hμ13, _, _⟩ := rayU0_spec hM hb_pos hb
  set u₀ := rayU0 M b
  set μ := M * u₀
  set Δφ := rayDeflection μ
  have hμ0 : 0 ≤ μ := by positivity
  have hpi_dphi : Real.pi + Δφ = rayTotalAngle μ := by dsimp only [Δφ]; unfold rayDeflection; ring
  let phiTheta_ray : ℝ → ℝ := fun θ => ∫ s in (0 : ℝ)..θ, rayIntegrand μ s
  have hcont_Ioo := continuousOn_rayIntegrand_Ioo hμ0 hμ13
  have hG_der : ∀ θ ∈ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4),
      HasDerivAt phiTheta_ray (rayIntegrand μ θ) θ := fun θ hθ => by
    have hcont_at := continuousAt_rayIntegrand_Ioo hμ0 hμ13 hθ
    have hint : IntervalIntegrable (rayIntegrand μ) volume 0 θ := by
      have hsub : uIcc 0 θ ⊆ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4) := by
        intro y hy
        rcases le_total 0 θ with h0θ | hθ0
        · rw [uIcc_of_le h0θ] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2, hθ.2]⟩
        · rw [uIcc_of_ge hθ0] at hy; exact ⟨by linarith [hy.1, hθ.1], by linarith [hy.2, Real.pi_pos]⟩
      rcases le_total 0 θ with h0θ | hθ0
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0θ]
        exact (hcont_Ioo.mono (by rw [uIcc_of_le h0θ] at hsub; exact hsub)).integrableOn_Icc
      · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hθ0).2
          ((hcont_Ioo.mono (by rw [uIcc_of_ge hθ0] at hsub; exact hsub)).integrableOn_Icc)).symm
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo θ hθ) hcont_at
  have hphi_strict : StrictMonoOn phiTheta_ray (Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) ?_ ?_
    · intro θ hθ
      exact (hG_der θ ⟨lt_of_lt_of_le (by norm_num) hθ.1,
        lt_of_le_of_lt hθ.2 (lt_add_of_pos_right Real.pi (by norm_num))⟩).continuousAt.continuousWithinAt
    · intro θ hθ
      rw [interior_Icc] at hθ
      rw [(hG_der θ ⟨lt_trans (by norm_num) hθ.1,
        lt_trans hθ.2 (lt_add_of_pos_right Real.pi (by norm_num))⟩).deriv]
      unfold rayIntegrand
      have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le
      exact one_div_pos.2 (Real.sqrt_pos.2 (rayDenom_bounds hμ0 hμ13 hsin).2.2.1)
  have hphi_cont_Icc : ContinuousOn phiTheta_ray (Icc 0 Real.pi) := fun θ hθ =>
    (hG_der θ ⟨lt_of_lt_of_le (by norm_num) hθ.1,
      lt_of_le_of_lt hθ.2 (lt_add_of_pos_right Real.pi (by norm_num))⟩).continuousAt.continuousWithinAt
  have hphi_0 : phiTheta_ray 0 = 0 := by dsimp only [phiTheta_ray]; simp
  have hphi_pi : phiTheta_ray Real.pi = Real.pi + Δφ := by
    rw [hpi_dphi, rayTotalAngle_eq_pi_integral hμ0 hμ13]
  have hsurj : ∀ ψ ∈ Ioo 0 (Real.pi + Δφ), ∃ θ ∈ Ioo 0 Real.pi, phiTheta_ray θ = ψ := by
    intro ψ hψ
    have hivt := intermediate_value_Ioo Real.pi_pos.le hphi_cont_Icc
    rw [hphi_0, hphi_pi] at hivt
    exact hivt hψ
  let θ_of_ψ : ℝ → ℝ := fun ψ =>
    if h : ψ ∈ Ioo 0 (Real.pi + Δφ) then Classical.choose (hsurj ψ h) else Real.pi / 2
  have hθ_mem : ∀ ψ ∈ Ioo 0 (Real.pi + Δφ), θ_of_ψ ψ ∈ Ioo 0 Real.pi := fun ψ hψ => by
    dsimp only [θ_of_ψ]; rw [dif_pos hψ]; exact (Classical.choose_spec (hsurj ψ hψ)).1
  have hθ_inv : ∀ ψ ∈ Ioo 0 (Real.pi + Δφ), phiTheta_ray (θ_of_ψ ψ) = ψ := fun ψ hψ => by
    dsimp only [θ_of_ψ]; rw [dif_pos hψ]; exact (Classical.choose_spec (hsurj ψ hψ)).2
  have hθ_left : ∀ θ ∈ Ioo 0 Real.pi, θ_of_ψ (phiTheta_ray θ) = θ := fun θ hθ => by
    have hmem : phiTheta_ray θ ∈ Ioo 0 (Real.pi + Δφ) := by
      rw [← hphi_0, ← hphi_pi]
      exact ⟨hphi_strict ⟨le_refl 0, Real.pi_pos.le⟩ (Ioo_subset_Icc_self hθ) hθ.1,
        hphi_strict (Ioo_subset_Icc_self hθ) ⟨Real.pi_pos.le, le_refl Real.pi⟩ hθ.2⟩
    exact hphi_strict.injOn (Ioo_subset_Icc_self (hθ_mem _ hmem)) (Ioo_subset_Icc_self hθ)
      (hθ_inv _ hmem)
  have hθ_contOn : ContinuousOn θ_of_ψ (Ioo 0 (Real.pi + Δφ)) := by
    intro ψ hψ
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    set θ := θ_of_ψ ψ
    have hθ_in : θ ∈ Ioo 0 Real.pi := hθ_mem ψ hψ
    set θ₁ := max (θ / 2) (θ - ε / 2)
    set θ₂ := min ((θ + Real.pi) / 2) (θ + ε / 2)
    have hθ₁_lt : θ₁ < θ := max_lt (by linarith [hθ_in.1]) (by linarith)
    have hθ₂_gt : θ < θ₂ := lt_min (by linarith [hθ_in.2]) (by linarith)
    have hθ₁_mem : θ₁ ∈ Ioo 0 Real.pi :=
      ⟨lt_of_lt_of_le (by linarith [hθ_in.1]) (le_max_left _ _), lt_trans hθ₁_lt hθ_in.2⟩
    have hθ₂_mem : θ₂ ∈ Ioo 0 Real.pi :=
      ⟨lt_trans hθ_in.1 hθ₂_gt, lt_of_le_of_lt (min_le_left _ _) (by linarith [hθ_in.2])⟩
    have hψ₁ : phiTheta_ray θ₁ < ψ := by
      rw [← hθ_inv ψ hψ]
      exact hphi_strict (Ioo_subset_Icc_self hθ₁_mem) (Ioo_subset_Icc_self hθ_in) hθ₁_lt
    have hψ₂ : ψ < phiTheta_ray θ₂ := by
      rw [← hθ_inv ψ hψ]
      exact hphi_strict (Ioo_subset_Icc_self hθ_in) (Ioo_subset_Icc_self hθ₂_mem) hθ₂_gt
    set δ := min (min (ψ - phiTheta_ray θ₁) (phiTheta_ray θ₂ - ψ))
      (min ψ (Real.pi + Δφ - ψ))
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min hψ.1 (by linarith [hψ.2]))
    refine ⟨δ, hδ_pos, fun ψ' hψ' => ?_⟩
    rw [Real.dist_eq] at hψ' ⊢
    have h12 := abs_lt.1 hψ'
    have hψ'_mem : ψ' ∈ Ioo 0 (Real.pi + Δφ) := by
      have hδ1 : δ ≤ ψ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ2 : δ ≤ Real.pi + Δφ - ψ := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [h12.1], by linarith [h12.2]⟩
    have hψ'_lt₁ : phiTheta_ray θ₁ < ψ' := by
      have hδ1 : δ ≤ ψ - phiTheta_ray θ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith [h12.1]
    have hψ'_lt₂ : ψ' < phiTheta_ray θ₂ := by
      have hδ2 : δ ≤ phiTheta_ray θ₂ - ψ := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith [h12.2]
    have hθ'_mem : θ_of_ψ ψ' ∈ Ioo 0 Real.pi := hθ_mem ψ' hψ'_mem
    have hθ'_gt₁ : θ₁ < θ_of_ψ ψ' := by
      by_contra hle; push Not at hle
      rcases hle.eq_or_lt with heq | hlt
      · rw [← heq, hθ_inv ψ' hψ'_mem] at hψ'_lt₁; exact lt_irrefl _ hψ'_lt₁
      · have := hphi_strict (Ioo_subset_Icc_self hθ'_mem) (Ioo_subset_Icc_self hθ₁_mem) hlt
        rw [hθ_inv ψ' hψ'_mem] at this; linarith
    have hθ'_lt₂ : θ_of_ψ ψ' < θ₂ := by
      by_contra hle; push Not at hle
      rcases hle.eq_or_lt with heq | hlt
      · rw [heq, hθ_inv ψ' hψ'_mem] at hψ'_lt₂; exact lt_irrefl _ hψ'_lt₂
      · have := hphi_strict (Ioo_subset_Icc_self hθ₂_mem) (Ioo_subset_Icc_self hθ'_mem) hlt
        rw [hθ_inv ψ' hψ'_mem] at this; linarith
    have hε1 : θ - ε < θ_of_ψ ψ' := by
      have : θ - ε / 2 ≤ θ₁ := le_max_right _ _; linarith
    have hε2 : θ_of_ψ ψ' < θ + ε := by
      have : θ₂ ≤ θ + ε / 2 := min_le_right _ _; linarith
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hθ_der : ∀ ψ ∈ Ioo 0 (Real.pi + Δφ),
      HasDerivAt θ_of_ψ (Real.sqrt (rayDenom μ (θ_of_ψ ψ))) ψ := fun ψ hψ => by
    have hmem := hθ_mem ψ hψ
    have hsin : 0 ≤ Real.sin (θ_of_ψ ψ) := Real.sin_nonneg_of_nonneg_of_le_pi hmem.1.le hmem.2.le
    have hrad := (rayDenom_bounds hμ0 hμ13 hsin).2.2.1
    have hsr := Real.sqrt_pos.2 hrad
    have hne : rayIntegrand μ (θ_of_ψ ψ) ≠ 0 := by unfold rayIntegrand; positivity
    have hcont_at : ContinuousAt θ_of_ψ ψ :=
      (hθ_contOn ψ hψ).continuousAt (isOpen_Ioo.mem_nhds hψ)
    have hev : ∀ᶠ y in 𝓝 ψ, phiTheta_ray (θ_of_ψ y) = y := by
      filter_upwards [isOpen_Ioo.mem_nhds hψ] with y hy
      exact hθ_inv y hy
    have hinv := (hG_der (θ_of_ψ ψ) ⟨lt_trans (by norm_num) hmem.1,
      lt_trans hmem.2 (lt_add_of_pos_right Real.pi (by norm_num))⟩).of_local_left_inverse
      hcont_at hne hev
    refine hinv.congr_deriv ?_
    unfold rayIntegrand
    field_simp [hsr.ne']
  let u_ang : ℝ → ℝ := fun ψ => u₀ * Real.sin (θ_of_ψ ψ)
  let u_ang' : ℝ → ℝ := fun ψ => u₀ * Real.cos (θ_of_ψ ψ) * Real.sqrt (rayDenom μ (θ_of_ψ ψ))
  let u_ang'' : ℝ → ℝ := fun ψ => 3 * M * u_ang ψ ^ 2 - u_ang ψ
  refine ⟨u_ang, u_ang', u_ang'', ?_, ?_⟩
  · intro ψ hψ
    set s := θ_of_ψ ψ
    have hs_mem := hθ_mem ψ hψ
    have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs_mem.1.le hs_mem.2.le
    have hrad := (rayDenom_bounds hμ0 hμ13 hsin).2.2.1
    have hsr := Real.sqrt_pos.2 hrad
    have hu_der : HasDerivAt u_ang (u_ang' ψ) ψ := by
      have h1 := ((Real.hasDerivAt_sin s).const_mul u₀).comp ψ (hθ_der ψ hψ)
      refine h1.congr_deriv ?_
      dsimp only [u_ang']
    have hden_s_der : HasDerivAt (rayDenom μ)
        (-(2 * μ * (Real.sin s * (2 + Real.sin s) / (1 + Real.sin s) ^ 2) * Real.cos s)) s := by
      have h1ps : 0 < 1 + Real.sin s := by linarith
      have hw : HasDerivAt (fun x : ℝ => (1 + Real.sin x + Real.sin x ^ 2) / (1 + Real.sin x))
          ((Real.sin s * (2 + Real.sin s) / (1 + Real.sin s) ^ 2) * Real.cos s) s := by
        have hnum : HasDerivAt (fun x : ℝ => 1 + Real.sin x + Real.sin x ^ 2)
            ((1 + 2 * Real.sin s) * Real.cos s) s := by
          have ha := (Real.hasDerivAt_sin s).const_add 1
          have hb := (Real.hasDerivAt_sin s).pow 2
          refine (ha.fun_add hb).congr_deriv ?_; ring
        have hden := (Real.hasDerivAt_sin s).const_add 1
        refine (hnum.fun_div hden h1ps.ne').congr_deriv ?_
        field_simp [h1ps.ne']; ring
      have hd : HasDerivAt (fun x : ℝ => 1 - 2 * μ * ((1 + Real.sin x + Real.sin x ^ 2) / (1 + Real.sin x)))
          (-(2 * μ * (Real.sin s * (2 + Real.sin s) / (1 + Real.sin s) ^ 2) * Real.cos s)) s := by
        refine ((hw.const_mul (2 * μ)).const_sub 1).congr_deriv ?_
        ring
      have heq : rayDenom μ =ᶠ[𝓝 s]
          fun x => 1 - 2 * μ * ((1 + Real.sin x + Real.sin x ^ 2) / (1 + Real.sin x)) :=
        Eventually.of_forall fun x => by unfold rayDenom; ring
      exact hd.congr_of_eventuallyEq heq
    have hsr_der : HasDerivAt (fun x => Real.sqrt (rayDenom μ x))
        ((-(2 * μ * (Real.sin s * (2 + Real.sin s) / (1 + Real.sin s) ^ 2) * Real.cos s)) /
          (2 * Real.sqrt (rayDenom μ s))) s :=
      hden_s_der.sqrt hrad.ne'
    have hcos_s_der : HasDerivAt (fun x => u₀ * Real.cos x) (-(u₀ * Real.sin s)) s := by
      simpa using ((Real.hasDerivAt_cos s).const_mul u₀).congr_deriv (by ring)
    have hprod_s := hcos_s_der.fun_mul hsr_der
    have hu'_der : HasDerivAt u_ang' (u_ang'' ψ) ψ := by
      have hc := hprod_s.comp ψ (hθ_der ψ hψ)
      refine hc.congr_deriv ?_
      have hsq := Real.sq_sqrt hrad.le
      have h1ps : 1 + Real.sin s ≠ 0 := by linarith
      have hcos2 : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
      dsimp only [u_ang'', u_ang]
      change (-(u₀ * Real.sin s) * Real.sqrt (rayDenom μ s) +
          u₀ * Real.cos s * (-(2 * μ * (Real.sin s * (2 + Real.sin s) / (1 + Real.sin s) ^ 2) *
            Real.cos s) / (2 * Real.sqrt (rayDenom μ s)))) * Real.sqrt (rayDenom μ s) =
        3 * M * (u₀ * Real.sin s) ^ 2 - u₀ * Real.sin s
      have hmul_sr : (-(u₀ * Real.sin s) * Real.sqrt (rayDenom μ s) +
          u₀ * Real.cos s * (-(2 * μ * (Real.sin s * (2 + Real.sin s) / (1 + Real.sin s) ^ 2) *
            Real.cos s) / (2 * Real.sqrt (rayDenom μ s)))) * Real.sqrt (rayDenom μ s) =
          -(u₀ * Real.sin s) * rayDenom μ s -
            u₀ * μ * Real.sin s * (2 + Real.sin s) / (1 + Real.sin s) ^ 2 * Real.cos s ^ 2 := by
        field_simp [hsr.ne', h1ps]
        rw [hsq]; ring
      rw [hmul_sr, hcos2]
      unfold rayDenom
      have hMμ : μ = M * u₀ := rfl
      rw [hMμ]
      field_simp [h1ps]
      ring
    exact ⟨hu_der, hu'_der, by dsimp only [u_ang'']; ring⟩
  · intro θ hθ
    dsimp only [u_ang, phiTheta_ray]
    rw [hθ_left θ hθ]

private lemma isoRho_tendsto_atTop (M : ℝ) (hM : 0 ≤ M) : Tendsto (isoRho M) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max (2 * B + 2 * M + 1) (2 * M + 1), fun R hR => ?_⟩
  have hR2M : 2 * M < R := by linarith [le_max_right (2 * B + 2 * M + 1) (2 * M + 1)]
  have hR_pos : 0 < R := by linarith
  have hR_nonneg : 0 ≤ R * (R - 2 * M) := mul_nonneg hR_pos.le (sub_nonneg.2 hR2M.le)
  have hsr : 0 ≤ Real.sqrt (R * (R - 2 * M)) := Real.sqrt_nonneg _
  have hB : 2 * B + 2 * M + 1 ≤ R := le_trans (le_max_left _ _) hR
  unfold isoRho
  linarith

private lemma RXi_tendsto_atTop {u₀ : ℝ} (hu₀ : 0 < u₀) : Tendsto (fun ξ => RXi u₀ ξ) atTop atTop := by
  unfold RXi
  have h1 : Tendsto (fun ξ : ℝ => Real.sqrt (1 + ξ ^ 2)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    rw [tendsto_atTop_atTop]
    intro c
    refine ⟨max c 1, fun ξ hξ => ?_⟩
    have h1 : 1 ≤ ξ := le_trans (le_max_right _ _) hξ
    have hc : c ≤ ξ := le_trans (le_max_left _ _) hξ
    nlinarith [sq_nonneg ξ]
  exact h1.atTop_div_const hu₀

private lemma RXi_tendsto_atBot {u₀ : ℝ} (hu₀ : 0 < u₀) : Tendsto (fun ξ => RXi u₀ ξ) atBot atTop := by
  unfold RXi
  have h1 : Tendsto (fun ξ : ℝ => Real.sqrt (1 + ξ ^ 2)) atBot atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    rw [tendsto_atBot_atTop]
    intro c
    refine ⟨min (-c) (-1), fun ξ hξ => ?_⟩
    have h1 : ξ ≤ -1 := le_trans hξ (min_le_right _ _)
    have hc : ξ ≤ -c := le_trans hξ (min_le_left _ _)
    nlinarith
  exact h1.atTop_div_const hu₀

private lemma rayIntegral_hasDerivAt {μ θ : ℝ} (hμ0 : 0 ≤ μ) (hμ13 : μ < 1 / 3)
    (hθ : θ ∈ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4)) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, rayIntegrand μ s) (rayIntegrand μ θ) θ := by
  have hcont_at := continuousAt_rayIntegrand_Ioo hμ0 hμ13 hθ
  have hcont_Ioo := continuousOn_rayIntegrand_Ioo hμ0 hμ13
  have hint : IntervalIntegrable (rayIntegrand μ) volume 0 θ := by
    have hsub : uIcc 0 θ ⊆ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4) := by
      intro y hy
      rcases le_total 0 θ with h0θ | hθ0
      · rw [uIcc_of_le h0θ] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2, hθ.2]⟩
      · rw [uIcc_of_ge hθ0] at hy; exact ⟨by linarith [hy.1, hθ.1], by linarith [hy.2, Real.pi_pos]⟩
    rcases le_total 0 θ with h0θ | hθ0
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0θ]
      exact (hcont_Ioo.mono (by rw [uIcc_of_le h0θ] at hsub; exact hsub)).integrableOn_Icc
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hθ0).2
        ((hcont_Ioo.mono (by rw [uIcc_of_ge hθ0] at hsub; exact hsub)).integrableOn_Icc)).symm
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo θ hθ) hcont_at

private lemma phiXi_ne_zero {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ13 : μ < 1 / 3) (ξ : ℝ) :
    phiXi μ ξ ≠ 0 := by
  have hmem := thetaXi_mem_Ioo ξ
  have hpos : 0 < ∫ s in (0 : ℝ)..(thetaXi ξ), rayIntegrand μ s := by
    refine intervalIntegral.integral_pos hmem.1 ?_ ?_
      ⟨thetaXi ξ / 2, ⟨by linarith [hmem.1], by linarith [hmem.1]⟩, ?_⟩
    · exact continuousOn_rayIntegrand hμ0 hμ13 |>.mono (Icc_subset_Icc_right hmem.2.le)
    · intro x hx
      have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2, hmem.2])
      unfold rayIntegrand
      exact (one_div_pos.2 (Real.sqrt_pos.2 (rayDenom_bounds hμ0 hμ13 hs).2.2.1)).le
    · have hm2 : thetaXi ξ / 2 ∈ Ioo 0 Real.pi :=
        ⟨by linarith [hmem.1], by linarith [hmem.2, Real.pi_pos]⟩
      have hs : 0 ≤ Real.sin (thetaXi ξ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hm2.1.le hm2.2.le
      unfold rayIntegrand
      exact one_div_pos.2 (Real.sqrt_pos.2 (rayDenom_bounds hμ0 hμ13 hs).2.2.1)
  exact hpos.ne'

private lemma psi_sq_inv_tendsto (M : ℝ) (ρ : ℝ → ℝ) (hρ : Tendsto ρ atBot atTop) :
    Tendsto (fun σ => 1 / psi (M / ρ σ) ^ 2) atBot (𝓝 1) := by
  have hMρ : Tendsto (fun σ => M / ρ σ) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop hρ
  have hψ_t : Tendsto (fun σ => psi (M / ρ σ)) atBot (𝓝 1) := by
    have heq : (fun σ => psi (M / ρ σ)) = fun σ => 1 + M / (2 * ρ σ) := by
      funext σ; exact psi_isotropic M (ρ σ)
    rw [heq]
    have h2 : Tendsto (fun σ => (1 : ℝ) + M / ρ σ / 2) atBot (𝓝 (1 + 0 / 2)) :=
      tendsto_const_nhds.add (hMρ.div_const 2)
    rw [zero_div, add_zero] at h2
    refine h2.congr' (Eventually.of_forall fun σ => by ring)
  have hdiv : Tendsto (fun σ => (1 : ℝ) / psi (M / ρ σ) ^ 2) atBot (𝓝 (1 / 1 ^ 2)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div (hψ_t.pow 2) (by norm_num)
  rwa [one_pow, div_one] at hdiv

private lemma sin_div_tendsto_one : Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using h

set_option maxHeartbeats 4000000 in
/-- **Existence of an actual global ray coming from infinity with impact parameter `b`:**
For any `M > 0` and `b > 0` outside the photon sphere (`27 M² < b²`), there exists a global
`C²` arc-length ray `(X, Y)` on `ℝ` (together with coordinate-time Hamiltonian trajectory
`(X_t, Y_t, P_t, Q_t)` and null-geodesic trajectory `(t_λ, ρ_λ, φ_λ)`) that:
1. Solves `IsFermatRay M X Y σ` everywhere on `ℝ` (with closest approach at `σ = 0`, `arealR = 1 / rayU0 M b`).
2. Solves `IsTowerLightHamiltonian M X_t Y_t P_t Q_t t` everywhere on `ℝ` with `towerH (Erel 0) M = 1`.
3. Solves `IsTowerNullRay M 1 b t_λ ρ_λ φ_λ lam` everywhere on `ℝ`, and `u_ang` solves the exact
   null Binet ODE `u'' + u = 3M u²` on `(0, rayTotalAngle (M * rayU0 M b))`.
4. Comes from infinity (`rad (X σ) (Y σ) → ∞`, `Y σ → b`, `X' σ → -1`, `Y' σ → 0`, `φ σ → 0`
   as `σ → -∞`) and escapes to infinity (`rad (X σ) (Y σ) → ∞`, `φ σ → π + Δφ`,
   `X' σ → -cos Δφ`, `Y' σ → -sin Δφ` as `σ → +∞`) with `Δφ = rayDeflection (M * rayU0 M b) > 0`. -/
theorem exists_global_ray {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b) (hb : 27 * M ^ 2 < b ^ 2) :
    let u₀ := rayU0 M b
    let μ := M * u₀
    let Δφ := rayDeflection μ
    ∃ X Y ρ φ X_t Y_t P_t Q_t t_lam ρ_lam φ_lam : ℝ → ℝ,
      -- (1) Global C² Fermat ray everywhere on ℝ
      (∀ σ : ℝ, IsFermatRay M X Y σ ∧
        M / 2 < ρ σ ∧
        X σ = ρ σ * Real.cos (φ σ) ∧
        Y σ = ρ σ * Real.sin (φ σ) ∧
        n_tower M (ρ σ) * ρ σ ^ 2 * deriv φ σ = b ∧
        deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2 = 1) ∧
      arealR M (ρ 0) = 1 / u₀ ∧
      -- (2) Global Hamiltonian trajectory for GP.towerH (Erel 0) M everywhere on ℝ
      (∀ t : ℝ, IsTowerLightHamiltonian M X_t Y_t P_t Q_t t ∧
        towerH (Erel 0) M (X_t t) (Y_t t) (P_t t) (Q_t t) = 1) ∧
      -- (3) Global null tower-geodesic trajectory everywhere on ℝ + null Binet ODE
      (∀ lam : ℝ, M / 2 < ρ_lam lam ∧ IsTowerNullRay M 1 b t_lam ρ_lam φ_lam lam) ∧
      (∃ u_ang u_ang' u_ang'' : ℝ → ℝ,
        (∀ ψ ∈ Ioo 0 (Real.pi + Δφ),
          HasDerivAt u_ang (u_ang' ψ) ψ ∧
          HasDerivAt u_ang' (u_ang'' ψ) ψ ∧
          u_ang'' ψ + u_ang ψ = 3 * M * u_ang ψ ^ 2) ∧
        (∀ σ : ℝ, u_ang (φ σ) = 1 / arealR M (ρ σ))) ∧
      -- (4) Asymptotics from infinity with impact parameter b and turning angle Δφ > 0
      Tendsto (fun σ => rad (X σ) (Y σ)) atBot atTop ∧
      Tendsto (fun σ => rad (X σ) (Y σ)) atTop atTop ∧
      Tendsto Y atBot (𝓝 b) ∧
      Tendsto (deriv X) atBot (𝓝 (-1)) ∧
      Tendsto (deriv Y) atBot (𝓝 0) ∧
      Tendsto φ atBot (𝓝 0) ∧
      Tendsto φ atTop (𝓝 (Real.pi + Δφ)) ∧
      Tendsto (deriv X) atTop (𝓝 (-Real.cos Δφ)) ∧
      Tendsto (deriv Y) atTop (𝓝 (-Real.sin Δφ)) := by
  obtain ⟨hu₀_pos, hμ13, hcub0, h1b_eq⟩ := rayU0_spec hM hb_pos hb
  set u₀ := rayU0 M b
  set μ := M * u₀
  set Δφ := rayDeflection μ
  have hμ0 : 0 ≤ μ := by positivity
  have hμ_pos : 0 < μ := by positivity
  -- Build global OrderIsos for σ(ξ), t(ξ), lam(ξ), and φ(ξ)
  have hcont_σ := continuous_sigmaDerivXi hM hb_pos hb
  have hcont_t := continuous_tDerivXi hM hb_pos hb
  have hcont_lam := continuous_lambdaDerivXi hM hb_pos hb
  have hσ_der : ∀ ξ, HasDerivAt (sigmaXi M b u₀ μ) (sigmaDerivXi M b u₀ μ ξ) ξ := fun ξ =>
    intervalIntegral.integral_hasDerivAt_right (hcont_σ.intervalIntegrable 0 ξ)
      (hcont_σ.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont_σ.continuousAt
  have ht_der : ∀ ξ, HasDerivAt (tXi M b u₀ μ) (tDerivXi M b u₀ μ ξ) ξ := fun ξ =>
    intervalIntegral.integral_hasDerivAt_right (hcont_t.intervalIntegrable 0 ξ)
      (hcont_t.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont_t.continuousAt
  have hlam_der : ∀ ξ, HasDerivAt (lambdaXi M b u₀ μ) (lambdaDerivXi M b u₀ μ ξ) ξ := fun ξ =>
    intervalIntegral.integral_hasDerivAt_right (hcont_lam.intervalIntegrable 0 ξ)
      (hcont_lam.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont_lam.continuousAt
  set cσ := 1 / (b * u₀ ^ 2 * psi (M / rhoXi M u₀ 0) ^ 2)
  obtain ⟨hcσ_pos, hσ_lb⟩ := sigmaDerivXi_ge_const hM hb_pos hb
  have ht_lb : ∀ ξ, cσ ≤ tDerivXi M b u₀ μ ξ := fun ξ => by
    have hρ := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
    have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
    have hhor : M < 2 * rhoXi M u₀ ξ := by unfold rhoXi; linarith
    have hn1 : 1 ≤ n_tower M (rhoXi M u₀ ξ) := n_tower_ge_one hM.le hρp hhor
    have hsd := hσ_lb ξ
    unfold tDerivXi
    nlinarith
  have hlam_lb : ∀ ξ, 1 / (b * u₀ ^ 2) ≤ lambdaDerivXi M b u₀ μ ξ := fun ξ => by
    have hsin : 0 ≤ Real.sin (thetaXi ξ) := by rw [sin_thetaXi]; positivity
    have hrad := rayDenom_bounds hμ0 hμ13 hsin
    have hsr_pos : 0 < Real.sqrt (rayDenom μ (thetaXi ξ)) := Real.sqrt_pos.2 hrad.2.2.1
    have hsr_le : Real.sqrt (rayDenom μ (thetaXi ξ)) ≤ 1 := Real.sqrt_le_one.2 hrad.2.2.2.2
    unfold lambdaDerivXi
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [show 0 < b * u₀ ^ 2 by positivity])
  have hσ_ms := strictMono_and_surj_of_deriv_ge hcσ_pos hσ_der hσ_lb
  have ht_ms := strictMono_and_surj_of_deriv_ge hcσ_pos ht_der ht_lb
  have hlam_ms := strictMono_and_surj_of_deriv_ge (by positivity : 0 < 1 / (b * u₀ ^ 2)) hlam_der hlam_lb
  let e_σ : ℝ ≃o ℝ := hσ_ms.1.orderIsoOfSurjective (sigmaXi M b u₀ μ) hσ_ms.2
  let e_t : ℝ ≃o ℝ := ht_ms.1.orderIsoOfSurjective (tXi M b u₀ μ) ht_ms.2
  let e_lam : ℝ ≃o ℝ := hlam_ms.1.orderIsoOfSurjective (lambdaXi M b u₀ μ) hlam_ms.2
  let ξ_of_σ : ℝ → ℝ := e_σ.symm
  let ξ_of_t : ℝ → ℝ := e_t.symm
  let ξ_of_lam : ℝ → ℝ := e_lam.symm
  have hξσ_inv : ∀ σ, sigmaXi M b u₀ μ (ξ_of_σ σ) = σ := fun σ => e_σ.apply_symm_apply σ
  have hξt_inv : ∀ t, tXi M b u₀ μ (ξ_of_t t) = t := fun t => e_t.apply_symm_apply t
  have hξlam_inv : ∀ lam, lambdaXi M b u₀ μ (ξ_of_lam lam) = lam := fun lam => e_lam.apply_symm_apply lam
  have hξσ_der : ∀ σ, HasDerivAt ξ_of_σ (1 / sigmaDerivXi M b u₀ μ (ξ_of_σ σ)) σ := fun σ => by
    have hne : sigmaDerivXi M b u₀ μ (ξ_of_σ σ) ≠ 0 := (lt_of_lt_of_le hcσ_pos (hσ_lb _)).ne'
    have hinv := (hσ_der (ξ_of_σ σ)).of_local_left_inverse e_σ.symm.continuous.continuousAt hne
      (Eventually.of_forall hξσ_inv)
    exact hinv.congr_deriv (one_div _).symm
  have hξlam_der : ∀ lam, HasDerivAt ξ_of_lam (1 / lambdaDerivXi M b u₀ μ (ξ_of_lam lam)) lam := fun lam => by
    have hne : lambdaDerivXi M b u₀ μ (ξ_of_lam lam) ≠ 0 :=
      (lt_of_lt_of_le (by positivity : 0 < 1 / (b * u₀ ^ 2)) (hlam_lb _)).ne'
    have hinv := (hlam_der (ξ_of_lam lam)).of_local_left_inverse e_lam.symm.continuous.continuousAt hne
      (Eventually.of_forall hξlam_inv)
    exact hinv.congr_deriv (one_div _).symm
  -- Define ρ, φ, X, Y (in σ) and t_lam, ρ_lam, φ_lam (in lam)
  let ρ : ℝ → ℝ := fun σ => rhoXi M u₀ (ξ_of_σ σ)
  let φ : ℝ → ℝ := fun σ => phiXi μ (ξ_of_σ σ)
  let X : ℝ → ℝ := fun σ => ρ σ * Real.cos (φ σ)
  let Y : ℝ → ℝ := fun σ => ρ σ * Real.sin (φ σ)
  let t_of_σ : ℝ ≃o ℝ := e_σ.symm.trans e_t
  let t_lam : ℝ → ℝ := fun lam => tXi M b u₀ μ (ξ_of_lam lam)
  let ρ_lam : ℝ → ℝ := fun lam => rhoXi M u₀ (ξ_of_lam lam)
  let φ_lam : ℝ → ℝ := fun lam => phiXi μ (ξ_of_lam lam)
  -- Derivatives of phiXi, rhoXi, and RXi wrt ξ
  have hphi_ξ_der : ∀ ξ, HasDerivAt (phiXi μ)
      (rayIntegrand μ (thetaXi ξ) / (1 + ξ ^ 2)) ξ := fun ξ => by
    have hmem : thetaXi ξ ∈ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4) := by
      have hm := thetaXi_mem_Ioo ξ
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hcont_at := continuousAt_rayIntegrand_Ioo hμ0 hμ13 hmem
    have hcont_Ioo := continuousOn_rayIntegrand_Ioo hμ0 hμ13
    have hint : IntervalIntegrable (rayIntegrand μ) volume 0 (thetaXi ξ) := by
      have hm := thetaXi_mem_Ioo ξ
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hm.1.le]
      exact (continuousOn_rayIntegrand hμ0 hμ13 |>.mono (Icc_subset_Icc_right hm.2.le)).integrableOn_Icc
    have hG := intervalIntegral.integral_hasDerivAt_right hint
      (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo (thetaXi ξ) hmem) hcont_at
    have hc := hG.comp ξ (thetaXi_hasDerivAt ξ)
    refine hc.congr_deriv ?_
    ring
  have hR_ξ_der : ∀ ξ, HasDerivAt (RXi u₀) (ξ / (u₀ * Real.sqrt (1 + ξ ^ 2))) ξ := fun ξ => by
    have h1x : 0 < 1 + ξ ^ 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * ξ) ξ := by
      simpa using (hasDerivAt_pow 2 ξ).const_add 1
    have h2 := (h1.sqrt h1x.ne').div_const u₀
    refine h2.congr_deriv ?_
    field_simp [hu₀_pos.ne']
  have hρ_ξ_der : ∀ ξ, HasDerivAt (rhoXi M u₀)
      ((ξ / (u₀ * Real.sqrt (1 + ξ ^ 2))) /
        (N (M / rhoXi M u₀ ξ) * psi (M / rhoXi M u₀ ξ) ^ 2)) ξ := fun ξ => by
    have hR2M : 2 * M < RXi u₀ ξ := by linarith [RXi_gt_3M hM hb_pos hb ξ]
    have hc := (isoRho_hasDerivAt hM hR2M).comp ξ (hR_ξ_der ξ)
    refine hc.congr_deriv ?_
    unfold rhoXi
    ring
  -- Explicit formulas for deriv ρ σ and deriv φ σ
  have hρ_σ_der : ∀ σ, HasDerivAt ρ
      (b * u₀ * (ξ_of_σ σ / Real.sqrt (1 + ξ_of_σ σ ^ 2)) *
        Real.sqrt (rayDenom μ (thetaXi (ξ_of_σ σ)))) σ := fun σ => by
    set ξ := ξ_of_σ σ
    have hρgt := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
    have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
    have hhor : M < 2 * rhoXi M u₀ ξ := by unfold rhoXi; linarith
    have hN := N_share_pos hM.le hρp hhor
    have hψ := psi_share_pos hM.le hρp
    have hsin : 0 ≤ Real.sin (thetaXi ξ) := by rw [sin_thetaXi]; positivity
    have hsr : 0 < Real.sqrt (rayDenom μ (thetaXi ξ)) :=
      Real.sqrt_pos.2 (rayDenom_bounds hμ0 hμ13 hsin).2.2.1
    have hc := (hρ_ξ_der ξ).comp σ (hξσ_der σ)
    refine hc.congr_deriv ?_
    unfold sigmaDerivXi
    field_simp [hN.ne', hψ.ne', hu₀_pos.ne', hsr.ne', hb_pos.ne']
    ring
  have hφ_σ_der : ∀ σ, HasDerivAt φ
      (b * N (M / ρ σ) * psi (M / ρ σ) ^ 2 * u₀ ^ 2 / (1 + ξ_of_σ σ ^ 2)) σ := fun σ => by
    set ξ := ξ_of_σ σ
    have hρgt := isoRho_gt_half_M hM (by linarith [RXi_gt_3M hM hb_pos hb ξ] : 2 * M < RXi u₀ ξ)
    have hρp : 0 < rhoXi M u₀ ξ := by unfold rhoXi; linarith
    have hhor : M < 2 * rhoXi M u₀ ξ := by unfold rhoXi; linarith
    have hN := N_share_pos hM.le hρp hhor
    have hψ := psi_share_pos hM.le hρp
    have hsin : 0 ≤ Real.sin (thetaXi ξ) := by rw [sin_thetaXi]; positivity
    have hsr : 0 < Real.sqrt (rayDenom μ (thetaXi ξ)) :=
      Real.sqrt_pos.2 (rayDenom_bounds hμ0 hμ13 hsin).2.2.1
    have hc := (hphi_ξ_der ξ).comp σ (hξσ_der σ)
    refine hc.congr_deriv ?_
    unfold sigmaDerivXi rayIntegrand ρ
    change (1 / Real.sqrt (rayDenom μ (thetaXi ξ))) / (1 + ξ ^ 2) *
        (1 / (1 / (b * u₀ ^ 2 * N (M / rhoXi M u₀ ξ) * psi (M / rhoXi M u₀ ξ) ^ 2 *
          Real.sqrt (rayDenom μ (thetaXi ξ))))) =
      b * N (M / rhoXi M u₀ ξ) * psi (M / rhoXi M u₀ ξ) ^ 2 * u₀ ^ 2 / (1 + ξ ^ 2)
    field_simp [hN.ne', hψ.ne', hu₀_pos.ne', hsr.ne', hb_pos.ne', (by positivity : 1 + ξ ^ 2 ≠ 0)]
  -- Verify X, Y satisfy IsFermatRay everywhere on ℝ
  have hFermat : ∀ σ : ℝ, IsFermatRay M X Y σ ∧
      M / 2 < ρ σ ∧
      X σ = ρ σ * Real.cos (φ σ) ∧
      Y σ = ρ σ * Real.sin (φ σ) ∧
      n_tower M (ρ σ) * ρ σ ^ 2 * deriv φ σ = b ∧
      deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2 = 1 := by
    intro σ
    set ξ := ξ_of_σ σ
    have hR2M : 2 * M < RXi u₀ ξ := by linarith [RXi_gt_3M hM hb_pos hb ξ]
    have hρgt : M / 2 < ρ σ := isoRho_gt_half_M hM hR2M
    have hρp : 0 < ρ σ := by linarith
    have hhor : M < 2 * ρ σ := by linarith
    have hR_eq : arealR M (ρ σ) = RXi u₀ ξ := arealR_isoRho hM hR2M
    have hRsq : ρ σ ^ 2 * psi (M / ρ σ) ^ 4 = RXi u₀ ξ ^ 2 := by
      rw [← hR_eq]; unfold arealR; ring
    have hN := N_share_pos hM.le hρp hhor
    have hψ := psi_share_pos hM.le hρp
    have hn := n_tower_pos hM.le hρp hhor
    have hsin : 0 ≤ Real.sin (thetaXi ξ) := by rw [sin_thetaXi]; positivity
    have hrad_pos : 0 < rayDenom μ (thetaXi ξ) := (rayDenom_bounds hμ0 hμ13 hsin).2.2.1
    have hsr_pos : 0 < Real.sqrt (rayDenom μ (thetaXi ξ)) := Real.sqrt_pos.2 hrad_pos
    have h1x : 0 < 1 + ξ ^ 2 := by positivity
    have hRXi_sq : RXi u₀ ξ ^ 2 = (1 + ξ ^ 2) / u₀ ^ 2 := by
      unfold RXi; rw [div_pow, Real.sq_sqrt h1x.le]
    have hAng : n_tower M (ρ σ) * ρ σ ^ 2 * deriv φ σ = b := by
      rw [(hφ_σ_der σ).deriv, n_tower_eq_psi_sq_div_N hM.le hρp hhor]
      have : ρ σ ^ 2 * psi (M / ρ σ) ^ 2 = RXi u₀ ξ ^ 2 / psi (M / ρ σ) ^ 2 := by
        rw [← hRsq]; field_simp [hψ.ne']
      calc psi (M / ρ σ) ^ 2 / N (M / ρ σ) * ρ σ ^ 2 *
            (b * N (M / ρ σ) * psi (M / ρ σ) ^ 2 * u₀ ^ 2 / (1 + ξ ^ 2))
          = (ρ σ ^ 2 * psi (M / ρ σ) ^ 4) * (b * u₀ ^ 2 / (1 + ξ ^ 2)) := by
              field_simp [hN.ne']
        _ = ((1 + ξ ^ 2) / u₀ ^ 2) * (b * u₀ ^ 2 / (1 + ξ ^ 2)) := by rw [hRsq, hRXi_sq]
        _ = b := by field_simp [hu₀_pos.ne', h1x.ne']
    have hSpeed_pol : deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2 = 1 := by
      have hNsq : N (M / ρ σ) ^ 2 = 1 - 2 * M * uXi u₀ ξ := by
        have h1 : N (M / ρ σ) ^ 2 = 1 - 2 * M / arealR M (ρ σ) := by
          unfold arealR; exact N_sq_areal M (ρ σ) hρp hM.le
        rw [h1, hR_eq]
        unfold RXi uXi
        field_simp [hu₀_pos.ne', h1x.ne']
      have hρφ_sq : ρ σ ^ 2 * deriv φ σ ^ 2 = b ^ 2 * N (M / ρ σ) ^ 2 * uXi u₀ ξ ^ 2 := by
        rw [(hφ_σ_der σ).deriv]
        have hξ_def : ξ_of_σ σ = ξ := rfl
        rw [hξ_def]
        have h1 : ρ σ ^ 2 * (b * N (M / ρ σ) * psi (M / ρ σ) ^ 2 * u₀ ^ 2 / (1 + ξ ^ 2)) ^ 2 =
            (ρ σ ^ 2 * psi (M / ρ σ) ^ 4) * b ^ 2 * N (M / ρ σ) ^ 2 * u₀ ^ 4 / (1 + ξ ^ 2) ^ 2 := by
          rw [div_pow]; ring
        rw [h1, hRsq, hRXi_sq]
        unfold uXi
        rw [div_pow, Real.sq_sqrt h1x.le]
        have hsimp : ((1 + ξ ^ 2) / u₀ ^ 2) * b ^ 2 * N (M / ρ σ) ^ 2 * u₀ ^ 4 / (1 + ξ ^ 2) ^ 2 =
            b ^ 2 * N (M / ρ σ) ^ 2 * (u₀ ^ 2 / (1 + ξ ^ 2)) := by
          field_simp [hu₀_pos.ne', h1x.ne']
        rw [hsimp]
      have hρ_sq : deriv ρ σ ^ 2 =
          b ^ 2 * (u₀ ^ 2 * (ξ ^ 2 / (1 + ξ ^ 2)) * rayDenom μ (thetaXi ξ)) := by
        rw [(hρ_σ_der σ).deriv]
        have hξ_def : ξ_of_σ σ = ξ := rfl
        rw [hξ_def, mul_pow, mul_pow, Real.sq_sqrt hrad_pos.le, div_pow, Real.sq_sqrt h1x.le]
        ring
      have hcub_xi : u₀ ^ 2 * (ξ ^ 2 / (1 + ξ ^ 2)) * rayDenom μ (thetaXi ξ) =
          2 * M * uXi u₀ ξ ^ 3 - uXi u₀ ξ ^ 2 + 1 / b ^ 2 := by
        have hu2 : u₀ ^ 2 - uXi u₀ ξ ^ 2 = u₀ ^ 2 * (ξ ^ 2 / (1 + ξ ^ 2)) := by
          unfold uXi; rw [div_pow, Real.sq_sqrt h1x.le]; field_simp [h1x.ne']; ring
        have h1b : 1 / b ^ 2 = u₀ ^ 2 * (1 - 2 * M * u₀) := by linarith
        have hsin_eq : Real.sin (thetaXi ξ) = uXi u₀ ξ / u₀ := by
          unfold uXi; rw [sin_thetaXi]; field_simp [hu₀_pos.ne']
        rw [h1b, null_cubic_factor_rayDenom hu₀_pos (by unfold uXi; positivity) hsin_eq, hu2]
      rw [hρ_sq, hcub_xi, hρφ_sq, hNsq]
      field_simp [hb_pos.ne']
      ring
    -- Compute HasDerivAt X, Y and second derivatives X', Y'
    have hX_eq_der : ∀ s, HasDerivAt X
        (deriv ρ s * Real.cos (φ s) - ρ s * Real.sin (φ s) * deriv φ s) s := fun s => by
      have hρs := (hρ_σ_der s).differentiableAt.hasDerivAt
      have hφs := (hφ_σ_der s).differentiableAt.hasDerivAt
      have hcos := (Real.hasDerivAt_cos (φ s)).comp s hφs
      have hmul := hρs.fun_mul hcos
      have hfun : X =ᶠ[𝓝 s] fun t => ρ t * Real.cos (φ t) := Eventually.of_forall fun _ => rfl
      refine (hmul.congr_of_eventuallyEq hfun).congr_deriv ?_
      dsimp only [Function.comp_def]; ring
    have hY_eq_der : ∀ s, HasDerivAt Y
        (deriv ρ s * Real.sin (φ s) + ρ s * Real.cos (φ s) * deriv φ s) s := fun s => by
      have hρs := (hρ_σ_der s).differentiableAt.hasDerivAt
      have hφs := (hφ_σ_der s).differentiableAt.hasDerivAt
      have hsin' := (Real.hasDerivAt_sin (φ s)).comp s hφs
      have hmul := hρs.fun_mul hsin'
      have hfun : Y =ᶠ[𝓝 s] fun t => ρ t * Real.sin (φ t) := Eventually.of_forall fun _ => rfl
      refine (hmul.congr_of_eventuallyEq hfun).congr_deriv ?_
      dsimp only [Function.comp_def]; ring
    -- First show deriv (deriv ρ) = b * uXi * (1 - 3 * M * uXi) * deriv φ
    have hρ_vel_eq : (fun s => deriv ρ s) =
        fun s => b * u₀ * (ξ_of_σ s / Real.sqrt (1 + ξ_of_σ s ^ 2)) *
          Real.sqrt (rayDenom μ (thetaXi (ξ_of_σ s))) :=
      funext fun s => (hρ_σ_der s).deriv
    have hρ''_der : HasDerivAt (deriv ρ)
        (b * uXi u₀ ξ * (1 - 3 * M * uXi u₀ ξ) * deriv φ σ) σ := by
      have h1 := (hasDerivAt_rho_vel_xi hM hb_pos hb ξ).comp σ (hξσ_der σ)
      have h1' : HasDerivAt (deriv ρ) _ σ :=
        h1.congr_of_eventuallyEq (Eventually.of_forall fun s => congrFun hρ_vel_eq s)
      refine h1'.congr_deriv ?_
      rw [(hφ_σ_der σ).deriv]
      unfold sigmaDerivXi
      change b * uXi u₀ ξ * (1 - 3 * M * uXi u₀ ξ) /
          ((1 + ξ ^ 2) * Real.sqrt (rayDenom μ (thetaXi ξ))) *
          (1 / (1 / (b * u₀ ^ 2 * N (M / ρ σ) * psi (M / ρ σ) ^ 2 *
            Real.sqrt (rayDenom μ (thetaXi ξ))))) =
        b * uXi u₀ ξ * (1 - 3 * M * uXi u₀ ξ) *
          (b * N (M / ρ σ) * psi (M / ρ σ) ^ 2 * u₀ ^ 2 / (1 + ξ ^ 2))
      field_simp [hN.ne', hψ.ne', hu₀_pos.ne', hsr_pos.ne', hb_pos.ne', h1x.ne']
    -- Differentiate n_tower M (ρ s) * deriv ρ s
    have hn_der : HasDerivAt (fun s => n_tower M (ρ s)) (n_tower' M (ρ σ) * deriv ρ σ) σ :=
      (n_tower_hasDerivAt hM.le hρp hhor).comp σ (hρ_σ_der σ).differentiableAt.hasDerivAt
    have hnρ'_der : HasDerivAt (fun s => n_tower M (ρ s) * deriv ρ s)
        (n_tower' M (ρ σ) * deriv ρ σ ^ 2 +
          n_tower M (ρ σ) * (b * uXi u₀ ξ * (1 - 3 * M * uXi u₀ ξ) * deriv φ σ)) σ := by
      refine (hn_der.fun_mul hρ''_der).congr_deriv ?_; ring
    -- Check Fermat radial ODE identity: n_tower' * ρ'^2 + n_tower * b * u * (1 - 3Mu) * φ' = n_tower' + n_tower * ρ * φ'^2
    have hrad_ode : n_tower' M (ρ σ) * deriv ρ σ ^ 2 +
        n_tower M (ρ σ) * (b * uXi u₀ ξ * (1 - 3 * M * uXi u₀ ξ) * deriv φ σ) =
        n_tower' M (ρ σ) + n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2 := by
      have hρ'_sq : deriv ρ σ ^ 2 - 1 = -(ρ σ ^ 2 * deriv φ σ ^ 2) := by linarith [hSpeed_pol]
      have hu_eq' : uXi u₀ ξ = 1 / (ρ σ * psi (M / ρ σ) ^ 2) := by
        change uXi u₀ ξ = 1 / arealR M (ρ σ)
        rw [hR_eq]
        unfold RXi uXi; field_simp [hu₀_pos.ne', (Real.sqrt_pos.2 h1x).ne']
      have hrem : n_tower M (ρ σ) * (b * uXi u₀ ξ * (1 - 3 * M * uXi u₀ ξ) * deriv φ σ) -
          n_tower' M (ρ σ) * (ρ σ ^ 2 * deriv φ σ ^ 2) -
          n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2 = 0 := by
        rw [← hAng, hu_eq', n_tower_eq_rational hM.le hρp hhor, psi_isotropic]
        unfold n_tower'
        have h2rm : 2 * ρ σ - M ≠ 0 := by linarith
        have h2rp : 2 * ρ σ + M ≠ 0 := by positivity
        have h1M : 1 + M / (2 * ρ σ) = (2 * ρ σ + M) / (2 * ρ σ) := by field_simp [hρp.ne']
        rw [h1M]
        field_simp [hρp.ne', h2rm, h2rp]
        ring
      calc n_tower' M (ρ σ) * deriv ρ σ ^ 2 +
            n_tower M (ρ σ) * (b * uXi u₀ ξ * (1 - 3 * M * uXi u₀ ξ) * deriv φ σ)
          = n_tower' M (ρ σ) + n_tower' M (ρ σ) * (deriv ρ σ ^ 2 - 1) +
              n_tower M (ρ σ) * (b * uXi u₀ ξ * (1 - 3 * M * uXi u₀ ξ) * deriv φ σ) := by ring
        _ = n_tower' M (ρ σ) - n_tower' M (ρ σ) * (ρ σ ^ 2 * deriv φ σ ^ 2) +
              n_tower M (ρ σ) * (b * uXi u₀ ξ * (1 - 3 * M * uXi u₀ ξ) * deriv φ σ) := by
            rw [hρ'_sq]; ring
        _ = n_tower' M (ρ σ) + n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2 +
              (n_tower M (ρ σ) * (b * uXi u₀ ξ * (1 - 3 * M * uXi u₀ ξ) * deriv φ σ) -
                n_tower' M (ρ σ) * (ρ σ ^ 2 * deriv φ σ ^ 2) -
                n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2) := by ring
        _ = n_tower' M (ρ σ) + n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2 := by rw [hrem, add_zero]
    have hnρ'_der' : HasDerivAt (fun s => n_tower M (ρ s) * deriv ρ s)
        (n_tower' M (ρ σ) + n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2) σ :=
      hnρ'_der.congr_deriv hrad_ode
    -- Differentiate b / ρ s
    have hboρ_der : HasDerivAt (fun s => b / ρ s) (-(b * deriv ρ σ / ρ σ ^ 2)) σ := by
      have := (hasDerivAt_const σ b).div (hρ_σ_der σ).differentiableAt.hasDerivAt hρp.ne'
      refine this.congr_deriv ?_; ring
    -- Express deriv φ in terms of b / (n_tower * ρ^2) cleanly for differentiability
    have hφ'_eq : ∀ s, deriv φ s = b / (n_tower M (ρ s) * ρ s ^ 2) := fun s => by
      set ξs := ξ_of_σ s
      have hξs_def : ξ_of_σ s = ξs := rfl
      have hR2Ms : 2 * M < RXi u₀ ξs := by linarith [RXi_gt_3M hM hb_pos hb ξs]
      have hρps : 0 < ρ s := by unfold ρ rhoXi; linarith [isoRho_gt_half_M hM hR2Ms]
      have hhors : M < 2 * ρ s := by unfold ρ rhoXi; linarith [isoRho_gt_half_M hM hR2Ms]
      have hNs := N_share_pos hM.le hρps hhors
      have hψs := psi_share_pos hM.le hρps
      have hRsq_s : ρ s ^ 2 * psi (M / ρ s) ^ 4 = RXi u₀ ξs ^ 2 := by
        have := arealR_isoRho hM hR2Ms
        change ρ s * psi (M / ρ s) ^ 2 = RXi u₀ ξs at this
        calc ρ s ^ 2 * psi (M / ρ s) ^ 4 = (ρ s * psi (M / ρ s) ^ 2) ^ 2 := by ring
          _ = RXi u₀ ξs ^ 2 := by rw [this]
      have h1xs : 0 < 1 + ξs ^ 2 := by positivity
      have hRXis_sq : RXi u₀ ξs ^ 2 = (1 + ξs ^ 2) / u₀ ^ 2 := by
        unfold RXi; rw [div_pow, Real.sq_sqrt h1xs.le]
      rw [(hφ_σ_der s).deriv, hξs_def, n_tower_eq_psi_sq_div_N hM.le hρps hhors]
      have hns : (psi (M / ρ s) ^ 2 / N (M / ρ s)) * ρ s ^ 2 ≠ 0 := by positivity
      field_simp [hNs.ne', hψs.ne', hρps.ne', h1xs.ne']
      rw [hRsq_s, hRXis_sq]
      field_simp [hu₀_pos.ne']
    -- Differentiability of deriv X and deriv Y
    have hφ''_diff : DifferentiableAt ℝ (deriv φ) σ := by
      have hfun : deriv φ = fun s => b * N (M / ρ s) * psi (M / ρ s) ^ 2 * u₀ ^ 2 / (1 + ξ_of_σ s ^ 2) :=
        funext fun s => (hφ_σ_der s).deriv
      rw [hfun]
      have hN_d : DifferentiableAt ℝ (fun s => N (M / ρ s)) σ := by
        have heq : (fun s => N (M / ρ s)) =ᶠ[𝓝 σ] fun s => (2 * ρ s - M) / (2 * ρ s + M) := by
          have hρ_cont : Continuous ρ := (continuous_rhoXi hM hb_pos hb).comp e_σ.symm.continuous
          have hopen : IsOpen {s : ℝ | M / 2 < ρ s} := isOpen_Ioi.preimage hρ_cont
          filter_upwards [hopen.mem_nhds hρgt] with s hs
          have hps : 0 < ρ s := by linarith
          have hU : -2 < M / ρ s := by
            have h0 : 0 ≤ M / ρ s := by positivity
            linarith
          rw [N_isotropic M (ρ s) hU]; field_simp [hps.ne']
        refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
        exact (((hρ_σ_der σ).differentiableAt.const_mul 2).sub_const M).div
          (((hρ_σ_der σ).differentiableAt.const_mul 2).add_const M) (by positivity)
      have hψ_d : DifferentiableAt ℝ (fun s => psi (M / ρ s)) σ := by
        have heq : (fun s => psi (M / ρ s)) = fun s => 1 + M / (2 * ρ s) := by
          funext s; exact psi_isotropic M (ρ s)
        rw [heq]
        exact differentiableAt_const _ |>.add
          (differentiableAt_const _ |>.div ((hρ_σ_der σ).differentiableAt.const_mul 2) (by positivity))
      exact ((((hN_d.const_mul b).mul (hψ_d.pow 2)).mul_const (u₀ ^ 2)).div
        (differentiableAt_const _ |>.add ((hξσ_der σ).differentiableAt.pow 2)) h1x.ne')
    have hX'_diff : DifferentiableAt ℝ (deriv X) σ := by
      have hfun : deriv X = fun s => deriv ρ s * Real.cos (φ s) - ρ s * Real.sin (φ s) * deriv φ s :=
        funext fun s => (hX_eq_der s).deriv
      rw [hfun]
      have hρs := (hρ_σ_der σ).differentiableAt
      have hφs := (hφ_σ_der σ).differentiableAt
      exact (hρ''_der.differentiableAt.mul (hφs.cos)).sub
        ((hρs.mul (hφs.sin)).mul hφ''_diff)
    have hY'_diff : DifferentiableAt ℝ (deriv Y) σ := by
      have hfun : deriv Y = fun s => deriv ρ s * Real.sin (φ s) + ρ s * Real.cos (φ s) * deriv φ s :=
        funext fun s => (hY_eq_der s).deriv
      rw [hfun]
      have hρs := (hρ_σ_der σ).differentiableAt
      have hφs := (hφ_σ_der σ).differentiableAt
      exact (hρ''_der.differentiableAt.mul (hφs.sin)).add
        ((hρs.mul (hφs.cos)).mul hφ''_diff)
    -- rad (X s) (Y s) = ρ s for all s
    have hrad_eq_all : ∀ s, rad (X s) (Y s) = ρ s := fun s => by
      set ξs := ξ_of_σ s
      have hR2Ms : 2 * M < RXi u₀ ξs := by linarith [RXi_gt_3M hM hb_pos hb ξs]
      have hρps : 0 < ρ s := by unfold ρ rhoXi; linarith [isoRho_gt_half_M hM hR2Ms]
      unfold rad
      have hsq : X s ^ 2 + Y s ^ 2 = ρ s ^ 2 := by
        dsimp only [X, Y]
        calc (ρ s * Real.cos (φ s)) ^ 2 + (ρ s * Real.sin (φ s)) ^ 2
            = ρ s ^ 2 * (Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2) := by ring
          _ = ρ s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq, Real.sqrt_sq hρps.le]
    -- Rewrite n_tower M (rad (X s) (Y s)) * deriv X s in polar form and differentiate!
    have hnX_eq : (fun s => n_tower M (rad (X s) (Y s)) * deriv X s) =
        fun s => (n_tower M (ρ s) * deriv ρ s) * Real.cos (φ s) - (b / ρ s) * Real.sin (φ s) := by
      funext s
      rw [hrad_eq_all s, (hX_eq_der s).deriv, hφ'_eq s]
      set ξs := ξ_of_σ s
      have hR2Ms : 2 * M < RXi u₀ ξs := by linarith [RXi_gt_3M hM hb_pos hb ξs]
      have hρps : 0 < ρ s := by unfold ρ rhoXi; linarith [isoRho_gt_half_M hM hR2Ms]
      have hhors : M < 2 * ρ s := by unfold ρ rhoXi; linarith [isoRho_gt_half_M hM hR2Ms]
      have hns := (n_tower_pos hM.le hρps hhors).ne'
      field_simp [hns, hρps.ne']
    have hnY_eq : (fun s => n_tower M (rad (X s) (Y s)) * deriv Y s) =
        fun s => (n_tower M (ρ s) * deriv ρ s) * Real.sin (φ s) + (b / ρ s) * Real.cos (φ s) := by
      funext s
      rw [hrad_eq_all s, (hY_eq_der s).deriv, hφ'_eq s]
      set ξs := ξ_of_σ s
      have hR2Ms : 2 * M < RXi u₀ ξs := by linarith [RXi_gt_3M hM hb_pos hb ξs]
      have hρps : 0 < ρ s := by unfold ρ rhoXi; linarith [isoRho_gt_half_M hM hR2Ms]
      have hhors : M < 2 * ρ s := by unfold ρ rhoXi; linarith [isoRho_gt_half_M hM hR2Ms]
      have hns := (n_tower_pos hM.le hρps hhors).ne'
      field_simp [hns, hρps.ne']
    have hcos_der : HasDerivAt (fun s => Real.cos (φ s)) (-Real.sin (φ σ) * deriv φ σ) σ :=
      (Real.hasDerivAt_cos (φ σ)).comp σ (hφ_σ_der σ).differentiableAt.hasDerivAt
    have hsin_der : HasDerivAt (fun s => Real.sin (φ s)) (Real.cos (φ σ) * deriv φ σ) σ :=
      (Real.hasDerivAt_sin (φ σ)).comp σ (hφ_σ_der σ).differentiableAt.hasDerivAt
    have hnX_der : HasDerivAt (fun s => n_tower M (rad (X s) (Y s)) * deriv X s)
        (n_tower' M (rad (X σ) (Y σ)) * (X σ / rad (X σ) (Y σ))) σ := by
      have hd := (hnρ'_der'.fun_mul hcos_der).fun_sub (hboρ_der.fun_mul hsin_der)
      have hcongr := hd.congr_of_eventuallyEq (Eventually.of_forall fun s => congrFun hnX_eq s)
      refine hcongr.congr_deriv ?_
      rw [hrad_eq_all σ]
      have hX_def : X σ / ρ σ = Real.cos (φ σ) := by
        dsimp only [X]; field_simp [hρp.ne']
      rw [hX_def]
      have hcancel : -(n_tower M (ρ σ) * deriv ρ σ * Real.sin (φ σ) * deriv φ σ) +
          b * deriv ρ σ / ρ σ ^ 2 * Real.sin (φ σ) = 0 := by
        rw [← hAng]; field_simp [hρp.ne']; ring
      have hcos_coef : (n_tower' M (ρ σ) + n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2) * Real.cos (φ σ) -
          b / ρ σ * (Real.cos (φ σ) * deriv φ σ) = n_tower' M (ρ σ) * Real.cos (φ σ) := by
        rw [← hAng]; field_simp [hρp.ne']; ring
      calc (n_tower' M (ρ σ) + n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2) * Real.cos (φ σ) +
            n_tower M (ρ σ) * deriv ρ σ * (-Real.sin (φ σ) * deriv φ σ) -
            (-(b * deriv ρ σ / ρ σ ^ 2) * Real.sin (φ σ) + b / ρ σ * (Real.cos (φ σ) * deriv φ σ))
          = ((n_tower' M (ρ σ) + n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2) * Real.cos (φ σ) -
              b / ρ σ * (Real.cos (φ σ) * deriv φ σ)) +
            (-(n_tower M (ρ σ) * deriv ρ σ * Real.sin (φ σ) * deriv φ σ) +
              b * deriv ρ σ / ρ σ ^ 2 * Real.sin (φ σ)) := by ring
        _ = n_tower' M (ρ σ) * Real.cos (φ σ) + 0 := by rw [hcos_coef, hcancel]
        _ = n_tower' M (ρ σ) * Real.cos (φ σ) := by ring
    have hnY_der : HasDerivAt (fun s => n_tower M (rad (X s) (Y s)) * deriv Y s)
        (n_tower' M (rad (X σ) (Y σ)) * (Y σ / rad (X σ) (Y σ))) σ := by
      have hd := (hnρ'_der'.fun_mul hsin_der).fun_add (hboρ_der.fun_mul hcos_der)
      have hcongr := hd.congr_of_eventuallyEq (Eventually.of_forall fun s => congrFun hnY_eq s)
      refine hcongr.congr_deriv ?_
      rw [hrad_eq_all σ]
      have hY_def : Y σ / ρ σ = Real.sin (φ σ) := by
        dsimp only [Y]; field_simp [hρp.ne']
      rw [hY_def]
      have hcancel : n_tower M (ρ σ) * deriv ρ σ * Real.cos (φ σ) * deriv φ σ -
          b * deriv ρ σ / ρ σ ^ 2 * Real.cos (φ σ) = 0 := by
        rw [← hAng]; field_simp [hρp.ne']; ring
      have hsin_coef : (n_tower' M (ρ σ) + n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2) * Real.sin (φ σ) -
          b / ρ σ * (Real.sin (φ σ) * deriv φ σ) = n_tower' M (ρ σ) * Real.sin (φ σ) := by
        rw [← hAng]; field_simp [hρp.ne']; ring
      calc (n_tower' M (ρ σ) + n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2) * Real.sin (φ σ) +
            n_tower M (ρ σ) * deriv ρ σ * (Real.cos (φ σ) * deriv φ σ) +
            (-(b * deriv ρ σ / ρ σ ^ 2) * Real.cos (φ σ) + b / ρ σ * (-Real.sin (φ σ) * deriv φ σ))
          = ((n_tower' M (ρ σ) + n_tower M (ρ σ) * ρ σ * deriv φ σ ^ 2) * Real.sin (φ σ) -
              b / ρ σ * (Real.sin (φ σ) * deriv φ σ)) +
            (n_tower M (ρ σ) * deriv ρ σ * Real.cos (φ σ) * deriv φ σ -
              b * deriv ρ σ / ρ σ ^ 2 * Real.cos (φ σ)) := by ring
        _ = n_tower' M (ρ σ) * Real.sin (φ σ) + 0 := by rw [hsin_coef, hcancel]
        _ = n_tower' M (ρ σ) * Real.sin (φ σ) := by ring
    have hSpeed_cart : deriv X σ ^ 2 + deriv Y σ ^ 2 = 1 := by
      rw [(hX_eq_der σ).deriv, (hY_eq_der σ).deriv]
      calc (deriv ρ σ * Real.cos (φ σ) - ρ σ * Real.sin (φ σ) * deriv φ σ) ^ 2 +
            (deriv ρ σ * Real.sin (φ σ) + ρ σ * Real.cos (φ σ) * deriv φ σ) ^ 2
          = (deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2) *
              (Real.cos (φ σ) ^ 2 + Real.sin (φ σ) ^ 2) := by ring
        _ = 1 * 1 := by rw [hSpeed_pol, Real.cos_sq_add_sin_sq]
        _ = 1 := by ring
    refine ⟨⟨(hX_eq_der σ).differentiableAt, (hY_eq_der σ).differentiableAt,
        hX'_diff, hY'_diff, ?_, hSpeed_cart, hnX_der, hnY_der⟩,
      hρgt, rfl, rfl, hAng, hSpeed_pol⟩
    rw [hrad_eq_all σ]; exact hρgt
  -- Periapsis at σ = 0 (since sigmaXi 0 = 0 => ξ_of_σ 0 = 0)
  have hξ0 : ξ_of_σ 0 = 0 := by
    have h0 : sigmaXi M b u₀ μ 0 = 0 := by unfold sigmaXi; simp
    have h1 : ξ_of_σ (sigmaXi M b u₀ μ 0) = 0 := e_σ.symm_apply_apply 0
    rwa [h0] at h1
  have hperi_0 : arealR M (ρ 0) = 1 / u₀ := by
    dsimp only [ρ, rhoXi]
    rw [hξ0, arealR_isoRho hM (by linarith [RXi_gt_3M hM hb_pos hb 0] : 2 * M < RXi u₀ 0)]
    unfold RXi; simp
  -- Coordinate-time Hamiltonian trajectory via light_hamiltonian_of_fermat_ray
  have ht_σ_der : ∀ σ : ℝ, HasDerivAt t_of_σ (n_tower M (rad (X σ) (Y σ))) σ := fun σ => by
    have hrad_eq : rad (X σ) (Y σ) = ρ σ := by
      have hρp : 0 < ρ σ := by linarith [(hFermat σ).2.1]
      unfold rad
      have hsq : X σ ^ 2 + Y σ ^ 2 = ρ σ ^ 2 := by
        dsimp only [X, Y]
        calc (ρ σ * Real.cos (φ σ)) ^ 2 + (ρ σ * Real.sin (φ σ)) ^ 2
            = ρ σ ^ 2 * (Real.cos (φ σ) ^ 2 + Real.sin (φ σ) ^ 2) := by ring
          _ = ρ σ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq, Real.sqrt_sq hρp.le]
    have hc : HasDerivAt (fun s => tXi M b u₀ μ (ξ_of_σ s))
        (tDerivXi M b u₀ μ (ξ_of_σ σ) * (1 / sigmaDerivXi M b u₀ μ (ξ_of_σ σ))) σ :=
      (ht_der (ξ_of_σ σ)).comp σ (hξσ_der σ)
    have ht_eq : (fun s => tXi M b u₀ μ (ξ_of_σ s)) = t_of_σ := rfl
    rw [ht_eq] at hc
    refine hc.congr_deriv ?_
    rw [hrad_eq]
    unfold tDerivXi
    have hsd_ne : sigmaDerivXi M b u₀ μ (ξ_of_σ σ) ≠ 0 := (lt_of_lt_of_le hcσ_pos (hσ_lb _)).ne'
    field_simp [hsd_ne]
    rfl
  have hHam := light_hamiltonian_of_fermat_ray hM.le X Y t_of_σ (fun σ => (hFermat σ).1) ht_σ_der
  -- Null tower-geodesic (t_lam, ρ_lam, φ_lam) everywhere on ℝ
  have hNull : ∀ lam : ℝ, M / 2 < ρ_lam lam ∧ IsTowerNullRay M 1 b t_lam ρ_lam φ_lam lam := by
    intro lam
    set ξ := ξ_of_lam lam
    have hR2M : 2 * M < RXi u₀ ξ := by linarith [RXi_gt_3M hM hb_pos hb ξ]
    have hρgt : M / 2 < ρ_lam lam := isoRho_gt_half_M hM hR2M
    have hρp : 0 < ρ_lam lam := by linarith
    have hhor : M < 2 * ρ_lam lam := by linarith
    have hR_eq : arealR M (ρ_lam lam) = RXi u₀ ξ := arealR_isoRho hM hR2M
    have hRsq : ρ_lam lam ^ 2 * psi (M / ρ_lam lam) ^ 4 = RXi u₀ ξ ^ 2 := by
      rw [← hR_eq]; unfold arealR; ring
    have hN := N_share_pos hM.le hρp hhor
    have hψ := psi_share_pos hM.le hρp
    have h1x : 0 < 1 + ξ ^ 2 := by positivity
    have hRXi_sq : RXi u₀ ξ ^ 2 = (1 + ξ ^ 2) / u₀ ^ 2 := by
      unfold RXi; rw [div_pow, Real.sq_sqrt h1x.le]
    have hsin : 0 ≤ Real.sin (thetaXi ξ) := by rw [sin_thetaXi]; positivity
    have hrad_pos : 0 < rayDenom μ (thetaXi ξ) := (rayDenom_bounds hμ0 hμ13 hsin).2.2.1
    have hsr_pos : 0 < Real.sqrt (rayDenom μ (thetaXi ξ)) := Real.sqrt_pos.2 hrad_pos
    have hξ_def : ξ_of_lam lam = ξ := rfl
    have htlam_der : HasDerivAt t_lam (1 / N (M / ρ_lam lam) ^ 2) lam := by
      have hc := (ht_der ξ).comp lam (hξlam_der lam)
      refine hc.congr_deriv ?_
      unfold tDerivXi sigmaDerivXi lambdaDerivXi
      rw [n_tower_eq_psi_sq_div_N hM.le hρp hhor]
      change (psi (M / ρ_lam lam) ^ 2 / N (M / ρ_lam lam)) *
          (1 / (b * u₀ ^ 2 * N (M / ρ_lam lam) * psi (M / ρ_lam lam) ^ 2 *
            Real.sqrt (rayDenom μ (thetaXi ξ)))) *
          (1 / (1 / (b * u₀ ^ 2 * Real.sqrt (rayDenom μ (thetaXi ξ))))) =
        1 / N (M / ρ_lam lam) ^ 2
      field_simp [hN.ne', hψ.ne', hu₀_pos.ne', hsr_pos.ne', hb_pos.ne']
    have hρlam_der : HasDerivAt ρ_lam
        (b * u₀ * (ξ / Real.sqrt (1 + ξ ^ 2)) * Real.sqrt (rayDenom μ (thetaXi ξ)) /
          (N (M / ρ_lam lam) * psi (M / ρ_lam lam) ^ 2)) lam := by
      have hc := (hρ_ξ_der ξ).comp lam (hξlam_der lam)
      refine hc.congr_deriv ?_
      unfold lambdaDerivXi
      change (ξ / (u₀ * Real.sqrt (1 + ξ ^ 2)) / (N (M / ρ_lam lam) * psi (M / ρ_lam lam) ^ 2)) *
          (1 / (1 / (b * u₀ ^ 2 * Real.sqrt (rayDenom μ (thetaXi ξ))))) =
        b * u₀ * (ξ / Real.sqrt (1 + ξ ^ 2)) * Real.sqrt (rayDenom μ (thetaXi ξ)) /
          (N (M / ρ_lam lam) * psi (M / ρ_lam lam) ^ 2)
      field_simp [hN.ne', hψ.ne', hu₀_pos.ne', hsr_pos.ne', hb_pos.ne']
    have hφlam_der : HasDerivAt φ_lam (b * u₀ ^ 2 / (1 + ξ ^ 2)) lam := by
      have hc := (hphi_ξ_der ξ).comp lam (hξlam_der lam)
      refine hc.congr_deriv ?_
      unfold lambdaDerivXi rayIntegrand
      change (1 / Real.sqrt (rayDenom μ (thetaXi ξ)) / (1 + ξ ^ 2)) *
          (1 / (1 / (b * u₀ ^ 2 * Real.sqrt (rayDenom μ (thetaXi ξ))))) =
        b * u₀ ^ 2 / (1 + ξ ^ 2)
      field_simp [hu₀_pos.ne', hsr_pos.ne', hb_pos.ne', h1x.ne']
    refine ⟨hρgt, htlam_der.differentiableAt, hρlam_der.differentiableAt, hφlam_der.differentiableAt,
      ?_, ?_, ?_⟩
    · rw [htlam_der.deriv]; field_simp [hN.ne']
    · rw [hφlam_der.deriv, hRsq, hRXi_sq]
      field_simp [hu₀_pos.ne', h1x.ne']
    · rw [htlam_der.deriv, hρlam_der.deriv, hφlam_der.deriv]
      have hNsq : N (M / ρ_lam lam) ^ 2 = 1 - 2 * M * uXi u₀ ξ := by
        have h1 : N (M / ρ_lam lam) ^ 2 = 1 - 2 * M / arealR M (ρ_lam lam) := by
          unfold arealR; exact N_sq_areal M (ρ_lam lam) hρp hM.le
        rw [h1, hR_eq]
        unfold RXi uXi; field_simp [hu₀_pos.ne', h1x.ne']
      have hcub_xi : u₀ ^ 2 * (ξ ^ 2 / (1 + ξ ^ 2)) * rayDenom μ (thetaXi ξ) =
          2 * M * uXi u₀ ξ ^ 3 - uXi u₀ ξ ^ 2 + 1 / b ^ 2 := by
        have hu2 : u₀ ^ 2 - uXi u₀ ξ ^ 2 = u₀ ^ 2 * (ξ ^ 2 / (1 + ξ ^ 2)) := by
          unfold uXi; rw [div_pow, Real.sq_sqrt h1x.le]; field_simp [h1x.ne']; ring
        have h1b : 1 / b ^ 2 = u₀ ^ 2 * (1 - 2 * M * u₀) := by linarith
        have hsin_eq : Real.sin (thetaXi ξ) = uXi u₀ ξ / u₀ := by
          unfold uXi; rw [sin_thetaXi]; field_simp [hu₀_pos.ne']
        rw [h1b, null_cubic_factor_rayDenom hu₀_pos (by unfold uXi; positivity) hsin_eq, hu2]
      have ht_term : -(N (M / ρ_lam lam) ^ 2 * (1 / N (M / ρ_lam lam) ^ 2) ^ 2) =
          -(1 / N (M / ρ_lam lam) ^ 2) := by
        field_simp [hN.ne']
      have hρ_term : psi (M / ρ_lam lam) ^ 4 *
          (b * u₀ * (ξ / Real.sqrt (1 + ξ ^ 2)) * Real.sqrt (rayDenom μ (thetaXi ξ)) /
            (N (M / ρ_lam lam) * psi (M / ρ_lam lam) ^ 2)) ^ 2 =
          b ^ 2 * (2 * M * uXi u₀ ξ ^ 3 - uXi u₀ ξ ^ 2 + 1 / b ^ 2) / N (M / ρ_lam lam) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hrad_pos.le, div_pow, Real.sq_sqrt h1x.le]
        have hnum : b ^ 2 * u₀ ^ 2 * (ξ ^ 2 / (1 + ξ ^ 2)) * rayDenom μ (thetaXi ξ) =
            b ^ 2 * (2 * M * uXi u₀ ξ ^ 3 - uXi u₀ ξ ^ 2 + 1 / b ^ 2) := by
          rw [← hcub_xi]; ring
        rw [show (b ^ 2 * u₀ ^ 2 * (ξ ^ 2 / (1 + ξ ^ 2)) * rayDenom μ (thetaXi ξ)) =
            b ^ 2 * (2 * M * uXi u₀ ξ ^ 3 - uXi u₀ ξ ^ 2 + 1 / b ^ 2) from hnum]
        field_simp [hN.ne', hψ.ne']
      have hφ_term : psi (M / ρ_lam lam) ^ 4 * (ρ_lam lam ^ 2 * (b * u₀ ^ 2 / (1 + ξ ^ 2)) ^ 2) =
          b ^ 2 * uXi u₀ ξ ^ 2 := by
        have h1 : psi (M / ρ_lam lam) ^ 4 * (ρ_lam lam ^ 2 * (b * u₀ ^ 2 / (1 + ξ ^ 2)) ^ 2) =
            (ρ_lam lam ^ 2 * psi (M / ρ_lam lam) ^ 4) * (b * u₀ ^ 2 / (1 + ξ ^ 2)) ^ 2 := by ring
        rw [h1, hRsq, hRXi_sq]
        unfold uXi; rw [div_pow, div_pow, Real.sq_sqrt h1x.le]
        field_simp [hu₀_pos.ne', h1x.ne']
      have h1m2u : 1 - 2 * M * uXi u₀ ξ ≠ 0 := by
        rw [← hNsq]; exact pow_ne_zero 2 hN.ne'
      rw [mul_add, ht_term, hρ_term, hφ_term, hNsq]
      field_simp [h1m2u, hb_pos.ne']
      ring
  -- Binet ODE u_ang'' + u_ang = 3 M u_ang^2 on Ioo 0 (π + Δφ)
  have hpi_dphi : Real.pi + Δφ = rayTotalAngle μ := by dsimp only [Δφ]; unfold rayDeflection; ring
  have hBinet : ∃ u_ang u_ang' u_ang'' : ℝ → ℝ,
      (∀ ψ ∈ Ioo 0 (Real.pi + Δφ),
        HasDerivAt u_ang (u_ang' ψ) ψ ∧
        HasDerivAt u_ang' (u_ang'' ψ) ψ ∧
        u_ang'' ψ + u_ang ψ = 3 * M * u_ang ψ ^ 2) ∧
      (∀ σ : ℝ, u_ang (φ σ) = 1 / arealR M (ρ σ)) := by
    obtain ⟨u_ang, u_ang', u_ang'', hODE, hval⟩ := ray_binet_inverse hM hb_pos hb
    refine ⟨u_ang, u_ang', u_ang'', hODE, fun σ => ?_⟩
    set ξ := ξ_of_σ σ
    have hmem : thetaXi ξ ∈ Ioo 0 Real.pi := thetaXi_mem_Ioo ξ
    have hφ_eq : φ σ = ∫ s in (0 : ℝ)..(thetaXi ξ), rayIntegrand μ s := rfl
    rw [hφ_eq, hval (thetaXi ξ) hmem, sin_thetaXi]
    have hR2M : 2 * M < RXi u₀ ξ := by linarith [RXi_gt_3M hM hb_pos hb ξ]
    dsimp only [ρ, rhoXi]
    rw [arealR_isoRho hM hR2M]
    unfold RXi
    have h1x : 0 < 1 + ξ ^ 2 := by positivity
    have hsr : 0 < Real.sqrt (1 + ξ ^ 2) := Real.sqrt_pos.2 h1x
    field_simp [hu₀_pos.ne', hsr.ne']
    rfl
  -- Asymptotics as σ → -∞ and σ → +∞
  have hξ_bot : Tendsto ξ_of_σ atBot atBot := by
    rw [tendsto_atBot_atBot]
    intro m
    refine ⟨e_σ m, fun σ hσ => ?_⟩
    exact (e_σ.symm_apply_le).2 hσ
  have hξ_top : Tendsto ξ_of_σ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro m
    refine ⟨e_σ m, fun σ hσ => ?_⟩
    exact (e_σ.le_symm_apply).2 hσ
  have hR_xi_top : Tendsto (fun ξ => RXi u₀ ξ) atTop atTop := RXi_tendsto_atTop hu₀_pos
  have hR_xi_bot : Tendsto (fun ξ => RXi u₀ ξ) atBot atTop := RXi_tendsto_atBot hu₀_pos
  have hiso_top : Tendsto (isoRho M) atTop atTop := isoRho_tendsto_atTop M hM.le
  have hρ_top : Tendsto ρ atTop atTop := hiso_top.comp (hR_xi_top.comp hξ_top)
  have hρ_bot : Tendsto ρ atBot atTop := hiso_top.comp (hR_xi_bot.comp hξ_bot)
  have hrad_eq_all : ∀ σ, rad (X σ) (Y σ) = ρ σ := fun σ => by
    have hρp : 0 < ρ σ := by linarith [(hFermat σ).2.1]
    unfold rad
    have hsq : X σ ^ 2 + Y σ ^ 2 = ρ σ ^ 2 := by
      dsimp only [X, Y]
      calc (ρ σ * Real.cos (φ σ)) ^ 2 + (ρ σ * Real.sin (φ σ)) ^ 2
          = ρ σ ^ 2 * (Real.cos (φ σ) ^ 2 + Real.sin (φ σ) ^ 2) := by ring
        _ = ρ σ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq, Real.sqrt_sq hρp.le]
  have hrad_bot : Tendsto (fun σ => rad (X σ) (Y σ)) atBot atTop := by
    simpa [hrad_eq_all] using hρ_bot
  have hrad_top : Tendsto (fun σ => rad (X σ) (Y σ)) atTop atTop := by
    simpa [hrad_eq_all] using hρ_top
  -- Limits of thetaXi (ξ_of_σ σ) and φ σ
  have hθ_bot : Tendsto (fun σ => thetaXi (ξ_of_σ σ)) atBot (𝓝 0) := by
    have h1 : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
      Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
    have h2 : Tendsto thetaXi atBot (𝓝 (Real.pi / 2 + -(Real.pi / 2))) :=
      tendsto_const_nhds.add h1
    rw [add_neg_cancel] at h2
    exact h2.comp hξ_bot
  have hθ_top : Tendsto (fun σ => thetaXi (ξ_of_σ σ)) atTop (𝓝 Real.pi) := by
    have h1 : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have h2 : Tendsto thetaXi atTop (𝓝 (Real.pi / 2 + Real.pi / 2)) :=
      tendsto_const_nhds.add h1
    rw [add_halves] at h2
    exact h2.comp hξ_top
  have hG_der_global : ∀ θ ∈ Ioo (-1 / 4 : ℝ) (Real.pi + 1 / 4),
      HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, rayIntegrand μ s) (rayIntegrand μ θ) θ :=
    fun θ hθ => rayIntegral_hasDerivAt hμ0 hμ13 hθ
  have hG_cont_0 : ContinuousAt (fun x => ∫ s in (0 : ℝ)..x, rayIntegrand μ s) 0 :=
    (hG_der_global 0 ⟨by norm_num, add_pos Real.pi_pos (by norm_num)⟩).continuousAt
  have hG_cont_pi : ContinuousAt (fun x => ∫ s in (0 : ℝ)..x, rayIntegrand μ s) Real.pi :=
    (hG_der_global Real.pi ⟨lt_trans (by norm_num) Real.pi_pos, lt_add_of_pos_right Real.pi (by norm_num)⟩).continuousAt
  have hφ_bot : Tendsto φ atBot (𝓝 0) := by
    have hG0 : ∫ s in (0 : ℝ)..(0 : ℝ), rayIntegrand μ s = 0 := by simp
    have h := hG_cont_0.tendsto.comp hθ_bot
    simpa only [φ, phiXi, Function.comp_def, hG0] using h
  have hφ_top : Tendsto φ atTop (𝓝 (Real.pi + Δφ)) := by
    have hGpi : ∫ s in (0 : ℝ)..Real.pi, rayIntegrand μ s = Real.pi + Δφ := by
      rw [hpi_dphi, rayTotalAngle_eq_pi_integral hμ0 hμ13]
    have h := hG_cont_pi.tendsto.comp hθ_top
    simpa only [φ, phiXi, Function.comp_def, hGpi] using h
  -- Tendsto Y atBot (𝓝 b): Y = (ρ/R) * (θ/sin θ / u₀) * (sin φ / φ) * (φ / θ)
  have hY_bot : Tendsto Y atBot (𝓝 b) := by
    have h_iso_ratio : Tendsto (fun σ => ρ σ / RXi u₀ (ξ_of_σ σ)) atBot (𝓝 1) := by
      refine (psi_sq_inv_tendsto M ρ hρ_bot).congr' ?_
      filter_upwards with σ
      set ξ := ξ_of_σ σ
      have hR3M : 3 * M < RXi u₀ ξ := RXi_gt_3M hM hb_pos hb ξ
      have hR2M : 2 * M < RXi u₀ ξ := by linarith only [hM, hR3M]
      have hReq : ρ σ * psi (M / ρ σ) ^ 2 = RXi u₀ ξ := arealR_isoRho hM hR2M
      have hρgt : M / 2 < ρ σ := isoRho_gt_half_M hM hR2M
      have hρp : 0 < ρ σ := by linarith only [hM, hρgt]
      have hψp : 0 < psi (M / ρ σ) := psi_share_pos hM.le hρp
      rw [← hReq]; field_simp [hψp.ne', hρp.ne']
    have h_sin_div : Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := sin_div_tendsto_one
    have h_theta_ne : ∀ᶠ σ in atBot, thetaXi (ξ_of_σ σ) ≠ 0 := by
      filter_upwards with σ; exact (thetaXi_mem_Ioo (ξ_of_σ σ)).1.ne'
    have h_theta_div_sin : Tendsto (fun σ => thetaXi (ξ_of_σ σ) / Real.sin (thetaXi (ξ_of_σ σ)))
        atBot (𝓝 1) := by
      have h1 : Tendsto (fun σ => Real.sin (thetaXi (ξ_of_σ σ)) / thetaXi (ξ_of_σ σ)) atBot (𝓝 1) :=
        h_sin_div.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_bot h_theta_ne)
      have h2 : Tendsto (fun σ => (1 : ℝ) / (Real.sin (thetaXi (ξ_of_σ σ)) / thetaXi (ξ_of_σ σ)))
          atBot (𝓝 (1 / 1)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div h1 one_ne_zero
      rw [div_one] at h2
      exact h2.congr' (Eventually.of_forall fun σ => by rw [one_div_div])
    have h_phi_ne : ∀ᶠ σ in atBot, φ σ ≠ 0 := by
      filter_upwards with σ
      exact phiXi_ne_zero hμ0 hμ13 (ξ_of_σ σ)
    have h_sinphi_div : Tendsto (fun σ => Real.sin (φ σ) / φ σ) atBot (𝓝 1) :=
      h_sin_div.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_bot h_phi_ne)
    have h_phi_div_theta : Tendsto (fun σ => φ σ / thetaXi (ξ_of_σ σ)) atBot
        (𝓝 (rayIntegrand μ 0)) := by
      have hd := hG_der_global 0 ⟨by norm_num, add_pos Real.pi_pos (by norm_num)⟩
      rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field] at hd
      have hG0 : ∫ s in (0 : ℝ)..(0 : ℝ), rayIntegrand μ s = 0 := by simp
      have h := hd.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_bot h_theta_ne)
      simpa [Function.comp_def, φ, phiXi, hG0] using h
    have h_prod : Tendsto (fun σ => (ρ σ / RXi u₀ (ξ_of_σ σ)) *
        ((thetaXi (ξ_of_σ σ) / Real.sin (thetaXi (ξ_of_σ σ))) / u₀) *
        (Real.sin (φ σ) / φ σ) * (φ σ / thetaXi (ξ_of_σ σ)))
        atBot (𝓝 (1 * (1 / u₀) * 1 * rayIntegrand μ 0)) :=
      ((h_iso_ratio.mul (h_theta_div_sin.div_const u₀)).mul h_sinphi_div).mul h_phi_div_theta
    have h_lim : 1 * (1 / u₀) * 1 * rayIntegrand μ 0 = b := by
      unfold rayIntegrand
      rw [rayDenom_at_zero μ]
      have hMμ : μ = M * u₀ := rfl
      have h1m2 : 0 < 1 - 2 * M * u₀ := by linarith only [hMμ, hμ13]
      have hsr : 0 < Real.sqrt (1 - 2 * M * u₀) := Real.sqrt_pos.2 h1m2
      rw [hMμ]
      have hbu : b * (u₀ * Real.sqrt (1 - 2 * M * u₀)) = 1 := by
        rw [← h1b_eq]; field_simp [hb_pos.ne']
      calc 1 * (1 / u₀) * 1 * (1 / Real.sqrt (1 - 2 * (M * u₀)))
          = 1 / (u₀ * Real.sqrt (1 - 2 * M * u₀)) := by ring
        _ = (b * (u₀ * Real.sqrt (1 - 2 * M * u₀))) / (u₀ * Real.sqrt (1 - 2 * M * u₀)) := by
            rw [hbu]
        _ = b := mul_div_cancel_right₀ b (mul_ne_zero hu₀_pos.ne' hsr.ne')
    rw [h_lim] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [h_theta_ne, h_phi_ne] with σ hθne hφne
    set ξ := ξ_of_σ σ
    have hRne : RXi u₀ ξ ≠ 0 := by linarith only [hM, RXi_gt_3M hM hb_pos hb ξ]
    have hsin_ne : Real.sin (thetaXi ξ) ≠ 0 := by
      rw [sin_thetaXi]
      have h1x : 0 < 1 + ξ ^ 2 := by positivity
      positivity
    have hR_sin : RXi u₀ ξ = 1 / (u₀ * Real.sin (thetaXi ξ)) := by
      rw [sin_thetaXi]; unfold RXi; field_simp [hu₀_pos.ne']
    dsimp only [Y]
    calc ρ σ / RXi u₀ ξ * (thetaXi ξ / Real.sin (thetaXi ξ) / u₀) *
          (Real.sin (φ σ) / φ σ) * (φ σ / thetaXi ξ)
        = ρ σ * (1 / (u₀ * Real.sin (thetaXi ξ)) / RXi u₀ ξ) * Real.sin (φ σ) *
          (thetaXi ξ / thetaXi ξ) * (φ σ / φ σ) := by ring
      _ = ρ σ * 1 * Real.sin (φ σ) * 1 * 1 := by
          rw [← hR_sin, div_self hRne, div_self hθne, div_self hφne]
      _ = ρ σ * Real.sin (φ σ) := by ring
  -- Velocity asymptotics as σ → -∞ and σ → +∞
  have hξ_ratio_bot : Tendsto (fun σ => ξ_of_σ σ / Real.sqrt (1 + ξ_of_σ σ ^ 2)) atBot (𝓝 (-1)) := by
    have h1 : Tendsto (fun ξ : ℝ => -(1 / Real.sqrt (ξ⁻¹ ^ 2 + 1))) atBot (𝓝 (-(1 / Real.sqrt (0 ^ 2 + 1)))) := by
      refine Tendsto.neg (Tendsto.div tendsto_const_nhds ?_ (by norm_num))
      exact ((tendsto_inv_atBot_zero.pow 2).add tendsto_const_nhds).sqrt
    have hlim : -(1 / Real.sqrt ((0 : ℝ) ^ 2 + 1)) = -1 := by norm_num
    rw [hlim] at h1
    have h2 : Tendsto (fun ξ : ℝ => ξ / Real.sqrt (1 + ξ ^ 2)) atBot (𝓝 (-1)) := by
      refine h1.congr' ?_
      filter_upwards [eventually_lt_atBot 0] with ξ hξ
      have hsq : 1 + ξ ^ 2 = (-ξ) ^ 2 * (ξ⁻¹ ^ 2 + 1) := by field_simp [hξ.ne]
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
      have hsr : 0 < Real.sqrt (ξ⁻¹ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
      field_simp [hξ.ne, hsr.ne']
    exact h2.comp hξ_bot
  have hξ_ratio_top : Tendsto (fun σ => ξ_of_σ σ / Real.sqrt (1 + ξ_of_σ σ ^ 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun ξ : ℝ => 1 / Real.sqrt (ξ⁻¹ ^ 2 + 1)) atTop (𝓝 (1 / Real.sqrt (0 ^ 2 + 1))) := by
      refine Tendsto.div tendsto_const_nhds ?_ (by norm_num)
      exact ((tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds).sqrt
    have hlim : 1 / Real.sqrt ((0 : ℝ) ^ 2 + 1) = 1 := by norm_num
    rw [hlim] at h1
    have h2 : Tendsto (fun ξ : ℝ => ξ / Real.sqrt (1 + ξ ^ 2)) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with ξ hξ
      have hsq : 1 + ξ ^ 2 = ξ ^ 2 * (ξ⁻¹ ^ 2 + 1) := by field_simp [hξ.ne']
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hξ.le]
      have hsr : 0 < Real.sqrt (ξ⁻¹ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
      field_simp [hξ.ne', hsr.ne']
    exact h2.comp hξ_top
  have hden_cont_0 : ContinuousAt (rayDenom μ) 0 := by
    unfold rayDenom
    refine continuousAt_const.sub (ContinuousAt.div ?_ ?_ (by simp))
    · exact continuousAt_const.mul ((continuousAt_const.add Real.continuous_sin.continuousAt).add
        ((Real.continuous_sin.pow 2).continuousAt))
    · exact continuousAt_const.add Real.continuous_sin.continuousAt
  have hden_cont_pi : ContinuousAt (rayDenom μ) Real.pi := by
    unfold rayDenom
    refine continuousAt_const.sub (ContinuousAt.div ?_ ?_ (by simp))
    · exact continuousAt_const.mul ((continuousAt_const.add Real.continuous_sin.continuousAt).add
        ((Real.continuous_sin.pow 2).continuousAt))
    · exact continuousAt_const.add Real.continuous_sin.continuousAt
  have hρ_vel_bot : Tendsto (deriv ρ) atBot (𝓝 (-1)) := by
    have hfun : deriv ρ = fun σ => b * u₀ * (ξ_of_σ σ / Real.sqrt (1 + ξ_of_σ σ ^ 2)) *
        Real.sqrt (rayDenom μ (thetaXi (ξ_of_σ σ))) := funext fun σ => (hρ_σ_der σ).deriv
    rw [hfun]
    have hsr_tend : Tendsto (fun σ => Real.sqrt (rayDenom μ (thetaXi (ξ_of_σ σ)))) atBot
        (𝓝 (Real.sqrt (1 - 2 * μ))) := by
      have h := hden_cont_0.sqrt.tendsto.comp hθ_bot
      simpa [Function.comp_def, rayDenom_at_zero] using h
    have hprod := ((tendsto_const_nhds (x := b * u₀)).mul hξ_ratio_bot).mul hsr_tend
    have hlim : b * u₀ * (-1) * Real.sqrt (1 - 2 * μ) = -1 := by
      have hMμ : μ = M * u₀ := rfl
      have e : 1 - 2 * (M * u₀) = 1 - 2 * M * u₀ := by ring
      rw [hMμ, e]
      have hbu : b * (u₀ * Real.sqrt (1 - 2 * M * u₀)) = 1 := by
        rw [← h1b_eq]; field_simp [hb_pos.ne']
      linarith only [hbu]
    rw [hlim] at hprod
    exact hprod
  have hρ_vel_top : Tendsto (deriv ρ) atTop (𝓝 1) := by
    have hfun : deriv ρ = fun σ => b * u₀ * (ξ_of_σ σ / Real.sqrt (1 + ξ_of_σ σ ^ 2)) *
        Real.sqrt (rayDenom μ (thetaXi (ξ_of_σ σ))) := funext fun σ => (hρ_σ_der σ).deriv
    rw [hfun]
    have hsr_tend : Tendsto (fun σ => Real.sqrt (rayDenom μ (thetaXi (ξ_of_σ σ)))) atTop
        (𝓝 (Real.sqrt (1 - 2 * μ))) := by
      have h := hden_cont_pi.sqrt.tendsto.comp hθ_top
      have hpi : rayDenom μ Real.pi = 1 - 2 * μ := by unfold rayDenom; simp
      simpa [Function.comp_def, hpi] using h
    have hprod := ((tendsto_const_nhds (x := b * u₀)).mul hξ_ratio_top).mul hsr_tend
    have hlim : b * u₀ * 1 * Real.sqrt (1 - 2 * μ) = 1 := by
      have hMμ : μ = M * u₀ := rfl
      have e : 1 - 2 * (M * u₀) = 1 - 2 * M * u₀ := by ring
      rw [hMμ, e]
      have hbu : b * (u₀ * Real.sqrt (1 - 2 * M * u₀)) = 1 := by
        rw [← h1b_eq]; field_simp [hb_pos.ne']
      linarith only [hbu]
    rw [hlim] at hprod
    exact hprod
  have hρφ_bot : Tendsto (fun σ => ρ σ * deriv φ σ) atBot (𝓝 0) := by
    have h1 : Tendsto (fun σ => b / ρ σ) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop hρ_bot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards with σ
      have hF := hFermat σ
      have hρp : 0 < ρ σ := by linarith only [hM, hF.2.1]
      have hhor : M < 2 * ρ σ := by linarith only [hF.2.1]
      have hn := n_tower_pos hM.le hρp hhor
      have hφp : 0 ≤ deriv φ σ := by
        have ha := hF.2.2.2.2.1
        have : deriv φ σ = b / (n_tower M (ρ σ) * ρ σ ^ 2) := by
          field_simp [hn.ne', hρp.ne']; linarith only [ha]
        rw [this]; positivity
      positivity
    · filter_upwards with σ
      have hF := hFermat σ
      have hρp : 0 < ρ σ := by linarith only [hM, hF.2.1]
      have hhor : M < 2 * ρ σ := by linarith only [hF.2.1]
      have hn1 : 1 ≤ n_tower M (ρ σ) := n_tower_ge_one hM.le hρp hhor
      have hAng := hF.2.2.2.2.1
      have hφeq : ρ σ * deriv φ σ = b / (n_tower M (ρ σ) * ρ σ) := by
        have hn := n_tower_pos hM.le hρp hhor
        field_simp [hn.ne', hρp.ne']
        linarith only [hAng]
      rw [hφeq]
      exact div_le_div_of_nonneg_left hb_pos.le hρp (by nlinarith only [hn1, hρp])
  have hρφ_top : Tendsto (fun σ => ρ σ * deriv φ σ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun σ => b / ρ σ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hρ_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards with σ
      have hF := hFermat σ
      have hρp : 0 < ρ σ := by linarith only [hM, hF.2.1]
      have hhor : M < 2 * ρ σ := by linarith only [hF.2.1]
      have hn := n_tower_pos hM.le hρp hhor
      have hφp : 0 ≤ deriv φ σ := by
        have ha := hF.2.2.2.2.1
        have : deriv φ σ = b / (n_tower M (ρ σ) * ρ σ ^ 2) := by
          field_simp [hn.ne', hρp.ne']; linarith only [ha]
        rw [this]; positivity
      positivity
    · filter_upwards with σ
      have hF := hFermat σ
      have hρp : 0 < ρ σ := by linarith only [hM, hF.2.1]
      have hhor : M < 2 * ρ σ := by linarith only [hF.2.1]
      have hn1 : 1 ≤ n_tower M (ρ σ) := n_tower_ge_one hM.le hρp hhor
      have hAng := hF.2.2.2.2.1
      have hφeq : ρ σ * deriv φ σ = b / (n_tower M (ρ σ) * ρ σ) := by
        have hn := n_tower_pos hM.le hρp hhor
        field_simp [hn.ne', hρp.ne']; linarith only [hAng]
      rw [hφeq]
      exact div_le_div_of_nonneg_left hb_pos.le hρp (by nlinarith only [hn1, hρp])
  have hX_vel_eq : deriv X = fun σ => deriv ρ σ * Real.cos (φ σ) - (ρ σ * deriv φ σ) * Real.sin (φ σ) := by
    funext σ
    have hρs := (hρ_σ_der σ).differentiableAt.hasDerivAt
    have hφs := (hφ_σ_der σ).differentiableAt.hasDerivAt
    have hcos := (Real.hasDerivAt_cos (φ σ)).comp σ hφs
    have hmul := hρs.fun_mul hcos
    have hfun : X =ᶠ[𝓝 σ] fun s => ρ s * Real.cos (φ s) := Eventually.of_forall fun _ => rfl
    rw [(hmul.congr_of_eventuallyEq hfun).deriv]; simp only [Function.comp_apply]; ring
  have hY_vel_eq : deriv Y = fun σ => deriv ρ σ * Real.sin (φ σ) + (ρ σ * deriv φ σ) * Real.cos (φ σ) := by
    funext σ
    have hρs := (hρ_σ_der σ).differentiableAt.hasDerivAt
    have hφs := (hφ_σ_der σ).differentiableAt.hasDerivAt
    have hsin' := (Real.hasDerivAt_sin (φ σ)).comp σ hφs
    have hmul := hρs.fun_mul hsin'
    have hfun : Y =ᶠ[𝓝 σ] fun s => ρ s * Real.sin (φ s) := Eventually.of_forall fun _ => rfl
    rw [(hmul.congr_of_eventuallyEq hfun).deriv]; simp only [Function.comp_apply]; ring
  have hX_bot : Tendsto (deriv X) atBot (𝓝 (-1)) := by
    rw [hX_vel_eq]
    have h := (hρ_vel_bot.mul (Real.continuous_cos.continuousAt.tendsto.comp hφ_bot)).sub
      (hρφ_bot.mul (Real.continuous_sin.continuousAt.tendsto.comp hφ_bot))
    simpa [Real.cos_zero, Real.sin_zero] using h
  have hY_vel_bot : Tendsto (deriv Y) atBot (𝓝 0) := by
    rw [hY_vel_eq]
    have h := (hρ_vel_bot.mul (Real.continuous_sin.continuousAt.tendsto.comp hφ_bot)).add
      (hρφ_bot.mul (Real.continuous_cos.continuousAt.tendsto.comp hφ_bot))
    simpa [Real.cos_zero, Real.sin_zero] using h
  have hX_top : Tendsto (deriv X) atTop (𝓝 (-Real.cos Δφ)) := by
    rw [hX_vel_eq]
    have h := (hρ_vel_top.mul (Real.continuous_cos.continuousAt.tendsto.comp hφ_top)).sub
      (hρφ_top.mul (Real.continuous_sin.continuousAt.tendsto.comp hφ_top))
    simpa [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi] using h
  have hY_vel_top : Tendsto (deriv Y) atTop (𝓝 (-Real.sin Δφ)) := by
    rw [hY_vel_eq]
    have h := (hρ_vel_top.mul (Real.continuous_sin.continuousAt.tendsto.comp hφ_top)).add
      (hρφ_top.mul (Real.continuous_cos.continuousAt.tendsto.comp hφ_top))
    simpa [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi] using h
  refine ⟨X, Y, ρ, φ,
    (fun t => X (t_of_σ.symm t)), (fun t => Y (t_of_σ.symm t)),
    (fun t => n_tower M (rad (X (t_of_σ.symm t)) (Y (t_of_σ.symm t))) * deriv X (t_of_σ.symm t)),
    (fun t => n_tower M (rad (X (t_of_σ.symm t)) (Y (t_of_σ.symm t))) * deriv Y (t_of_σ.symm t)),
    t_lam, ρ_lam, φ_lam,
    hFermat, hperi_0, hHam, hNull, hBinet, hrad_bot, hrad_top, hY_bot,
    hX_bot, hY_vel_bot, hφ_bot, hφ_top, hX_top, hY_vel_top⟩

/-! ## 6. Proven `O(M²/b²)` remainder bound for `Δφ - 4M/b` -/

lemma rayDeflection_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ13 : μ < 1 / 3) :
    0 < rayDeflection μ := by
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  have hcont : ContinuousOn (rayIntegrand μ) (Icc 0 (Real.pi / 2)) :=
    (continuousOn_rayIntegrand hμ0.le hμ13).mono (Icc_subset_Icc_right (by linarith [Real.pi_pos]))
  have h1m2 : 0 < 1 - 2 * μ := by linarith
  have hsr_pos : 0 < Real.sqrt (1 - 2 * μ) := Real.sqrt_pos.2 h1m2
  have hsr_lt : Real.sqrt (1 - 2 * μ) < 1 := by
    calc Real.sqrt (1 - 2 * μ) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1m2.le (by linarith)
      _ = 1 := Real.sqrt_one
  have hint_c : IntervalIntegrable (fun _ : ℝ => 1 / Real.sqrt (1 - 2 * μ)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_const
  have hint_f : IntervalIntegrable (rayIntegrand μ) volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpi2_pos.le]
    exact hcont.integrableOn_Icc
  have hmono : ∫ _ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - 2 * μ) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2), rayIntegrand μ θ := by
    refine intervalIntegral.integral_mono_on hpi2_pos.le hint_c hint_f ?_
    intro θ hθ
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hb := rayDenom_bounds hμ0.le hμ13 hsin
    unfold rayIntegrand
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hb.2.2.1) (Real.sqrt_le_sqrt hb.2.2.2.1)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have h1lt : 1 < 1 / Real.sqrt (1 - 2 * μ) := (one_lt_div hsr_pos).2 hsr_lt
  unfold rayDeflection rayTotalAngle
  nlinarith

/-- **Exact `O(M²/b²)` remainder bound on `Δφ = rayDeflection (M * rayU0 M b)`:**
1. On the full domain `27 M² < b²`:
   `0 ≤ Δφ - 4 M / b ≤ ((27 π + 24) / √(1 - 3 M u₀)) (M / b)²`.
2. Uniformly for `6 M ≤ b`:
   `0 ≤ Δφ - 4 M / b ≤ (36 π + 16) (M / b)² ≤ 130 (M / b)²`. -/
theorem rayDeflection_remainder_bound {M b : ℝ} (hM : 0 < M) (hb_pos : 0 < b)
    (hb : 27 * M ^ 2 < b ^ 2) :
    let u₀ := rayU0 M b
    let μ := M * u₀
    let Δφ := rayDeflection μ
    0 ≤ Δφ - 4 * M / b ∧
    |Δφ - 4 * M / b| ≤ ((27 * Real.pi + 24) / Real.sqrt (1 - 3 * μ)) * (M / b) ^ 2 ∧
    (6 * M ≤ b → |Δφ - 4 * M / b| ≤ (36 * Real.pi + 16) * (M / b) ^ 2 ∧
      |Δφ - 4 * M / b| ≤ 130 * (M / b) ^ 2) := by
  obtain ⟨hu₀_pos, hμ13, _, h1b_eq⟩ := rayU0_spec hM hb_pos hb
  set u₀ := rayU0 M b
  set μ := M * u₀
  set Δφ := rayDeflection μ
  have hμ_pos : 0 < μ := by positivity
  have h1m3_pos : 0 < 1 - 3 * μ := by linarith
  have hsr3_pos : 0 < Real.sqrt (1 - 3 * μ) := Real.sqrt_pos.2 h1m3_pos
  have hsr3_le : Real.sqrt (1 - 3 * μ) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hpi2_pos : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let lin : ℝ → ℝ := fun θ => 1 + μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ))
  have hcont_lin : ContinuousOn lin (Icc 0 (Real.pi / 2)) := by
    refine continuousOn_const.add (continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_))
    · exact (continuousOn_const.add Real.continuous_sin.continuousOn).add
        ((Real.continuous_sin.pow 2).continuousOn)
    · exact continuousOn_const.add Real.continuous_sin.continuousOn
    · intro θ hθ
      have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      linarith
  have hcont_int : ContinuousOn (rayIntegrand μ) (Icc 0 (Real.pi / 2)) :=
    (continuousOn_rayIntegrand hμ_pos.le hμ13).mono (Icc_subset_Icc_right (by linarith [Real.pi_pos]))
  have hint_int : IntervalIntegrable (rayIntegrand μ) volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpi2_pos]
    exact hcont_int.integrableOn_Icc
  have hint_lin : IntervalIntegrable lin volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpi2_pos]
    exact hcont_lin.integrableOn_Icc
  have hlin_int : ∫ θ in (0 : ℝ)..(Real.pi / 2), lin θ = Real.pi / 2 + 2 * μ := by
    have h1 : ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) = Real.pi / 2 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have h2 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)) = 2 * μ := by
      rw [intervalIntegral.integral_const_mul, rayWeight_integral_eq_two]
      ring
    have hint_w : IntervalIntegrable (fun θ => μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)))
        volume 0 (Real.pi / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpi2_pos]
      have hcw : ContinuousOn (fun θ => μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)))
          (Icc 0 (Real.pi / 2)) := by
        refine continuousOn_const.mul (ContinuousOn.div ?_ (continuousOn_const.add Real.continuous_sin.continuousOn) ?_)
        · exact (continuousOn_const.add Real.continuous_sin.continuousOn).add
            ((Real.continuous_sin.pow 2).continuousOn)
        · intro θ hθ
          have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
          linarith
      exact hcw.integrableOn_Icc
    have hsum : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((1 : ℝ) + μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ))) =
        (∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ)) +
          ∫ θ in (0 : ℝ)..(Real.pi / 2), μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)) :=
      intervalIntegral.integral_add intervalIntegrable_const hint_w
    have hlin_eq : lin = fun θ => (1 : ℝ) + μ * ((1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)) := rfl
    rw [hlin_eq, hsum, h1, h2]
  have hpt : ∀ θ ∈ Icc 0 (Real.pi / 2), 0 ≤ rayIntegrand μ θ - lin θ ∧
      rayIntegrand μ θ - lin θ ≤ (9 / Real.sqrt (1 - 3 * μ)) * μ ^ 2 := by
    intro θ hθ
    have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hsin1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hw := rayWeight_bounds hsin0 hsin1
    set w := (1 + Real.sin θ + Real.sin θ ^ 2) / (1 + Real.sin θ)
    set x := 2 * μ * w
    have hx0 : 0 ≤ x := by positivity
    have hx_ub : x ≤ 3 * μ := by
      dsimp only [x]
      calc 2 * μ * w ≤ 2 * μ * (3 / 2) := mul_le_mul_of_nonneg_left hw.2 (by positivity)
        _ = 3 * μ := by ring
    have hx1 : x < 1 := by linarith
    have hsub := inv_sqrt_sub_linear_bound hx0 hx1
    have hden_eq : rayDenom μ θ = 1 - x := by unfold rayDenom; dsimp only [x, w]; ring
    have heq : rayIntegrand μ θ - lin θ = 1 / Real.sqrt (1 - x) - (1 + x / 2) := by
      unfold rayIntegrand; rw [hden_eq]; dsimp only [lin, x, w]; ring
    rw [heq]
    refine ⟨hsub.1, ?_⟩
    have h1mx_ge : 1 - 3 * μ ≤ 1 - x := by linarith
    have hsr_le : Real.sqrt (1 - 3 * μ) ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt h1mx_ge
    have hx2_le : x ^ 2 ≤ 9 * μ ^ 2 := by nlinarith
    calc 1 / Real.sqrt (1 - x) - (1 + x / 2)
        ≤ x ^ 2 / Real.sqrt (1 - x) := hsub.2
      _ ≤ (9 * μ ^ 2) / Real.sqrt (1 - x) :=
          div_le_div_of_nonneg_right hx2_le (Real.sqrt_nonneg _)
      _ ≤ (9 * μ ^ 2) / Real.sqrt (1 - 3 * μ) :=
          div_le_div_of_nonneg_left (by positivity) hsr3_pos hsr_le
      _ = (9 / Real.sqrt (1 - 3 * μ)) * μ ^ 2 := by ring
  have hsub_eq : Δφ - 4 * μ = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (rayIntegrand μ θ - lin θ) := by
    dsimp only [Δφ]; unfold rayDeflection rayTotalAngle
    rw [intervalIntegral.integral_sub hint_int hint_lin, hlin_int]
    ring
  have h1_nonneg : 0 ≤ Δφ - 4 * μ := by
    rw [hsub_eq]
    have hint : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), (rayIntegrand μ θ - lin θ) :=
      intervalIntegral.integral_nonneg hpi2_pos (fun θ hθ => (hpt θ hθ).1)
    linarith
  have h1_ub : Δφ - 4 * μ ≤ (9 * Real.pi / Real.sqrt (1 - 3 * μ)) * μ ^ 2 := by
    have hint : ∫ θ in (0 : ℝ)..(Real.pi / 2), (rayIntegrand μ θ - lin θ) ≤
        ∫ _ in (0 : ℝ)..(Real.pi / 2), ((9 / Real.sqrt (1 - 3 * μ)) * μ ^ 2) :=
      intervalIntegral.integral_mono_on hpi2_pos (hint_int.sub hint_lin)
        intervalIntegrable_const (fun θ hθ => (hpt θ hθ).2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    calc Δφ - 4 * μ = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (rayIntegrand μ θ - lin θ) := hsub_eq
      _ ≤ 2 * ((Real.pi / 2) * ((9 / Real.sqrt (1 - 3 * μ)) * μ ^ 2)) := by linarith
      _ = (9 * Real.pi / Real.sqrt (1 - 3 * μ)) * μ ^ 2 := by ring
  -- Bound 4 * μ - 4 * M / b = 8 * μ² / (1 + √(1 - 2μ))
  have h1m2_pos : 0 < 1 - 2 * μ := by linarith
  have hsr2_pos : 0 < Real.sqrt (1 - 2 * μ) := Real.sqrt_pos.2 h1m2_pos
  have hsr2_le : Real.sqrt (1 - 2 * μ) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hMb_eq : M / b = μ * Real.sqrt (1 - 2 * μ) := by
    have h1 : M / b = M * (u₀ * Real.sqrt (1 - 2 * M * u₀)) := by
      calc M / b = M * (1 / b) := by ring
        _ = M * (u₀ * Real.sqrt (1 - 2 * M * u₀)) := by rw [h1b_eq]
    rw [h1]; dsimp only [μ]; rw [show 2 * (M * u₀) = 2 * M * u₀ by ring]; ring
  have h2_eq : 4 * μ - 4 * M / b = 8 * μ ^ 2 / (1 + Real.sqrt (1 - 2 * μ)) := by
    rw [show 4 * M / b = 4 * (M / b) by ring, hMb_eq]
    have hfac : 1 + Real.sqrt (1 - 2 * μ) ≠ 0 := by positivity
    have hsq : Real.sqrt (1 - 2 * μ) ^ 2 = 1 - 2 * μ := Real.sq_sqrt h1m2_pos.le
    calc 4 * μ - 4 * (μ * Real.sqrt (1 - 2 * μ))
        = (4 * μ * (1 - Real.sqrt (1 - 2 * μ)) * (1 + Real.sqrt (1 - 2 * μ))) /
            (1 + Real.sqrt (1 - 2 * μ)) := by field_simp [hfac]
      _ = (4 * μ * (1 - Real.sqrt (1 - 2 * μ) ^ 2)) / (1 + Real.sqrt (1 - 2 * μ)) := by ring
      _ = (4 * μ * (1 - (1 - 2 * μ))) / (1 + Real.sqrt (1 - 2 * μ)) := by rw [hsq]
      _ = 8 * μ ^ 2 / (1 + Real.sqrt (1 - 2 * μ)) := by ring
  have h2_nonneg : 0 ≤ 4 * μ - 4 * M / b := by rw [h2_eq]; positivity
  have h2_ub : 4 * μ - 4 * M / b ≤ 8 * μ ^ 2 := by
    rw [h2_eq, div_le_iff₀ (by positivity)]
    have : 0 ≤ μ ^ 2 * Real.sqrt (1 - 2 * μ) := by positivity
    linarith
  have htot_nonneg : 0 ≤ Δφ - 4 * M / b := by linarith
  have htot_ub_mu : Δφ - 4 * M / b ≤ (9 * Real.pi / Real.sqrt (1 - 3 * μ) + 8) * μ ^ 2 := by
    linarith
  have hμ_sq_eq : (M / b) ^ 2 = μ ^ 2 * (1 - 2 * μ) := by
    rw [hMb_eq, mul_pow, Real.sq_sqrt h1m2_pos.le]
  have hμ_sq_le_3 : μ ^ 2 ≤ 3 * (M / b) ^ 2 := by
    have : 1 / 3 < 1 - 2 * μ := by linarith
    have h1 : μ ^ 2 * (1 / 3) ≤ μ ^ 2 * (1 - 2 * μ) :=
      mul_le_mul_of_nonneg_left this.le (sq_nonneg μ)
    linarith [hμ_sq_eq]
  refine ⟨htot_nonneg, ?_, ?_⟩
  · rw [abs_of_nonneg htot_nonneg]
    have h8_le : 8 ≤ 8 / Real.sqrt (1 - 3 * μ) :=
      (le_div_iff₀ hsr3_pos).2 (by linarith)
    have hc_le : 9 * Real.pi / Real.sqrt (1 - 3 * μ) + 8 ≤
        (9 * Real.pi + 8) / Real.sqrt (1 - 3 * μ) := by
      have : (9 * Real.pi + 8) / Real.sqrt (1 - 3 * μ) =
          9 * Real.pi / Real.sqrt (1 - 3 * μ) + 8 / Real.sqrt (1 - 3 * μ) := by ring
      linarith
    have hc_pos : 0 ≤ (9 * Real.pi + 8) / Real.sqrt (1 - 3 * μ) := by positivity
    calc Δφ - 4 * M / b
        ≤ (9 * Real.pi / Real.sqrt (1 - 3 * μ) + 8) * μ ^ 2 := htot_ub_mu
      _ ≤ ((9 * Real.pi + 8) / Real.sqrt (1 - 3 * μ)) * μ ^ 2 :=
          mul_le_mul_of_nonneg_right hc_le (sq_nonneg μ)
      _ ≤ ((9 * Real.pi + 8) / Real.sqrt (1 - 3 * μ)) * (3 * (M / b) ^ 2) :=
          mul_le_mul_of_nonneg_left hμ_sq_le_3 hc_pos
      _ = ((27 * Real.pi + 24) / Real.sqrt (1 - 3 * μ)) * (M / b) ^ 2 := by ring
  · intro h6M
    rw [abs_of_nonneg htot_nonneg]
    have hμ_lt_14 : μ < 1 / 4 := by
      have hMb_le : (M / b) ^ 2 ≤ 1 / 36 := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hb_pos 2) (by norm_num)]
        nlinarith [sq_nonneg M, sq_nonneg b]
      by_contra hge
      rw [not_lt] at hge
      have hmono := ray_mu_poly_strictMono.monotoneOn ⟨by norm_num, by norm_num⟩
        ⟨hμ_pos.le, hμ13.le⟩ hge
      have h1 : (1 / 32 : ℝ) ≤ (M / b) ^ 2 := by
        calc (1 / 32 : ℝ) = (1 / 4 : ℝ) ^ 2 * (1 - 2 * (1 / 4 : ℝ)) := by norm_num
          _ ≤ μ ^ 2 * (1 - 2 * μ) := hmono
          _ = (M / b) ^ 2 := hμ_sq_eq.symm
      linarith [hMb_le, h1]
    have hμ_sq_le_2 : μ ^ 2 ≤ 2 * (M / b) ^ 2 := by
      have : 1 / 2 < 1 - 2 * μ := by linarith
      have h1 : μ ^ 2 * (1 / 2) ≤ μ ^ 2 * (1 - 2 * μ) :=
        mul_le_mul_of_nonneg_left this.le (sq_nonneg μ)
      linarith [hμ_sq_eq]
    have hsr3_lb : 1 / 2 ≤ Real.sqrt (1 - 3 * μ) := by
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
        _ ≤ Real.sqrt (1 - 3 * μ) := Real.sqrt_le_sqrt (by linarith)
    have hconst : 9 * Real.pi / Real.sqrt (1 - 3 * μ) + 8 ≤ 18 * Real.pi + 8 := by
      have h9 : 9 * Real.pi / Real.sqrt (1 - 3 * μ) ≤ 18 * Real.pi := by
        rw [div_le_iff₀ hsr3_pos]
        calc 9 * Real.pi = 18 * Real.pi * (1 / 2) := by ring
          _ ≤ 18 * Real.pi * Real.sqrt (1 - 3 * μ) :=
              mul_le_mul_of_nonneg_left hsr3_lb (by positivity [Real.pi_pos])
      linarith
    have hub1 : Δφ - 4 * M / b ≤ (36 * Real.pi + 16) * (M / b) ^ 2 := by
      calc Δφ - 4 * M / b
          ≤ (9 * Real.pi / Real.sqrt (1 - 3 * μ) + 8) * μ ^ 2 := htot_ub_mu
        _ ≤ (18 * Real.pi + 8) * μ ^ 2 := mul_le_mul_of_nonneg_right hconst (sq_nonneg μ)
        _ ≤ (18 * Real.pi + 8) * (2 * (M / b) ^ 2) :=
            mul_le_mul_of_nonneg_left hμ_sq_le_2 (by positivity [Real.pi_pos])
        _ = (36 * Real.pi + 16) * (M / b) ^ 2 := by ring
    refine ⟨hub1, ?_⟩
    have hpi := Real.pi_lt_d2
    have hc130 : 36 * Real.pi + 16 ≤ 130 := by linarith
    exact hub1.trans (mul_le_mul_of_nonneg_right hc130 (sq_nonneg _))

/-! ## 7. Collecting theorem -/

/-- **Light bending from the actual ray of index `n = 1/C = ψ²/N` (`CRY-086`).**
For any source mass `M > 0` and impact parameter `b > 0` outside the photon sphere
(`27 M² < b²`, i.e. `b > 3√3 M`):
1. **Tower index and exact Binet first integral:** `n_tower M r = 1/C(M/r) = ψ(M/r)²/N(M/r)`
   for `M/2 < r`, every `IsFermatRay` conserves `n_tower M r (X Y' - Y X')`, and both polar
   Fermat rays and `IsTowerNullRay` trajectories satisfy `(du/dφ)² = 2M u³ - u² + 1/b²` for
   `u = 1 / arealR M ρ`.
2. **Universal turning-angle integral:** ANY incoming polar Fermat ray coming monotonically
   from infinity (`arealR → ∞`, `φ → φ_in`) with `n_tower M ρ * ρ² * φ' = b` to closest approach
   `arealR = 1 / rayU0 M b` sweeps `φ σ₀ - φ_in = rayTotalAngle (M * rayU0 M b) / 2`.
3. **Existence of an actual global curved ray from infinity with impact parameter `b`:** there
   exist global `C²` functions `(X, Y)` solving `IsFermatRay M X Y σ` everywhere on `ℝ`,
   coordinate-time `(X_t, Y_t, P_t, Q_t)` solving Hamilton's equations for `GP.towerH (Erel 0) M`
   everywhere on `ℝ`, and `(t_λ, ρ_λ, φ_λ)` solving `IsTowerNullRay M 1 b` everywhere on `ℝ`
   (with `u_ang'' + u_ang = 3M u_ang²`), coming from infinity with asymptotic impact parameter `b`
   (`Y → b`, `X' → -1`, `Y' → 0`, `φ → 0` as `σ → -∞`), escaping to infinity (`φ → π + Δφ` as
   `σ → +∞`), and strictly curved (`0 < Δφ`).
4. **Proven `O(M²/b²)` remainder bound:**
   `0 ≤ Δφ - 4M/b ≤ ((27π + 24) / √(1 - 3 M u₀)) (M/b)²` on `27 M² < b²`, and uniformly
   `0 ≤ Δφ - 4M/b ≤ (36π + 16)(M/b)² ≤ 130 (M/b)²` for `6M ≤ b`. -/
theorem bending_from_the_ray (M b : ℝ) (hM : 0 < M) (hb_pos : 0 < b)
    (hb : 27 * M ^ 2 < b ^ 2) :
    let u₀ := rayU0 M b
    let μ := M * u₀
    ∃ Δφ : ℝ, Δφ = rayDeflection μ ∧ 0 < Δφ ∧
      -- (1) Index = ψ²/N, angular momentum conservation, and Binet first integrals
      (∀ r, M / 2 < r → n_tower M r = psi (M / r) ^ 2 / N (M / r)) ∧
      (∀ (X Y : ℝ → ℝ) σ, IsFermatRay M X Y σ →
        HasDerivAt (fun s => n_tower M (rad (X s) (Y s)) * (X s * deriv Y s - Y s * deriv X s)) 0 σ) ∧
      (∀ (t ρ φ u_ang : ℝ → ℝ) u' τ,
        0 < ρ τ → M < 2 * ρ τ →
        IsTowerNullRay M 1 b t ρ φ τ →
        (∀ᶠ s in 𝓝 τ, u_ang (φ s) = 1 / arealR M (ρ s)) →
        HasDerivAt u_ang u' (φ τ) →
        u' ^ 2 = 2 * M * u_ang (φ τ) ^ 3 - u_ang (φ τ) ^ 2 + 1 / b ^ 2) ∧
      -- (2) Universal half-ray apsidal angle for any incoming polar Fermat ray
      (∀ (ρ φ : ℝ → ℝ) σ₀ φ_in,
        (∀ σ ≤ σ₀, M / 2 < ρ σ) →
        (∀ σ ≤ σ₀, DifferentiableAt ℝ ρ σ) →
        (∀ σ ≤ σ₀, DifferentiableAt ℝ φ σ) →
        (∀ σ ≤ σ₀, n_tower M (ρ σ) * ρ σ ^ 2 * deriv φ σ = b) →
        (∀ σ ≤ σ₀, deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2 = 1) →
        arealR M (ρ σ₀) = 1 / u₀ →
        (∀ σ < σ₀, 1 / u₀ < arealR M (ρ σ)) →
        (∀ σ < σ₀, deriv (fun s => arealR M (ρ s)) σ < 0) →
        Tendsto (fun σ => arealR M (ρ σ)) atBot atTop →
        Tendsto φ atBot (𝓝 φ_in) →
        φ σ₀ - φ_in = (Real.pi + Δφ) / 2) ∧
      -- (3) Existence of an actual global ray from infinity with impact parameter b and turning Δφ
      (∃ X Y ρ φ X_t Y_t P_t Q_t t_lam ρ_lam φ_lam : ℝ → ℝ,
        (∀ σ : ℝ, IsFermatRay M X Y σ ∧
          M / 2 < ρ σ ∧
          X σ = ρ σ * Real.cos (φ σ) ∧
          Y σ = ρ σ * Real.sin (φ σ) ∧
          n_tower M (ρ σ) * ρ σ ^ 2 * deriv φ σ = b ∧
          deriv ρ σ ^ 2 + ρ σ ^ 2 * deriv φ σ ^ 2 = 1) ∧
        arealR M (ρ 0) = 1 / u₀ ∧
        (∀ t : ℝ, IsTowerLightHamiltonian M X_t Y_t P_t Q_t t ∧
          towerH (Erel 0) M (X_t t) (Y_t t) (P_t t) (Q_t t) = 1) ∧
        (∀ lam : ℝ, M / 2 < ρ_lam lam ∧ IsTowerNullRay M 1 b t_lam ρ_lam φ_lam lam) ∧
        (∃ u_ang u_ang' u_ang'' : ℝ → ℝ,
          (∀ ψ ∈ Ioo 0 (Real.pi + Δφ),
            HasDerivAt u_ang (u_ang' ψ) ψ ∧
            HasDerivAt u_ang' (u_ang'' ψ) ψ ∧
            u_ang'' ψ + u_ang ψ = 3 * M * u_ang ψ ^ 2) ∧
          (∀ σ : ℝ, u_ang (φ σ) = 1 / arealR M (ρ σ))) ∧
        Tendsto (fun σ => rad (X σ) (Y σ)) atBot atTop ∧
        Tendsto (fun σ => rad (X σ) (Y σ)) atTop atTop ∧
        Tendsto Y atBot (𝓝 b) ∧
        Tendsto (deriv X) atBot (𝓝 (-1)) ∧
        Tendsto (deriv Y) atBot (𝓝 0) ∧
        Tendsto φ atBot (𝓝 0) ∧
        Tendsto φ atTop (𝓝 (Real.pi + Δφ)) ∧
        Tendsto (deriv X) atTop (𝓝 (-Real.cos Δφ)) ∧
        Tendsto (deriv Y) atTop (𝓝 (-Real.sin Δφ))) ∧
      -- (4) Proven O(M²/b²) remainder bound
      (0 ≤ Δφ - 4 * M / b ∧
       |Δφ - 4 * M / b| ≤ ((27 * Real.pi + 24) / Real.sqrt (1 - 3 * μ)) * (M / b) ^ 2 ∧
       (6 * M ≤ b → |Δφ - 4 * M / b| ≤ (36 * Real.pi + 16) * (M / b) ^ 2 ∧
         |Δφ - 4 * M / b| ≤ 130 * (M / b) ^ 2)) := by
  obtain ⟨hu₀_pos, hμ13, _, _⟩ := rayU0_spec hM hb_pos hb
  set u₀ := rayU0 M b
  set μ := M * u₀
  have hμ_pos : 0 < μ := by positivity
  refine ⟨rayDeflection μ, rfl, rayDeflection_pos hμ_pos hμ13, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact n_tower_eq_psi_sq_div_N hM.le (by linarith) (by linarith)
  · exact fermat_angular_momentum_conserved M
  · intro t ρ φ u_ang u' τ hρ hhor hRay hu_eq hu_der
    have h := null_ray_binet_first_integral M 1 b t ρ φ u_ang u' τ hM.le hρ hhor hb_pos.ne'
      hRay hu_eq hu_der
    simpa only [one_div, inv_pow] using h
  · intro ρ φ σ₀ φ_in hρ_dom hρ_diff hφ_diff hAng hSpeed hperi hR_range hR_mono hinf_R hinf_φ
    have h := half_ray_angle_of_polar hM hb_pos hb ρ φ σ₀ φ_in hρ_dom hρ_diff hφ_diff hAng hSpeed
      hperi hR_range hR_mono hinf_R hinf_φ
    unfold rayDeflection at h ⊢
    linarith
  · exact exists_global_ray hM hb_pos hb
  · exact rayDeflection_remainder_bound hM hb_pos hb

#print axioms bending_from_the_ray

end

end Mixed.Gravity.LightBendingFromTheRay


