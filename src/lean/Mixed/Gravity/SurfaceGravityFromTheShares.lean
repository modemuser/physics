import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.GravityTests
import Mixed.Gravity.GravityPremisesOnTheTower
import Physics.Gravity.GeodesicFromTheShares

/-!
# Surface gravity from the model's shares as a limit

**Records:** CRY-791
**Shows:**
- **Metric, full Koszul Christoffel symbols, and covariant 4-acceleration (`christoffel2`, `christoffel2_table`, `covAccel2_eq`):**
- For the static diagonal metric `metric2 M r` (`g_tt = -N(M/r)²`, `g_rr = ψ(M/r)⁴`), all 8 1+1 Christoffel symbols `Γ^μ_{αβ} = ½ ∑_σ g^{μσ} (∂_α g_{βσ} + ∂_β g_{ασ} - ∂_σ g_{αβ})` are computed from `metric2`, `invMetric2`, and the exact coordinate derivatives `dMetric2` (verified via `HasDerivAt`), showing `Γ^t_{tt} =.
- Along any `C²` curve `(t(τ), ρ(τ))`, the covariant 4-acceleration vector `A^μ = u̇^μ + ∑_{α,β} Γ^μ_{αβ} u^α u^β` agrees with `covAccel2`, whose norm in `metric2` defines `properAccelTraj`.
- **Proper acceleration of an observer at rest (`static_observer_accel`, `properAccelAtRest_eq`, `properAccelAtRest_closed`, `properAccelAtRest_areal`):**
- For ANY `C²` worldline held at rest at constant isotropic radius `ρ₀ > M / 2` (`ρ τ = ρ₀`), future-directed (`0 < t' τ`), and parameterized by proper time (`metric Norm shares = -1`): `ρ' τ = 0`, `ρ'' τ = 0`, `t' τ = 1 / N(M/ρ₀)`, and `t'' τ = 0` are derived (not assumed).
**Does not show:**
- Derivation of the two working rules `N = α/ω`, `ψ = 2ω` (`TwoRulesGiveSchwarzschild`), or of the harmonic profile `U = M/ρ` (`RadialHarmonicOnTheShares`).
- Derivation of the Unruh-Hawking factor `1/(2π)` from quantum fields or discrete paths.
- Behaviour of the metric inside `0 < ρ < M / 2` (all observer statements require `M / 2 < ρ`, where `N(M/ρ) > 0`; `κ = 1/(4M)` is obtained as the limit `ρ → M / 2` of the formula).
- `hM : 0 < M` (positive source mass; worldline and Newtonian bounds also hold for `0 ≤ M`).
**Rests on:** ClockAndRulerRules, HarmonicShares, RadialHarmonicExcess
-/

namespace Mixed.Gravity.SurfaceGravityFromTheShares

open Real Filter Topology Set
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.GravityTests
open Mixed.Gravity.GravityPremisesOnTheTower
open Physics.Gravity.GeodesicFromTheShares

noncomputable section

/-! ## §1. Static 1+1 metric, full Koszul Christoffel symbols, and covariant 4-acceleration -/

/-- Static diagonal 1+1 metric tensor `g_{μν}` (`0 ↦ t`, `1 ↦ ρ`) built from `GeodesicFromTheShares.g_tt`
and `g_rr`. -/
def metric2 (M r : ℝ) (μ ν : Fin 2) : ℝ :=
  if μ = 0 ∧ ν = 0 then g_tt M r
  else if μ = 1 ∧ ν = 1 then g_rr M r
  else 0

/-- Inverse static diagonal 1+1 metric tensor `g^{μν}`. -/
def invMetric2 (M r : ℝ) (μ ν : Fin 2) : ℝ :=
  if μ = 0 ∧ ν = 0 then 1 / g_tt M r
  else if μ = 1 ∧ ν = 1 then 1 / g_rr M r
  else 0

/-- Coordinate partial derivatives `∂_α g_{μν}` of the static metric (`∂_t g = 0`,
`∂_ρ g_{tt} = g_tt'`, `∂_ρ g_{ρρ} = g_rr'`). -/
def dMetric2 (M r : ℝ) (α μ ν : Fin 2) : ℝ :=
  if α = 1 then
    if μ = 0 ∧ ν = 0 then g_tt' M r
    else if μ = 1 ∧ ν = 1 then g_rr' M r
    else 0
  else 0

lemma hasDerivAt_metric2_t (M r : ℝ) (μ ν : Fin 2) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => metric2 M r μ ν) (dMetric2 M r 0 μ ν) t := by
  simpa [dMetric2] using hasDerivAt_const t (metric2 M r μ ν)

lemma hasDerivAt_metric2_r {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (μ ν : Fin 2) :
    HasDerivAt (fun s : ℝ => metric2 M s μ ν) (dMetric2 M r 1 μ ν) r := by
  fin_cases μ <;> fin_cases ν
  · simpa [metric2, dMetric2] using hasDerivAt_g_tt hM hr
  · simpa [metric2, dMetric2] using hasDerivAt_const r (0 : ℝ)
  · simpa [metric2, dMetric2] using hasDerivAt_const r (0 : ℝ)
  · simpa [metric2, dMetric2] using hasDerivAt_g_rr M hr.ne'

/-- Full 1+1 Koszul Christoffel symbols
`Γ^μ_{αβ} = ½ ∑_σ g^{μσ} (∂_α g_{βσ} + ∂_β g_{ασ} - ∂_σ g_{αβ})`. -/
def christoffel2 (M r : ℝ) (μ α β : Fin 2) : ℝ :=
  (1 / 2) * ∑ σ : Fin 2, invMetric2 M r μ σ *
    (dMetric2 M r α β σ + dMetric2 M r β α σ - dMetric2 M r σ α β)

/-- Exact table of all 8 Christoffel symbols `Γ^μ_{αβ}` in terms of `Gamma_t_tr`, `Gamma_r_tt`,
and `Gamma_r_rr` from `GeodesicFromTheShares`. -/
theorem christoffel2_table (M r : ℝ) :
    christoffel2 M r 0 0 0 = 0 ∧
    christoffel2 M r 0 0 1 = Gamma_t_tr M r ∧
    christoffel2 M r 0 1 0 = Gamma_t_tr M r ∧
    christoffel2 M r 0 1 1 = 0 ∧
    christoffel2 M r 1 0 0 = Gamma_r_tt M r ∧
    christoffel2 M r 1 0 1 = 0 ∧
    christoffel2 M r 1 1 0 = 0 ∧
    christoffel2 M r 1 1 1 = Gamma_r_rr M r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [christoffel2, Fin.sum_univ_two, invMetric2, dMetric2,
      Gamma_t_tr, Gamma_r_tt, Gamma_r_rr] <;>
    norm_num <;>
    ring

/-- Covariant 4-acceleration vector `A^μ = a^μ + ∑_{α,β} Γ^μ_{αβ} v^α v^β` along a curve
with radial coordinate `ρ τ`, 2-velocity `v τ`, and coordinate 2-acceleration `a τ`. -/
def covAccel2 (M : ℝ) (ρ : ℝ → ℝ) (v a : ℝ → Fin 2 → ℝ) (τ : ℝ) (μ : Fin 2) : ℝ :=
  a τ μ + ∑ α : Fin 2, ∑ β : Fin 2, christoffel2 M (ρ τ) μ α β * v τ α * v τ β

/-- The covariant 4-acceleration components equal the geodesic ODE operators from
`GeodesicFromTheShares`. -/
theorem covAccel2_eq (M : ℝ) (ρ ρ' ρ'' t' t'' : ℝ → ℝ) (τ : ℝ) :
    covAccel2 M ρ (fun s => ![t' s, ρ' s]) (fun s => ![t'' s, ρ'' s]) τ 0 =
      t'' τ + 2 * Gamma_t_tr M (ρ τ) * t' τ * ρ' τ ∧
    covAccel2 M ρ (fun s => ![t' s, ρ' s]) (fun s => ![t'' s, ρ'' s]) τ 1 =
      ρ'' τ + Gamma_r_tt M (ρ τ) * t' τ ^ 2 + Gamma_r_rr M (ρ τ) * ρ' τ ^ 2 := by
  obtain ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩ := christoffel2_table M (ρ τ)
  constructor
  · simp only [covAccel2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      h000, h001, h010, h011]
    ring
  · simp only [covAccel2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      h100, h101, h110, h111]
    ring

/-- Metric inner product `g_{μν} u^μ v^ν` at radius `r`. -/
def metricInner2 (M r : ℝ) (u v : Fin 2 → ℝ) : ℝ :=
  ∑ μ : Fin 2, ∑ ν : Fin 2, metric2 M r μ ν * u μ * v ν

lemma metricInner2_eq (M r : ℝ) (u v : Fin 2 → ℝ) :
    metricInner2 M r u v = g_tt M r * u 0 * v 0 + g_rr M r * u 1 * v 1 := by
  simp only [metricInner2, Fin.sum_univ_two, metric2]
  norm_num

lemma metricInner2_self_eq_metricNorm (M : ℝ) (ρ t' ρ' : ℝ → ℝ) (τ : ℝ) :
    metricInner2 M (ρ τ) ![t' τ, ρ' τ] ![t' τ, ρ' τ] = metricNorm_shares M ρ t' ρ' τ := by
  rw [metricInner2_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, g_tt, g_rr, metricNorm_shares]
  ring

/-- Magnitude `√(g_{μν} A^μ A^ν)` of the covariant 4-acceleration along a trajectory `(t, ρ)`. -/
def properAccelTraj (M : ℝ) (ρ : ℝ → ℝ) (v a : ℝ → Fin 2 → ℝ) (τ : ℝ) : ℝ :=
  Real.sqrt (metricInner2 M (ρ τ) (covAccel2 M ρ v a τ) (covAccel2 M ρ v a τ))

/-! ## §2. Proper acceleration of an observer at rest at `ρ₀ > M / 2` -/

lemma N_share_pos' {M r : ℝ} (hM : 0 ≤ M) (hrM : M / 2 < r) : 0 < N (M / r) := by
  have hr : 0 < r := by linarith
  have hMr : M < 2 * r := by linarith
  have hU : -2 < M / r := by
    have : 0 ≤ M / r := by positivity
    linarith
  rw [N_isotropic M r hU]
  have h1 : 0 < 1 - M / (2 * r) := by
    have : M / (2 * r) < 1 := (div_lt_one (by positivity)).mpr hMr
    linarith
  have h2 : 0 < 1 + M / (2 * r) := by positivity
  exact div_pos h1 h2

lemma psi_share_pos' {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) : 0 < psi (M / r) := by
  rw [psi_isotropic]
  positivity

lemma N_share'_nonneg {M r : ℝ} (hM : 0 ≤ M) : 0 ≤ N_share' M r := by
  unfold N_share'
  positivity

lemma N_share'_pos {M r : ℝ} (hM : 0 < M) (hr : 0 < r) : 0 < N_share' M r := by
  unfold N_share'
  positivity

/-- **Any `C²` unit-timelike future-directed worldline held at rest at `ρ₀ > M / 2`:**
from `ρ τ = ρ₀`, `metricNorm_shares = -1`, and `0 < t' τ`, we derive (not assume):
1. `ρ' τ = 0`, `ρ'' τ = 0`, `t' τ = 1 / N(M/ρ₀)`, `t'' τ = 0`;
2. `A^t = 0` and `A^ρ = N'(M/ρ₀) / (N(M/ρ₀) ψ(M/ρ₀)⁴)`;
3. orthogonality `g_{μν} u^μ A^ν = 0`;
4. `g_{μν} A^μ A^ν = (N'(M/ρ₀) / (N(M/ρ₀) ψ(M/ρ₀)²))²`;
5. `properAccelTraj = N'(M/ρ₀) / (N(M/ρ₀) ψ(M/ρ₀)²)`. -/
theorem static_observer_accel {M ρ₀ : ℝ} (hM : 0 ≤ M) (hρ₀ : M / 2 < ρ₀)
    (ρ ρ' ρ'' t t' t'' : ℝ → ℝ)
    (h_rest : ∀ τ, ρ τ = ρ₀)
    (hder : ∀ τ, HasDerivAt t (t' τ) τ ∧ HasDerivAt t' (t'' τ) τ ∧
      HasDerivAt ρ (ρ' τ) τ ∧ HasDerivAt ρ' (ρ'' τ) τ)
    (ht_pos : ∀ τ, 0 < t' τ)
    (hnorm : ∀ τ, metricNorm_shares M ρ t' ρ' τ = -1) :
    let v : ℝ → Fin 2 → ℝ := fun s => ![t' s, ρ' s]
    let a : ℝ → Fin 2 → ℝ := fun s => ![t'' s, ρ'' s]
    (∀ τ, ρ' τ = 0 ∧ ρ'' τ = 0 ∧ t' τ = 1 / N (M / ρ₀) ∧ t'' τ = 0) ∧
    (∀ τ, covAccel2 M ρ v a τ 0 = 0 ∧
      covAccel2 M ρ v a τ 1 = N_share' M ρ₀ / (N (M / ρ₀) * psi (M / ρ₀) ^ 4)) ∧
    (∀ τ, metricInner2 M (ρ τ) (v τ) (covAccel2 M ρ v a τ) = 0) ∧
    (∀ τ, metricInner2 M (ρ τ) (covAccel2 M ρ v a τ) (covAccel2 M ρ v a τ) =
      (N_share' M ρ₀ / (N (M / ρ₀) * psi (M / ρ₀) ^ 2)) ^ 2) ∧
    (∀ τ, properAccelTraj M ρ v a τ = N_share' M ρ₀ / (N (M / ρ₀) * psi (M / ρ₀) ^ 2)) := by
  intro v a
  have hr_pos : 0 < ρ₀ := by linarith
  have hN_pos : 0 < N (M / ρ₀) := N_share_pos' hM hρ₀
  have hp_pos : 0 < psi (M / ρ₀) := psi_share_pos' hM hr_pos
  have hρ'_zero : ∀ τ, ρ' τ = 0 := fun τ => by
    have hconst : HasDerivAt ρ 0 τ := by
      have : ρ = fun _ => ρ₀ := funext h_rest
      rw [this]
      exact hasDerivAt_const τ ρ₀
    exact (hder τ).2.2.1.unique hconst
  have hρ''_zero : ∀ τ, ρ'' τ = 0 := fun τ => by
    have hconst : HasDerivAt ρ' 0 τ := by
      have : ρ' = fun _ => 0 := funext hρ'_zero
      rw [this]
      exact hasDerivAt_const τ (0 : ℝ)
    exact (hder τ).2.2.2.unique hconst
  have ht'_eq : ∀ τ, t' τ = 1 / N (M / ρ₀) := fun τ => by
    have hn := hnorm τ
    rw [metricNorm_shares, h_rest τ, hρ'_zero τ] at hn
    have hpos : 0 < N (M / ρ₀) * t' τ := mul_pos hN_pos (ht_pos τ)
    have h1 : N (M / ρ₀) * t' τ = 1 := by nlinarith
    exact eq_one_div_of_mul_eq_one_right h1
  have ht''_zero : ∀ τ, t'' τ = 0 := fun τ => by
    have hconst : HasDerivAt t' 0 τ := by
      have : t' = fun _ => 1 / N (M / ρ₀) := funext ht'_eq
      rw [this]
      exact hasDerivAt_const τ (1 / N (M / ρ₀))
    exact (hder τ).2.1.unique hconst
  have hA : ∀ τ, covAccel2 M ρ v a τ 0 = 0 ∧
      covAccel2 M ρ v a τ 1 = N_share' M ρ₀ / (N (M / ρ₀) * psi (M / ρ₀) ^ 4) := fun τ => by
    obtain ⟨h0, h1⟩ := covAccel2_eq M ρ ρ' ρ'' t' t'' τ
    simp only [h_rest τ, hρ'_zero τ, hρ''_zero τ, ht'_eq τ, ht''_zero τ] at h0 h1
    refine ⟨?_, ?_⟩
    · rw [h0]; ring
    · rw [h1, Gamma_r_tt_eq hM hr_pos]
      have hN0 : N (M / ρ₀) ≠ 0 := hN_pos.ne'
      have hp0 : psi (M / ρ₀) ≠ 0 := hp_pos.ne'
      field_simp [hN0, hp0]
      ring
  have horth : ∀ τ, metricInner2 M (ρ τ) (v τ) (covAccel2 M ρ v a τ) = 0 := fun τ => by
    rw [metricInner2_eq, (hA τ).1]
    dsimp only [v]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hρ'_zero τ, mul_zero]
    ring
  have hsq : ∀ τ, metricInner2 M (ρ τ) (covAccel2 M ρ v a τ) (covAccel2 M ρ v a τ) =
      (N_share' M ρ₀ / (N (M / ρ₀) * psi (M / ρ₀) ^ 2)) ^ 2 := fun τ => by
    rw [metricInner2_eq, h_rest τ, (hA τ).1, (hA τ).2]
    unfold g_rr
    field_simp [hN_pos.ne', hp_pos.ne']
    ring
  have hmag : ∀ τ, properAccelTraj M ρ v a τ =
      N_share' M ρ₀ / (N (M / ρ₀) * psi (M / ρ₀) ^ 2) := fun τ => by
    unfold properAccelTraj
    rw [hsq τ]
    have hnonneg : 0 ≤ N_share' M ρ₀ / (N (M / ρ₀) * psi (M / ρ₀) ^ 2) :=
      div_nonneg (N_share'_nonneg hM) (mul_pos hN_pos (pow_pos hp_pos 2)).le
    exact Real.sqrt_sq hnonneg
  exact ⟨fun τ => ⟨hρ'_zero τ, hρ''_zero τ, ht'_eq τ, ht''_zero τ⟩, hA, horth, hsq, hmag⟩

/-- Canonical proper-time coordinate clock of a static observer at `ρ₀`: `t(τ) = τ / N(M/ρ₀)`. -/
def staticTime (M ρ₀ τ : ℝ) : ℝ := τ / N (M / ρ₀)

/-- Constant radial worldline `ρ(τ) = ρ₀` of an observer at rest. -/
def staticRho (ρ₀ _τ : ℝ) : ℝ := ρ₀

lemma static_observer_admissible {M ρ₀ : ℝ} (hM : 0 ≤ M) (hρ₀ : M / 2 < ρ₀) :
    (∀ τ : ℝ, HasDerivAt (staticTime M ρ₀) (1 / N (M / ρ₀)) τ ∧
      HasDerivAt (fun _ : ℝ => 1 / N (M / ρ₀)) 0 τ ∧
      HasDerivAt (staticRho ρ₀) 0 τ ∧
      HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 τ) ∧
    (∀ _τ : ℝ, 0 < (1 / N (M / ρ₀))) ∧
    (∀ τ : ℝ, metricNorm_shares M (staticRho ρ₀) (fun _ => 1 / N (M / ρ₀)) (fun _ => 0) τ = -1) := by
  have hN_pos : 0 < N (M / ρ₀) := N_share_pos' hM hρ₀
  refine ⟨fun τ => ⟨?_, hasDerivAt_const τ _, hasDerivAt_const τ _, hasDerivAt_const τ _⟩,
    fun _ => one_div_pos.mpr hN_pos, fun τ => ?_⟩
  · change HasDerivAt (fun x : ℝ => x / N (M / ρ₀)) (1 / N (M / ρ₀)) τ
    simpa [one_div] using (hasDerivAt_id' τ).div_const (N (M / ρ₀))
  · unfold metricNorm_shares staticRho
    field_simp [hN_pos.ne']
    ring

/-- **Proper acceleration `a(ρ₀)` of an observer at rest at `ρ₀`**, defined as the metric norm
`√(g_{μν} A^μ A^ν)` of the covariant 4-acceleration computed from the Koszul Christoffel symbols
along the static worldline `(staticTime M ρ₀, staticRho ρ₀)` (NOT defined by the answer formula). -/
def properAccelAtRest (M ρ₀ : ℝ) : ℝ :=
  properAccelTraj M (staticRho ρ₀)
    (fun _ => ![1 / N (M / ρ₀), 0])
    (fun _ => ![0, 0])
    0

/-- **Proper acceleration formula from Christoffel symbols:** for `0 ≤ M` and `M / 2 < ρ₀`,
`a(ρ₀) = N'(M/ρ₀) / (N(M/ρ₀) · ψ(M/ρ₀)²)`. -/
theorem properAccelAtRest_eq {M ρ₀ : ℝ} (hM : 0 ≤ M) (hρ₀ : M / 2 < ρ₀) :
    properAccelAtRest M ρ₀ = N_share' M ρ₀ / (N (M / ρ₀) * psi (M / ρ₀) ^ 2) := by
  obtain ⟨hder, ht_pos, hnorm⟩ := static_observer_admissible hM hρ₀
  have h := (static_observer_accel hM hρ₀ (staticRho ρ₀) (fun _ => 0) (fun _ => 0)
    (staticTime M ρ₀) (fun _ => 1 / N (M / ρ₀)) (fun _ => 0)
    (fun _ => rfl) hder ht_pos hnorm).2.2.2.2 0
  simpa [properAccelAtRest] using h

/-- Closed rational form of `properAccelAtRest`:
`a(ρ₀) = 16 M ρ₀² / ((2ρ₀ - M)(2ρ₀ + M)³)`. -/
theorem properAccelAtRest_closed {M ρ₀ : ℝ} (hM : 0 ≤ M) (hρ₀ : M / 2 < ρ₀) :
    properAccelAtRest M ρ₀ =
      16 * M * ρ₀ ^ 2 / ((2 * ρ₀ - M) * (2 * ρ₀ + M) ^ 3) := by
  rw [properAccelAtRest_eq hM hρ₀]
  have hr : 0 < ρ₀ := by linarith
  have hU : -2 < M / ρ₀ := by
    have : 0 ≤ M / ρ₀ := by positivity
    linarith
  have hN : N (M / ρ₀) = (2 * ρ₀ - M) / (2 * ρ₀ + M) := by
    rw [N_form hU]
    field_simp [hr.ne']
  have hp : psi (M / ρ₀) = (2 * ρ₀ + M) / (2 * ρ₀) := by
    rw [psi_isotropic]
    field_simp [hr.ne']
  rw [hN, hp]
  unfold N_share'
  have h1 : 2 * ρ₀ - M ≠ 0 := by linarith
  have h2 : 2 * ρ₀ + M ≠ 0 := by positivity
  field_simp [hr.ne', h1, h2]
  ring

/-- Areal-radius expression for `properAccelAtRest`:
`a(ρ₀) = M / (R(ρ₀)² · N(M/ρ₀))`, where `R(ρ₀) = ρ₀ · ψ(M/ρ₀)²`. -/
theorem properAccelAtRest_areal {M ρ₀ : ℝ} (hM : 0 ≤ M) (hρ₀ : M / 2 < ρ₀) :
    properAccelAtRest M ρ₀ = M / ((ρ₀ * psi (M / ρ₀) ^ 2) ^ 2 * N (M / ρ₀)) := by
  rw [properAccelAtRest_closed hM hρ₀]
  have hr : 0 < ρ₀ := by linarith
  have hN_pos : 0 < N (M / ρ₀) := N_share_pos' hM hρ₀
  have hU : -2 < M / ρ₀ := by
    have : 0 ≤ M / ρ₀ := by positivity
    linarith
  have hN : N (M / ρ₀) = (2 * ρ₀ - M) / (2 * ρ₀ + M) := by
    rw [N_form hU]
    field_simp [hr.ne']
  have hp : psi (M / ρ₀) = (2 * ρ₀ + M) / (2 * ρ₀) := by
    rw [psi_isotropic]
    field_simp [hr.ne']
  rw [hN, hp]
  have h1 : 2 * ρ₀ - M ≠ 0 := by linarith
  have h2 : 2 * ρ₀ + M ≠ 0 := by positivity
  field_simp [hr.ne', h1, h2]
  ring

theorem properAccelAtRest_pos {M ρ₀ : ℝ} (hM : 0 < M) (hρ₀ : M / 2 < ρ₀) :
    0 < properAccelAtRest M ρ₀ := by
  rw [properAccelAtRest_closed hM.le hρ₀]
  have hr : 0 < ρ₀ := by linarith
  have h1 : 0 < 2 * ρ₀ - M := by linarith
  have h2 : 0 < 2 * ρ₀ + M := by positivity
  positivity

/-! ## §3. Redshifted acceleration `N · a` and the limit `ρ → M / 2` -/

/-- Smooth redshifted acceleration formula `N'(M/ρ) / ψ(M/ρ)²` (defined on `ρ > 0`, agreeing with
`N(M/ρ) * properAccelAtRest M ρ` for all `ρ > M / 2`). -/
def redshiftedFormula (M ρ : ℝ) : ℝ := N_share' M ρ / psi (M / ρ) ^ 2

theorem redshiftedFormula_closed (M : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (h2ρM : 2 * ρ + M ≠ 0) :
    redshiftedFormula M ρ = 16 * M * ρ ^ 2 / (2 * ρ + M) ^ 4 := by
  unfold redshiftedFormula N_share'
  rw [psi_isotropic]
  field_simp [hρ, h2ρM]
  ring

theorem redshiftedFormula_areal (M : ℝ) {ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) :
    redshiftedFormula M ρ = M / (ρ * psi (M / ρ) ^ 2) ^ 2 := by
  have h2ρM : 2 * ρ + M ≠ 0 := by positivity
  rw [redshiftedFormula_closed M hρ.ne' h2ρM, psi_isotropic]
  field_simp [hρ.ne', h2ρM]
  ring

/-- For every `0 ≤ M` and `M / 2 < ρ`, the redshifted proper acceleration `N(M/ρ) · a(ρ)`
equals `N'(M/ρ) / ψ(M/ρ)²`, `16 M ρ² / (2ρ + M)⁴`, and `M / R(ρ)²`. -/
theorem redshiftedAccel_eq {M ρ : ℝ} (hM : 0 ≤ M) (hρ : M / 2 < ρ) :
    N (M / ρ) * properAccelAtRest M ρ = redshiftedFormula M ρ ∧
    N (M / ρ) * properAccelAtRest M ρ = 16 * M * ρ ^ 2 / (2 * ρ + M) ^ 4 ∧
    N (M / ρ) * properAccelAtRest M ρ = M / (ρ * psi (M / ρ) ^ 2) ^ 2 := by
  have hr_pos : 0 < ρ := by linarith
  have hN_pos : 0 < N (M / ρ) := N_share_pos' hM hρ
  have hp_pos : 0 < psi (M / ρ) := psi_share_pos' hM hr_pos
  have h2ρM : 2 * ρ + M ≠ 0 := by positivity
  have h1 : N (M / ρ) * properAccelAtRest M ρ = redshiftedFormula M ρ := by
    rw [properAccelAtRest_eq hM hρ]
    unfold redshiftedFormula
    field_simp [hN_pos.ne', hp_pos.ne']
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, redshiftedFormula_closed M hr_pos.ne' h2ρM]
  · rw [h1, redshiftedFormula_areal M hM hr_pos]

/-- Value of `redshiftedFormula` at `ρ = M / 2`: `1 / (4 * M)`, matching
`GravityPremisesOnTheTower.tower_surface_gravity`. -/
theorem redshiftedFormula_at_half_M {M : ℝ} (hM : 0 < M) :
    redshiftedFormula M (M / 2) = 1 / (4 * M) ∧
    redshiftedFormula M (M / 2) = deriv (fun r => N (M / r)) (M / 2) / psi 2 ^ 2 := by
  have hr : 0 < M / 2 := by positivity
  have h2ρM : 2 * (M / 2) + M ≠ 0 := by positivity
  have hval : redshiftedFormula M (M / 2) = 1 / (4 * M) := by
    rw [redshiftedFormula_closed M hr.ne' h2ρM]
    field_simp [hM.ne']
    ring
  refine ⟨hval, ?_⟩
  rw [hval, GravityPremisesOnTheTower.tower_surface_gravity hM]

theorem redshiftedFormula_continuousAt {M : ℝ} (hM : 0 < M) :
    ContinuousAt (redshiftedFormula M) (M / 2) := by
  let g : ℝ → ℝ := fun ρ => 16 * M * ρ ^ 2 / (2 * ρ + M) ^ 4
  have hg_cont : ContinuousAt g (M / 2) := by
    have hden : (2 * (M / 2) + M) ^ 4 ≠ 0 := by
      have : 0 < 2 * (M / 2) + M := by positivity
      exact pow_ne_zero 4 this.ne'
    refine ContinuousAt.div ?_ ?_ hden
    · exact (continuousAt_const.mul (continuousAt_id.pow 2))
    · exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).pow 4)
  have hev : redshiftedFormula M =ᶠ[𝓝 (M / 2)] g := by
    have hr0 : (0 : ℝ) < M / 2 := by positivity
    filter_upwards [lt_mem_nhds hr0] with ρ hρ
    have h2ρM : 2 * ρ + M ≠ 0 := by positivity
    exact redshiftedFormula_closed M hρ.ne' h2ρM
  exact hg_cont.congr hev.symm

/-- **Two-sided limit of the formula:** `N'(M/ρ) / ψ(M/ρ)² → 1 / (4 * M)` as `ρ → M / 2`. -/
theorem redshiftedFormula_tendsto {M : ℝ} (hM : 0 < M) :
    Tendsto (redshiftedFormula M) (𝓝 (M / 2)) (𝓝 (1 / (4 * M))) := by
  have h := (redshiftedFormula_continuousAt hM).tendsto
  rwa [(redshiftedFormula_at_half_M hM).1] at h

/-- **Surface gravity as a limit of the redshifted proper acceleration:**
for every `M > 0`, as `ρ → (M / 2)⁺` from the exterior `ρ > M / 2`,
`N(M/ρ) · a(ρ) → 1 / (4 * M)`. -/
theorem redshiftedAccel_tendsto {M : ℝ} (hM : 0 < M) :
    Tendsto (fun ρ => N (M / ρ) * properAccelAtRest M ρ) (𝓝[>] (M / 2)) (𝓝 (1 / (4 * M))) := by
  have hlim : Tendsto (redshiftedFormula M) (𝓝[>] (M / 2)) (𝓝 (1 / (4 * M))) :=
    (redshiftedFormula_tendsto hM).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : M / 2 < ρ)
  exact (redshiftedAccel_eq hM.le hρ).1.symm

/-- **Divergence of the local proper acceleration:** as `ρ → (M / 2)⁺`, the unredshifted proper
acceleration `a(ρ)` diverges to `+∞`. -/
theorem properAccelAtRest_tendsto_atTop {M : ℝ} (hM : 0 < M) :
    Tendsto (properAccelAtRest M) (𝓝[>] (M / 2)) atTop := by
  have h_pos : 0 < 1 / (4 * M) := by positivity
  have hnum : Tendsto (redshiftedFormula M) (𝓝[>] (M / 2)) (𝓝 (1 / (4 * M))) :=
    (redshiftedFormula_tendsto hM).mono_left nhdsWithin_le_nhds
  have hN_cont : ContinuousAt (fun ρ => N (M / ρ)) (M / 2) := by
    let q : ℝ → ℝ := fun ρ => (2 * ρ - M) / (2 * ρ + M)
    have hq : ContinuousAt q (M / 2) := by
      have hden : 2 * (M / 2) + M ≠ 0 := by positivity
      exact (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hden)
    have hev : (fun ρ => N (M / ρ)) =ᶠ[𝓝 (M / 2)] q := by
      have hr0 : (0 : ℝ) < M / 2 := by positivity
      filter_upwards [lt_mem_nhds hr0] with ρ hρ
      have hU : -2 < M / ρ := by
        have : 0 ≤ M / ρ := by positivity
        linarith
      rw [N_form hU]
      dsimp only [q]
      field_simp [hρ.ne']
    exact hq.congr hev.symm
  have hN_val : N (M / (M / 2)) = 0 := by
    have h2 : M / (M / 2) = 2 := by field_simp [hM.ne']
    rw [h2]
    unfold N alpha omega
    norm_num
  have hN_gt : Tendsto (fun ρ => N (M / ρ)) (𝓝[>] (M / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have ht : Tendsto (fun ρ => N (M / ρ)) (𝓝[>] (M / 2)) (𝓝 (N (M / (M / 2)))) :=
        hN_cont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hN_val] at ht
    · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : M / 2 < ρ)
      exact N_share_pos' hM.le hρ
  have hinv : Tendsto (fun ρ => (N (M / ρ))⁻¹) (𝓝[>] (M / 2)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hN_gt
  have hprod : Tendsto (fun ρ => redshiftedFormula M ρ * (N (M / ρ))⁻¹) (𝓝[>] (M / 2)) atTop :=
    hnum.pos_mul_atTop h_pos hinv
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : M / 2 < ρ)
  have hN_ne : N (M / ρ) ≠ 0 := (N_share_pos' hM.le hρ).ne'
  rw [← (redshiftedAccel_eq hM.le hρ).1]
  field_simp [hN_ne]

/-- **Redshifted Unruh-Hawking temperature limit:**
`N(M/ρ) · (a(ρ) / (2π)) → 1 / (8πM)` as `ρ → (M / 2)⁺`, matching
`GravityPremisesOnTheTower.tower_hawking_temperature`. -/
theorem redshifted_unruh_tendsto {M : ℝ} (hM : 0 < M) :
    Tendsto (fun ρ => N (M / ρ) * (properAccelAtRest M ρ / (2 * Real.pi)))
      (𝓝[>] (M / 2)) (𝓝 (1 / (8 * Real.pi * M))) ∧
    deriv (fun r => N (M / r)) (M / 2) / psi 2 ^ 2 / (2 * Real.pi) = 1 / (8 * Real.pi * M) := by
  refine ⟨?_, GravityPremisesOnTheTower.tower_hawking_temperature hM⟩
  have h := (redshiftedAccel_tendsto hM).div_const (2 * Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : (1 / (4 * M)) / (2 * Real.pi) = 1 / (8 * Real.pi * M) := by
    field_simp [hM.ne', hpi]
    ring
  rw [heq] at h
  refine h.congr (fun ρ => by ring)

/-! ## §4. Monotonicity, exact quadratic remainder near `M / 2`, and Newtonian far-field bounds -/

/-- Exact excess of the limiting surface gravity `1 / (4 * M)` over the redshifted proper
acceleration `N(M/ρ) · a(ρ)` for `M > 0`, `M / 2 < ρ`. -/
theorem kappa_sub_redshiftedAccel_eq {M ρ : ℝ} (hM : 0 < M) (hρ : M / 2 < ρ) :
    1 / (4 * M) - N (M / ρ) * properAccelAtRest M ρ =
      (2 * ρ - M) ^ 2 * (4 * ρ ^ 2 + 12 * M * ρ + M ^ 2) / (4 * M * (2 * ρ + M) ^ 4) := by
  rw [(redshiftedAccel_eq hM.le hρ).2.1]
  have hρ_pos : 0 < ρ := by linarith
  have h2ρM : 0 < 2 * ρ + M := by positivity
  have hden1 : (2 * ρ + M) ^ 4 ≠ 0 := (pow_pos h2ρM 4).ne'
  have hden2 : 4 * M * (2 * ρ + M) ^ 4 ≠ 0 := by positivity
  rw [div_sub_div _ _ (by positivity) hden1, div_eq_div_iff (by positivity) hden2]
  ring

/-- **Strict bound and explicit quadratic remainder near `M / 2`:**
for every `M > 0` and `M / 2 < ρ`,
`0 < 1 / (4 * M) - N(M/ρ) · a(ρ) ≤ (ρ - M / 2)² / (2 M³)`
(where `1 / (2 M³)` is the exact leading quadratic coefficient). -/
theorem kappa_sub_redshiftedAccel_bound {M ρ : ℝ} (hM : 0 < M) (hρ : M / 2 < ρ) :
    0 < 1 / (4 * M) - N (M / ρ) * properAccelAtRest M ρ ∧
    1 / (4 * M) - N (M / ρ) * properAccelAtRest M ρ ≤ (ρ - M / 2) ^ 2 / (2 * M ^ 3) := by
  rw [kappa_sub_redshiftedAccel_eq hM hρ]
  have hρ_pos : 0 < ρ := by linarith
  have h1 : 0 < 2 * ρ - M := by linarith
  have h2 : 0 < 2 * ρ + M := by positivity
  have hpos : 0 < (2 * ρ - M) ^ 2 * (4 * ρ ^ 2 + 12 * M * ρ + M ^ 2) /
      (4 * M * (2 * ρ + M) ^ 4) := by positivity
  refine ⟨hpos, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hexpand : (ρ - M / 2) ^ 2 * (4 * M * (2 * ρ + M) ^ 4) -
      (2 * ρ - M) ^ 2 * (4 * ρ ^ 2 + 12 * M * ρ + M ^ 2) * (2 * M ^ 3) =
      M * (2 * ρ - M) ^ 3 * (M ^ 3 + 18 * M ^ 2 * ρ + 20 * M * ρ ^ 2 + 8 * ρ ^ 3) := by
    ring
  have hdiff_nonneg : 0 ≤ M * (2 * ρ - M) ^ 3 *
      (M ^ 3 + 18 * M ^ 2 * ρ + 20 * M * ρ ^ 2 + 8 * ρ ^ 3) := by positivity
  linarith

/-- Radial derivative of `redshiftedFormula M` on `(0, ∞)`: `-32 M ρ (2ρ - M) / (2ρ + M)⁵`,
which is strictly negative on `(M / 2, ∞)`. -/
lemma hasDerivAt_redshiftedFormula {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) :
    HasDerivAt (redshiftedFormula M) (-(32 * M * ρ * (2 * ρ - M)) / (2 * ρ + M) ^ 5) ρ := by
  let g : ℝ → ℝ := fun s => 16 * M * s ^ 2 / (2 * s + M) ^ 4
  have h2ρM : 2 * ρ + M ≠ 0 := by positivity
  have hnum : HasDerivAt (fun s : ℝ => 16 * M * s ^ 2) (32 * M * ρ) ρ := by
    have h := (hasDerivAt_pow 2 ρ).const_mul (16 * M)
    refine h.congr_deriv ?_
    ring
  have hden : HasDerivAt (fun s : ℝ => (2 * s + M) ^ 4) (8 * (2 * ρ + M) ^ 3) ρ := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * s + M) 2 ρ := by
      simpa using ((hasDerivAt_id' ρ).const_mul 2).add_const M
    have h := hlin.pow 4
    refine h.congr_deriv ?_
    ring
  have hg : HasDerivAt g
      ((32 * M * ρ * (2 * ρ + M) ^ 4 - 16 * M * ρ ^ 2 * (8 * (2 * ρ + M) ^ 3)) /
        ((2 * ρ + M) ^ 4) ^ 2) ρ :=
    hnum.div hden (pow_ne_zero 4 h2ρM)
  have hg' : HasDerivAt g (-(32 * M * ρ * (2 * ρ - M)) / (2 * ρ + M) ^ 5) ρ := by
    refine hg.congr_deriv ?_
    field_simp [h2ρM]
    ring
  have hev : redshiftedFormula M =ᶠ[𝓝 ρ] g := by
    filter_upwards [lt_mem_nhds hρ] with s hs
    have h2sM : 2 * s + M ≠ 0 := by positivity
    exact redshiftedFormula_closed M hs.ne' h2sM
  exact hg'.congr_of_eventuallyEq hev

/-- `redshiftedFormula M` is strictly decreasing on `[M / 2, ∞)` (hence strictly increasing as
`ρ` decreases toward `M / 2`, attaining its maximum in the limit `ρ → M / 2`). -/
theorem redshiftedFormula_strictAntiOn {M : ℝ} (hM : 0 < M) :
    StrictAntiOn (redshiftedFormula M) (Set.Ici (M / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (M / 2)) ?_ ?_
  · intro ρ hρ
    have hρ_pos : 0 < ρ := by
      have : M / 2 ≤ ρ := hρ
      linarith
    have h2ρM : 2 * ρ + M ≠ 0 := by positivity
    exact (hasDerivAt_redshiftedFormula hM hρ_pos).continuousAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ici] at hρ
    have hρ_gt : M / 2 < ρ := hρ
    have hρ_pos : 0 < ρ := by linarith
    rw [(hasDerivAt_redshiftedFormula hM hρ_pos).deriv]
    have h1 : 0 < 2 * ρ - M := by linarith
    have h2 : 0 < 2 * ρ + M := by positivity
    have hpos : 0 < 32 * M * ρ * (2 * ρ - M) / (2 * ρ + M) ^ 5 := by positivity
    rw [neg_div]
    linarith

/-- **Newtonian far-field bounds:** for `0 ≤ M ≤ ρ` with `0 < ρ`, both the proper acceleration
`a(ρ)` and the redshifted acceleration `N(M/ρ) · a(ρ)` agree with Newton's `M / ρ²` up to
explicit cubic remainder `2 M² / ρ³`. -/
theorem properAccel_newton_bound {M ρ : ℝ} (hM : 0 ≤ M) (hMρ : M ≤ ρ) (hρ : 0 < ρ) :
    0 ≤ M / ρ ^ 2 - properAccelAtRest M ρ ∧
    M / ρ ^ 2 - properAccelAtRest M ρ ≤ 2 * M ^ 2 / ρ ^ 3 ∧
    0 ≤ M / ρ ^ 2 - N (M / ρ) * properAccelAtRest M ρ ∧
    M / ρ ^ 2 - N (M / ρ) * properAccelAtRest M ρ ≤ 2 * M ^ 2 / ρ ^ 3 := by
  have hρ_gt : M / 2 < ρ := by linarith
  have h1 : 0 < 2 * ρ - M := by linarith
  have h2 : 0 < 2 * ρ + M := by positivity
  rw [(redshiftedAccel_eq hM hρ_gt).2.1, properAccelAtRest_closed hM hρ_gt]
  have hden_a : (2 * ρ - M) * (2 * ρ + M) ^ 3 ≠ 0 := by positivity
  have hden_a' : ρ ^ 2 * (2 * ρ - M) * (2 * ρ + M) ^ 3 ≠ 0 := by positivity
  have hden_Na : (2 * ρ + M) ^ 4 ≠ 0 := by positivity
  have hden_Na' : ρ ^ 2 * (2 * ρ + M) ^ 4 ≠ 0 := by positivity
  have ha_eq : M / ρ ^ 2 - 16 * M * ρ ^ 2 / ((2 * ρ - M) * (2 * ρ + M) ^ 3) =
      M ^ 2 * (16 * ρ ^ 3 - 4 * M ^ 2 * ρ - M ^ 3) /
        (ρ ^ 2 * (2 * ρ - M) * (2 * ρ + M) ^ 3) := by
    rw [div_sub_div _ _ (pow_ne_zero 2 hρ.ne') hden_a, div_eq_div_iff (by positivity) hden_a']
    ring
  have hNa_eq : M / ρ ^ 2 - 16 * M * ρ ^ 2 / (2 * ρ + M) ^ 4 =
      M ^ 2 * (M + 4 * ρ) * (M ^ 2 + 4 * M * ρ + 8 * ρ ^ 2) /
        (ρ ^ 2 * (2 * ρ + M) ^ 4) := by
    rw [div_sub_div _ _ (pow_ne_zero 2 hρ.ne') hden_Na, div_eq_div_iff (by positivity) hden_Na']
    ring
  have hpoly1 : 0 ≤ 16 * ρ ^ 3 - 4 * M ^ 2 * ρ - M ^ 3 := by
    nlinarith [sq_nonneg M, sq_nonneg ρ, mul_nonneg (sq_nonneg M) (sub_nonneg.2 hMρ),
      mul_nonneg (mul_nonneg hM (sub_nonneg.2 hMρ)) hρ.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha_eq]
    exact div_nonneg (mul_nonneg (sq_nonneg M) hpoly1) (by positivity)
  · rw [ha_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hexpand : 2 * M ^ 2 * (ρ ^ 2 * (2 * ρ - M) * (2 * ρ + M) ^ 3) -
        M ^ 2 * (16 * ρ ^ 3 - 4 * M ^ 2 * ρ - M ^ 3) * ρ ^ 3 =
        M ^ 2 * ρ ^ 2 * (16 * ρ ^ 4 + 32 * M * ρ ^ 3 + 4 * M ^ 2 * ρ ^ 2 -
          7 * M ^ 3 * ρ - 2 * M ^ 4) := by
      ring
    have hpoly2 : 0 ≤ 16 * ρ ^ 4 + 32 * M * ρ ^ 3 + 4 * M ^ 2 * ρ ^ 2 -
        7 * M ^ 3 * ρ - 2 * M ^ 4 := by
      have hM2 : M ^ 2 ≤ ρ ^ 2 := by nlinarith
      have hM3 : M ^ 3 ≤ M * ρ ^ 2 := by nlinarith [mul_nonneg hM (sub_nonneg.2 hMρ)]
      have hM4 : M ^ 4 ≤ M ^ 2 * ρ ^ 2 := by nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.2 hMρ)]
      nlinarith [sq_nonneg ρ, mul_nonneg hM (pow_nonneg hρ.le 3)]
    have hnonneg : 0 ≤ M ^ 2 * ρ ^ 2 * (16 * ρ ^ 4 + 32 * M * ρ ^ 3 + 4 * M ^ 2 * ρ ^ 2 -
        7 * M ^ 3 * ρ - 2 * M ^ 4) := mul_nonneg (by positivity) hpoly2
    linarith
  · rw [hNa_eq]
    positivity
  · rw [hNa_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hexpand : 2 * M ^ 2 * (ρ ^ 2 * (2 * ρ + M) ^ 4) -
        M ^ 2 * (M + 4 * ρ) * (M ^ 2 + 4 * M * ρ + 8 * ρ ^ 2) * ρ ^ 3 =
        M ^ 3 * ρ ^ 2 * (2 * M ^ 3 + 15 * M ^ 2 * ρ + 40 * M * ρ ^ 2 + 40 * ρ ^ 3) := by
      ring
    have hnonneg : 0 ≤ M ^ 3 * ρ ^ 2 *
        (2 * M ^ 3 + 15 * M ^ 2 * ρ + 40 * M * ρ ^ 2 + 40 * ρ ^ 3) := by positivity
    linarith

/-! ## §5. Collecting theorem -/

/-- **Surface gravity from the tower's shares as a limit (`CRY-082`).**
For the static isotropic 1+1 metric `g = diag(-N(M/ρ)², ψ(M/ρ)⁴)` built from `TwoRulesGiveSchwarzschild`
(`N = α/ω`, `ψ = 2ω`) at `U = M/ρ` (`M > 0`):
1. The Koszul Christoffel symbols `christoffel2` computed from `metric2` match `Gamma_t_tr`, `Gamma_r_tt`,
   `Gamma_r_rr` (with all other components vanishing), and `covAccel2` equals the geodesic
   acceleration operator of `GeodesicFromTheShares`.
2. Any `C²` unit-timelike future-directed worldline held at rest at `ρ₀ > M / 2` has `t' = 1 / N(M/ρ₀)`,
   `t'' = 0`, `A^t = 0`, `A^ρ = N'(M/ρ₀) / (N(M/ρ₀) ψ(M/ρ₀)⁴)`, `g_{μν} u^μ A^ν = 0`, and proper
   acceleration `a(ρ₀) = N'(M/ρ₀) / (N(M/ρ₀) ψ(M/ρ₀)²) = 16 M ρ₀² / ((2ρ₀ - M)(2ρ₀ + M)³) = M / (R(ρ₀)² N(M/ρ₀))`.
3. For every `ρ > M / 2`, the redshifted proper acceleration satisfies
   `N(M/ρ) · a(ρ) = N'(M/ρ) / ψ(M/ρ)² = 16 M ρ² / (2ρ + M)⁴ = M / R(ρ)²`.
4. As `ρ → (M / 2)⁺` from the exterior `ρ > M / 2`, the local proper acceleration diverges
   (`Tendsto (properAccelAtRest M) (𝓝[>] (M / 2)) atTop`), while the redshifted proper
   acceleration tends to the surface gravity:
   `Tendsto (fun ρ => N (M / ρ) * properAccelAtRest M ρ) (𝓝[>] (M / 2)) (𝓝 (1 / (4 * M)))`
   (and the smooth formula `redshiftedFormula M ρ = N'(M/ρ) / ψ(M/ρ)²` has the two-sided limit
   `Tendsto (redshiftedFormula M) (𝓝 (M / 2)) (𝓝 (1 / (4 * M)))` and agrees at `M / 2` with
   `GravityPremisesOnTheTower.tower_surface_gravity`).
5. Exact near-`M / 2` bound for all `ρ > M / 2`:
   `0 < 1 / (4 * M) - N(M/ρ) · a(ρ) ≤ (ρ - M / 2)² / (2 M³)` (with `redshiftedFormula M` strictly
   decreasing on `[M / 2, ∞)`), and for `M ≤ ρ`, `0 ≤ M / ρ² - a(ρ) ≤ 2 M² / ρ³` and
   `0 ≤ M / ρ² - N(M/ρ) · a(ρ) ≤ 2 M² / ρ³`.
6. Redshifted Unruh-Hawking limit:
   `Tendsto (fun ρ => N (M / ρ) * (properAccelAtRest M ρ / (2 * π))) (𝓝[>] (M / 2)) (𝓝 (1 / (8 * π * M)))`,
   matching `GravityPremisesOnTheTower.tower_hawking_temperature`. -/
theorem surface_gravity_as_a_limit (M : ℝ) (hM : 0 < M) :
    (∀ r : ℝ,
      christoffel2 M r 0 0 0 = 0 ∧
      christoffel2 M r 0 0 1 = Gamma_t_tr M r ∧
      christoffel2 M r 0 1 0 = Gamma_t_tr M r ∧
      christoffel2 M r 0 1 1 = 0 ∧
      christoffel2 M r 1 0 0 = Gamma_r_tt M r ∧
      christoffel2 M r 1 0 1 = 0 ∧
      christoffel2 M r 1 1 0 = 0 ∧
      christoffel2 M r 1 1 1 = Gamma_r_rr M r) ∧
    (∀ (ρ₀ : ℝ) (ρ ρ' ρ'' t t' t'' : ℝ → ℝ), M / 2 < ρ₀ →
      (∀ τ, ρ τ = ρ₀) →
      (∀ τ, HasDerivAt t (t' τ) τ ∧ HasDerivAt t' (t'' τ) τ ∧
        HasDerivAt ρ (ρ' τ) τ ∧ HasDerivAt ρ' (ρ'' τ) τ) →
      (∀ τ, 0 < t' τ) →
      (∀ τ, metricNorm_shares M ρ t' ρ' τ = -1) →
      ∀ τ,
        covAccel2 M ρ (fun s => ![t' s, ρ' s]) (fun s => ![t'' s, ρ'' s]) τ 0 = 0 ∧
        covAccel2 M ρ (fun s => ![t' s, ρ' s]) (fun s => ![t'' s, ρ'' s]) τ 1 =
          N_share' M ρ₀ / (N (M / ρ₀) * psi (M / ρ₀) ^ 4) ∧
        metricInner2 M (ρ τ) ![t' τ, ρ' τ]
          (covAccel2 M ρ (fun s => ![t' s, ρ' s]) (fun s => ![t'' s, ρ'' s]) τ) = 0 ∧
        properAccelTraj M ρ (fun s => ![t' s, ρ' s]) (fun s => ![t'' s, ρ'' s]) τ =
          N_share' M ρ₀ / (N (M / ρ₀) * psi (M / ρ₀) ^ 2)) ∧
    (∀ ρ : ℝ, M / 2 < ρ →
      properAccelAtRest M ρ = N_share' M ρ / (N (M / ρ) * psi (M / ρ) ^ 2) ∧
      properAccelAtRest M ρ = 16 * M * ρ ^ 2 / ((2 * ρ - M) * (2 * ρ + M) ^ 3) ∧
      properAccelAtRest M ρ = M / ((ρ * psi (M / ρ) ^ 2) ^ 2 * N (M / ρ)) ∧
      N (M / ρ) * properAccelAtRest M ρ = redshiftedFormula M ρ ∧
      N (M / ρ) * properAccelAtRest M ρ = 16 * M * ρ ^ 2 / (2 * ρ + M) ^ 4 ∧
      N (M / ρ) * properAccelAtRest M ρ = M / (ρ * psi (M / ρ) ^ 2) ^ 2) ∧
    Tendsto (properAccelAtRest M) (𝓝[>] (M / 2)) atTop ∧
    Tendsto (fun ρ => N (M / ρ) * properAccelAtRest M ρ) (𝓝[>] (M / 2)) (𝓝 (1 / (4 * M))) ∧
    Tendsto (redshiftedFormula M) (𝓝 (M / 2)) (𝓝 (1 / (4 * M))) ∧
    (redshiftedFormula M (M / 2) = 1 / (4 * M) ∧
      redshiftedFormula M (M / 2) = deriv (fun r => N (M / r)) (M / 2) / psi 2 ^ 2) ∧
    (∀ ρ : ℝ, M / 2 < ρ →
      0 < 1 / (4 * M) - N (M / ρ) * properAccelAtRest M ρ ∧
      1 / (4 * M) - N (M / ρ) * properAccelAtRest M ρ ≤ (ρ - M / 2) ^ 2 / (2 * M ^ 3)) ∧
    StrictAntiOn (redshiftedFormula M) (Set.Ici (M / 2)) ∧
    (∀ ρ : ℝ, M ≤ ρ →
      0 ≤ M / ρ ^ 2 - properAccelAtRest M ρ ∧
      M / ρ ^ 2 - properAccelAtRest M ρ ≤ 2 * M ^ 2 / ρ ^ 3 ∧
      0 ≤ M / ρ ^ 2 - N (M / ρ) * properAccelAtRest M ρ ∧
      M / ρ ^ 2 - N (M / ρ) * properAccelAtRest M ρ ≤ 2 * M ^ 2 / ρ ^ 3) ∧
    (Tendsto (fun ρ => N (M / ρ) * (properAccelAtRest M ρ / (2 * Real.pi)))
        (𝓝[>] (M / 2)) (𝓝 (1 / (8 * Real.pi * M))) ∧
      deriv (fun r => N (M / r)) (M / 2) / psi 2 ^ 2 / (2 * Real.pi) = 1 / (8 * Real.pi * M)) := by
  refine ⟨christoffel2_table M, ?_, ?_, properAccelAtRest_tendsto_atTop hM,
    redshiftedAccel_tendsto hM, redshiftedFormula_tendsto hM, redshiftedFormula_at_half_M hM,
    fun ρ hρ => kappa_sub_redshiftedAccel_bound hM hρ, redshiftedFormula_strictAntiOn hM,
    ?_, redshifted_unruh_tendsto hM⟩
  · intro ρ₀ ρ ρ' ρ'' t t' t'' hρ₀ h_rest hder ht_pos hnorm τ
    have h := static_observer_accel hM.le hρ₀ ρ ρ' ρ'' t t' t'' h_rest hder ht_pos hnorm
    exact ⟨(h.2.1 τ).1, (h.2.1 τ).2, h.2.2.1 τ, h.2.2.2.2 τ⟩
  · intro ρ hρ
    have hR := redshiftedAccel_eq hM.le hρ
    exact ⟨properAccelAtRest_eq hM.le hρ, properAccelAtRest_closed hM.le hρ,
      properAccelAtRest_areal hM.le hρ, hR.1, hR.2.1, hR.2.2⟩
  · intro ρ hMρ
    have hρ_pos : 0 < ρ := by linarith
    exact properAccel_newton_bound hM.le hMρ hρ_pos

#print axioms surface_gravity_as_a_limit

end

end Mixed.Gravity.SurfaceGravityFromTheShares
