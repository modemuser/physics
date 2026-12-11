import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Physics.Gravity.GravityTests
import Mixed.Gravity.GravityPremisesOnTheTower
import Physics.Gravity.EpicyclicPrecessionFromTheShares

/-!
# Photon sphere (`R = 3M`) and last stable circular orbit (`R = 6M`) from the model's shares

**Records:** CRY-789
**Shows:**
- **Existence of massive circular orbits iff `R₀ > 3M` (`V_iso_circular_iff_all`, `V_iso_circular_exists_iff`, `exists circular chain geodesic`):**
- For ALL `ρ₀ > M/2` and ALL `L : ℝ` (without assuming `3M < R₀` in advance): `deriv (V_iso M L) ρ₀ = 0 ↔ 3 * M < R₀ ∧ L ^ 2 = M * R₀ ^ 2 / (R₀ - 3 * M)`.
- Hence `(∃ L : ℝ, deriv (V_iso M L) ρ₀ = 0) ↔ 3 * M < R₀`; for every `ρ₀ > M/2` with `arealR M ρ₀ ≤ 3 * M` and every `L : ℝ`, `0 < deriv (V_iso M L) ρ₀` (no circular equilibrium exists at or inside `3M`).
- At every circular orbit, `0 < L ^ 2`, `V_iso M L ρ₀ = (R₀ - 2M)² / (R₀ (R₀ - 3M)) > 0` (with `V_iso M L ρ₀ < 1 ↔ 4M < R₀`), and for every `R₀ > 3M` there exists an explicit circular timelike trajectory `Is chain Geodesic` at `ρ ≡ isoRho M R₀`.
- **Stability iff `R₀ > 6M` from `V_iso''` (`V_iso_stable_iff`, `V_iso_localMin_iff`):**
**Does not show:**
- General eccentric or plunging trajectories away from circular equilibria (for `0 ≤ e < 1` and `(6 + 2e)M < p` see `stage.Perihelion From The Shares`).
- Non-equatorial (polar/inclined) circular orbits or Kerr spin extensions.
- Derivation of the two working rules `N = α/ω`, `ψ = 2ω` (`TwoRulesGiveSchwarzschild`), of the harmonic profile `U = M/ρ` (`RadialHarmonicOnTheShares`), or of geodesic / Hamilton motion from the discrete net walk (`GeodesicFromTheShares`).
- `hM : 0 < M`: positive source mass (`G = c = 1`).
**Rests on:** ClockAndRulerRules, HarmonicShares, RadialHarmonicExcess, RaySpeedRule
-/

namespace Mixed.Gravity.PhotonSphereAndLastOrbit

open Real Filter Topology Set
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.EpicyclicPrecessionFromTheShares

noncomputable section

private abbrev towerH := Mixed.Gravity.GravityPremisesOnTheTower.towerH
private abbrev rad := TopDown.Statics.Light.LightBending.rad

/-! ## 1. Auxiliary monotonicity & share positivity -/

lemma arealR_strictMono {M ρ₁ ρ₂ : ℝ} (hM : 0 ≤ M) (h1 : M / 2 < ρ₁) (h12 : ρ₁ < ρ₂) :
    arealR M ρ₁ < arealR M ρ₂ := by
  have hρ₁ : 0 < ρ₁ := by linarith
  have hρ₂ : 0 < ρ₂ := by linarith
  rw [arealR_eq M ρ₁ hρ₁.ne', arealR_eq M ρ₂ hρ₂.ne']
  have hdiff : (2 * ρ₂ + M) ^ 2 / (4 * ρ₂) - (2 * ρ₁ + M) ^ 2 / (4 * ρ₁) =
      (ρ₂ - ρ₁) * (4 * ρ₁ * ρ₂ - M ^ 2) / (4 * ρ₁ * ρ₂) := by
    field_simp
    ring
  have hnum : 0 < (ρ₂ - ρ₁) * (4 * ρ₁ * ρ₂ - M ^ 2) / (4 * ρ₁ * ρ₂) := by
    have h4 : M ^ 2 < 4 * ρ₁ * ρ₂ := by nlinarith
    have hsub : 0 < ρ₂ - ρ₁ := by linarith
    have hsub2 : 0 < 4 * ρ₁ * ρ₂ - M ^ 2 := by linarith
    positivity
  linarith

private lemma N_pos_of_gt {M ρ : ℝ} (hM : 0 ≤ M) (hρ : M / 2 < ρ) : 0 < N (M / ρ) := by
  have hρpos : 0 < ρ := by linarith
  have hU : -2 < M / ρ := by
    have : 0 ≤ M / ρ := by positivity
    linarith
  rw [N_isotropic M ρ hU]
  have h1 : 0 < 1 - M / (2 * ρ) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have h2 : 0 < 1 + M / (2 * ρ) := by positivity
  positivity

private lemma psi_pos_of_gt {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) : 0 < psi (M / ρ) := by
  rw [psi_isotropic]; positivity

/-! ## 2. Massive circular orbits exist iff `R > 3M` (`V_iso`) -/

/-- **Circular orbit condition for all `R₀ > 2M`:** for `M > 0`, `ρ₀ > M / 2`, and any `L : ℝ`
(without assuming `3M < R₀` in advance), `deriv (V_iso M L) ρ₀ = 0` holds if and only if
`3 * M < arealR M ρ₀` and `L ^ 2 = M * arealR M ρ₀ ^ 2 / (arealR M ρ₀ - 3 * M)`. -/
theorem V_iso_circular_iff_all (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀) :
    deriv (V_iso M L) ρ₀ = 0 ↔
      3 * M < arealR M ρ₀ ∧ L ^ 2 = M * arealR M ρ₀ ^ 2 / (arealR M ρ₀ - 3 * M) := by
  have hρpos : 0 < ρ₀ := by linarith
  have hR2 : 2 * M < arealR M ρ₀ := arealR_gt_2M M ρ₀ hM hρ₀
  have hRpos : 0 < arealR M ρ₀ := by linarith
  have hjac : 0 < N (M / ρ₀) * psi (M / ρ₀) ^ 2 :=
    N_mul_psi_sq_pos M ρ₀ hM.le hρpos (by linarith)
  constructor
  · intro hcirc
    rw [(V_iso_hasDerivAt M L ρ₀ hM.le hρpos).deriv, mul_eq_zero, or_iff_left hjac.ne'] at hcirc
    unfold V_eff_areal_deriv at hcirc
    rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 4 hRpos.ne')] at hcirc
    have hprod : L ^ 2 * (arealR M ρ₀ - 3 * M) = M * arealR M ρ₀ ^ 2 := by linarith
    have hMR2 : 0 < M * arealR M ρ₀ ^ 2 := by positivity
    have hsub : 0 < arealR M ρ₀ - 3 * M := by
      by_contra hle
      have hle' : arealR M ρ₀ - 3 * M ≤ 0 := le_of_not_gt hle
      have hnonpos : L ^ 2 * (arealR M ρ₀ - 3 * M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) hle'
      linarith
    have hR3 : 3 * M < arealR M ρ₀ := by linarith
    exact ⟨hR3, (eq_div_iff hsub.ne').2 hprod⟩
  · rintro ⟨hR3, hL2⟩
    exact (V_iso_circular_iff M L ρ₀ hM hρ₀ hR3).2 hL2

/-- **Existential circular-orbit threshold:** at `ρ₀ > M / 2`, a circular-orbit `L` exists
iff `arealR M ρ₀ > 3 * M`. -/
theorem V_iso_circular_exists_iff (M ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀) :
    (∃ L : ℝ, deriv (V_iso M L) ρ₀ = 0) ↔ 3 * M < arealR M ρ₀ := by
  constructor
  · rintro ⟨L, hcirc⟩
    exact ((V_iso_circular_iff_all M L ρ₀ hM hρ₀).1 hcirc).1
  · intro hR3
    refine ⟨Real.sqrt (M * arealR M ρ₀ ^ 2 / (arealR M ρ₀ - 3 * M)), ?_⟩
    apply (V_iso_circular_iff M _ ρ₀ hM hρ₀ hR3).2
    have hsub : 0 < arealR M ρ₀ - 3 * M := by linarith
    have hRpos : 0 < arealR M ρ₀ := by linarith
    exact Real.sq_sqrt (by positivity)

/-- **No equilibrium at or inside `3M`:** for `M > 0`, `M / 2 < ρ₀`, if `arealR M ρ₀ ≤ 3 * M`,
then `0 < deriv (V_iso M L) ρ₀` for every `L : ℝ`. -/
theorem V_iso_deriv_pos_le_3M (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hle : arealR M ρ₀ ≤ 3 * M) :
    0 < deriv (V_iso M L) ρ₀ := by
  have hρpos : 0 < ρ₀ := by linarith
  have hR2 : 2 * M < arealR M ρ₀ := arealR_gt_2M M ρ₀ hM hρ₀
  have hRpos : 0 < arealR M ρ₀ := by linarith
  have hjac : 0 < N (M / ρ₀) * psi (M / ρ₀) ^ 2 :=
    N_mul_psi_sq_pos M ρ₀ hM.le hρpos (by linarith)
  rw [(V_iso_hasDerivAt M L ρ₀ hM.le hρpos).deriv]
  unfold V_eff_areal_deriv
  have hnum : 0 < 2 * (M * arealR M ρ₀ ^ 2 - L ^ 2 * (arealR M ρ₀ - 3 * M)) := by
    have h1 : 0 < M * arealR M ρ₀ ^ 2 := by positivity
    have h2 : L ^ 2 * (arealR M ρ₀ - 3 * M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) (by linarith)
    linarith
  have hden : 0 < arealR M ρ₀ ^ 4 := by positivity
  exact mul_pos (div_pos hnum hden) hjac

/-- Angular momentum squared and energy squared `V_iso M L ρ₀` at any circular orbit. -/
theorem circular_energy_and_L_pos (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hcirc : deriv (V_iso M L) ρ₀ = 0) :
    let R₀ := arealR M ρ₀
    3 * M < R₀ ∧
    0 < L ^ 2 ∧
    L ^ 2 = M * R₀ ^ 2 / (R₀ - 3 * M) ∧
    V_iso M L ρ₀ = (R₀ - 2 * M) ^ 2 / (R₀ * (R₀ - 3 * M)) ∧
    0 < V_iso M L ρ₀ ∧
    (V_iso M L ρ₀ < 1 ↔ 4 * M < R₀) := by
  obtain ⟨hR3, hL2⟩ := (V_iso_circular_iff_all M L ρ₀ hM hρ₀).1 hcirc
  set R₀ := arealR M ρ₀
  have hρpos : 0 < ρ₀ := by linarith
  have hRpos : 0 < R₀ := by linarith
  have hd_pos : 0 < R₀ - 3 * M := by linarith
  have hLpos : 0 < L ^ 2 := by
    rw [hL2]; positivity
  have hV : V_iso M L ρ₀ = (R₀ - 2 * M) ^ 2 / (R₀ * (R₀ - 3 * M)) := by
    rw [V_iso_eq_V_eff_areal M L ρ₀ hM.le hρpos]
    change V_eff_areal M L R₀ = _
    unfold V_eff_areal
    rw [hL2]
    set d := R₀ - 3 * M with hd
    change (1 - 2 * M / R₀) * (1 + M * R₀ ^ 2 / d / R₀ ^ 2) = (R₀ - 2 * M) ^ 2 / (R₀ * d)
    field_simp [hRpos.ne', hd_pos.ne']
    rw [hd]; ring
  have hVpos : 0 < V_iso M L ρ₀ := by
    rw [hV]
    have h2M : 0 < R₀ - 2 * M := by linarith
    positivity
  refine ⟨hR3, hLpos, hL2, hV, hVpos, ?_⟩
  rw [hV, div_lt_one (by positivity)]
  have hdiff : R₀ * (R₀ - 3 * M) - (R₀ - 2 * M) ^ 2 = M * (R₀ - 4 * M) := by ring
  constructor
  · intro hlt
    have : 0 < M * (R₀ - 4 * M) := by linarith
    have : 0 < R₀ - 4 * M := (mul_pos_iff_of_pos_left hM).1 this
    linarith
  · intro h4
    have : 0 < M * (R₀ - 4 * M) := mul_pos hM (by linarith)
    linarith

/-- **Existence of circular timelike geodesic for every `R₀ > 3M`:**
there exists `(t, ρ, φ)` with `ρ ≡ ρ₀ = isoRho M R₀` satisfying `IsTowerGeodesic` and
`deriv (V_iso M L) ρ₀ = 0` everywhere on `ℝ`. -/
theorem exists_circular_tower_geodesic (M R₀ : ℝ) (hM : 0 < M) (hR3 : 3 * M < R₀) :
    let ρ₀ := isoRho M R₀
    let L := Real.sqrt (M * R₀ ^ 2 / (R₀ - 3 * M))
    let E := Real.sqrt (V_iso M L ρ₀)
    M / 2 < ρ₀ ∧ arealR M ρ₀ = R₀ ∧
    deriv (V_iso M L) ρ₀ = 0 ∧
    ∃ t ρ φ : ℝ → ℝ, (∀ τ, ρ τ = ρ₀) ∧
      ∀ τ, IsTowerGeodesic M E L t ρ φ τ := by
  set ρ₀ := isoRho M R₀
  have hR2 : 2 * M < R₀ := by linarith
  have hρ₀ : M / 2 < ρ₀ := isoRho_gt_half_M M R₀ hM hR2
  have hρpos : 0 < ρ₀ := by linarith
  have hR_eq : arealR M ρ₀ = R₀ := arealR_isoRho M R₀ hM hR2
  have hR3' : 3 * M < arealR M ρ₀ := by rwa [hR_eq]
  have hd_pos : 0 < R₀ - 3 * M := by linarith
  have hRpos : 0 < R₀ := by linarith
  set L := Real.sqrt (M * R₀ ^ 2 / (R₀ - 3 * M))
  have hL2 : L ^ 2 = M * arealR M ρ₀ ^ 2 / (arealR M ρ₀ - 3 * M) := by
    rw [hR_eq]
    exact Real.sq_sqrt (by positivity)
  have hcirc : deriv (V_iso M L) ρ₀ = 0 :=
    (V_iso_circular_iff M L ρ₀ hM hρ₀ hR3').2 hL2
  have hVpos : 0 < V_iso M L ρ₀ :=
    (circular_energy_and_L_pos M L ρ₀ hM hρ₀ hcirc).2.2.2.2.1
  set E := Real.sqrt (V_iso M L ρ₀)
  have hE2 : E ^ 2 = V_iso M L ρ₀ := Real.sq_sqrt hVpos.le
  have hNpos : 0 < N (M / ρ₀) := N_pos_of_gt hM.le hρ₀
  have hψpos : 0 < psi (M / ρ₀) := psi_pos_of_gt hM.le hρpos
  refine ⟨hρ₀, hR_eq, hcirc, ?_⟩
  refine ⟨fun τ => (E / N (M / ρ₀) ^ 2) * τ, fun _ => ρ₀,
    fun τ => (L / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) * τ, fun _ => rfl, ?_⟩
  intro τ
  have ht_der : HasDerivAt (fun s => (E / N (M / ρ₀) ^ 2) * s) (E / N (M / ρ₀) ^ 2) τ := by
    simpa using (hasDerivAt_id' τ).const_mul (E / N (M / ρ₀) ^ 2)
  have hρ_der : HasDerivAt (fun _ : ℝ => ρ₀) 0 τ := hasDerivAt_const τ ρ₀
  have hφ_der : HasDerivAt (fun s => (L / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) * s)
      (L / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) τ := by
    simpa using (hasDerivAt_id' τ).const_mul (L / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4))
  refine ⟨ht_der.differentiableAt, hρ_der.differentiableAt, hφ_der.differentiableAt, ?_, ?_, ?_⟩
  · rw [ht_der.deriv]
    field_simp [hNpos.ne']
    rfl
  · rw [hφ_der.deriv]
    field_simp [hρpos.ne', hψpos.ne']
  · rw [ht_der.deriv, hρ_der.deriv, hφ_der.deriv]
    have hV_unfold : V_iso M L ρ₀ =
        N (M / ρ₀) ^ 2 * (1 + L ^ 2 / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) := rfl
    have hE_eq : E ^ 2 = N (M / ρ₀) ^ 2 * (1 + L ^ 2 / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) := by
      rw [hE2, hV_unfold]
    have hnorm : -(N (M / ρ₀) ^ 2 * (E / N (M / ρ₀) ^ 2) ^ 2) +
        psi (M / ρ₀) ^ 4 * (0 ^ 2 + ρ₀ ^ 2 * (L / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) ^ 2) = -1 := by
      have h1 : N (M / ρ₀) ^ 2 * (E / N (M / ρ₀) ^ 2) ^ 2 = E ^ 2 / N (M / ρ₀) ^ 2 := by
        field_simp [hNpos.ne']
      have h2 : psi (M / ρ₀) ^ 4 * (0 ^ 2 + ρ₀ ^ 2 * (L / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) ^ 2) =
          L ^ 2 / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4) := by
        field_simp [hρpos.ne', hψpos.ne']
        ring
      rw [h1, h2, hE_eq]
      field_simp [hNpos.ne', hρpos.ne', hψpos.ne']
      ring
    exact hnorm

/-! ## 3. Stability iff `R > 6M` from `V_iso''` (`deriv (deriv (V_iso M L)) ρ₀`) -/

/-- Closed form of `deriv (deriv (V_iso M L)) ρ₀` at ANY circular orbit (`M > 0`, `M / 2 < ρ₀`,
`deriv (V_iso M L) ρ₀ = 0`), without assuming `3M < R₀` or `6M < R₀` in advance. -/
theorem V_iso_second_at_circular_eq (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hcirc : deriv (V_iso M L) ρ₀ = 0) :
    deriv (deriv (V_iso M L)) ρ₀ =
      (2 * M * (arealR M ρ₀ - 6 * M) / (arealR M ρ₀ ^ 3 * (arealR M ρ₀ - 3 * M))) *
        (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ^ 2 := by
  have hR3 : 3 * M < arealR M ρ₀ := ((V_iso_circular_iff_all M L ρ₀ hM hρ₀).1 hcirc).1
  exact (V_iso_second_at_circular M L ρ₀ hM hρ₀ hR3 hcirc).deriv

/-- **Stability is the sign of `V_iso''`, both directions (iff):**
at any circular orbit (`M > 0`, `M / 2 < ρ₀`, `deriv (V_iso M L) ρ₀ = 0`):
* `0 < V_iso''(ρ₀) ↔ 6 * M < arealR M ρ₀` (stable circular orbits)
* `V_iso''(ρ₀) = 0 ↔ arealR M ρ₀ = 6 * M` (last stable circular orbit, ISCO)
* `V_iso''(ρ₀) < 0 ↔ arealR M ρ₀ < 6 * M` (unstable circular orbits, `3M < R₀ < 6M`)
* `0 < omegaRsq M L ρ₀ ↔ 6 * M < arealR M ρ₀` and `0 < OmegaRsq M L ρ₀ ↔ 6 * M < arealR M ρ₀`. -/
theorem V_iso_stable_iff (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hcirc : deriv (V_iso M L) ρ₀ = 0) :
    (0 < deriv (deriv (V_iso M L)) ρ₀ ↔ 6 * M < arealR M ρ₀) ∧
    (deriv (deriv (V_iso M L)) ρ₀ = 0 ↔ arealR M ρ₀ = 6 * M) ∧
    (deriv (deriv (V_iso M L)) ρ₀ < 0 ↔ arealR M ρ₀ < 6 * M) ∧
    (0 < omegaRsq M L ρ₀ ↔ 6 * M < arealR M ρ₀) ∧
    (0 < OmegaRsq M L ρ₀ ↔ 6 * M < arealR M ρ₀) := by
  have hρpos : 0 < ρ₀ := by linarith
  have hR3 : 3 * M < arealR M ρ₀ := ((V_iso_circular_iff_all M L ρ₀ hM hρ₀).1 hcirc).1
  have hRpos : 0 < arealR M ρ₀ := by linarith
  have hd_pos : 0 < arealR M ρ₀ - 3 * M := by linarith
  have hjac : 0 < N (M / ρ₀) * psi (M / ρ₀) ^ 2 :=
    N_mul_psi_sq_pos M ρ₀ hM.le hρpos (by linarith)
  set c := (2 * M / (arealR M ρ₀ ^ 3 * (arealR M ρ₀ - 3 * M))) *
      (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ^ 2
  have hc_pos : 0 < c := by positivity
  have h2nd : deriv (deriv (V_iso M L)) ρ₀ = c * (arealR M ρ₀ - 6 * M) := by
    rw [V_iso_second_at_circular_eq M L ρ₀ hM hρ₀ hcirc]
    dsimp only [c]
    ring
  have hpos_iff : 0 < deriv (deriv (V_iso M L)) ρ₀ ↔ 6 * M < arealR M ρ₀ := by
    rw [h2nd, mul_pos_iff_of_pos_left hc_pos]
    constructor <;> intro h <;> linarith
  have heq_iff : deriv (deriv (V_iso M L)) ρ₀ = 0 ↔ arealR M ρ₀ = 6 * M := by
    rw [h2nd, mul_eq_zero, or_iff_right hc_pos.ne']
    constructor <;> intro h <;> linarith
  have hneg_iff : deriv (deriv (V_iso M L)) ρ₀ < 0 ↔ arealR M ρ₀ < 6 * M := by
    rw [h2nd]
    have hmul : c * (arealR M ρ₀ - 6 * M) < 0 ↔ arealR M ρ₀ - 6 * M < 0 := by
      constructor
      · intro h; nlinarith
      · intro h; exact mul_neg_of_pos_of_neg hc_pos h
    rw [hmul]
    constructor <;> intro h <;> linarith
  have hNpos : 0 < N (M / ρ₀) := N_pos_of_gt hM.le hρ₀
  have hψpos : 0 < psi (M / ρ₀) := psi_pos_of_gt hM.le hρpos
  have hden1 : 0 < 2 * N (M / ρ₀) ^ 2 * psi (M / ρ₀) ^ 4 := by positivity
  have hVpos : 0 < V_iso M L ρ₀ :=
    (circular_energy_and_L_pos M L ρ₀ hM hρ₀ hcirc).2.2.2.2.1
  have hden2 : 0 < V_iso M L ρ₀ / N (M / ρ₀) ^ 4 := by positivity
  have hω_iff : 0 < omegaRsq M L ρ₀ ↔ 6 * M < arealR M ρ₀ := by
    unfold omegaRsq
    rw [div_pos_iff_of_pos_right hden1]
    exact hpos_iff
  have hΩ_iff : 0 < OmegaRsq M L ρ₀ ↔ 6 * M < arealR M ρ₀ := by
    unfold OmegaRsq
    rw [div_pos_iff_of_pos_right hden2]
    exact hω_iff
  exact ⟨hpos_iff, heq_iff, hneg_iff, hω_iff, hΩ_iff⟩

/-! ### Second-derivative test and exact ISCO cubic identity (`IsLocalMin ↔ R > 6M`) -/

private lemma strict_local_min_of_second_pos {f f' : ℝ → ℝ} {x₀ c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (f' x) x) (hf'0 : f' x₀ = 0)
    (hf'' : HasDerivAt f' c x₀) :
    ∀ᶠ x in 𝓝 x₀, x ≠ x₀ → f x₀ < f x := by
  have hlim : Tendsto (slope f' x₀) (𝓝[≠] x₀) (𝓝 c) := hasDerivAt_iff_tendsto_slope.1 hf''
  have hpos_slope : ∀ᶠ x in 𝓝[≠] x₀, 0 < f' x / (x - x₀) := by
    have h1 := hlim.eventually (lt_mem_nhds hc)
    filter_upwards [h1] with x hx
    rw [slope_def_field, hf'0, sub_zero] at hx
    exact hx
  rw [eventually_nhdsWithin_iff] at hpos_slope
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hf.and hpos_slope)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun x hx hne => ?_⟩
  have hx' : |x - x₀| < δ := by rwa [Real.dist_eq] at hx
  rw [abs_lt] at hx'
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Icc x x₀) := fun y hy =>
      ((hball (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2])).1).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Ioo x x₀, HasDerivAt f (f' y) y := fun y hy =>
      ((hball (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2])).1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
    have hξball : dist ξ x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hξ.1, hξ.2]
    have hξslope := (hball hξball).2 hξ.2.ne
    have hξneg : ξ - x₀ < 0 := sub_neg.2 hξ.2
    have hf'neg : f' ξ < 0 := by
      have : f' ξ = (f' ξ / (ξ - x₀)) * (ξ - x₀) := by field_simp [hξneg.ne]
      rw [this]
      exact mul_neg_of_pos_of_neg hξslope hξneg
    have hnum : (f x₀ - f x) / (x₀ - x) < 0 := by rwa [← hslope]
    have hden : 0 < x₀ - x := sub_pos.2 hlt
    have hdiff_neg : f x₀ - f x < 0 := by
      have : f x₀ - f x = ((f x₀ - f x) / (x₀ - x)) * (x₀ - x) := by field_simp [hden.ne']
      rw [this]
      exact mul_neg_of_neg_of_pos hnum hden
    linarith
  · exact absurd rfl hne
  · have hcont : ContinuousOn f (Icc x₀ x) := fun y hy =>
      ((hball (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2])).1).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Ioo x₀ x, HasDerivAt f (f' y) y := fun y hy =>
      ((hball (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2])).1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont hdiff
    have hξball : dist ξ x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hξ.1, hξ.2]
    have hξslope := (hball hξball).2 hξ.1.ne'
    have hξpos : 0 < ξ - x₀ := sub_pos.2 hξ.1
    have hf'pos : 0 < f' ξ := by
      have : f' ξ = (f' ξ / (ξ - x₀)) * (ξ - x₀) := by field_simp [hξpos.ne']
      rw [this]
      exact mul_pos hξslope hξpos
    have hnum : 0 < (f x - f x₀) / (x - x₀) := by rwa [← hslope]
    have hden : 0 < x - x₀ := sub_pos.2 hgt
    have hdiff_pos : 0 < f x - f x₀ := by
      have : f x - f x₀ = ((f x - f x₀) / (x - x₀)) * (x - x₀) := by field_simp [hden.ne']
      rw [this]
      exact mul_pos hnum hden
    linarith

/-- **Exact ISCO cubic potential identity:**
at `R₀ = 6M` (`L² = 12M²`), `V_iso M L ρ₀ = 8/9` and
`V_iso M L ρ - 8/9 = (arealR M ρ - 6M)³ / (9 · arealR M ρ³)` for all `ρ > 0`. -/
theorem isco_cubic_identity (M L ρ₀ ρ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hR6 : arealR M ρ₀ = 6 * M) (hcirc : deriv (V_iso M L) ρ₀ = 0) (hρ : 0 < ρ) :
    V_iso M L ρ₀ = 8 / 9 ∧
    L ^ 2 = 12 * M ^ 2 ∧
    V_iso M L ρ - V_iso M L ρ₀ = (arealR M ρ - 6 * M) ^ 3 / (9 * arealR M ρ ^ 3) := by
  have hcirc_info := circular_energy_and_L_pos M L ρ₀ hM hρ₀ hcirc
  have hL2 : L ^ 2 = 12 * M ^ 2 := by
    have h := hcirc_info.2.2.1
    rw [hR6] at h
    have hM0 : M ≠ 0 := hM.ne'
    field_simp [hM0] at h ⊢
    linarith
  have hV0 : V_iso M L ρ₀ = 8 / 9 := by
    have h := hcirc_info.2.2.2.1
    rw [hR6] at h
    have hM0 : M ≠ 0 := hM.ne'
    rw [h]
    field_simp [hM0]
    ring
  refine ⟨hV0, hL2, ?_⟩
  rw [hV0, V_iso_eq_V_eff_areal M L ρ hM.le hρ]
  unfold V_eff_areal
  rw [hL2]
  set R := arealR M ρ
  have hRpos : 0 < R := by
    dsimp only [R]; rw [arealR_eq M ρ hρ.ne']; positivity
  field_simp [hRpos.ne']
  ring

/-- **Local-minimum stability iff `R > 6M` (including the ISCO boundary `R = 6M`):**
at any circular orbit (`M > 0`, `M / 2 < ρ₀`, `deriv (V_iso M L) ρ₀ = 0`):
* `6 * M < arealR M ρ₀ → ∀ᶠ ρ in 𝓝 ρ₀, ρ ≠ ρ₀ → V_iso M L ρ₀ < V_iso M L ρ` (strict local min)
* `arealR M ρ₀ < 6 * M → ∀ᶠ ρ in 𝓝 ρ₀, ρ ≠ ρ₀ → V_iso M L ρ < V_iso M L ρ₀` (strict local max)
* `arealR M ρ₀ = 6 * M → ∀ ρ, M / 2 < ρ → ρ < ρ₀ → V_iso M L ρ < V_iso M L ρ₀` (marginally
  unstable inward)
* `IsLocalMin (V_iso M L) ρ₀ ↔ 6 * M < arealR M ρ₀` (exact iff!). -/
theorem V_iso_localMin_iff (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hcirc : deriv (V_iso M L) ρ₀ = 0) :
    (6 * M < arealR M ρ₀ → ∀ᶠ ρ in 𝓝 ρ₀, ρ ≠ ρ₀ → V_iso M L ρ₀ < V_iso M L ρ) ∧
    (arealR M ρ₀ < 6 * M → ∀ᶠ ρ in 𝓝 ρ₀, ρ ≠ ρ₀ → V_iso M L ρ < V_iso M L ρ₀) ∧
    (arealR M ρ₀ = 6 * M → ∀ ρ, M / 2 < ρ → ρ < ρ₀ → V_iso M L ρ < V_iso M L ρ₀) ∧
    (IsLocalMin (V_iso M L) ρ₀ ↔ 6 * M < arealR M ρ₀) := by
  have hρpos : 0 < ρ₀ := by linarith
  have hR3 : 3 * M < arealR M ρ₀ := ((V_iso_circular_iff_all M L ρ₀ hM hρ₀).1 hcirc).1
  have hf : ∀ᶠ ρ in 𝓝 ρ₀, HasDerivAt (V_iso M L) (deriv (V_iso M L) ρ) ρ := by
    filter_upwards [Ioi_mem_nhds hρpos] with ρ hρ
    have hd := V_iso_hasDerivAt M L ρ hM.le hρ
    rwa [hd.deriv]
  have hf'' := V_iso_second_at_circular M L ρ₀ hM hρ₀ hR3 hcirc
  have hstab := V_iso_stable_iff M L ρ₀ hM hρ₀ hcirc
  have hmin : 6 * M < arealR M ρ₀ → ∀ᶠ ρ in 𝓝 ρ₀, ρ ≠ ρ₀ → V_iso M L ρ₀ < V_iso M L ρ := by
    intro h6
    have hc : 0 < deriv (deriv (V_iso M L)) ρ₀ := hstab.1.2 h6
    rw [hf''.deriv] at hc
    exact strict_local_min_of_second_pos hc hf hcirc hf''
  have hmax : arealR M ρ₀ < 6 * M → ∀ᶠ ρ in 𝓝 ρ₀, ρ ≠ ρ₀ → V_iso M L ρ < V_iso M L ρ₀ := by
    intro h6
    have hc : deriv (deriv (V_iso M L)) ρ₀ < 0 := hstab.2.2.1.2 h6
    rw [hf''.deriv] at hc
    have hf_neg : ∀ᶠ ρ in 𝓝 ρ₀, HasDerivAt (fun r => -V_iso M L r) (-deriv (V_iso M L) ρ) ρ := by
      filter_upwards [hf] with ρ hρ
      exact hρ.neg
    have hf'_neg0 : -deriv (V_iso M L) ρ₀ = 0 := by simp [hcirc]
    have hres := strict_local_min_of_second_pos (neg_pos.2 hc) hf_neg hf'_neg0 hf''.neg
    filter_upwards [hres] with ρ hρ hne
    linarith [hρ hne]
  have hisco : arealR M ρ₀ = 6 * M → ∀ ρ, M / 2 < ρ → ρ < ρ₀ → V_iso M L ρ < V_iso M L ρ₀ := by
    intro h6 ρ hρ hlt
    have hρp : 0 < ρ := by linarith
    have hid := (isco_cubic_identity M L ρ₀ ρ hM hρ₀ h6 hcirc hρp).2.2
    have hRlt : arealR M ρ < arealR M ρ₀ := arealR_strictMono hM.le hρ hlt
    rw [h6] at hRlt
    have hRpos : 0 < arealR M ρ := by
      rw [arealR_eq M ρ hρp.ne']; positivity
    have hneg : arealR M ρ - 6 * M < 0 := by linarith
    have hcube : (arealR M ρ - 6 * M) ^ 3 < 0 := Odd.pow_neg (by decide) hneg
    have hdiv : (arealR M ρ - 6 * M) ^ 3 / (9 * arealR M ρ ^ 3) < 0 :=
      div_neg_of_neg_of_pos hcube (by positivity)
    linarith
  refine ⟨hmin, hmax, hisco, ?_⟩
  constructor
  · intro hloc
    by_contra hle
    have hle' : arealR M ρ₀ ≤ 6 * M := le_of_not_gt hle
    rcases lt_or_eq_of_le hle' with hlt | heq
    · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hloc.and (hmax hlt))
      set ρ := ρ₀ + δ / 2
      have hmem : dist ρ ρ₀ < δ := by
        rw [Real.dist_eq]
        have : ρ - ρ₀ = δ / 2 := by dsimp only [ρ]; ring
        rw [this, abs_of_pos (by linarith)]
        linarith
      have hne : ρ ≠ ρ₀ := by dsimp only [ρ]; linarith
      have hb := hball hmem
      linarith [hb.1, hb.2 hne]
    · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hloc
      set ε := min (δ / 2) ((ρ₀ - M / 2) / 2)
      have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
      set ρ := ρ₀ - ε
      have hmem : dist ρ ρ₀ < δ := by
        rw [Real.dist_eq]
        have h1 : ρ - ρ₀ = -ε := by dsimp only [ρ]; ring
        rw [h1, abs_neg, abs_of_pos hεpos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hρ_gt : M / 2 < ρ := by
        dsimp only [ρ]
        have : ε ≤ (ρ₀ - M / 2) / 2 := min_le_right _ _
        linarith
      have hρ_lt : ρ < ρ₀ := by dsimp only [ρ]; linarith
      linarith [hball hmem, hisco heq ρ hρ_gt hρ_lt]
  · intro h6
    filter_upwards [hmin h6] with ρ hρ
    by_cases he : ρ = ρ₀
    · subst he; exact le_rfl
    · exact (hρ he).le

/-! ## 4. Light's circular orbit at `R = 3M` (photon sphere) -/

/-- First-integral null geodesic equations in the equatorial plane of the tower's isotropic metric
`ds² = -N(M/ρ)² dt² + ψ(M/ρ)⁴ (dρ² + ρ² dφ²)`: identical to `IsTowerGeodesic` except the
metric norm is `0` (`m = 0`). -/
def IsTowerNullGeodesic (M E L : ℝ) (t ρ φ : ℝ → ℝ) (τ : ℝ) : Prop :=
  DifferentiableAt ℝ t τ ∧ DifferentiableAt ℝ ρ τ ∧ DifferentiableAt ℝ φ τ ∧
  N (M / ρ τ) ^ 2 * deriv t τ = E ∧
  ρ τ ^ 2 * psi (M / ρ τ) ^ 4 * deriv φ τ = L ∧
  -(N (M / ρ τ) ^ 2 * deriv t τ ^ 2) +
    psi (M / ρ τ) ^ 4 * (deriv ρ τ ^ 2 + ρ τ ^ 2 * deriv φ τ ^ 2) = 0

/-- Effective radial potential for light (null geodesics, `m = 0`) in the tower's isotropic
coordinates: `V_null_iso M L ρ = N(M/ρ)² · L² / (ρ² · ψ(M/ρ)⁴)`. -/
def V_null_iso (M L ρ : ℝ) : ℝ :=
  N (M / ρ) ^ 2 * (L ^ 2 / (ρ ^ 2 * psi (M / ρ) ^ 4))

/-- Areal effective potential for light: `V_null_areal M L R = (1 - 2M/R) · L² / R²`. -/
def V_null_areal (M L R : ℝ) : ℝ :=
  (1 - 2 * M / R) * (L ^ 2 / R ^ 2)

/-- First derivative of `V_null_areal M L` in `R`: `2 L² (3M - R) / R⁴`. -/
def V_null_areal_deriv (M L R : ℝ) : ℝ :=
  2 * L ^ 2 * (3 * M - R) / R ^ 4

/-- Second derivative of `V_null_areal M L` in `R`: `6 L² (R - 4M) / R⁵`. -/
def V_null_areal_second (M L R : ℝ) : ℝ :=
  6 * L ^ 2 * (R - 4 * M) / R ^ 5

lemma V_iso_eq_N_sq_add_V_null_iso (M L ρ : ℝ) :
    V_iso M L ρ = N (M / ρ) ^ 2 + V_null_iso M L ρ := by
  unfold V_iso V_null_iso
  ring

/-- **Bridge to the tower's light speed `C`:** `V_null_iso M L ρ = (C (M / ρ) / ρ)² · L²`. -/
theorem V_null_iso_eq_C (M L ρ : ℝ) (hM : 0 ≤ M) (hρ : M / 2 < ρ) :
    V_null_iso M L ρ = (C (M / ρ) / ρ) ^ 2 * L ^ 2 := by
  have hρpos : 0 < ρ := by linarith
  have hU1 : -2 < M / ρ := by
    have : 0 ≤ M / ρ := by positivity
    linarith
  have hU2 : M / ρ < 2 := by
    rw [div_lt_iff₀ hρpos]; linarith
  have hψpos : 0 < psi (M / ρ) := psi_pos_of_gt hM hρpos
  rw [C_eq_N_div hU1 hU2]
  unfold V_null_iso
  field_simp [hρpos.ne', hψpos.ne']

/-- **Bridge via `TR.N_sq_areal`:** `V_null_iso M L ρ = V_null_areal M L (arealR M ρ)`. -/
theorem V_null_iso_eq_V_null_areal (M L ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    V_null_iso M L ρ = V_null_areal M L (arealR M ρ) := by
  unfold V_null_iso V_null_areal arealR
  rw [N_sq_areal M ρ hρ hM]
  have : (ρ * psi (M / ρ) ^ 2) ^ 2 = ρ ^ 2 * psi (M / ρ) ^ 4 := by ring
  rw [this]

/-- **Null geodesic reduction to `V_null_iso` and coordinate light speed `C(M/ρ)`:**
any `C¹` trajectory obeying `IsTowerNullGeodesic` outside the horizon satisfies
`N² ψ⁴ ρ̇² + V_null_iso M L ρ = E²`, `Ṙ² + V_null_areal M L R = E²`, and (when `ṫ ≠ 0`)
coordinate speed `(dρ/dt)² + ρ² (dφ/dt)² = C(M/ρ)²`. -/
theorem null_geodesic_radial_potential (M E L : ℝ) (t ρ φ : ℝ → ℝ) (τ : ℝ)
    (hM : 0 ≤ M) (hρ : 0 < ρ τ) (hhor : M < 2 * ρ τ)
    (hNull : IsTowerNullGeodesic M E L t ρ φ τ) :
    N (M / ρ τ) ^ 2 * psi (M / ρ τ) ^ 4 * deriv ρ τ ^ 2 + V_null_iso M L (ρ τ) = E ^ 2 ∧
    deriv (fun s => arealR M (ρ s)) τ ^ 2 + V_null_areal M L (arealR M (ρ τ)) = E ^ 2 ∧
    (deriv t τ ≠ 0 →
      (deriv ρ τ / deriv t τ) ^ 2 + ρ τ ^ 2 * (deriv φ τ / deriv t τ) ^ 2 = C (M / ρ τ) ^ 2) := by
  rcases hNull with ⟨_, hρ_diff, _, hE, hL, hnorm⟩
  have hNpos : 0 < N (M / ρ τ) := N_pos_of_gt hM (by linarith)
  have hψpos : 0 < psi (M / ρ τ) := psi_pos_of_gt hM hρ
  have hE2 : N (M / ρ τ) ^ 4 * deriv t τ ^ 2 = E ^ 2 := by
    calc N (M / ρ τ) ^ 4 * deriv t τ ^ 2
        = (N (M / ρ τ) ^ 2 * deriv t τ) ^ 2 := by ring
      _ = E ^ 2 := by rw [hE]
  have hL2 : ρ τ ^ 4 * psi (M / ρ τ) ^ 8 * deriv φ τ ^ 2 = L ^ 2 := by
    calc ρ τ ^ 4 * psi (M / ρ τ) ^ 8 * deriv φ τ ^ 2
        = (ρ τ ^ 2 * psi (M / ρ τ) ^ 4 * deriv φ τ) ^ 2 := by ring
      _ = L ^ 2 := by rw [hL]
  have hiso : N (M / ρ τ) ^ 2 * psi (M / ρ τ) ^ 4 * deriv ρ τ ^ 2 + V_null_iso M L (ρ τ) = E ^ 2 := by
    have hm := congrArg (fun z => N (M / ρ τ) ^ 2 * z) hnorm
    unfold V_null_iso
    have hφ : N (M / ρ τ) ^ 2 * (psi (M / ρ τ) ^ 4 * (ρ τ ^ 2 * deriv φ τ ^ 2)) =
        N (M / ρ τ) ^ 2 * (L ^ 2 / (ρ τ ^ 2 * psi (M / ρ τ) ^ 4)) := by
      rw [← hL2]
      field_simp [hρ.ne', hψpos.ne']
    have ht : N (M / ρ τ) ^ 2 * (N (M / ρ τ) ^ 2 * deriv t τ ^ 2) = E ^ 2 := by
      calc N (M / ρ τ) ^ 2 * (N (M / ρ τ) ^ 2 * deriv t τ ^ 2)
          = N (M / ρ τ) ^ 4 * deriv t τ ^ 2 := by ring
        _ = E ^ 2 := hE2
    linarith [hm, hφ, ht]
  refine ⟨hiso, ?_, ?_⟩
  · have hRderiv : HasDerivAt (fun s => arealR M (ρ s))
        (N (M / ρ τ) * psi (M / ρ τ) ^ 2 * deriv ρ τ) τ :=
      (arealR_hasDerivAt M (ρ τ) hM hρ).comp τ hρ_diff.hasDerivAt
    rw [hRderiv.deriv, ← V_null_iso_eq_V_null_areal M L (ρ τ) hM hρ]
    calc (N (M / ρ τ) * psi (M / ρ τ) ^ 2 * deriv ρ τ) ^ 2 + V_null_iso M L (ρ τ)
        = N (M / ρ τ) ^ 2 * psi (M / ρ τ) ^ 4 * deriv ρ τ ^ 2 + V_null_iso M L (ρ τ) := by ring
      _ = E ^ 2 := hiso
  · intro ht0
    have hU1 : -2 < M / ρ τ := by
      have : 0 ≤ M / ρ τ := by positivity
      linarith
    have hU2 : M / ρ τ < 2 := by rw [div_lt_iff₀ hρ]; exact hhor
    rw [C_eq_N_div hU1 hU2]
    have hspd : psi (M / ρ τ) ^ 4 * (deriv ρ τ ^ 2 + ρ τ ^ 2 * deriv φ τ ^ 2) =
        N (M / ρ τ) ^ 2 * deriv t τ ^ 2 := by linarith
    field_simp [ht0, hψpos.ne']
    nlinarith [hspd]

lemma C_iso_eq (M ρ : ℝ) (hM : 0 ≤ M) (hρ : M / 2 < ρ) :
    C (M / ρ) = 4 * ρ ^ 2 * (2 * ρ - M) / (2 * ρ + M) ^ 3 := by
  have hρpos : 0 < ρ := by linarith
  have hU1 : -2 < M / ρ := by
    have : 0 ≤ M / ρ := by positivity
    linarith
  have hU2 : M / ρ < 2 := by rw [div_lt_iff₀ hρpos]; linarith
  rw [C_eq_N_div hU1 hU2, N_isotropic M ρ hU1, psi_isotropic]
  have h1 : 2 * ρ + M ≠ 0 := by positivity
  field_simp [hρpos.ne', h1]
  ring

lemma C_div_rho_eq (M ρ : ℝ) (hM : 0 ≤ M) (hρ : M / 2 < ρ) :
    C (M / ρ) / ρ = 4 * ρ * (2 * ρ - M) / (2 * ρ + M) ^ 3 := by
  have hρpos : 0 < ρ := by linarith
  rw [C_iso_eq M ρ hM hρ]
  field_simp [hρpos.ne']

lemma C_hasDerivAt (M ρ : ℝ) (hM : 0 ≤ M) (hρ : M / 2 < ρ) :
    HasDerivAt (fun r => C (M / r))
      ((4 * (6 * ρ ^ 2 - 2 * M * ρ) * (2 * ρ + M) ^ 3 -
          4 * ρ ^ 2 * (2 * ρ - M) * (6 * (2 * ρ + M) ^ 2)) / (2 * ρ + M) ^ 6) ρ := by
  have hρpos : 0 < ρ := by linarith
  have hpos2 : 0 < 2 * ρ + M := by linarith
  have hnum : HasDerivAt (fun r : ℝ => 4 * r ^ 2 * (2 * r - M))
      (4 * (6 * ρ ^ 2 - 2 * M * ρ)) ρ := by
    have hA : HasDerivAt (fun r : ℝ => 4 * r ^ 2) (8 * ρ) ρ := by
      have := (hasDerivAt_pow 2 ρ).const_mul 4
      refine this.congr_deriv ?_; ring
    have hB : HasDerivAt (fun r : ℝ => 2 * r - M) 2 ρ := by
      simpa using ((hasDerivAt_id' ρ).const_mul 2).sub_const M
    refine (hA.mul hB).congr_deriv ?_; ring
  have hden : HasDerivAt (fun r : ℝ => (2 * r + M) ^ 3) (6 * (2 * ρ + M) ^ 2) ρ := by
    have hlin : HasDerivAt (fun r : ℝ => 2 * r + M) 2 ρ := by
      simpa using ((hasDerivAt_id' ρ).const_mul 2).add_const M
    refine ((hasDerivAt_pow 3 (2 * ρ + M)).comp ρ hlin).congr_deriv ?_
    simp; ring
  have hden_ne : (2 * ρ + M) ^ 3 ≠ 0 := pow_ne_zero 3 hpos2.ne'
  have hq : HasDerivAt (fun r => C (M / r))
      ((4 * (6 * ρ ^ 2 - 2 * M * ρ) * (2 * ρ + M) ^ 3 -
          4 * ρ ^ 2 * (2 * ρ - M) * (6 * (2 * ρ + M) ^ 2)) / ((2 * ρ + M) ^ 3) ^ 2) ρ := by
    refine (hnum.div hden hden_ne).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact C_iso_eq M r hM hr
  refine hq.congr_deriv ?_
  ring

/-- Exact derivative of the circular light frequency `C(M/ρ)/ρ`:
`d/dρ (C(M/ρ)/ρ) = -16 ρ (arealR M ρ - 3M) / (2ρ + M)⁴`. -/
theorem C_div_rho_hasDerivAt (M ρ : ℝ) (hM : 0 ≤ M) (hρ : M / 2 < ρ) :
    HasDerivAt (fun r => C (M / r) / r)
      (-16 * ρ * (arealR M ρ - 3 * M) / (2 * ρ + M) ^ 4) ρ := by
  have hρpos : 0 < ρ := by linarith
  have hnum : HasDerivAt (fun r : ℝ => 4 * r * (2 * r - M)) (16 * ρ - 4 * M) ρ := by
    have hA : HasDerivAt (fun r : ℝ => 4 * r) 4 ρ := by
      simpa using (hasDerivAt_id' ρ).const_mul 4
    have hB : HasDerivAt (fun r : ℝ => 2 * r - M) 2 ρ := by
      simpa using ((hasDerivAt_id' ρ).const_mul 2).sub_const M
    refine (hA.mul hB).congr_deriv ?_; ring
  have hden : HasDerivAt (fun r : ℝ => (2 * r + M) ^ 3) (6 * (2 * ρ + M) ^ 2) ρ := by
    have hlin : HasDerivAt (fun r : ℝ => 2 * r + M) 2 ρ := by
      simpa using ((hasDerivAt_id' ρ).const_mul 2).add_const M
    refine ((hasDerivAt_pow 3 (2 * ρ + M)).comp ρ hlin).congr_deriv ?_
    simp; ring
  have hden_ne : (2 * ρ + M) ^ 3 ≠ 0 := by positivity
  have hq := (hnum.div hden hden_ne).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact C_div_rho_eq M r hM hr)
  refine hq.congr_deriv ?_
  rw [arealR_eq M ρ hρpos.ne']
  have h1 : 2 * ρ + M ≠ 0 := by positivity
  field_simp [hρpos.ne', h1]
  ring

lemma V_null_areal_hasDerivAt (M L R : ℝ) (hR : 0 < R) :
    HasDerivAt (fun r => V_null_areal M L r) (V_null_areal_deriv M L R) R := by
  have hR0 : R ≠ 0 := hR.ne'
  have h1 : HasDerivAt (fun r : ℝ => 1 - 2 * M / r) (2 * M / R ^ 2) R := by
    have hd : HasDerivAt (fun r : ℝ => 2 * M / r) (-(2 * M) / R ^ 2) R := by
      have := (hasDerivAt_const R (2 * M)).div (hasDerivAt_id' R) hR0
      refine this.congr_deriv ?_; ring
    exact ((hasDerivAt_const R 1).sub hd).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ => L ^ 2 / r ^ 2) (-(2 * L ^ 2) / R ^ 3) R := by
    have := (hasDerivAt_const R (L ^ 2)).div (hasDerivAt_pow 2 R) (by positivity)
    refine this.congr_deriv ?_; field_simp; ring
  have hp := h1.mul h2
  unfold V_null_areal V_null_areal_deriv
  refine hp.congr_deriv ?_
  field_simp
  ring

lemma V_null_areal_second_hasDerivAt (M L R : ℝ) (hR : 0 < R) :
    HasDerivAt (fun r => V_null_areal_deriv M L r) (V_null_areal_second M L R) R := by
  have hnum : HasDerivAt (fun r : ℝ => 2 * L ^ 2 * (3 * M - r)) (-(2 * L ^ 2)) R := by
    have h1 : HasDerivAt (fun r : ℝ => 3 * M - r) (-1) R := by
      simpa using (hasDerivAt_id' R).const_sub (3 * M)
    exact (h1.const_mul (2 * L ^ 2)).congr_deriv (by ring)
  have hden : HasDerivAt (fun r : ℝ => r ^ 4) (4 * R ^ 3) R := by
    simpa using hasDerivAt_pow 4 R
  have hd := hnum.div hden (by positivity)
  unfold V_null_areal_deriv V_null_areal_second
  refine hd.congr_deriv ?_
  field_simp [hR.ne']
  ring

/-- First derivative of `V_null_iso M L` at `ρ > 0` (`M ≥ 0`). -/
theorem V_null_iso_hasDerivAt (M L ρ : ℝ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    HasDerivAt (fun r => V_null_iso M L r)
      (V_null_areal_deriv M L (arealR M ρ) * (N (M / ρ) * psi (M / ρ) ^ 2)) ρ := by
  have hRpos : 0 < arealR M ρ := by
    rw [arealR_eq M ρ hρ.ne']; positivity
  have hc := (V_null_areal_hasDerivAt M L (arealR M ρ) hRpos).comp ρ
    (arealR_hasDerivAt M ρ hM hρ)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hρ] with r hr
  exact V_null_iso_eq_V_null_areal M L r hM hr

/-- Second derivative of `V_null_iso M L` at the photon sphere `arealR M ρ₀ = 3 * M`. -/
theorem V_null_iso_second_at_photon (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hR3 : arealR M ρ₀ = 3 * M) :
    HasDerivAt (fun r => deriv (V_null_iso M L) r)
      (-(2 * L ^ 2 / (81 * M ^ 4)) * (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ^ 2) ρ₀ := by
  have hρpos : 0 < ρ₀ := by linarith
  set R₀ := arealR M ρ₀
  have hRpos : 0 < R₀ := by linarith
  have hV_ev : ∀ᶠ r in 𝓝 ρ₀,
      deriv (V_null_iso M L) r =
        V_null_areal_deriv M L (arealR M r) * (N (M / r) * psi (M / r) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hρpos] with r hr
    exact (V_null_iso_hasDerivAt M L r hM.le hr).deriv
  have hd1 : HasDerivAt (fun r => V_null_areal_deriv M L (arealR M r))
      (V_null_areal_second M L R₀ * (N (M / ρ₀) * psi (M / ρ₀) ^ 2)) ρ₀ :=
    (V_null_areal_second_hasDerivAt M L (arealR M ρ₀) hRpos).comp ρ₀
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
  have hVder0 : V_null_areal_deriv M L R₀ = 0 := by
    unfold V_null_areal_deriv
    change 2 * L ^ 2 * (3 * M - R₀) / R₀ ^ 4 = 0
    rw [hR3]
    simp
  have h2nd_val : V_null_areal_second M L R₀ = -(2 * L ^ 2 / (81 * M ^ 4)) := by
    unfold V_null_areal_second
    change 6 * L ^ 2 * (R₀ - 4 * M) / R₀ ^ 5 = _
    rw [hR3]
    have hM0 : M ≠ 0 := hM.ne'
    field_simp [hM0]
    ring
  refine (hprod.congr_of_eventuallyEq hV_ev).congr_deriv ?_
  rw [hVder0, zero_mul, add_zero, h2nd_val]
  ring

/-- Exact characterization of `arealR M ρ₀ = 3 * M` in isotropic radius `ρ₀ > M / 2`. -/
theorem arealR_eq_3M_iff (M ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀) :
    arealR M ρ₀ = 3 * M ↔ ρ₀ = (2 + Real.sqrt 3) * M / 2 := by
  have h2M : 2 * M < 3 * M := by linarith
  have hiso : isoRho M (3 * M) = (2 + Real.sqrt 3) * M / 2 := by
    unfold isoRho
    have hsq : Real.sqrt (3 * M * (3 * M - 2 * M)) = Real.sqrt 3 * M := by
      have h1 : 3 * M * (3 * M - 2 * M) = 3 * M ^ 2 := by ring
      rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq hM.le]
    rw [hsq]
    ring
  have hR_iso : arealR M ((2 + Real.sqrt 3) * M / 2) = 3 * M := by
    rw [← hiso]
    exact arealR_isoRho M (3 * M) hM h2M
  have h_gt : M / 2 < (2 + Real.sqrt 3) * M / 2 := by
    rw [← hiso]
    exact isoRho_gt_half_M M (3 * M) hM h2M
  constructor
  · intro heq
    exact arealR_unique M ρ₀ ((2 + Real.sqrt 3) * M / 2) hM.le hρ₀ h_gt (heq.trans hR_iso.symm)
  · intro heq
    rw [heq, hR_iso]

/-- **Photon sphere `R = 3M` (iff from both `V_null_iso` and `C(M/ρ)/ρ`):**
for `M > 0`, `M / 2 < ρ₀`, and `L ≠ 0`:
1. `deriv (V_null_iso M L) ρ₀ = 0 ↔ arealR M ρ₀ = 3 * M`
2. `deriv (fun r => C (M / r) / r) ρ₀ = 0 ↔ arealR M ρ₀ = 3 * M`
3. `arealR M ρ₀ = 3 * M ↔ ρ₀ = (2 + √3) * M / 2` (`= isoRho M (3 * M)`). -/
theorem photon_sphere_iff (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀) (hL : L ≠ 0) :
    (deriv (V_null_iso M L) ρ₀ = 0 ↔ arealR M ρ₀ = 3 * M) ∧
    (deriv (fun r => C (M / r) / r) ρ₀ = 0 ↔ arealR M ρ₀ = 3 * M) ∧
    (arealR M ρ₀ = 3 * M ↔ ρ₀ = (2 + Real.sqrt 3) * M / 2) := by
  have hρpos : 0 < ρ₀ := by linarith
  have hR2 : 2 * M < arealR M ρ₀ := arealR_gt_2M M ρ₀ hM hρ₀
  have hRpos : 0 < arealR M ρ₀ := by linarith
  have hjac : 0 < N (M / ρ₀) * psi (M / ρ₀) ^ 2 :=
    N_mul_psi_sq_pos M ρ₀ hM.le hρpos (by linarith)
  refine ⟨?_, ?_, arealR_eq_3M_iff M ρ₀ hM hρ₀⟩
  · rw [(V_null_iso_hasDerivAt M L ρ₀ hM.le hρpos).deriv, mul_eq_zero, or_iff_left hjac.ne']
    unfold V_null_areal_deriv
    rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 4 hRpos.ne')]
    have hL2 : 2 * L ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hL)
    have : 2 * L ^ 2 * (3 * M - arealR M ρ₀) = 0 ↔ 3 * M - arealR M ρ₀ = 0 :=
      mul_eq_zero_iff_left hL2
    rw [this]
    constructor <;> intro h <;> linarith
  · rw [(C_div_rho_hasDerivAt M ρ₀ hM.le hρ₀).deriv]
    have hden : (2 * ρ₀ + M) ^ 4 ≠ 0 := by positivity
    rw [div_eq_zero_iff, or_iff_left hden]
    have h16 : -16 * ρ₀ ≠ 0 := by linarith
    rw [mul_eq_zero, or_iff_right h16]
    constructor <;> intro h <;> linarith

/-- **Photon-sphere properties at `R = 3M`:**
unstable maximum of `V_null_iso` and `C(M/ρ)/ρ`, `N² = 1/3`, and critical impact parameter
`b_c² = 27 M²` (`V_null_iso M 1 ρ₀ = (C(M/ρ₀)/ρ₀)² = 1/(27M²)`). -/
theorem photon_sphere_unstable_and_impact (M L ρ₀ : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hR3 : arealR M ρ₀ = 3 * M) (hL : L ≠ 0) :
    deriv (deriv (V_null_iso M L)) ρ₀ =
      -(2 * L ^ 2 / (81 * M ^ 4)) * (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ^ 2 ∧
    deriv (deriv (V_null_iso M L)) ρ₀ < 0 ∧
    deriv (deriv (fun r => C (M / r) / r)) ρ₀ < 0 ∧
    N (M / ρ₀) ^ 2 = 1 / 3 ∧
    V_null_iso M 1 ρ₀ = 1 / (27 * M ^ 2) ∧
    (C (M / ρ₀) / ρ₀) ^ 2 = 1 / (27 * M ^ 2) := by
  have hρpos : 0 < ρ₀ := by linarith
  have hjac : 0 < N (M / ρ₀) * psi (M / ρ₀) ^ 2 :=
    N_mul_psi_sq_pos M ρ₀ hM.le hρpos (by linarith)
  have h2nd := (V_null_iso_second_at_photon M L ρ₀ hM hρ₀ hR3).deriv
  have h2nd_neg : deriv (deriv (V_null_iso M L)) ρ₀ < 0 := by
    rw [h2nd]
    have hL2 : 0 < L ^ 2 := sq_pos_of_ne_zero hL
    have h1 : 0 < 2 * L ^ 2 / (81 * M ^ 4) := by positivity
    have h2 : 0 < (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ^ 2 := pow_pos hjac 2
    nlinarith
  have hC_ev : ∀ᶠ r in 𝓝 ρ₀,
      deriv (fun s => C (M / s) / s) r =
        (-16 * r / (2 * r + M) ^ 4) * (arealR M r - 3 * M) := by
    filter_upwards [Ioi_mem_nhds hρ₀] with r hr
    rw [(C_div_rho_hasDerivAt M r hM.le hr).deriv]
    ring
  have hdA : HasDerivAt (fun r : ℝ => -16 * r / (2 * r + M) ^ 4)
      ((-16 * (2 * ρ₀ + M) ^ 4 - (-16 * ρ₀) * (8 * (2 * ρ₀ + M) ^ 3)) /
        ((2 * ρ₀ + M) ^ 4) ^ 2) ρ₀ := by
    have ha : HasDerivAt (fun r : ℝ => -16 * r) (-16) ρ₀ := by
      simpa using (hasDerivAt_id' ρ₀).const_mul (-16)
    have hb : HasDerivAt (fun r : ℝ => (2 * r + M) ^ 4) (8 * (2 * ρ₀ + M) ^ 3) ρ₀ := by
      have hlin : HasDerivAt (fun r : ℝ => 2 * r + M) 2 ρ₀ := by
        simpa using ((hasDerivAt_id' ρ₀).const_mul 2).add_const M
      refine ((hasDerivAt_pow 4 (2 * ρ₀ + M)).comp ρ₀ hlin).congr_deriv ?_
      simp; ring
    exact ha.div hb (by positivity)
  have hdB : HasDerivAt (fun r => arealR M r - 3 * M) (N (M / ρ₀) * psi (M / ρ₀) ^ 2) ρ₀ := by
    simpa using (arealR_hasDerivAt M ρ₀ hM.le hρpos).sub_const (3 * M)
  have hC_2nd : HasDerivAt (fun r => deriv (fun s => C (M / s) / s) r)
      ((-16 * ρ₀ / (2 * ρ₀ + M) ^ 4) * (N (M / ρ₀) * psi (M / ρ₀) ^ 2)) ρ₀ := by
    have hp := (hdA.mul hdB).congr_of_eventuallyEq hC_ev
    refine hp.congr_deriv ?_
    have h0 : arealR M ρ₀ - 3 * M = 0 := by linarith
    rw [h0, mul_zero, zero_add]
  have hC_2nd_neg : deriv (deriv (fun r => C (M / r) / r)) ρ₀ < 0 := by
    have hder : deriv (deriv (fun r => C (M / r) / r)) ρ₀ =
        (-16 * ρ₀ / (2 * ρ₀ + M) ^ 4) * (N (M / ρ₀) * psi (M / ρ₀) ^ 2) := hC_2nd.deriv
    rw [hder]
    have hpos : 0 < 16 * ρ₀ / (2 * ρ₀ + M) ^ 4 * (N (M / ρ₀) * psi (M / ρ₀) ^ 2) := by
      have : 0 < 2 * ρ₀ + M := by positivity
      positivity
    have heq : -16 * ρ₀ / (2 * ρ₀ + M) ^ 4 * (N (M / ρ₀) * psi (M / ρ₀) ^ 2) =
        -(16 * ρ₀ / (2 * ρ₀ + M) ^ 4 * (N (M / ρ₀) * psi (M / ρ₀) ^ 2)) := by ring
    linarith
  have hN2 : N (M / ρ₀) ^ 2 = 1 / 3 := by
    have hsq := N_sq_areal M ρ₀ hρpos hM.le
    change N (M / ρ₀) ^ 2 = 1 - 2 * M / arealR M ρ₀ at hsq
    rw [hsq, hR3]
    field_simp [hM.ne']
    ring
  have hV1 : V_null_iso M 1 ρ₀ = 1 / (27 * M ^ 2) := by
    rw [V_null_iso_eq_V_null_areal M 1 ρ₀ hM.le hρpos]
    unfold V_null_areal
    change (1 - 2 * M / arealR M ρ₀) * (1 ^ 2 / arealR M ρ₀ ^ 2) = _
    rw [hR3]
    field_simp [hM.ne']
    ring
  have hC2 : (C (M / ρ₀) / ρ₀) ^ 2 = 1 / (27 * M ^ 2) := by
    have h := V_null_iso_eq_C M 1 ρ₀ hM.le hρ₀
    rw [hV1, one_pow, mul_one] at h
    exact h.symm
  exact ⟨h2nd, h2nd_neg, hC_2nd_neg, hN2, hV1, hC2⟩

/-- **Existence of circular null geodesic at `R = 3M`:**
for `M > 0`, `E > 0`, `ρ₀ = isoRho M (3 * M)`, and `L = 3 √3 M E`, there exists a circular
`IsTowerNullGeodesic M E L t ρ φ τ` with `ρ τ ≡ ρ₀`. -/
theorem exists_circular_null_geodesic (M E : ℝ) (hM : 0 < M) (hE : 0 < E) :
    let ρ₀ := isoRho M (3 * M)
    let L := 3 * Real.sqrt 3 * M * E
    M / 2 < ρ₀ ∧ arealR M ρ₀ = 3 * M ∧
    deriv (V_null_iso M L) ρ₀ = 0 ∧
    deriv (fun r => C (M / r) / r) ρ₀ = 0 ∧
    ∃ t ρ φ : ℝ → ℝ, (∀ τ, ρ τ = ρ₀) ∧
      ∀ τ, IsTowerNullGeodesic M E L t ρ φ τ := by
  set ρ₀ := isoRho M (3 * M)
  have h2M : 2 * M < 3 * M := by linarith
  have hρ₀ : M / 2 < ρ₀ := isoRho_gt_half_M M (3 * M) hM h2M
  have hρpos : 0 < ρ₀ := by linarith
  have hR3 : arealR M ρ₀ = 3 * M := arealR_isoRho M (3 * M) hM h2M
  set L := 3 * Real.sqrt 3 * M * E
  have hLpos : 0 < L := by positivity
  have hph := photon_sphere_iff M L ρ₀ hM hρ₀ hLpos.ne'
  have hV0 : deriv (V_null_iso M L) ρ₀ = 0 := hph.1.2 hR3
  have hC0 : deriv (fun r => C (M / r) / r) ρ₀ = 0 := hph.2.1.2 hR3
  have hNpos : 0 < N (M / ρ₀) := N_pos_of_gt hM.le hρ₀
  have hψpos : 0 < psi (M / ρ₀) := psi_pos_of_gt hM.le hρpos
  have hV_val : V_null_iso M L ρ₀ = E ^ 2 := by
    rw [V_null_iso_eq_V_null_areal M L ρ₀ hM.le hρpos]
    unfold V_null_areal
    change (1 - 2 * M / arealR M ρ₀) * (L ^ 2 / arealR M ρ₀ ^ 2) = E ^ 2
    rw [hR3]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp only [L]
    have hLsq : (3 * Real.sqrt 3 * M * E) ^ 2 = 27 * M ^ 2 * E ^ 2 := by
      calc (3 * Real.sqrt 3 * M * E) ^ 2 = 9 * Real.sqrt 3 ^ 2 * M ^ 2 * E ^ 2 := by ring
        _ = 9 * 3 * M ^ 2 * E ^ 2 := by rw [hs3]
        _ = 27 * M ^ 2 * E ^ 2 := by ring
    have : (1 - 2 * M / (3 * M)) * ((3 * Real.sqrt 3 * M * E) ^ 2 / (3 * M) ^ 2) = E ^ 2 := by
      rw [hLsq]
      field_simp [hM.ne']
      ring
    exact this
  refine ⟨hρ₀, hR3, hV0, hC0, ?_⟩
  refine ⟨fun τ => (E / N (M / ρ₀) ^ 2) * τ, fun _ => ρ₀,
    fun τ => (L / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) * τ, fun _ => rfl, ?_⟩
  intro τ
  have ht_der : HasDerivAt (fun s => (E / N (M / ρ₀) ^ 2) * s) (E / N (M / ρ₀) ^ 2) τ := by
    simpa using (hasDerivAt_id' τ).const_mul (E / N (M / ρ₀) ^ 2)
  have hρ_der : HasDerivAt (fun _ : ℝ => ρ₀) 0 τ := hasDerivAt_const τ ρ₀
  have hφ_der : HasDerivAt (fun s => (L / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) * s)
      (L / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) τ := by
    simpa using (hasDerivAt_id' τ).const_mul (L / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4))
  refine ⟨ht_der.differentiableAt, hρ_der.differentiableAt, hφ_der.differentiableAt, ?_, ?_, ?_⟩
  · rw [ht_der.deriv]; field_simp [hNpos.ne']
  · rw [hφ_der.deriv]; field_simp [hρpos.ne', hψpos.ne']
  · rw [ht_der.deriv, hρ_der.deriv, hφ_der.deriv]
    have h1 : N (M / ρ₀) ^ 2 * (E / N (M / ρ₀) ^ 2) ^ 2 = E ^ 2 / N (M / ρ₀) ^ 2 := by
      field_simp [hNpos.ne']
    have h2 : psi (M / ρ₀) ^ 4 * (0 ^ 2 + ρ₀ ^ 2 * (L / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) ^ 2) =
        L ^ 2 / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4) := by
      field_simp [hρpos.ne', hψpos.ne']
      ring
    rw [h1, h2]
    have hV_unfold : V_null_iso M L ρ₀ = N (M / ρ₀) ^ 2 * (L ^ 2 / (ρ₀ ^ 2 * psi (M / ρ₀) ^ 4)) := rfl
    rw [← hV_val, hV_unfold]
    field_simp [hNpos.ne', hρpos.ne', hψpos.ne']
    ring

/-! ### Light's circular ray from `GP.towerH id M` (`C(M/r) * |p|`) -/

private lemma rad_pos_iff (x y : ℝ) (h : 0 < x ^ 2 + y ^ 2) : 0 < rad x y :=
  Real.sqrt_pos.2 h

private lemma hasDerivAt_rad_x {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun x' => rad x' y) (x / rad x y) x := by
  have h1 : HasDerivAt (fun x' : ℝ => x' ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have hs := h1.sqrt h.ne'
  refine hs.congr_deriv ?_
  change 2 * x / (2 * √(x ^ 2 + y ^ 2)) = x / √(x ^ 2 + y ^ 2)
  ring

private lemma hasDerivAt_rad_y {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun y' => rad x y') (y / rad x y) y := by
  have h1 : HasDerivAt (fun y' : ℝ => x ^ 2 + y' ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have hs := h1.sqrt h.ne'
  refine hs.congr_deriv ?_
  change 2 * y / (2 * √(x ^ 2 + y ^ 2)) = y / √(x ^ 2 + y ^ 2)
  ring

private lemma towerH_id_eq_C_mul_rad {M x y p q : ℝ} (hM : 0 ≤ M)
    (hhor : M < 2 * rad x y) :
    towerH id M x y p q = C (M / rad x y) * rad p q := by
  have hr : 0 < rad x y := by linarith
  have hU1 : -2 < M / rad x y := by
    have : 0 ≤ M / rad x y := by positivity
    linarith
  have hU2 : M / rad x y < 2 := by rw [div_lt_iff₀ hr]; exact hhor
  unfold towerH Mixed.Gravity.GravityPremisesOnTheTower.towerH
  rw [C_eq_N_div hU1 hU2]
  dsimp only [id]
  ring

private lemma towerH_id_partials {M x y p q : ℝ} (hM : 0 ≤ M)
    (hxy : 0 < x ^ 2 + y ^ 2) (hhor : M < 2 * rad x y) (hpq : 0 < p ^ 2 + q ^ 2) :
    HasDerivAt (fun p' => towerH id M x y p' q) (C (M / rad x y) * (p / rad p q)) p ∧
    HasDerivAt (fun q' => towerH id M x y p q') (C (M / rad x y) * (q / rad p q)) q ∧
    HasDerivAt (fun x' => towerH id M x' y p q)
      (deriv (fun s => C (M / s)) (rad x y) * (x / rad x y) * rad p q) x ∧
    HasDerivAt (fun y' => towerH id M x y' p q)
      (deriv (fun s => C (M / s)) (rad x y) * (y / rad x y) * rad p q) y := by
  have hr : 0 < rad x y := rad_pos_iff x y hxy
  have hk : 0 < rad p q := rad_pos_iff p q hpq
  have hC_der : HasDerivAt (fun s => C (M / s)) (deriv (fun s => C (M / s)) (rad x y)) (rad x y) := by
    have h := C_hasDerivAt M (rad x y) hM (by linarith)
    exact h.congr_deriv h.deriv.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdp : HasDerivAt (fun p' => C (M / rad x y) * rad p' q)
        (C (M / rad x y) * (p / rad p q)) p :=
      (hasDerivAt_rad_x hpq).const_mul (C (M / rad x y))
    refine hdp.congr_of_eventuallyEq ?_
    filter_upwards with p'
    exact towerH_id_eq_C_mul_rad hM hhor
  · have hdq : HasDerivAt (fun q' => C (M / rad x y) * rad p q')
        (C (M / rad x y) * (q / rad p q)) q :=
      (hasDerivAt_rad_y hpq).const_mul (C (M / rad x y))
    refine hdq.congr_of_eventuallyEq ?_
    filter_upwards with q'
    exact towerH_id_eq_C_mul_rad hM hhor
  · have hradx := hasDerivAt_rad_x hxy
    have hcomp := (hC_der.comp x hradx).mul_const (rad p q)
    have hev : ∀ᶠ x' in 𝓝 x, towerH id M x' y p q = C (M / rad x' y) * rad p q := by
      have hcont : Continuous (fun x' => M - 2 * √(x' ^ 2 + y ^ 2)) := by fun_prop
      have hlt : M - 2 * √(x ^ 2 + y ^ 2) < 0 := by simpa [rad, TopDown.Statics.Light.LightBending.rad] using sub_neg.2 hhor
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlt)] with x' hx'
      exact towerH_id_eq_C_mul_rad hM (by
        change M < 2 * √(x' ^ 2 + y ^ 2)
        linarith)
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  · have hrady := hasDerivAt_rad_y hxy
    have hcomp := (hC_der.comp y hrady).mul_const (rad p q)
    have hev : ∀ᶠ y' in 𝓝 y, towerH id M x y' p q = C (M / rad x y') * rad p q := by
      have hcont : Continuous (fun y' => M - 2 * √(x ^ 2 + y' ^ 2)) := by fun_prop
      have hlt : M - 2 * √(x ^ 2 + y ^ 2) < 0 := by simpa [rad, TopDown.Statics.Light.LightBending.rad] using sub_neg.2 hhor
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlt)] with y' hy'
      exact towerH_id_eq_C_mul_rad hM (by
        change M < 2 * √(x ^ 2 + y' ^ 2)
        linarith)
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    ring

/-- **Circular light ray in `GP.towerH id M` iff `R = 3M`:**
a circular ray `(X, Y, P, Q)` of radius `ρ₀ > M / 2`, momentum magnitude `p₀ > 0`, and angular
frequency `Ω > 0` solves Hamilton's equations of `GP.towerH id M` (light of index `1 / C`)
if and only if `Ω = C (M / ρ₀) / ρ₀` and `arealR M ρ₀ = 3 * M`. -/
theorem towerH_light_circular_iff (M ρ₀ p₀ Ω : ℝ) (hM : 0 < M) (hρ₀ : M / 2 < ρ₀)
    (hp₀ : 0 < p₀) (hΩ : 0 < Ω) :
    let X : ℝ → ℝ := fun t => ρ₀ * Real.cos (Ω * t)
    let Y : ℝ → ℝ := fun t => ρ₀ * Real.sin (Ω * t)
    let P : ℝ → ℝ := fun t => -p₀ * Real.sin (Ω * t)
    let Q : ℝ → ℝ := fun t => p₀ * Real.cos (Ω * t)
    (∀ t,
      HasDerivAt X (deriv (fun p => towerH id M (X t) (Y t) p (Q t)) (P t)) t ∧
      HasDerivAt Y (deriv (fun q => towerH id M (X t) (Y t) (P t) q) (Q t)) t ∧
      HasDerivAt P (-deriv (fun x => towerH id M x (Y t) (P t) (Q t)) (X t)) t ∧
      HasDerivAt Q (-deriv (fun y => towerH id M (X t) y (P t) (Q t)) (Y t)) t) ↔
    (Ω = C (M / ρ₀) / ρ₀ ∧ arealR M ρ₀ = 3 * M) := by
  intro X Y P Q
  have hρpos : 0 < ρ₀ := by linarith
  have hradXY : ∀ t, rad (X t) (Y t) = ρ₀ := fun t => by
    change √((ρ₀ * Real.cos (Ω * t)) ^ 2 + (ρ₀ * Real.sin (Ω * t)) ^ 2) = ρ₀
    have h : (ρ₀ * Real.cos (Ω * t)) ^ 2 + (ρ₀ * Real.sin (Ω * t)) ^ 2 = ρ₀ ^ 2 := by
      calc (ρ₀ * Real.cos (Ω * t)) ^ 2 + (ρ₀ * Real.sin (Ω * t)) ^ 2
          = ρ₀ ^ 2 * (Real.cos (Ω * t) ^ 2 + Real.sin (Ω * t) ^ 2) := by ring
        _ = ρ₀ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = ρ₀ ^ 2 := by ring
    rw [h, Real.sqrt_sq hρpos.le]
  have hradPQ : ∀ t, rad (P t) (Q t) = p₀ := fun t => by
    change √((-p₀ * Real.sin (Ω * t)) ^ 2 + (p₀ * Real.cos (Ω * t)) ^ 2) = p₀
    have h : (-p₀ * Real.sin (Ω * t)) ^ 2 + (p₀ * Real.cos (Ω * t)) ^ 2 = p₀ ^ 2 := by
      calc (-p₀ * Real.sin (Ω * t)) ^ 2 + (p₀ * Real.cos (Ω * t)) ^ 2
          = p₀ ^ 2 * (Real.sin (Ω * t) ^ 2 + Real.cos (Ω * t) ^ 2) := by ring
        _ = p₀ ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
        _ = p₀ ^ 2 := by ring
    rw [h, Real.sqrt_sq hp₀.le]
  have hxy_pos : ∀ t, 0 < X t ^ 2 + Y t ^ 2 := fun t => by
    have h : √(X t ^ 2 + Y t ^ 2) = ρ₀ := hradXY t
    have hsq : √(X t ^ 2 + Y t ^ 2) ^ 2 = ρ₀ ^ 2 := by rw [h]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ X t ^ 2 + Y t ^ 2)]
  have hpq_pos : ∀ t, 0 < P t ^ 2 + Q t ^ 2 := fun t => by
    have h : √(P t ^ 2 + Q t ^ 2) = p₀ := hradPQ t
    have hsq : √(P t ^ 2 + Q t ^ 2) ^ 2 = p₀ ^ 2 := by rw [h]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ P t ^ 2 + Q t ^ 2)]
  have hX_der : ∀ t, HasDerivAt X (-ρ₀ * Ω * Real.sin (Ω * t)) t := fun t => by
    have h1 : HasDerivAt (fun s => Ω * s) Ω t := by simpa using (hasDerivAt_id' t).const_mul Ω
    refine ((Real.hasDerivAt_cos (Ω * t)).comp t h1 |>.const_mul ρ₀).congr_deriv ?_
    ring
  have hY_der : ∀ t, HasDerivAt Y (ρ₀ * Ω * Real.cos (Ω * t)) t := fun t => by
    have h1 : HasDerivAt (fun s => Ω * s) Ω t := by simpa using (hasDerivAt_id' t).const_mul Ω
    refine ((Real.hasDerivAt_sin (Ω * t)).comp t h1 |>.const_mul ρ₀).congr_deriv ?_
    ring
  have hP_der : ∀ t, HasDerivAt P (-p₀ * Ω * Real.cos (Ω * t)) t := fun t => by
    have h1 : HasDerivAt (fun s => Ω * s) Ω t := by simpa using (hasDerivAt_id' t).const_mul Ω
    refine ((Real.hasDerivAt_sin (Ω * t)).comp t h1 |>.const_mul (-p₀)).congr_deriv ?_
    ring
  have hQ_der : ∀ t, HasDerivAt Q (-p₀ * Ω * Real.sin (Ω * t)) t := fun t => by
    have h1 : HasDerivAt (fun s => Ω * s) Ω t := by simpa using (hasDerivAt_id' t).const_mul Ω
    refine ((Real.hasDerivAt_cos (Ω * t)).comp t h1 |>.const_mul p₀).congr_deriv ?_
    ring
  have hC_der : HasDerivAt (fun s => C (M / s)) (deriv (fun s => C (M / s)) ρ₀) ρ₀ := by
    have h := C_hasDerivAt M ρ₀ hM.le hρ₀
    exact h.congr_deriv h.deriv.symm
  have hC_div_eq : deriv (fun r => C (M / r) / r) ρ₀ =
      (deriv (fun s => C (M / s)) ρ₀ * ρ₀ - C (M / ρ₀)) / ρ₀ ^ 2 := by
    have hq := hC_der.div (hasDerivAt_id' ρ₀) hρpos.ne'
    have hf : ((fun s => C (M / s)) / fun x => x) = fun r => C (M / r) / r := rfl
    rw [← hf, hq.deriv]
    ring
  constructor
  · intro hHam
    have h0 := hHam 0
    have hpart := towerH_id_partials hM.le (hxy_pos 0) (by rw [hradXY 0]; linarith) (hpq_pos 0)
    have hY_ham := h0.2.1
    rw [hpart.2.1.deriv] at hY_ham
    have hP_ham := h0.2.2.1
    rw [hpart.2.2.1.deriv] at hP_ham
    have hY0 : ρ₀ * Ω * Real.cos (Ω * 0) = C (M / rad (X 0) (Y 0)) * (Q 0 / rad (P 0) (Q 0)) :=
      (hY_der 0).unique hY_ham
    have hP0 : -p₀ * Ω * Real.cos (Ω * 0) =
        -(deriv (fun s => C (M / s)) (rad (X 0) (Y 0)) * (X 0 / rad (X 0) (Y 0)) *
          rad (P 0) (Q 0)) :=
      (hP_der 0).unique hP_ham
    rw [hradXY 0, hradPQ 0] at hY0 hP0
    have hX0v : X 0 = ρ₀ := by dsimp only [X]; simp
    have hQ0v : Q 0 = p₀ := by dsimp only [Q]; simp
    rw [hQ0v, mul_zero, Real.cos_zero, mul_one, div_self hp₀.ne', mul_one] at hY0
    rw [hX0v, mul_zero, Real.cos_zero, mul_one, div_self hρpos.ne', mul_one] at hP0
    have hΩ_eq : Ω = C (M / ρ₀) / ρ₀ := by
      rw [← hY0]; field_simp [hρpos.ne']
    have hc_eq : deriv (fun s => C (M / s)) ρ₀ = Ω := by
      have : -p₀ * Ω = -(deriv (fun s => C (M / s)) ρ₀ * p₀) := hP0
      have : p₀ * deriv (fun s => C (M / s)) ρ₀ = p₀ * Ω := by linarith
      exact (mul_left_cancel₀ hp₀.ne' this)
    have hC_div0 : deriv (fun r => C (M / r) / r) ρ₀ = 0 := by
      rw [hC_div_eq, hc_eq, hΩ_eq]
      field_simp [hρpos.ne']
      ring
    have hR3 : arealR M ρ₀ = 3 * M := (photon_sphere_iff M 1 ρ₀ hM hρ₀ one_ne_zero).2.1.1 hC_div0
    exact ⟨hΩ_eq, hR3⟩
  · rintro ⟨hΩ_eq, hR3⟩ t
    have hC_div0 : deriv (fun r => C (M / r) / r) ρ₀ = 0 :=
      (photon_sphere_iff M 1 ρ₀ hM hρ₀ one_ne_zero).2.1.2 hR3
    have hc_eq : deriv (fun s => C (M / s)) ρ₀ = Ω := by
      rw [hC_div_eq] at hC_div0
      have hnum : deriv (fun s => C (M / s)) ρ₀ * ρ₀ - C (M / ρ₀) = 0 :=
        (div_eq_zero_iff.1 hC_div0).resolve_right (pow_ne_zero 2 hρpos.ne')
      rw [hΩ_eq]
      field_simp [hρpos.ne']
      linarith
    have hpart := towerH_id_partials hM.le (hxy_pos t) (by rw [hradXY t]; linarith) (hpq_pos t)
    rw [hpart.1.deriv, hpart.2.1.deriv, hpart.2.2.1.deriv, hpart.2.2.2.deriv]
    rw [hradXY t, hradPQ t, hc_eq]
    have h1 : C (M / ρ₀) * (P t / p₀) = -ρ₀ * Ω * Real.sin (Ω * t) := by
      dsimp only [P]; rw [hΩ_eq]; field_simp [hρpos.ne', hp₀.ne']
    have h2 : C (M / ρ₀) * (Q t / p₀) = ρ₀ * Ω * Real.cos (Ω * t) := by
      dsimp only [Q]; rw [hΩ_eq]; field_simp [hρpos.ne', hp₀.ne']
    have h3 : -(Ω * (X t / ρ₀) * p₀) = -p₀ * Ω * Real.cos (Ω * t) := by
      dsimp only [X]; field_simp [hρpos.ne']
    have h4 : -(Ω * (Y t / ρ₀) * p₀) = -p₀ * Ω * Real.sin (Ω * t) := by
      dsimp only [Y]; field_simp [hρpos.ne']
    rw [h1, h2, h3, h4]
    exact ⟨hX_der t, hY_der t, hP_der t, hQ_der t⟩

/-! ## 5. Collecting theorem -/

/-- **Photon sphere (`R = 3M`) and last stable circular orbit (`R = 6M`) from the tower's shares.**
For any `M > 0`:
1. **Circular orbits exist only for `R > 3M` (`L² = M R² / (R - 3M) > 0`):**
   * For every `ρ₀ > M / 2` and `L : ℝ`, `deriv (V_iso M L) ρ₀ = 0 ↔ 3 * M < arealR M ρ₀ ∧ L ^ 2 = M * arealR M ρ₀ ^ 2 / (arealR M ρ₀ - 3 * M)` (so `(∃ L, deriv (V_iso M L) ρ₀ = 0) ↔ 3 * M < arealR M ρ₀`, `0 < L ^ 2`, `0 < V_iso M L ρ₀`, and `0 < deriv (V_iso M L) ρ₀` whenever `arealR M ρ₀ ≤ 3 * M`).
   * For every `R > 3 * M`, there exists a unique `ρ₀ > M / 2` with `arealR M ρ₀ = R` and an
     explicit circular `IsTowerGeodesic` at `ρ ≡ ρ₀` with `L = √(M R² / (R - 3M))`,
     `E = √(V_iso M L ρ₀)`.
2. **Stability iff `R > 6M` (`V_iso'' > 0`, both directions):**
   * At any circular orbit (`ρ₀ > M / 2`, `deriv (V_iso M L) ρ₀ = 0`),
     `0 < deriv (deriv (V_iso M L)) ρ₀ ↔ 6 * M < arealR M ρ₀`,
     `deriv (deriv (V_iso M L)) ρ₀ = 0 ↔ arealR M ρ₀ = 6 * M`,
     `deriv (deriv (V_iso M L)) ρ₀ < 0 ↔ arealR M ρ₀ < 6 * M`,
     `0 < omegaRsq M L ρ₀ ↔ 6 * M < arealR M ρ₀`, and
     `IsLocalMin (V_iso M L) ρ₀ ↔ 6 * M < arealR M ρ₀`.
   * At the last stable circular orbit (`R = 6M`, `ρ_isco = isoRho M (6M)`, `L_isco = √(12 M²)`),
     `deriv (V_iso M L_isco) ρ_isco = 0`, `deriv (deriv (V_iso M L_isco)) ρ_isco = 0`,
     `V_iso M L_isco ρ_isco = 8 / 9`, and for all `ρ > 0`,
     `V_iso M L_isco ρ - 8 / 9 = (arealR M ρ - 6 * M) ^ 3 / (9 * arealR M ρ ^ 3)`.
3. **Light's circular orbit is at `R = 3M`:**
   * For every `ρ₀ > M / 2` and `L ≠ 0`:
     `deriv (V_null_iso M L) ρ₀ = 0 ↔ arealR M ρ₀ = 3 * M`,
     `deriv (fun r => C (M / r) / r) ρ₀ = 0 ↔ arealR M ρ₀ = 3 * M`, and
     `arealR M ρ₀ = 3 * M ↔ ρ₀ = (2 + √3) * M / 2`.
   * A circular ray in `GP.towerH id M` (`p₀ > 0`, `Ω > 0`) solves Hamilton's equations iff
     `Ω = C (M / ρ₀) / ρ₀ ∧ arealR M ρ₀ = 3 * M`.
   * At `ρ_ph = isoRho M (3 * M)`, `arealR M ρ_ph = 3 * M`, `N (M / ρ_ph) ^ 2 = 1 / 3`,
     `V_null_iso M 1 ρ_ph = (C (M / ρ_ph) / ρ_ph) ^ 2 = 1 / (27 * M ^ 2)`, for all `L ≠ 0`,
     `deriv (deriv (V_null_iso M L)) ρ_ph < 0`, and an explicit circular `IsTowerNullGeodesic`
     exists with `E = 1`, `L = 3 √3 M`. -/
theorem photon_sphere_and_last_orbit (M : ℝ) (hM : 0 < M) :
    (∀ ρ₀ L : ℝ, M / 2 < ρ₀ →
      (deriv (V_iso M L) ρ₀ = 0 ↔
        3 * M < arealR M ρ₀ ∧ L ^ 2 = M * arealR M ρ₀ ^ 2 / (arealR M ρ₀ - 3 * M)) ∧
      (arealR M ρ₀ ≤ 3 * M → 0 < deriv (V_iso M L) ρ₀)) ∧
    (∀ ρ₀ : ℝ, M / 2 < ρ₀ →
      ((∃ L : ℝ, deriv (V_iso M L) ρ₀ = 0) ↔ 3 * M < arealR M ρ₀)) ∧
    (∀ R : ℝ, 3 * M < R →
      ∃! ρ₀ : ℝ, M / 2 < ρ₀ ∧ arealR M ρ₀ = R ∧
        (let L := Real.sqrt (M * R ^ 2 / (R - 3 * M))
         let E := Real.sqrt (V_iso M L ρ₀)
         0 < L ^ 2 ∧ 0 < E ^ 2 ∧ deriv (V_iso M L) ρ₀ = 0 ∧
         ∃ t ρ φ : ℝ → ℝ, (∀ τ, ρ τ = ρ₀) ∧ ∀ τ, IsTowerGeodesic M E L t ρ φ τ)) ∧
    (∀ ρ₀ L : ℝ, M / 2 < ρ₀ → deriv (V_iso M L) ρ₀ = 0 →
      (0 < deriv (deriv (V_iso M L)) ρ₀ ↔ 6 * M < arealR M ρ₀) ∧
      (deriv (deriv (V_iso M L)) ρ₀ = 0 ↔ arealR M ρ₀ = 6 * M) ∧
      (deriv (deriv (V_iso M L)) ρ₀ < 0 ↔ arealR M ρ₀ < 6 * M) ∧
      (0 < omegaRsq M L ρ₀ ↔ 6 * M < arealR M ρ₀) ∧
      (IsLocalMin (V_iso M L) ρ₀ ↔ 6 * M < arealR M ρ₀)) ∧
    (let ρ_isco := isoRho M (6 * M)
     let L_isco := Real.sqrt (12 * M ^ 2)
     M / 2 < ρ_isco ∧ arealR M ρ_isco = 6 * M ∧
     deriv (V_iso M L_isco) ρ_isco = 0 ∧
     deriv (deriv (V_iso M L_isco)) ρ_isco = 0 ∧
     V_iso M L_isco ρ_isco = 8 / 9 ∧
     ∀ ρ : ℝ, 0 < ρ →
       V_iso M L_isco ρ - 8 / 9 = (arealR M ρ - 6 * M) ^ 3 / (9 * arealR M ρ ^ 3)) ∧
    (∀ ρ₀ L : ℝ, M / 2 < ρ₀ → L ≠ 0 →
      (deriv (V_null_iso M L) ρ₀ = 0 ↔ arealR M ρ₀ = 3 * M) ∧
      (deriv (fun r => C (M / r) / r) ρ₀ = 0 ↔ arealR M ρ₀ = 3 * M) ∧
      (arealR M ρ₀ = 3 * M ↔ ρ₀ = (2 + Real.sqrt 3) * M / 2)) ∧
    (∀ ρ₀ p₀ Ω : ℝ, M / 2 < ρ₀ → 0 < p₀ → 0 < Ω →
      let X : ℝ → ℝ := fun t => ρ₀ * Real.cos (Ω * t)
      let Y : ℝ → ℝ := fun t => ρ₀ * Real.sin (Ω * t)
      let P : ℝ → ℝ := fun t => -p₀ * Real.sin (Ω * t)
      let Q : ℝ → ℝ := fun t => p₀ * Real.cos (Ω * t)
      (∀ t,
        HasDerivAt X (deriv (fun p => towerH id M (X t) (Y t) p (Q t)) (P t)) t ∧
        HasDerivAt Y (deriv (fun q => towerH id M (X t) (Y t) (P t) q) (Q t)) t ∧
        HasDerivAt P (-deriv (fun x => towerH id M x (Y t) (P t) (Q t)) (X t)) t ∧
        HasDerivAt Q (-deriv (fun y => towerH id M (X t) y (P t) (Q t)) (Y t)) t) ↔
      (Ω = C (M / ρ₀) / ρ₀ ∧ arealR M ρ₀ = 3 * M)) ∧
    (let ρ_ph := isoRho M (3 * M)
     M / 2 < ρ_ph ∧ arealR M ρ_ph = 3 * M ∧
     N (M / ρ_ph) ^ 2 = 1 / 3 ∧
     V_null_iso M 1 ρ_ph = 1 / (27 * M ^ 2) ∧
     (C (M / ρ_ph) / ρ_ph) ^ 2 = 1 / (27 * M ^ 2) ∧
     (∀ L : ℝ, L ≠ 0 → deriv (deriv (V_null_iso M L)) ρ_ph < 0) ∧
     ∃ t ρ φ : ℝ → ℝ, (∀ τ, ρ τ = ρ_ph) ∧
       ∀ τ, IsTowerNullGeodesic M 1 (3 * Real.sqrt 3 * M) t ρ φ τ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ₀ L hρ₀
    exact ⟨V_iso_circular_iff_all M L ρ₀ hM hρ₀, V_iso_deriv_pos_le_3M M L ρ₀ hM hρ₀⟩
  · intro ρ₀ hρ₀
    exact V_iso_circular_exists_iff M ρ₀ hM hρ₀
  · intro R hR3
    refine ⟨isoRho M R, ?_, ?_⟩
    · have hex := exists_circular_tower_geodesic M R hM hR3
      set ρ₀ := isoRho M R
      set L := Real.sqrt (M * R ^ 2 / (R - 3 * M))
      set E := Real.sqrt (V_iso M L ρ₀)
      have hcirc_info := circular_energy_and_L_pos M L ρ₀ hM hex.1 hex.2.2.1
      have hE2 : E ^ 2 = V_iso M L ρ₀ := Real.sq_sqrt hcirc_info.2.2.2.2.1.le
      refine ⟨hex.1, hex.2.1, hcirc_info.2.1, by rw [hE2]; exact hcirc_info.2.2.2.2.1,
        hex.2.2.1, hex.2.2.2⟩
    · intro ρ' ⟨hρ', hareal', _⟩
      exact arealR_unique M ρ' (isoRho M R) hM.le hρ'
        (isoRho_gt_half_M M R hM (by linarith))
        (hareal'.trans (arealR_isoRho M R hM (by linarith)).symm)
  · intro ρ₀ L hρ₀ hcirc
    have hs := V_iso_stable_iff M L ρ₀ hM hρ₀ hcirc
    have hl := V_iso_localMin_iff M L ρ₀ hM hρ₀ hcirc
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hl.2.2.2⟩
  · set ρ_isco := isoRho M (6 * M)
    set L_isco := Real.sqrt (12 * M ^ 2)
    have hρ_isco : M / 2 < ρ_isco := isoRho_gt_half_M M (6 * M) hM (by linarith)
    have hR6 : arealR M ρ_isco = 6 * M := arealR_isoRho M (6 * M) hM (by linarith)
    have hL2 : L_isco ^ 2 = M * arealR M ρ_isco ^ 2 / (arealR M ρ_isco - 3 * M) := by
      rw [hR6]
      have hsq : L_isco ^ 2 = 12 * M ^ 2 := Real.sq_sqrt (by positivity)
      rw [hsq]
      field_simp [hM.ne']
      ring
    have hcirc : deriv (V_iso M L_isco) ρ_isco = 0 :=
      (V_iso_circular_iff M L_isco ρ_isco hM hρ_isco (by linarith)).2 hL2
    have h2nd0 : deriv (deriv (V_iso M L_isco)) ρ_isco = 0 :=
      (V_iso_stable_iff M L_isco ρ_isco hM hρ_isco hcirc).2.1.2 hR6
    have hisco_id := fun ρ (hρ : 0 < ρ) => isco_cubic_identity M L_isco ρ_isco ρ hM hρ_isco hR6 hcirc hρ
    refine ⟨hρ_isco, hR6, hcirc, h2nd0, (hisco_id 1 one_pos).1, fun ρ hρ => ?_⟩
    have h := hisco_id ρ hρ
    rw [← h.1]
    exact h.2.2
  · intro ρ₀ L hρ₀ hL
    exact photon_sphere_iff M L ρ₀ hM hρ₀ hL
  · intro ρ₀ p₀ Ω hρ₀ hp₀ hΩ
    exact towerH_light_circular_iff M ρ₀ p₀ Ω hM hρ₀ hp₀ hΩ
  · set ρ_ph := isoRho M (3 * M)
    have hex := exists_circular_null_geodesic M 1 hM one_pos
    have hph := photon_sphere_unstable_and_impact M 1 ρ_ph hM hex.1 hex.2.1 one_ne_zero
    have hmul : 3 * Real.sqrt 3 * M * 1 = 3 * Real.sqrt 3 * M := by ring
    refine ⟨hex.1, hex.2.1, hph.2.2.2.1, hph.2.2.2.2.1, hph.2.2.2.2.2, ?_, ?_⟩
    · intro L hL
      exact (photon_sphere_unstable_and_impact M L ρ_ph hM hex.1 hex.2.1 hL).2.1
    · rcases hex.2.2.2.2 with ⟨t, ρ, φ, hconst, hnull⟩
      refine ⟨t, ρ, φ, hconst, fun τ => ?_⟩
      simpa [hmul] using hnull τ

#print axioms photon_sphere_and_last_orbit

end

end Mixed.Gravity.PhotonSphereAndLastOrbit
