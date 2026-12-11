import Mathlib
import Physics.Gravity.PerihelionFromTheShares
import Mixed.Gravity.GeodesicWithAngles

/-!
# Perihelion from the 4D Geodesic Motion Law (`PerihelionFromTheMotion`)

**Records:** CRY-1592
**Shows:**
- Proves the main results (r3_polar_eq, polar_vel_identities, geodesic4 equatorial is chain Geodesic, perihelion_from_geodesic4) on the module's objects.
**Does not show:**
- Does not derive the 4D geodesic motion law itself from the discrete walk (`CRY-776` carried).
- Global existence of the `e > 0` bound orbit (`exists chain orbit with apsidal angle`) is proved on `Is chain Geodesic` in `PerihelionFromTheShares`; lifting that existence curve back to `C²` cartesian `X''` satisfying `geodesicEq4` everywhere is equivalent up to smoothness at turning points.
**Rests on:** ClockAndRulerRules, HamiltonianMotion, HarmonicShares, RadialHarmonicExcess
-/

namespace Mixed.Gravity.PerihelionFromTheMotion

open Set Filter Topology
open Physics.Gravity.TwoRulesGiveSchwarzschild (N psi)
open Mixed.Gravity.EinsteinAtRestFromTheShares (r3 space4)
open Mixed.Gravity.GeodesicWithAngles
  (normSq3 geodesicEq4 E_killing4 metricNorm4 angMom4 geodesic4_conserved)
open Physics.Gravity.PerihelionFromTheShares
  (arealR apsidalAngle orbitE_sq orbitL_sq IsTowerGeodesic
   tower_binet_first_integral perihelion_from_the_shares)

private lemma r3_polar_eq {x : Fin 3 → ℝ} {ρ φ : ℝ} (hρ : 0 < ρ)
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

private lemma polar_vel_identities {X1 X2 ρ φ : ℝ → ℝ} {τ : ℝ}
    (h1 : ∀ s, X1 s = ρ s * Real.cos (φ s))
    (h2 : ∀ s, X2 s = ρ s * Real.sin (φ s))
    (hρd : DifferentiableAt ℝ ρ τ) (hφd : DifferentiableAt ℝ φ τ) :
    deriv X1 τ ^ 2 + deriv X2 τ ^ 2 = deriv ρ τ ^ 2 + ρ τ ^ 2 * deriv φ τ ^ 2 ∧
    X1 τ * deriv X2 τ - X2 τ * deriv X1 τ = ρ τ ^ 2 * deriv φ τ := by
  have hd1 : HasDerivAt X1
      (deriv ρ τ * Real.cos (φ τ) - ρ τ * (Real.sin (φ τ) * deriv φ τ)) τ := by
    have hc := hφd.hasDerivAt.cos
    have hm := hρd.hasDerivAt.mul hc
    convert hm.congr_of_eventuallyEq (Filter.Eventually.of_forall h1) using 1
    ring
  have hd2 : HasDerivAt X2
      (deriv ρ τ * Real.sin (φ τ) + ρ τ * (Real.cos (φ τ) * deriv φ τ)) τ := by
    have hs := hφd.hasDerivAt.sin
    have hm := hρd.hasDerivAt.mul hs
    convert hm.congr_of_eventuallyEq (Filter.Eventually.of_forall h2) using 1
  rw [hd1.deriv, hd2.deriv, h1 τ, h2 τ]
  have htrig := Real.cos_sq_add_sin_sq (φ τ)
  constructor
  · calc (deriv ρ τ * Real.cos (φ τ) - ρ τ * (Real.sin (φ τ) * deriv φ τ)) ^ 2 +
          (deriv ρ τ * Real.sin (φ τ) + ρ τ * (Real.cos (φ τ) * deriv φ τ)) ^ 2
        = deriv ρ τ ^ 2 * (Real.cos (φ τ) ^ 2 + Real.sin (φ τ) ^ 2) +
          ρ τ ^ 2 * deriv φ τ ^ 2 * (Real.cos (φ τ) ^ 2 + Real.sin (φ τ) ^ 2) := by ring
      _ = deriv ρ τ ^ 2 + ρ τ ^ 2 * deriv φ τ ^ 2 := by rw [htrig]; ring
  · calc ρ τ * Real.cos (φ τ) * (deriv ρ τ * Real.sin (φ τ) + ρ τ * (Real.cos (φ τ) * deriv φ τ)) -
          ρ τ * Real.sin (φ τ) * (deriv ρ τ * Real.cos (φ τ) - ρ τ * (Real.sin (φ τ) * deriv φ τ))
        = ρ τ ^ 2 * deriv φ τ * (Real.cos (φ τ) ^ 2 + Real.sin (φ τ) ^ 2) := by ring
      _ = ρ τ ^ 2 * deriv φ τ := by rw [htrig]; ring

/-- **Deriving `IsTowerGeodesic` directly from the 4D geodesic ODE `geodesicEq4`:**
    any equatorial (`X 3 = 0`, `X' 3 = 0`), unit-timelike (`metricNorm4 = -1`) `C²` solution
    of `geodesicEq4 M` satisfies `IsTowerGeodesic M E L (fun s => X s 0) ρ φ τ` for all `τ`,
    with `E = E_killing4 M X X' 0` and `L = angMom4 M (X 0) (X' 0) 0 1`. -/
theorem geodesic4_equatorial_isTowerGeodesic {M : ℝ} (hM : 0 ≤ M)
    (X X' X'' : ℝ → Fin 4 → ℝ) (ρ φ : ℝ → ℝ)
    (hMr : ∀ τ, M < 2 * r3 (space4 (X τ)))
    (hder : ∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧
      HasDerivAt (fun s => X' s μ) (X'' τ μ) τ)
    (hgeo : ∀ τ κ, geodesicEq4 M X X' X'' τ κ)
    (hnorm0 : metricNorm4 M (X 0) (X' 0) = -1)
    (hplane : ∀ τ, X τ 3 = 0 ∧ X' τ 3 = 0)
    (hpol : ∀ τ, 0 < ρ τ ∧ X τ 1 = ρ τ * Real.cos (φ τ) ∧ X τ 2 = ρ τ * Real.sin (φ τ) ∧
      DifferentiableAt ℝ ρ τ ∧ DifferentiableAt ℝ φ τ) :
    ∀ τ : ℝ, IsTowerGeodesic M (E_killing4 M X X' 0) (angMom4 M (X 0) (X' 0) 0 1)
      (fun s => X s 0) ρ φ τ := by
  intro τ
  have hcons := geodesic4_conserved hM X X' X'' hMr hder hgeo τ
  have hr : r3 (space4 (X τ)) = ρ τ :=
    r3_polar_eq (hpol τ).1 (hpol τ).2.1 (hpol τ).2.2.1 (hplane τ).1
  have hvp := polar_vel_identities (fun s => (hpol s).2.1) (fun s => (hpol s).2.2.1)
    (hpol τ).2.2.2.1 (hpol τ).2.2.2.2
  have hX0' : deriv (fun s => X s 0) τ = X' τ 0 := (hder τ 0).1.deriv
  have hnormsq : normSq3 (space4 (X' τ)) = deriv ρ τ ^ 2 + ρ τ ^ 2 * deriv φ τ ^ 2 := by
    unfold normSq3 space4
    have hx1 : (X' τ 1) = deriv (fun s => X s 1) τ := (hder τ 1).1.deriv.symm
    have hx2 : (X' τ 2) = deriv (fun s => X s 2) τ := (hder τ 2).1.deriv.symm
    change X' τ 1 ^ 2 + X' τ 2 ^ 2 + X' τ 3 ^ 2 = _
    rw [(hplane τ).2, hx1, hx2, hvp.1]
    ring
  have hang : angMom4 M (X τ) (X' τ) 0 1 = ρ τ ^ 2 * psi (M / ρ τ) ^ 4 * deriv φ τ := by
    unfold angMom4
    rw [hr]
    unfold space4
    have hx2 : (X' τ 2) = deriv (fun s => X s 2) τ := (hder τ 2).1.deriv.symm
    have hx1 : (X' τ 1) = deriv (fun s => X s 1) τ := (hder τ 1).1.deriv.symm
    change psi (M / ρ τ) ^ 4 * (X τ 1 * X' τ 2 - X τ 2 * X' τ 1) = _
    rw [hx1, hx2, hvp.2]
    ring
  have hE : N (M / ρ τ) ^ 2 * deriv (fun s => X s 0) τ = E_killing4 M X X' 0 := by
    have hE0 := hcons.2.1
    unfold E_killing4 at hE0
    rw [hr, ← hX0'] at hE0
    exact hE0
  have hL : ρ τ ^ 2 * psi (M / ρ τ) ^ 4 * deriv φ τ = angMom4 M (X 0) (X' 0) 0 1 := by
    rw [← hang]
    exact (hcons.2.2.2.2 0 1).2
  have hnorm : -(N (M / ρ τ) ^ 2 * deriv (fun s => X s 0) τ ^ 2) +
      psi (M / ρ τ) ^ 4 * (deriv ρ τ ^ 2 + ρ τ ^ 2 * deriv φ τ ^ 2) = -1 := by
    have hm := hcons.2.2.2.1.trans hnorm0
    unfold metricNorm4 at hm
    rw [hr, hnormsq, ← hX0'] at hm
    linarith
  exact ⟨(hder τ 0).1.differentiableAt, (hpol τ).2.2.2.1, (hpol τ).2.2.2.2, hE, hL, hnorm⟩

/-- **Perihelion from the motion law (`geodesicEq4`):**
    for every equatorial `geodesicEq4` solution `(X, X', X'')`, its derived `IsTowerGeodesic`
    obeys the exact Binet first integral and ODE, and if bound with `(E, L)` matching `(p, e)`,
    advances by `Δφ = 6π M / p + O((M/p)²)` (`≤ 384π (M/p)²` for `9M ≤ p`). -/
theorem perihelion_from_geodesic4 (M p e : ℝ) (hM : 0 < M) (he : 0 ≤ e ∧ e < 1)
    (hp : (6 + 2 * e) * M < p) :
    ∃ Δφ : ℝ, Δφ = apsidalAngle M p e - 2 * Real.pi ∧
      -- (1) Any equatorial geodesicEq4 solution obeys the Binet first integral
      (∀ (X X' X'' : ℝ → Fin 4 → ℝ) (ρ φ u_ang u_ang' : ℝ → ℝ) τ,
        (∀ s, M < 2 * r3 (space4 (X s))) →
        (∀ s μ, HasDerivAt (fun r => X r μ) (X' s μ) s ∧ HasDerivAt (fun r => X' r μ) (X'' s μ) s) →
        (∀ s κ, geodesicEq4 M X X' X'' s κ) →
        metricNorm4 M (X 0) (X' 0) = -1 →
        (∀ s, X s 3 = 0 ∧ X' s 3 = 0) →
        (∀ s, 0 < ρ s ∧ X s 1 = ρ s * Real.cos (φ s) ∧ X s 2 = ρ s * Real.sin (φ s) ∧
          DifferentiableAt ℝ ρ s ∧ DifferentiableAt ℝ φ s) →
        angMom4 M (X 0) (X' 0) 0 1 ≠ 0 →
        (∀ᶠ s in 𝓝 τ, u_ang (φ s) = 1 / arealR M (ρ s)) →
        HasDerivAt u_ang (u_ang' (φ τ)) (φ τ) →
        u_ang' (φ τ) ^ 2 = 2 * M * u_ang (φ τ) ^ 3 - u_ang (φ τ) ^ 2 +
          (2 * M / angMom4 M (X 0) (X' 0) 0 1 ^ 2) * u_ang (φ τ) +
          (E_killing4 M X X' 0 ^ 2 - 1) / angMom4 M (X 0) (X' 0) 0 1 ^ 2) ∧
      -- (2) Any monotone half-orbit of geodesicEq4 with bound constants advances by Δφ/2 + π
      (0 < e → ∀ (X X' X'' : ℝ → Fin 4 → ℝ) (ρ φ : ℝ → ℝ) (τ₁ τ₂ : ℝ), τ₁ < τ₂ →
        (∀ s, M < 2 * r3 (space4 (X s))) →
        (∀ s μ, HasDerivAt (fun r => X r μ) (X' s μ) s ∧ HasDerivAt (fun r => X' r μ) (X'' s μ) s) →
        (∀ s κ, geodesicEq4 M X X' X'' s κ) →
        metricNorm4 M (X 0) (X' 0) = -1 →
        E_killing4 M X X' 0 = Real.sqrt (orbitE_sq M p e) →
        angMom4 M (X 0) (X' 0) 0 1 = Real.sqrt (orbitL_sq M p e) →
        (∀ s, X s 3 = 0 ∧ X' s 3 = 0) →
        (∀ s, 0 < ρ s ∧ X s 1 = ρ s * Real.cos (φ s) ∧ X s 2 = ρ s * Real.sin (φ s) ∧
          DifferentiableAt ℝ ρ s ∧ DifferentiableAt ℝ φ s) →
        arealR M (ρ τ₁) = p / (1 - e) →
        arealR M (ρ τ₂) = p / (1 + e) →
        (∀ τ ∈ Ioo τ₁ τ₂, p / (1 + e) < arealR M (ρ τ) ∧ arealR M (ρ τ) < p / (1 - e)) →
        (∀ τ ∈ Ioo τ₁ τ₂, deriv (fun s => arealR M (ρ s)) τ < 0) →
        φ τ₂ - φ τ₁ = (Δφ + 2 * Real.pi) / 2) ∧
      -- (3) Exact remainder bound for Δφ
      (0 ≤ Δφ - 6 * Real.pi * M / p ∧
       |Δφ - 6 * Real.pi * M / p| ≤
         (128 * Real.pi / Real.sqrt (1 - 2 * (3 + e) * M / p)) * (M / p) ^ 2 ∧
       (9 * M ≤ p → |Δφ - 6 * Real.pi * M / p| ≤ 384 * Real.pi * (M / p) ^ 2)) := by
  obtain ⟨Δφ, hdef, hbinet, hhalf, _, hrem⟩ := perihelion_from_the_shares M p e hM he hp
  refine ⟨Δφ, hdef, ?_, ?_, hrem⟩
  · intro X X' X'' ρ φ u_ang u_ang' τ hMr hder hgeo hnorm0 hplane hpol hL hu_eq hu_der
    have hGeo := geodesic4_equatorial_isTowerGeodesic hM.le X X' X'' ρ φ hMr hder hgeo hnorm0 hplane hpol τ
    have hρpos : 0 < ρ τ := (hpol τ).1
    have hr3 := r3_polar_eq (x := space4 (X τ)) hρpos (hpol τ).2.1 (hpol τ).2.2.1 (hplane τ).1
    have hhor : M < 2 * ρ τ := by rw [← hr3]; exact hMr τ
    exact hbinet (E_killing4 M X X' 0) (angMom4 M (X 0) (X' 0) 0 1) (fun s => X s 0) ρ φ
      u_ang u_ang' τ hρpos hhor hL hGeo hu_eq hu_der
  · intro he0 X X' X'' ρ φ τ₁ τ₂ h12 hMr hder hgeo hnorm0 hE_eq hL_eq hplane hpol hR1 hR2 hIo hmono
    have hGeo : ∀ τ ∈ Icc τ₁ τ₂,
        IsTowerGeodesic M (Real.sqrt (orbitE_sq M p e)) (Real.sqrt (orbitL_sq M p e))
          (fun s => X s 0) ρ φ τ := fun τ _ => by
      have hg := geodesic4_equatorial_isTowerGeodesic hM.le X X' X'' ρ φ hMr hder hgeo hnorm0 hplane hpol τ
      rwa [← hE_eq, ← hL_eq]
    have hρ_dom : ∀ τ ∈ Icc τ₁ τ₂, M / 2 < ρ τ := fun τ _ => by
      have hr3 := r3_polar_eq (x := space4 (X τ)) (hpol τ).1 (hpol τ).2.1 (hpol τ).2.2.1 (hplane τ).1
      linarith [hMr τ]
    exact hhalf he0 (fun s => X s 0) ρ φ τ₁ τ₂ h12 hρ_dom hGeo hR1 hR2 hIo hmono

end Mixed.Gravity.PerihelionFromTheMotion
