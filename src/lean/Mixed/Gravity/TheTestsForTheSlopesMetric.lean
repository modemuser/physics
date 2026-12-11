import Mathlib
import Mixed.Gravity.TheSlopeIntoTheMetric
import Mixed.Gravity.TheBoundOrbitExists
import Mixed.Gravity.ClassicalTestsCorollaries
import Mixed.Gravity.LightBendingFromTheRay
import Mixed.Gravity.PhotonSphereAndLastOrbit
import Mixed.Gravity.CircularOrbitsFromTheMotion

/-!
# All Classical Tests Stated for the Slope's Metric `gFromSlope U` (`TheTestsForTheSlopesMetric`)

**Records:** CRY-1686
**Shows:**
- Proves the main results (r3_radPoint, radPoint_ne_zero, metric_quantities_of_gShares4, geodesicEq_congr_of_nhds, radial_bridge_nhds, tests_for_the_slopes_metric) on the module's objects.
**Does not show:**
- Does not derive `U` from counts (`CountsToTheSlope`, `G2`) or eliminate the put-in clock/ruler rules. No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.TheTestsForTheSlopesMetric

open Filter Topology Set MeasureTheory
open Physics.Gravity.TwoRulesGiveSchwarzschild (N psi C C_eq_N_div)
open Physics.Gravity.GravityTests (index_bound shapiro_delay)
open Mixed.Gravity.EinsteinAtRestFromTheShares
  (r3 r3_pos space4 christoffel4 ricci4 einstein4 gShares4 gShares4Inv static4 static4Inv)
open Mixed.Gravity.RadialHarmonicOnTheShares (radial_harmonic_on_the_shares)
open Physics.Gravity.PerihelionFromTheShares
  (arealR apsidalAngle orbitE_sq orbitL_sq N_share_pos psi_share_pos)
open Physics.Gravity.EpicyclicPrecessionFromTheShares (V_iso)
open Mixed.Gravity.GeodesicWithAngles
  (geodesicEq4 E_killing4 metricNorm4 angMom4 metricNorm4_eq_quadForm)
open Mixed.Gravity.LightBendingFromTheRay
  (n_tower rayU0 rayDeflection bending_from_the_ray)
open Mixed.Gravity.PhotonSphereAndLastOrbit
  (V_null_iso photon_sphere_iff photon_sphere_unstable_and_impact)
open Mixed.Gravity.CircularOrbitsFromTheMotion
  (IsCircularMotion circle_in_the_motion_iff circle_forces_V_deriv_zero)
open Mixed.Gravity.ClassicalTestsCorollaries (classical_tests_collected)
open Mixed.Gravity.TheSlopeIntoTheMetric
  (gFromSlope gFromSlopeInv gFromSlope_eq_gShares4_near radial_harmonic_slope_gives_vacuum_einstein)
open Mixed.Gravity.TheBoundOrbitExists (bound_orbit_exists_for_geodesic4)

noncomputable section

/-- Metric-defined lapse `N` from `-g_{00}`. -/
def N_of_g (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (-g X 0 0)

/-- Metric-defined ruler factor `ψ²` from `g_{11}`. -/
def psi_sq_of_g (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (g X 1 1)

/-- Metric-defined coordinate light speed `N / ψ²`. -/
def C_of_g (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ) : ℝ :=
  N_of_g g X / psi_sq_of_g g X

/-- Metric-defined optical index `1 / C = ψ² / N`. -/
def n_of_g (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ) : ℝ :=
  1 / C_of_g g X

/-- Metric-defined areal radius `ρ · ψ(ρ)²` evaluated at `![0, ρ, 0, 0]`. -/
def arealR_of_g (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ) : ℝ :=
  ρ * psi_sq_of_g g ![0, ρ, 0, 0]

/-- Metric-defined null effective potential `(C / ρ)² L²`. -/
def V_null_of_g (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (L ρ : ℝ) : ℝ :=
  (C_of_g g ![0, ρ, 0, 0] / ρ) ^ 2 * L ^ 2

/-- Metric-defined massive effective potential `N² (1 + L² / (ρ² ψ⁴))`. -/
def V_iso_of_g (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (L ρ : ℝ) : ℝ :=
  N_of_g g ![0, ρ, 0, 0] ^ 2 * (1 + L ^ 2 / (ρ ^ 2 * psi_sq_of_g g ![0, ρ, 0, 0] ^ 2))

/-- 4D geodesic ODE directly from any metric pair `(g, gInv)`. -/
def geodesicEq_of_g (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X X' X'' : ℝ → Fin 4 → ℝ) (τ : ℝ) (κ : Fin 4) : Prop :=
  X'' τ κ + ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g gInv (X τ) κ μ ν * X' τ μ * X' τ ν = 0

/-- 4D metric norm directly from any `g`. -/
def metricNorm_of_g (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X V : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, g X μ ν * V μ * V ν

/-- Killing energy `-g_{00} X'⁰` directly from any `g`. -/
def E_killing_of_g (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X X' : ℝ → Fin 4 → ℝ) (τ : ℝ) : ℝ :=
  (-g (X τ) 0 0) * X' τ 0

/-- Planar angular momentum `ψ(x)² (x_i v_j - x_j v_i)` directly from `psi_sq_of_g g`. -/
def angMom_of_g (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (X V : Fin 4 → ℝ) (i j : Fin 3) : ℝ :=
  psi_sq_of_g g X ^ 2 * (X i.succ * V j.succ - X j.succ * V i.succ)

/-- Planar timelike circular geodesic at radius `ρ₀` directly from `(g, gInv)`. -/
def IsCircularMotion_of_g (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (ρ₀ : ℝ) (X X' X'' : ℝ → Fin 4 → ℝ) : Prop :=
  (∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧ HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) ∧
  (∀ τ κ, geodesicEq_of_g g gInv X X' X'' τ κ) ∧
  (∀ τ, metricNorm_of_g g (X τ) (X' τ) = -1) ∧
  (∀ τ, r3 (space4 (X τ)) = ρ₀) ∧
  (∀ τ, X τ 3 = 0) ∧
  0 < X' 0 0

private lemma r3_radPoint (ρ : ℝ) (hρ : 0 < ρ) : r3 (space4 ![0, ρ, 0, 0]) = ρ := by
  unfold r3 space4
  simp
  exact Real.sqrt_sq hρ.le

private lemma radPoint_ne_zero (ρ : ℝ) (hρ : 0 < ρ) : space4 ![0, ρ, 0, 0] ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0
  simp [space4] at h1
  linarith

private lemma metric_quantities_of_gShares4 {M : ℝ} (hM : 0 ≤ M) {X : Fin 4 → ℝ}
    (hMr : M < 2 * r3 (space4 X)) :
    N_of_g (gShares4 M) X = N (M / r3 (space4 X)) ∧
    psi_sq_of_g (gShares4 M) X = psi (M / r3 (space4 X)) ^ 2 := by
  have hx0 : space4 X ≠ 0 := by
    intro h0
    have hr0 : r3 (space4 X) = 0 := by simp [r3, h0]
    linarith
  have hposR : 0 < r3 (space4 X) := r3_pos hx0
  have hNpos : 0 < N (M / r3 (space4 X)) := N_share_pos hM hposR hMr
  have hψpos : 0 < psi (M / r3 (space4 X)) := psi_share_pos hM hposR
  constructor
  · unfold N_of_g gShares4 static4
    simp
    exact Real.sqrt_sq hNpos.le
  · unfold psi_sq_of_g gShares4 static4
    simp
    have h4 : psi (M / r3 (space4 X)) ^ 4 = (psi (M / r3 (space4 X)) ^ 2) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (by positivity)]

private lemma geodesicEq_congr_of_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X X' X'' : ℝ → Fin 4 → ℝ} {τ : ℝ}
    (hg : g =ᶠ[𝓝 (X τ)] g') (hInv : gInv =ᶠ[𝓝 (X τ)] gInv') (κ : Fin 4) :
    geodesicEq_of_g g gInv X X' X'' τ κ ↔ geodesicEq_of_g g' gInv' X X' X'' τ κ := by
  unfold geodesicEq_of_g
  have hc : ∀ α β : Fin 4, christoffel4 g gInv (X τ) κ α β = christoffel4 g' gInv' (X τ) κ α β := by
    intro α β
    unfold christoffel4
    have hI : gInv (X τ) = gInv' (X τ) := hInv.eq_of_nhds
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hp : ∀ a μ ν : Fin 4,
        Mixed.Gravity.EinsteinAtRestFromTheShares.partial4 g a (X τ) μ ν =
        Mixed.Gravity.EinsteinAtRestFromTheShares.partial4 g' a (X τ) μ ν := by
      intro a μ ν
      unfold Mixed.Gravity.EinsteinAtRestFromTheShares.partial4
      have hcomp : (fun s => g (Mixed.Gravity.EinsteinAtRestFromTheShares.update4 (X τ) a s) μ ν) =ᶠ[𝓝 (X τ a)]
          (fun s => g' (Mixed.Gravity.EinsteinAtRestFromTheShares.update4 (X τ) a s) μ ν) := by
        have hc' : ContinuousAt (fun s => Mixed.Gravity.EinsteinAtRestFromTheShares.update4 (X τ) a s) (X τ a) := by
          refine (continuous_pi fun j => ?_).continuousAt
          by_cases h : j = a
          · simp [Mixed.Gravity.EinsteinAtRestFromTheShares.update4, h]; exact continuous_id
          · simp [Mixed.Gravity.EinsteinAtRestFromTheShares.update4, h]; exact continuous_const
        have ht' : Tendsto (fun s => Mixed.Gravity.EinsteinAtRestFromTheShares.update4 (X τ) a s)
            (𝓝 (X τ a)) (𝓝 (X τ)) := by
          simpa [Mixed.Gravity.EinsteinAtRestFromTheShares.update4_eq_self] using hc'.tendsto
        exact (ht'.eventually hg).mono fun s hs => congrFun (congrFun hs μ) ν
      exact hcomp.deriv_eq
    rw [hI, hp α β lam, hp β α lam, hp lam α β]
  simp_rw [hc]

private lemma radial_bridge_nhds (U : ℝ → ℝ) (M : ℝ) (hU : ∀ ρ > 0, U ρ = M / ρ)
    (hM : 0 ≤ M) {ρ₀ : ℝ} (hρ₀ : M / 2 < ρ₀) :
    (∀ᶠ ρ in 𝓝 ρ₀, M / 2 < ρ ∧ 0 < ρ) ∧
    (fun ρ => N_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => N (M / ρ)) ∧
    (fun ρ => psi_sq_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => psi (M / ρ) ^ 2) ∧
    (fun ρ => C_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => C (M / ρ)) ∧
    (fun ρ => arealR_of_g (gFromSlope U) ρ) =ᶠ[𝓝 ρ₀] (fun ρ => arealR M ρ) ∧
    (∀ L : ℝ, V_null_of_g (gFromSlope U) L =ᶠ[𝓝 ρ₀] V_null_iso M L) ∧
    (∀ L : ℝ, V_iso_of_g (gFromSlope U) L =ᶠ[𝓝 ρ₀] V_iso M L) := by
  have hρpos : 0 < ρ₀ := by linarith
  have hdom : ∀ᶠ ρ in 𝓝 ρ₀, M / 2 < ρ ∧ 0 < ρ :=
    Filter.inter_mem (isOpen_Ioi.mem_nhds hρ₀) (isOpen_Ioi.mem_nhds hρpos)
  have hg : (fun ρ => N_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => N (M / ρ)) ∧
      (fun ρ => psi_sq_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => psi (M / ρ) ^ 2) := by
    refine ⟨hdom.mono fun ρ ⟨hMρ, hρ⟩ => ?_, hdom.mono fun ρ ⟨hMρ, hρ⟩ => ?_⟩
    · obtain ⟨hg', _⟩ := gFromSlope_eq_gShares4_near U M hU (radPoint_ne_zero ρ hρ)
      have hMr : M < 2 * r3 (space4 (![0, ρ, 0, 0] : Fin 4 → ℝ)) := by
        rw [r3_radPoint ρ hρ]; linarith
      have hm := (metric_quantities_of_gShares4 hM hMr).1
      rw [r3_radPoint ρ hρ] at hm
      unfold N_of_g at hm ⊢
      dsimp only at hm ⊢
      rw [hg'.eq_of_nhds]
      exact hm
    · obtain ⟨hg', _⟩ := gFromSlope_eq_gShares4_near U M hU (radPoint_ne_zero ρ hρ)
      have hMr : M < 2 * r3 (space4 (![0, ρ, 0, 0] : Fin 4 → ℝ)) := by
        rw [r3_radPoint ρ hρ]; linarith
      have hm := (metric_quantities_of_gShares4 hM hMr).2
      rw [r3_radPoint ρ hρ] at hm
      unfold psi_sq_of_g at hm ⊢
      dsimp only at hm ⊢
      rw [hg'.eq_of_nhds]
      exact hm
  have hC : (fun ρ => C_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => C (M / ρ)) := by
    filter_upwards [hdom, hg.1, hg.2] with ρ ⟨hMρ, hρ⟩ hN hψ
    unfold C_of_g
    rw [hN, hψ]
    have h0le : 0 ≤ M / ρ := by positivity
    have h1 : -2 < M / ρ := by linarith
    have h2 : M / ρ < 2 := (div_lt_iff₀ hρ).2 (by linarith)
    exact (C_eq_N_div h1 h2).symm
  have hR : (fun ρ => arealR_of_g (gFromSlope U) ρ) =ᶠ[𝓝 ρ₀] (fun ρ => arealR M ρ) := by
    filter_upwards [hg.2] with ρ hψ
    unfold arealR_of_g arealR
    rw [hψ]
  have hVn : ∀ L : ℝ, V_null_of_g (gFromSlope U) L =ᶠ[𝓝 ρ₀] V_null_iso M L := by
    intro L
    filter_upwards [hg.1, hg.2] with ρ hN hψ
    unfold V_null_of_g C_of_g V_null_iso
    rw [hN, hψ]
    ring
  have hVi : ∀ L : ℝ, V_iso_of_g (gFromSlope U) L =ᶠ[𝓝 ρ₀] V_iso M L := by
    intro L
    filter_upwards [hg.1, hg.2] with ρ hN hψ
    unfold V_iso_of_g V_iso
    rw [hN, hψ]
    have hsq : (psi (M / ρ) ^ 2) ^ 2 = psi (M / ρ) ^ 4 := by ring
    rw [hsq]
  exact ⟨hdom, hg.1, hg.2, hC, hR, hVn, hVi⟩

/-- **Main theorem (`G1`, Queue `G1`):**
    For any slope `U : ℝ → ℝ` solving `U'' + (2/ρ) U' = 0` on `(0, ∞)`, `U → 0` at `∞`, and
    Gauss flux `4πM` (`0 < M`), the metric `(gFromSlope U, gFromSlopeInv U)` built directly from `U`
    satisfies ALL classical GR tests via `gFromSlope_eq_gShares4_near` (no test stated for
    `gShares4 M` alone):
    1. Local equivalence with `gShares4 M` and vacuum Einstein `ricci4 = 0`, `einstein4 = 0` for
       `M < 2 r3 (space4 X)`.
    2. Metric quantities `N_of_g`, `psi_sq_of_g`, `C_of_g`, `n_of_g`, `arealR_of_g` at all `ρ > M/2`,
       light bending `4M/b + O((M/b)²)` for the metric's index, and Shapiro delay.
    3. Photon sphere at `arealR_of_g (gFromSlope U) ρ₀ = 3M` (`deriv (V_null_of_g ...) = 0` and
       `V_null'' < 0`).
    4. Massive circular geodesic motions `IsCircularMotion_of_g (gFromSlope U) (gFromSlopeInv U)`
       exist iff `3M < arealR_of_g (gFromSlope U) ρ₀`, and are stable iff `6M < arealR_of_g`.
    5. Global `C²` equatorial bound orbit solving `geodesicEq_of_g (gFromSlope U) (gFromSlopeInv U)`
       with `metricNorm_of_g = -1`, conserved `E_killing_of_g` and `angMom_of_g`, and perihelion
       advance `6πM/p + O((M/p)²)` for all `0 ≤ e < 1`, `(6 + 2e)M < p`. -/
theorem tests_for_the_slopes_metric
    (U : ℝ → ℝ)
    (hODE : ∀ ρ > 0, HasDerivAt (fun r => deriv U r) (-(2 / ρ) * deriv U ρ) ρ ∧
      DifferentiableAt ℝ U ρ)
    (hTop : Tendsto U atTop (𝓝 0))
    (M : ℝ) (hM : 0 < M)
    (hFlux : ∃ ρ₀ > 0, -4 * Real.pi * ρ₀ ^ 2 * deriv U ρ₀ = 4 * Real.pi * M) :
    -- (1) Slope U = M/ρ, local agreement with gShares4 M, and vacuum Einstein for gFromSlope U
    ((∀ ρ > 0, U ρ = M / ρ) ∧
     (∀ X : Fin 4 → ℝ, M < 2 * r3 (space4 X) →
       (gFromSlope U =ᶠ[𝓝 X] gShares4 M) ∧
       gFromSlope U X * gFromSlopeInv U X = 1 ∧
       ∀ μ ν : Fin 4,
         ricci4 (gFromSlope U) (gFromSlopeInv U) X μ ν = 0 ∧
         einstein4 (gFromSlope U) (gFromSlopeInv U) X μ ν = 0)) ∧
    -- (2) Metric lapse, ruler, light speed, optical index, light bending 4M/b, Shapiro delay
    ((∀ ρ : ℝ, M / 2 < ρ →
       N_of_g (gFromSlope U) ![0, ρ, 0, 0] = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) ∧
       psi_sq_of_g (gFromSlope U) ![0, ρ, 0, 0] = (1 + M / (2 * ρ)) ^ 2 ∧
       C_of_g (gFromSlope U) ![0, ρ, 0, 0] = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) ^ 3 ∧
       n_of_g (gFromSlope U) ![0, ρ, 0, 0] = n_tower M ρ ∧
       arealR_of_g (gFromSlope U) ρ = arealR M ρ) ∧
     (∀ b : ℝ, 0 < b → 27 * M ^ 2 < b ^ 2 →
       let Δφ := rayDeflection (M * rayU0 M b)
       0 ≤ Δφ - 4 * M / b ∧
       (6 * M ≤ b → |Δφ - 4 * M / b| ≤ (36 * Real.pi + 16) * (M / b) ^ 2)) ∧
     (∀ b x₁ x₂ : ℝ, 0 < b →
       ∫ x in x₁..x₂, (1 + 2 * M / Real.sqrt (x ^ 2 + b ^ 2)) =
         (x₂ - x₁) + 2 * M * Real.log ((x₂ + Real.sqrt (x₂ ^ 2 + b ^ 2)) /
           (x₁ + Real.sqrt (x₁ ^ 2 + b ^ 2))))) ∧
    -- (3) Photon sphere at arealR_of_g = 3M and instability V_null'' < 0
    (∀ L ρ₀ : ℝ, M / 2 < ρ₀ → L ≠ 0 →
      (deriv (V_null_of_g (gFromSlope U) L) ρ₀ = 0 ↔
        arealR_of_g (gFromSlope U) ρ₀ = 3 * M) ∧
      (arealR_of_g (gFromSlope U) ρ₀ = 3 * M →
        deriv (deriv (V_null_of_g (gFromSlope U) L)) ρ₀ < 0)) ∧
    -- (4) Massive circular motions for gFromSlope U exist iff R > 3M, stable iff R > 6M
    (∀ ρ₀ m : ℝ, M / 2 < ρ₀ → 0 < m →
      ((∃ X X' X'' : ℝ → Fin 4 → ℝ,
          IsCircularMotion_of_g (gFromSlope U) (gFromSlopeInv U) ρ₀ X X' X'') ↔
        3 * M < arealR_of_g (gFromSlope U) ρ₀) ∧
      (∀ X X' X'' : ℝ → Fin 4 → ℝ,
        IsCircularMotion_of_g (gFromSlope U) (gFromSlopeInv U) ρ₀ X X' X'' →
        (0 < deriv (deriv (V_iso_of_g (gFromSlope U) (angMom_of_g (gFromSlope U) (X 0) (X' 0) 0 1))) ρ₀ ↔
          6 * M < arealR_of_g (gFromSlope U) ρ₀))) ∧
    -- (5) Global C² bound orbit solving geodesicEq_of_g (gFromSlope U) + perihelion 6πM/p
    (∀ p e : ℝ, 0 ≤ e → e < 1 → (6 + 2 * e) * M < p →
      let Δφ := apsidalAngle M p e - 2 * Real.pi
      (0 ≤ Δφ - 6 * Real.pi * M / p ∧
        (9 * M ≤ p → |Δφ - 6 * Real.pi * M / p| ≤ 384 * Real.pi * (M / p) ^ 2)) ∧
      ∃ X X' X'' : ℝ → Fin 4 → ℝ, ∃ ρ φ : ℝ → ℝ, ∃ τ₁ τ₂ : ℝ,
        0 < τ₁ ∧ τ₁ < τ₂ ∧
        (∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧ HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) ∧
        (∀ τ κ, geodesicEq_of_g (gFromSlope U) (gFromSlopeInv U) X X' X'' τ κ) ∧
        (∀ τ, M < 2 * r3 (space4 (X τ))) ∧
        metricNorm_of_g (gFromSlope U) (X 0) (X' 0) = -1 ∧
        E_killing_of_g (gFromSlope U) X X' 0 = Real.sqrt (orbitE_sq M p e) ∧
        angMom_of_g (gFromSlope U) (X 0) (X' 0) 0 1 = Real.sqrt (orbitL_sq M p e) ∧
        arealR_of_g (gFromSlope U) (ρ 0) = p / (1 - e) ∧
        arealR_of_g (gFromSlope U) (ρ τ₁) = p / (1 + e) ∧
        arealR_of_g (gFromSlope U) (ρ τ₂) = p / (1 - e) ∧
        φ τ₂ - φ 0 = apsidalAngle M p e) := by
  have hVac := radial_harmonic_slope_gives_vacuum_einstein U hODE hTop M hM.le hFlux
  have hU : ∀ ρ > 0, U ρ = M / ρ := fun ρ hρ => (hVac.1 ρ hρ).1
  have hColl := classical_tests_collected
  refine ⟨⟨hU, hVac.2⟩, ⟨?_, fun b hb h27 => hColl.2.1 M b hM hb h27, fun b x₁ x₂ hb => hColl.2.2.2.1 M b x₁ x₂ hb⟩, ?_, ?_, ?_⟩
  · intro ρ hρ₀
    have hρ : 0 < ρ := by linarith
    have hbr := radial_bridge_nhds U M hU hM.le hρ₀
    have hN := hbr.2.1.eq_of_nhds
    have hψ := hbr.2.2.1.eq_of_nhds
    have hC := hbr.2.2.2.1.eq_of_nhds
    have hR := hbr.2.2.2.2.1.eq_of_nhds
    have hUpos : 0 < M / ρ := by positivity
    have hU1 : -2 < M / ρ := by linarith
    have hU2 : M / ρ < 2 := (div_lt_iff₀ hρ).2 (by linarith)
    refine ⟨?_, ?_, ?_, ?_, hR⟩
    · rw [hN, ← (hVac.1 ρ hρ).1]; exact (hVac.1 ρ hρ).2.2.2.2 hU1
    · rw [hψ, ← (hVac.1 ρ hρ).1, (hVac.1 ρ hρ).2.2.2.1]
    · rw [hC]
      have hdivpos : 0 < M / (2 * ρ) := by positivity
      have hlc := hColl.1 (M / (2 * ρ)) (by linarith) (by rw [div_lt_one (by positivity)]; linarith)
      have h2m : 2 * (M / (2 * ρ)) = M / ρ := by field_simp [hρ.ne']
      rw [h2m] at hlc
      exact hlc.2
    · unfold n_of_g C_of_g n_tower
      show 1 / (N_of_g (gFromSlope U) ![0, ρ, 0, 0] / psi_sq_of_g (gFromSlope U) ![0, ρ, 0, 0]) = 1 / C (M / ρ)
      rw [← hC]; rfl
  · intro L ρ₀ hρ₀ hL
    have hbr := radial_bridge_nhds U M hU hM.le hρ₀
    have hVn := hbr.2.2.2.2.2.1 L
    have hR := hbr.2.2.2.2.1.eq_of_nhds
    have hd1 : deriv (V_null_of_g (gFromSlope U) L) ρ₀ = deriv (V_null_iso M L) ρ₀ := hVn.deriv_eq
    have hd2 : deriv (deriv (V_null_of_g (gFromSlope U) L)) ρ₀ =
        deriv (deriv (V_null_iso M L)) ρ₀ := by
      have hfn : deriv (V_null_of_g (gFromSlope U) L) =ᶠ[𝓝 ρ₀] deriv (V_null_iso M L) :=
        hVn.deriv
      exact hfn.deriv_eq
    rw [hd1, hd2, hR]
    exact ⟨(photon_sphere_iff M L ρ₀ hM hρ₀ hL).1, fun h3 =>
      (photon_sphere_unstable_and_impact M L ρ₀ hM hρ₀ h3 hL).2.1⟩
  · intro ρ₀ m hρ₀ _hm
    have hbr := radial_bridge_nhds U M hU hM.le hρ₀
    have hR := hbr.2.2.2.2.1.eq_of_nhds
    have heqv : ∀ X X' X'' : ℝ → Fin 4 → ℝ,
        IsCircularMotion_of_g (gFromSlope U) (gFromSlopeInv U) ρ₀ X X' X'' ↔
        ((∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧ HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) ∧
         (∀ τ κ, geodesicEq4 M X X' X'' τ κ) ∧
         (∀ τ, metricNorm4 M (X τ) (X' τ) = -1) ∧
         (∀ τ, r3 (space4 (X τ)) = ρ₀) ∧
         (∀ τ, X τ 3 = 0) ∧
         0 < X' 0 0) := by
      intro X X' X''
      constructor <;> rintro ⟨hder, hgeo, hnorm, hrad, hpl, hpos⟩ <;> refine ⟨hder, ?_, ?_, hrad, hpl, hpos⟩
      · intro τ κ
        have hMr : M < 2 * r3 (space4 (X τ)) := by rw [hrad τ]; linarith
        have hx : space4 (X τ) ≠ 0 := by
          intro h0; have hr0 : r3 (space4 (X τ)) = 0 := by simp [r3, h0]
          linarith
        obtain ⟨hg, hInv⟩ := gFromSlope_eq_gShares4_near U M hU hx
        exact (geodesicEq_congr_of_nhds hg hInv κ).mp (hgeo τ κ)
      · intro τ
        have hMr : M < 2 * r3 (space4 (X τ)) := by rw [hrad τ]; linarith
        have hx : space4 (X τ) ≠ 0 := by
          intro h0; have hr0 : r3 (space4 (X τ)) = 0 := by simp [r3, h0]
          linarith
        obtain ⟨hg, _⟩ := gFromSlope_eq_gShares4_near U M hU hx
        rw [← hnorm τ, metricNorm4_eq_quadForm]; unfold metricNorm_of_g; rw [hg.eq_of_nhds]
      · intro τ κ
        have hMr : M < 2 * r3 (space4 (X τ)) := by rw [hrad τ]; linarith
        have hx : space4 (X τ) ≠ 0 := by
          intro h0; have hr0 : r3 (space4 (X τ)) = 0 := by simp [r3, h0]
          linarith
        obtain ⟨hg, hInv⟩ := gFromSlope_eq_gShares4_near U M hU hx
        exact (geodesicEq_congr_of_nhds hg hInv κ).mpr (hgeo τ κ)
      · intro τ
        have hMr : M < 2 * r3 (space4 (X τ)) := by rw [hrad τ]; linarith
        have hx : space4 (X τ) ≠ 0 := by
          intro h0; have hr0 : r3 (space4 (X τ)) = 0 := by simp [r3, h0]
          linarith
        obtain ⟨hg, _⟩ := gFromSlope_eq_gShares4_near U M hU hx
        rw [← hnorm τ, metricNorm4_eq_quadForm]; unfold metricNorm_of_g; rw [hg.eq_of_nhds]
    have hang_eq : ∀ X X' : ℝ → Fin 4 → ℝ,
        r3 (space4 (X 0)) = ρ₀ →
        angMom_of_g (gFromSlope U) (X 0) (X' 0) 0 1 = angMom4 M (X 0) (X' 0) 0 1 := by
      intro X X' hrad0
      have hx : space4 (X 0) ≠ 0 := by
        intro h0; have hr0 : r3 (space4 (X 0)) = 0 := by simp [r3, h0]
        linarith
      have hMr0 : M < 2 * r3 (space4 (X 0)) := by rw [hrad0]; linarith
      obtain ⟨hg, _⟩ := gFromSlope_eq_gShares4_near U M hU hx
      unfold angMom_of_g angMom4
      rw [show psi_sq_of_g (gFromSlope U) (X 0) = psi_sq_of_g (gShares4 M) (X 0) by
        unfold psi_sq_of_g; rw [hg.eq_of_nhds]]
      rw [(metric_quantities_of_gShares4 hM.le hMr0).2]
      have h4 : (psi (M / r3 (space4 (X 0))) ^ 2) ^ 2 = psi (M / r3 (space4 (X 0))) ^ 4 := by ring
      rw [h4]
      rfl
    rw [hR]
    constructor
    · constructor
      · rintro ⟨X, X', X'', h⟩
        obtain ⟨hder, hgeo, hnorm, hrad, hpl, _⟩ := (heqv X X' X'').mp h
        have hV := circle_forces_V_deriv_zero hM hρ₀ X X' X'' hder hgeo hnorm hrad hpl 0
        exact ((Mixed.Gravity.PhotonSphereAndLastOrbit.V_iso_circular_iff_all
          M (angMom4 M (X 0) (X' 0) 0 1) ρ₀ hM hρ₀).1 hV).1
      · intro hR3
        obtain ⟨hρ', hRe, X, X', X'', hder, hgeo, hnorm, hrad, hpl, hpos, _⟩ :=
          Mixed.Gravity.CircularOrbitsFromTheMotion.exists_circular_motion M (arealR M ρ₀) hM hR3
        have hρeq : Physics.Gravity.EpicyclicPrecessionFromTheShares.isoRho M (arealR M ρ₀) = ρ₀ :=
          Physics.Gravity.EpicyclicPrecessionFromTheShares.arealR_unique M _ ρ₀ hM.le hρ' hρ₀ hRe
        rw [hρeq] at hrad
        exact ⟨X, X', X'', (heqv X X' X'').mpr ⟨hder, hgeo, hnorm, hrad, hpl, hpos⟩⟩
    · intro X X' X'' h
      obtain ⟨hder, hgeo, hnorm, hrad, hpl, _⟩ := (heqv X X' X'').mp h
      have hV := circle_forces_V_deriv_zero hM hρ₀ X X' X'' hder hgeo hnorm hrad hpl 0
      set L := angMom4 M (X 0) (X' 0) 0 1
      have hVi2 : deriv (deriv (V_iso_of_g (gFromSlope U) L)) ρ₀ =
          deriv (deriv (V_iso M L)) ρ₀ :=
        (hbr.2.2.2.2.2.2 L).deriv.deriv_eq
      rw [hang_eq X X' (hrad 0), hVi2]
      exact (Mixed.Gravity.PhotonSphereAndLastOrbit.V_iso_stable_iff M L ρ₀ hM hρ₀ hV).1
  · intro p e he0 he1 hp
    obtain ⟨X, X', X'', ρ, φ, τ₁, τ₂, ht1, ht2, hder, hgeo, hMr, hnorm0, hEkill, hang, hpl, hpol,
      hR0, hR1, hR2, _, _, hphi2, ⟨Δφ, hΔφ, _, hrem⟩⟩ := bound_orbit_exists_for_geodesic4 hM he0 he1 hp
    have hr3_eq : ∀ τ : ℝ, r3 (space4 (X τ)) = ρ τ := by
      intro τ
      obtain ⟨hρp, hx1, hx2, _, _⟩ := hpol τ
      have hx3 := (hpl τ).1
      unfold r3 space4
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
      rw [h3, hx1, hx2, hx3]
      have htrig := Real.cos_sq_add_sin_sq (φ τ)
      have hs : (ρ τ * Real.cos (φ τ)) ^ 2 + (ρ τ * Real.sin (φ τ)) ^ 2 + 0 ^ 2 = ρ τ ^ 2 := by
        linear_combination ρ τ ^ 2 * htrig
      rw [hs, Real.sqrt_sq hρp.le]
    have hR_eq : ∀ τ : ℝ, arealR_of_g (gFromSlope U) (ρ τ) = arealR M (ρ τ) := by
      intro τ
      have hMρ : M / 2 < ρ τ := by have := hMr τ; rw [hr3_eq τ] at this; linarith
      exact (radial_bridge_nhds U M hU hM.le hMρ).2.2.2.2.1.eq_of_nhds
    refine ⟨?_, X, X', X'', ρ, φ, τ₁, τ₂, ht1, ht2, hder, ?_, hMr, ?_, ?_, ?_, ?_, ?_, ?_, hphi2⟩
    · rw [← hΔφ]
      exact ⟨hrem.1, hrem.2.2⟩
    · intro τ κ
      have hx : space4 (X τ) ≠ 0 := by
        intro h0; have hr0 : r3 (space4 (X τ)) = 0 := by simp [r3, h0]
        linarith [hMr τ]
      obtain ⟨hg, hInv⟩ := gFromSlope_eq_gShares4_near U M hU hx
      exact (geodesicEq_congr_of_nhds hg hInv κ).mpr (hgeo τ κ)
    · have hx : space4 (X 0) ≠ 0 := by
        intro h0; have hr0 : r3 (space4 (X 0)) = 0 := by simp [r3, h0]
        linarith [hMr 0]
      obtain ⟨hg, _⟩ := gFromSlope_eq_gShares4_near U M hU hx
      unfold metricNorm_of_g; rw [hg.eq_of_nhds, ← metricNorm4_eq_quadForm]; exact hnorm0
    · have hx : space4 (X 0) ≠ 0 := by
        intro h0; have hr0 : r3 (space4 (X 0)) = 0 := by simp [r3, h0]
        linarith [hMr 0]
      obtain ⟨hg, _⟩ := gFromSlope_eq_gShares4_near U M hU hx
      unfold E_killing_of_g; rw [hg.eq_of_nhds]
      have h00 : -gShares4 M (X 0) 0 0 = N (M / r3 (space4 (X 0))) ^ 2 := by
        unfold gShares4 static4; simp
      rw [h00]; exact hEkill
    · have hx : space4 (X 0) ≠ 0 := by
        intro h0; have hr0 : r3 (space4 (X 0)) = 0 := by simp [r3, h0]
        linarith [hMr 0]
      obtain ⟨hg, _⟩ := gFromSlope_eq_gShares4_near U M hU hx
      unfold angMom_of_g
      rw [show psi_sq_of_g (gFromSlope U) (X 0) = psi_sq_of_g (gShares4 M) (X 0) by
        unfold psi_sq_of_g; rw [hg.eq_of_nhds]]
      rw [(metric_quantities_of_gShares4 hM.le (hMr 0)).2]
      have h4 : (psi (M / r3 (space4 (X 0))) ^ 2) ^ 2 = psi (M / r3 (space4 (X 0))) ^ 4 := by ring
      rw [h4]; exact hang
    · rw [hR_eq 0]; exact hR0
    · rw [hR_eq τ₁]; exact hR1
    · rw [hR_eq τ₂]; exact hR2

end

end Mixed.Gravity.TheTestsForTheSlopesMetric
