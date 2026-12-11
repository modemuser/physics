import Mathlib
import Mixed.Gravity.TheJoinOutsideARadius
import Mixed.Gravity.TheTestsForTheSlopesMetric

/-!
# The classical tests for the join's metric, outside a radius

**Records:** CRY-1702
**Shows:**
- `the_tests_outside_a_radius`, with exactly the hypotheses of `the_join_outside_a_radius`, for `g = gFromSlope (fun s => 2 * (ω s - α s))` and its inverse `gInv = gFromSlopeInv (fun s => 2 * (ω s - α s))`:
- (a) for `ρ > ρ₁`, read off `g` at `![0, ρ, 0, 0]`: the clock `N = (1 - M/(2ρ))/(1 + M/(2ρ))`, the ruler `ψ² = (1 + M/(2ρ))²`, light's speed `(1 - M/(2ρ))/(1 + M/(2ρ))³`, the index `n chain M ρ`, and the areal radius `arealR M ρ`.
- (b) light's circle, for `ρ₀ > ρ₁`, `L ≠ 0`: the derivative of the null potential of `g` vanishes iff the areal radius of `g` is `3M`, and there its second derivative is negative.
- (c) for `ρ₀ > ρ₁`: a circular geodesic of `(g, gInv)` at `ρ₀` exists iff the areal radius of `g` is above `3M`, and it is stable (second derivative of the potential of `g` positive) iff the areal radius is above `6M`.
- (d) the bound orbit: for `0 ≤ e < 1`, `(6 + 2e) M < p`, the curve of `TheBoundOrbitExists.bound_orbit_exists_for_geodesic4` with EVERY conjunct of that theorem (the relation of `ρ` and `φ` to the curve, the plane, the areal radii at the turning points, the descent, the apsidal angle and the perihelion bounds; the.
**Does not show:**
- That the bound orbit of (d) stays beyond `ρ₁` at every `τ`. The source theorem bounds the orbit's areal radius only on the first half turn `(0, τ₁)` and gives `M/2 < ρ τ` for all `τ`; so the condition `ρ₁ < ρ τ` is carried, `τ` by `τ`, as a hypothesis.
- Light bending and the delay of earlier stage's part (2): there they are statements about the index `n chain` and an integral, not about a metric, so nothing is to be carried over. A ray that stays beyond `ρ₁` is not treated.
- A witness: the theorem has no hypothesis beyond those of `the_join_outside_a_radius`, whose witness is `the_join_has_a_witness`.
- Everything `TheJoinOutsideARadius` does not show: why the excess is radial harmonic, the two rules, whole counts, anything at or inside `ρ₁`. No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.TheTestsOutsideARadius

open Filter Topology Set
open Physics.Gravity.TwoRulesGiveSchwarzschild (N psi)
open Mixed.Gravity.RadialHarmonicOnTheShares (radial_harmonic_iff)
open Mixed.Gravity.EinsteinAtRestFromTheShares
  (r3 continuous_r3 space4 christoffel4 static4 static4Inv gShares4 gShares4Inv)
open Physics.Gravity.PerihelionFromTheShares
  (arealR apsidalAngle orbitE_sq orbitL_sq psi_share_pos)
open Mixed.Gravity.GeodesicWithAngles
  (geodesicEq4 E_killing4 metricNorm4 angMom4 metricNorm4_eq_quadForm)
open Mixed.Gravity.LightBendingFromTheRay (n_tower)
open Mixed.Gravity.TheSlopeIntoTheMetric (gFromSlope gFromSlopeInv)
open Mixed.Gravity.TheBoundOrbitExists (bound_orbit_exists_for_geodesic4)
open Mixed.Gravity.TheTestsForTheSlopesMetric
open Mixed.Gravity.TheJoinOutsideARadius
  (continuous_space4 christoffel4_congr_nhds the_join_outside_a_radius)

/-! ## Two metrics that agree at a point, or near it, give the same quantities there -/

lemma point_quantities_congr {g g' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {X : Fin 4 → ℝ}
    (h : g X = g' X) :
    N_of_g g X = N_of_g g' X ∧ psi_sq_of_g g X = psi_sq_of_g g' X ∧
    C_of_g g X = C_of_g g' X ∧ n_of_g g X = n_of_g g' X := by
  unfold n_of_g C_of_g N_of_g psi_sq_of_g
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma arealR_of_g_congr {g g' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {ρ : ℝ}
    (h : g ![0, ρ, 0, 0] = g' ![0, ρ, 0, 0]) :
    arealR_of_g g ρ = arealR_of_g g' ρ := by
  unfold arealR_of_g psi_sq_of_g
  rw [h]

lemma V_null_of_g_congr {g g' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {ρ : ℝ}
    (h : g ![0, ρ, 0, 0] = g' ![0, ρ, 0, 0]) (L : ℝ) :
    V_null_of_g g L ρ = V_null_of_g g' L ρ := by
  unfold V_null_of_g C_of_g N_of_g psi_sq_of_g
  rw [h]

lemma V_iso_of_g_congr {g g' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {ρ : ℝ}
    (h : g ![0, ρ, 0, 0] = g' ![0, ρ, 0, 0]) (L : ℝ) :
    V_iso_of_g g L ρ = V_iso_of_g g' L ρ := by
  unfold V_iso_of_g N_of_g psi_sq_of_g
  rw [h]

lemma angMom_of_g_congr {g g' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {X : Fin 4 → ℝ}
    (h : g X = g' X) (V : Fin 4 → ℝ) (i j : Fin 3) :
    angMom_of_g g X V i j = angMom_of_g g' X V i j := by
  unfold angMom_of_g psi_sq_of_g
  rw [h]

lemma metricNorm_of_g_congr {g g' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {X : Fin 4 → ℝ}
    (h : g X = g' X) (V : Fin 4 → ℝ) :
    metricNorm_of_g g X V = metricNorm_of_g g' X V := by
  unfold metricNorm_of_g
  rw [h]

lemma geodesicEq_of_g_congr_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X X' X'' : ℝ → Fin 4 → ℝ} {τ : ℝ}
    (hg : g =ᶠ[𝓝 (X τ)] g') (hInv : gInv =ᶠ[𝓝 (X τ)] gInv') (κ : Fin 4) :
    geodesicEq_of_g g gInv X X' X'' τ κ ↔ geodesicEq_of_g g' gInv' X X' X'' τ κ := by
  have hc : ∀ μ ν : Fin 4,
      christoffel4 g gInv (X τ) κ μ ν = christoffel4 g' gInv' (X τ) κ μ ν :=
    fun μ ν => christoffel4_congr_nhds hg hInv κ μ ν
  unfold geodesicEq_of_g
  simp_rw [hc]

/-- Two metric pairs that agree near every point of the sphere of radius `ρ₀` have the same
circular motions at `ρ₀`. -/
lemma isCircularMotion_of_g_congr {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {ρ₀ : ℝ}
    (h : ∀ Y : Fin 4 → ℝ, r3 (space4 Y) = ρ₀ → g =ᶠ[𝓝 Y] g' ∧ gInv =ᶠ[𝓝 Y] gInv')
    (X X' X'' : ℝ → Fin 4 → ℝ) :
    IsCircularMotion_of_g g gInv ρ₀ X X' X'' → IsCircularMotion_of_g g' gInv' ρ₀ X X' X'' := by
  rintro ⟨hder, hgeo, hnorm, hrad, hpl, hpos⟩
  refine ⟨hder, fun τ κ => ?_, fun τ => ?_, hrad, hpl, hpos⟩
  · obtain ⟨h1, h2⟩ := h (X τ) (hrad τ)
    exact (geodesicEq_of_g_congr_nhds h1 h2 κ).mp (hgeo τ κ)
  · rw [← hnorm τ]
    exact (metricNorm_of_g_congr (h (X τ) (hrad τ)).1.eq_of_nhds (X' τ)).symm

lemma r3_radPoint (ρ : ℝ) (hρ : 0 < ρ) : r3 (space4 ![0, ρ, 0, 0]) = ρ := by
  unfold r3 space4
  simp
  exact Real.sqrt_sq hρ.le

/-! ## The tests -/

/-- **The classical tests for the join's metric, beyond `ρ₁`.** Hypotheses: exactly those of
`the_join_outside_a_radius`. For `g = gFromSlope (fun s => 2 * (ω s - α s))` and its inverse:
(a) clock, ruler, light speed, index and areal radius at every `ρ > ρ₁`; (b) light's circle at
areal radius `3M`; (c) circular geodesics exist iff the areal radius is above `3M` and are
stable iff it is above `6M`; (d) the bound orbit of the shares' metric, with every conjunct of
its existence theorem, solves the geodesic equation of `g` at every `τ` at which it is beyond
`ρ₁`, with the same norm, Killing energy, angular momentum and areal radius. -/
theorem the_tests_outside_a_radius
    (α ω : ℝ → ℝ) (ρ₁ M : ℝ) (hρ₁ : 0 ≤ ρ₁) (hM : 0 < M)
    (hsum : ∀ ρ > ρ₁, α ρ + ω ρ = 1)
    (hα : ∀ ρ > ρ₁, 0 < α ρ)
    (hODE : ∀ ρ > ρ₁,
      HasDerivAt (fun r => deriv (fun s => ω s - α s) r)
        (-(2 / ρ) * deriv (fun s => ω s - α s) ρ) ρ ∧
      DifferentiableAt ℝ (fun s => ω s - α s) ρ)
    (hTop : Tendsto (fun s => ω s - α s) atTop (𝓝 0))
    (hFlux : ∃ ρ₀ > ρ₁,
      -4 * Real.pi * ρ₀ ^ 2 * deriv (fun s => ω s - α s) ρ₀ = 2 * Real.pi * M) :
    ∀ g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
      g = gFromSlope (fun s => 2 * (ω s - α s)) →
      gInv = gFromSlopeInv (fun s => 2 * (ω s - α s)) →
    -- (a) clock, ruler, light speed, index, areal radius
    (∀ ρ : ℝ, ρ₁ < ρ →
      N_of_g g ![0, ρ, 0, 0] = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) ∧
      psi_sq_of_g g ![0, ρ, 0, 0] = (1 + M / (2 * ρ)) ^ 2 ∧
      C_of_g g ![0, ρ, 0, 0] = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) ^ 3 ∧
      n_of_g g ![0, ρ, 0, 0] = n_tower M ρ ∧
      arealR_of_g g ρ = arealR M ρ) ∧
    -- (b) light's circle
    (∀ L ρ₀ : ℝ, ρ₁ < ρ₀ → L ≠ 0 →
      (deriv (V_null_of_g g L) ρ₀ = 0 ↔ arealR_of_g g ρ₀ = 3 * M) ∧
      (arealR_of_g g ρ₀ = 3 * M → deriv (deriv (V_null_of_g g L)) ρ₀ < 0)) ∧
    -- (c) circular geodesics: exist iff R > 3M, stable iff R > 6M
    (∀ ρ₀ : ℝ, ρ₁ < ρ₀ →
      ((∃ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion_of_g g gInv ρ₀ X X' X'') ↔
        3 * M < arealR_of_g g ρ₀) ∧
      (∀ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion_of_g g gInv ρ₀ X X' X'' →
        (0 < deriv (deriv (V_iso_of_g g (angMom_of_g g (X 0) (X' 0) 0 1))) ρ₀ ↔
          6 * M < arealR_of_g g ρ₀))) ∧
    -- (d) the bound orbit, and where it is beyond ρ₁ it is a geodesic of g
    (∀ p e : ℝ, 0 ≤ e → e < 1 → (6 + 2 * e) * M < p →
      ∃ X X' X'' : ℝ → Fin 4 → ℝ, ∃ ρ φ : ℝ → ℝ, ∃ τ₁ τ₂ : ℝ,
        (0 < τ₁ ∧ τ₁ < τ₂ ∧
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
          (9 * M ≤ p → |Δφ - 6 * Real.pi * M / p| ≤ 384 * Real.pi * (M / p) ^ 2))) ∧
        (∀ τ, ρ₁ < ρ τ →
          r3 (space4 (X τ)) = ρ τ ∧
          (∀ κ, geodesicEq_of_g g gInv X X' X'' τ κ) ∧
          metricNorm_of_g g (X τ) (X' τ) = metricNorm4 M (X τ) (X' τ) ∧
          E_killing_of_g g X X' τ = E_killing4 M X X' τ ∧
          angMom_of_g g (X τ) (X' τ) 0 1 = angMom4 M (X τ) (X' τ) 0 1 ∧
          arealR_of_g g (ρ τ) = arealR M (ρ τ))) := by
  rintro g gInv rfl rfl
  obtain ⟨hsh, hρ₁M, -⟩ :=
    the_join_outside_a_radius α ω ρ₁ M hρ₁ hM hsum hα hODE hTop hFlux
  have hU : ∀ ρ > ρ₁, 2 * (ω ρ - α ρ) = M / ρ := by
    intro ρ hρ
    rw [(hsh ρ hρ).1]
    have hρ0 : ρ ≠ 0 := (lt_of_le_of_lt hρ₁ hρ).ne'
    field_simp [hρ0]
  -- the comparison metric: the slope M/ρ on all ρ > 0, to which Batch 28's theorem applies
  have hODE₀ : ∀ ρ > 0,
      HasDerivAt (fun r => deriv (fun s : ℝ => M / s) r)
        (-(2 / ρ) * deriv (fun s : ℝ => M / s) ρ) ρ ∧
      DifferentiableAt ℝ (fun s : ℝ => M / s) ρ :=
    (radial_harmonic_iff _).2 ⟨0, M, fun ρ _ => by ring⟩
  have hTop₀ : Tendsto (fun s : ℝ => M / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hFlux₀ : ∃ ρ₀ > 0,
      -4 * Real.pi * ρ₀ ^ 2 * deriv (fun s : ℝ => M / s) ρ₀ = 4 * Real.pi * M := by
    refine ⟨1, one_pos, ?_⟩
    have hd : HasDerivAt (fun s : ℝ => M / s) (-M) 1 := by
      have h := (hasDerivAt_const (1 : ℝ) M).div (hasDerivAt_id' (1 : ℝ)) one_ne_zero
      refine h.congr_deriv ?_
      ring
    rw [hd.deriv]
    ring
  have T := tests_for_the_slopes_metric (fun s : ℝ => M / s) hODE₀ hTop₀ M hM hFlux₀
  -- the join's metric is the comparison metric, and the shares' metric, at every point beyond ρ₁
  have hS : ∀ Y : Fin 4 → ℝ, ρ₁ < r3 (space4 Y) →
      gFromSlope (fun s => 2 * (ω s - α s)) Y = gFromSlope (fun s : ℝ => M / s) Y ∧
      gFromSlopeInv (fun s => 2 * (ω s - α s)) Y = gFromSlopeInv (fun s : ℝ => M / s) Y := by
    intro Y hY
    constructor
    · unfold gFromSlope static4
      dsimp only
      rw [hU (r3 (space4 Y)) hY]
    · unfold gFromSlopeInv static4Inv
      dsimp only
      rw [hU (r3 (space4 Y)) hY]
  have hSh : ∀ Y : Fin 4 → ℝ, ρ₁ < r3 (space4 Y) →
      gFromSlope (fun s => 2 * (ω s - α s)) Y = gShares4 M Y ∧
      gFromSlopeInv (fun s => 2 * (ω s - α s)) Y = gShares4Inv M Y := by
    intro Y hY
    constructor
    · unfold gFromSlope gShares4 static4
      dsimp only
      rw [hU (r3 (space4 Y)) hY]
    · unfold gFromSlopeInv gShares4Inv static4Inv
      dsimp only
      rw [hU (r3 (space4 Y)) hY]
  have hopen : IsOpen {Y : Fin 4 → ℝ | ρ₁ < r3 (space4 Y)} :=
    isOpen_lt continuous_const (continuous_r3.comp continuous_space4)
  have hnhds : ∀ Y : Fin 4 → ℝ, ρ₁ < r3 (space4 Y) → ∀ᶠ Z in 𝓝 Y, ρ₁ < r3 (space4 Z) :=
    fun Y hY => hopen.mem_nhds hY
  have hrad : ∀ ρ : ℝ, ρ₁ < ρ → ρ₁ < r3 (space4 ![0, ρ, 0, 0]) := by
    intro ρ hρ
    rw [r3_radPoint ρ (lt_of_le_of_lt hρ₁ hρ)]
    exact hρ
  have hradEv : ∀ ρ₀ : ℝ, ρ₁ < ρ₀ → ∀ᶠ ρ in 𝓝 ρ₀,
      gFromSlope (fun s => 2 * (ω s - α s)) ![0, ρ, 0, 0] =
        gFromSlope (fun s : ℝ => M / s) ![0, ρ, 0, 0] := by
    intro ρ₀ hρ₀
    have hmem : ∀ᶠ ρ in 𝓝 ρ₀, ρ₁ < ρ := isOpen_Ioi.mem_nhds hρ₀
    exact hmem.mono fun ρ hρ => (hS _ (hrad ρ hρ)).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a)
    intro ρ hρ
    have hX := (hS _ (hrad ρ hρ)).1
    obtain ⟨h1, h2, h3, h4⟩ := point_quantities_congr hX
    have t := T.2.1.1 ρ (by linarith)
    rw [h1, h2, h3, h4, arealR_of_g_congr hX]
    exact t
  · -- (b)
    intro L ρ₀ hρ₀ hL
    have t := T.2.2.1 L ρ₀ (by linarith) hL
    have hV : V_null_of_g (gFromSlope (fun s => 2 * (ω s - α s))) L =ᶠ[𝓝 ρ₀]
        V_null_of_g (gFromSlope (fun s : ℝ => M / s)) L :=
      (hradEv ρ₀ hρ₀).mono fun ρ h => V_null_of_g_congr h L
    rw [hV.deriv_eq, hV.deriv.deriv_eq, arealR_of_g_congr (hradEv ρ₀ hρ₀).self_of_nhds]
    exact t
  · -- (c)
    intro ρ₀ hρ₀
    have t := T.2.2.2.1 ρ₀ 1 (by linarith) one_pos
    have hnear : ∀ Y : Fin 4 → ℝ, r3 (space4 Y) = ρ₀ →
        gFromSlope (fun s => 2 * (ω s - α s)) =ᶠ[𝓝 Y] gFromSlope (fun s : ℝ => M / s) ∧
        gFromSlopeInv (fun s => 2 * (ω s - α s)) =ᶠ[𝓝 Y]
          gFromSlopeInv (fun s : ℝ => M / s) := by
      intro Y hY
      have hY' : ρ₁ < r3 (space4 Y) := by rw [hY]; exact hρ₀
      exact ⟨(hnhds Y hY').mono fun Z hZ => (hS Z hZ).1,
        (hnhds Y hY').mono fun Z hZ => (hS Z hZ).2⟩
    have hto : ∀ X X' X'' : ℝ → Fin 4 → ℝ,
        IsCircularMotion_of_g (gFromSlope (fun s => 2 * (ω s - α s)))
          (gFromSlopeInv (fun s => 2 * (ω s - α s))) ρ₀ X X' X'' →
        IsCircularMotion_of_g (gFromSlope (fun s : ℝ => M / s))
          (gFromSlopeInv (fun s : ℝ => M / s)) ρ₀ X X' X'' :=
      fun X X' X'' => isCircularMotion_of_g_congr hnear X X' X''
    have hfrom : ∀ X X' X'' : ℝ → Fin 4 → ℝ,
        IsCircularMotion_of_g (gFromSlope (fun s : ℝ => M / s))
          (gFromSlopeInv (fun s : ℝ => M / s)) ρ₀ X X' X'' →
        IsCircularMotion_of_g (gFromSlope (fun s => 2 * (ω s - α s)))
          (gFromSlopeInv (fun s => 2 * (ω s - α s))) ρ₀ X X' X'' :=
      fun X X' X'' => isCircularMotion_of_g_congr
        (fun Y hY => ⟨(hnear Y hY).1.symm, (hnear Y hY).2.symm⟩) X X' X''
    rw [arealR_of_g_congr (hradEv ρ₀ hρ₀).self_of_nhds]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨X, X', X'', h⟩
      exact t.1.1 ⟨X, X', X'', hto X X' X'' h⟩
    · intro h3
      obtain ⟨X, X', X'', h⟩ := t.1.2 h3
      exact ⟨X, X', X'', hfrom X X' X'' h⟩
    · intro X X' X'' h
      have h0 := hto X X' X'' h
      have hr0 : ρ₁ < r3 (space4 (X 0)) := by rw [h.2.2.2.1 0]; exact hρ₀
      have hVi : ∀ L : ℝ, V_iso_of_g (gFromSlope (fun s => 2 * (ω s - α s))) L =ᶠ[𝓝 ρ₀]
          V_iso_of_g (gFromSlope (fun s : ℝ => M / s)) L :=
        fun L => (hradEv ρ₀ hρ₀).mono fun ρ h => V_iso_of_g_congr h L
      rw [angMom_of_g_congr (hS _ hr0).1 (X' 0) 0 1, (hVi _).deriv.deriv_eq]
      exact t.2 X X' X'' h0
  · -- (d)
    intro p e he0 he1 hp
    obtain ⟨X, X', X'', ρ, φ, τ₁, τ₂, hall⟩ := bound_orbit_exists_for_geodesic4 hM he0 he1 hp
    refine ⟨X, X', X'', ρ, φ, τ₁, τ₂, hall, ?_⟩
    obtain ⟨-, -, -, hgeo, -, -, -, -, hpl, hpol, -⟩ := hall
    intro τ hτ
    have hr3 : r3 (space4 (X τ)) = ρ τ := by
      obtain ⟨hρp, hx1, hx2, -, -⟩ := hpol τ
      have hx3 := (hpl τ).1
      unfold r3 space4
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
      rw [h3, hx1, hx2, hx3]
      have htrig := Real.cos_sq_add_sin_sq (φ τ)
      have hs : (ρ τ * Real.cos (φ τ)) ^ 2 + (ρ τ * Real.sin (φ τ)) ^ 2 + 0 ^ 2 = ρ τ ^ 2 := by
        linear_combination ρ τ ^ 2 * htrig
      rw [hs, Real.sqrt_sq hρp.le]
    have hY : ρ₁ < r3 (space4 (X τ)) := by rw [hr3]; exact hτ
    have hposR : 0 < r3 (space4 (X τ)) := lt_of_le_of_lt hρ₁ hY
    have hgX := (hSh _ hY).1
    have hg : gFromSlope (fun s => 2 * (ω s - α s)) =ᶠ[𝓝 (X τ)] gShares4 M :=
      (hnhds _ hY).mono fun Z hZ => (hSh Z hZ).1
    have hInv : gFromSlopeInv (fun s => 2 * (ω s - α s)) =ᶠ[𝓝 (X τ)] gShares4Inv M :=
      (hnhds _ hY).mono fun Z hZ => (hSh Z hZ).2
    refine ⟨hr3, fun κ => ?_, ?_, ?_, ?_, ?_⟩
    · exact (geodesicEq_of_g_congr_nhds hg hInv κ).mpr (hgeo τ κ)
    · rw [metricNorm4_eq_quadForm]
      exact metricNorm_of_g_congr hgX (X' τ)
    · unfold E_killing_of_g E_killing4
      rw [hgX]
      have h00 : -gShares4 M (X τ) 0 0 = N (M / r3 (space4 (X τ))) ^ 2 := by
        unfold gShares4 static4; simp
      rw [h00]
    · have hψpos : 0 < psi (M / r3 (space4 (X τ))) := psi_share_pos hM.le hposR
      have hψ : psi_sq_of_g (gFromSlope (fun s => 2 * (ω s - α s))) (X τ) =
          psi (M / r3 (space4 (X τ))) ^ 2 := by
        unfold psi_sq_of_g
        rw [hgX]
        unfold gShares4 static4
        simp
        have h4 : psi (M / r3 (space4 (X τ))) ^ 4 = (psi (M / r3 (space4 (X τ))) ^ 2) ^ 2 := by
          ring
        rw [h4, Real.sqrt_sq (by positivity)]
      unfold angMom_of_g angMom4
      rw [hψ]
      have h4 : (psi (M / r3 (space4 (X τ))) ^ 2) ^ 2 = psi (M / r3 (space4 (X τ))) ^ 4 := by
        ring
      rw [h4]
      rfl
    · rw [arealR_of_g_congr (hS _ (hrad (ρ τ) hτ)).1]
      exact (T.2.1.1 (ρ τ) (by linarith)).2.2.2.2

end Mixed.Gravity.TheTestsOutsideARadius

#print axioms Mixed.Gravity.TheTestsOutsideARadius.the_tests_outside_a_radius
