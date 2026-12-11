import Mathlib
import Physics.Counts.UpAndDown
import Mixed.Gravity.ClockAndRulerStructure
import Mixed.Gravity.ClassicalTestsCorollaries
import Mixed.Gravity.TheSlopeIntoTheMetric
import Mixed.Gravity.TheBoundOrbitExists
import Physics.Gravity.NothingInsideOneStatement
import Mixed.Stack.ClockCountsEvents

/-!
# The Schwarzschild Chain in One File (`ChainInOneFile`)

**Records:** CRY-1672
**Shows:**
- Proves the main results (continuous_update4, partial4_congr_nhds, partialS4_congr_nhds, christoffel4_congr_nhds, ricci4_congr_nhds, einstein4_congr_nhds, step1_counts_to_shares, step2_shares_to_u) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.ChainInOneFile

open Filter Topology
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Physics.Gravity.GravityTests
open Mixed.Gravity.EinsteinAtRestFromTheShares
open Physics.Gravity.PerihelionFromTheShares
open Mixed.Gravity.GeodesicWithAngles
open Physics.Counts.ThreeCoordinates
open Physics.Counts.UpAndDown
open Mixed.Gravity.ClockAndRulerStructure
open Mixed.Gravity.ClassicalTestsCorollaries
open Mixed.Gravity.LightBendingFromTheRay
open Physics.Gravity.EpicyclicPrecessionFromTheShares (V_iso)
open Mixed.Gravity.PhotonSphereAndLastOrbit
open Mixed.Gravity.CircularOrbitsFromTheMotion
open Physics.Gravity.NothingInside
open Mixed.Gravity.TheSlopeIntoTheMetric
open Mixed.Gravity.TheBoundOrbitExists
open Physics.Gravity.NothingInsideOneStatement
open Mixed.Stack.ClockCountsEvents

private lemma continuous_update4 (X : Fin 4 → ℝ) (a : Fin 4) :
    Continuous (fun s => update4 X a s) := by
  refine continuous_pi fun j => ?_
  by_cases h : j = a
  · simp only [update4, h, ite_true]; exact continuous_id
  · simp only [update4, h, ite_false]; exact continuous_const

private lemma partial4_congr_nhds {g g' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (h : g =ᶠ[𝓝 X] g') (a μ ν : Fin 4) :
    partial4 g a X μ ν = partial4 g' a X μ ν := by
  unfold partial4
  have hcomp : (fun s => g (update4 X a s) μ ν) =ᶠ[𝓝 (X a)]
      (fun s => g' (update4 X a s) μ ν) := by
    have ht : ContinuousAt (fun s => update4 X a s) (X a) :=
      (continuous_update4 X a).continuousAt
    have hmem : ∀ᶠ s in 𝓝 (X a), g (update4 X a s) = g' (update4 X a s) := by
      have ht' : Filter.Tendsto (fun s => update4 X a s) (𝓝 (X a)) (𝓝 X) := by
        simpa [update4_eq_self] using ht.tendsto
      exact ht'.eventually h
    refine hmem.mono fun s hs => congrFun (congrFun hs μ) ν
  exact hcomp.deriv_eq

private lemma partialS4_congr_nhds {f f' : (Fin 4 → ℝ) → ℝ}
    {X : Fin 4 → ℝ} (h : f =ᶠ[𝓝 X] f') (a : Fin 4) :
    partialS4 f a X = partialS4 f' a X := by
  unfold partialS4
  have hcomp : (fun s => f (update4 X a s)) =ᶠ[𝓝 (X a)]
      (fun s => f' (update4 X a s)) := by
    have ht : ContinuousAt (fun s => update4 X a s) (X a) :=
      (continuous_update4 X a).continuousAt
    have ht' : Filter.Tendsto (fun s => update4 X a s) (𝓝 (X a)) (𝓝 X) := by
      simpa [update4_eq_self] using ht.tendsto
    exact ht'.eventually h
  exact hcomp.deriv_eq

private lemma christoffel4_congr_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 X] g') (hInv : gInv =ᶠ[𝓝 X] gInv') (κ μ ν : Fin 4) :
    christoffel4 g gInv X κ μ ν = christoffel4 g' gInv' X κ μ ν := by
  unfold christoffel4
  rw [hInv.eq_of_nhds]
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [partial4_congr_nhds hg μ ν lam, partial4_congr_nhds hg ν μ lam,
    partial4_congr_nhds hg lam μ ν]

private lemma ricci4_congr_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 X] g') (hInv : gInv =ᶠ[𝓝 X] gInv') (μ ν : Fin 4) :
    ricci4 g gInv X μ ν = ricci4 g' gInv' X μ ν := by
  have hC : ∀ κ α β : Fin 4,
      (fun Y => christoffel4 g gInv Y κ α β) =ᶠ[𝓝 X]
      (fun Y => christoffel4 g' gInv' Y κ α β) := by
    intro κ α β
    filter_upwards [eventually_eventually_nhds.mpr hg, eventually_eventually_nhds.mpr hInv]
      with Y hgY hInvY
    exact christoffel4_congr_nhds hgY hInvY κ α β
  unfold ricci4
  congr 1
  · refine Finset.sum_congr rfl fun κ _ => ?_
    rw [partialS4_congr_nhds (hC κ μ ν) κ, partialS4_congr_nhds (hC κ μ κ) ν]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun lam _ => by
    rw [christoffel4_congr_nhds hg hInv κ κ lam, christoffel4_congr_nhds hg hInv lam μ ν,
      christoffel4_congr_nhds hg hInv κ ν lam, christoffel4_congr_nhds hg hInv lam μ κ]

private lemma einstein4_congr_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 X] g') (hInv : gInv =ᶠ[𝓝 X] gInv') (μ ν : Fin 4) :
    einstein4 g gInv X μ ν = einstein4 g' gInv' X μ ν := by
  unfold einstein4 scalarCurv4
  have hS : (∑ α : Fin 4, ∑ β : Fin 4, gInv X α β * ricci4 g gInv X α β) =
      ∑ α : Fin 4, ∑ β : Fin 4, gInv' X α β * ricci4 g' gInv' X α β := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hInv.eq_of_nhds, ricci4_congr_nhds hg hInv α β]
  rw [ricci4_congr_nhds hg hInv μ ν, hS, hg.eq_of_nhds]

/-- Conclusion of Step 1: whole counts `(E, Q)` yield normalized shares and potential `u ≤ 1`. -/
def SharesFromCounts (_E _Q : ℕ) (α ω u : ℝ) : Prop :=
  0 ≤ α ∧ 0 < ω ∧ α + ω = 1 ∧ α = alphaU u ∧ ω = omegaU u ∧ u ≤ 1

/-- Conclusion of Step 2: positive counts produce a `Hinge` element parametrized by `u ∈ (-1, 1)`. -/
def HingeParam (E Q : ℕ) (h : Hinge) : Prop :=
  h.u = ((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ)) ∧
  h.omega = (1 + h.u) / 2 ∧
  (1 + h.u) / 2 = 1 / (1 + h.N) ∧
  1 / (1 + h.N) = (1 + Real.sin h.theta) / 2 ∧
  (1 + Real.sin h.theta) / 2 = Real.sin h.lambda ^ 2 ∧
  h.alpha = 1 - h.omega

/-- Conclusion of Step 3: `(N, ψ, C)` from `u ∈ (-1, 1)` under event-counting clocks (`CRY-1563`). -/
def ClockRulerAtU (u : ℝ) : Prop :=
  NU u = (1 - u) / (1 + u) ∧
  psiU u = 1 + u ∧
  alpha (2 * u) = N (2 * u) * omega (2 * u) ∧
  2 * alpha (2 * u) = N (2 * u) * psi (2 * u) ∧
  N (2 * u) * psi (2 * u) ^ 2 = 4 * alpha (2 * u) * omega (2 * u) ∧
  N (2 * u) / psi (2 * u) ^ 2 = alpha (2 * u) / (4 * omega (2 * u) ^ 3) ∧
  C (2 * u) = (1 - u) / (1 + u) ^ 3 ∧
  HasDerivAt (fun x => (1 + x) ^ 2 / N (2 * x)) 4 0

/-- Conclusion of Step 4: radial harmonic slope fixes `U(ρ) = M/ρ` and shares everywhere `ρ > 0`. -/
def ExteriorShares (U : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ ρ > 0,
    U ρ = M / ρ ∧
    alpha (U ρ) = (1 - M / (2 * ρ)) / 2 ∧
    omega (U ρ) = (1 + M / (2 * ρ)) / 2 ∧
    psi (U ρ) = 1 + M / (2 * ρ) ∧
    (-2 < M / ρ → N (U ρ) = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)))

/-- Conclusion of Step 5: slope metric `gFromSlope U` matches `gShares4 M` and is Ricci/Einstein-flat. -/
def MetricAndVacuum (U : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ X : Fin 4 → ℝ, M < 2 * r3 (space4 X) →
    (gFromSlope U =ᶠ[𝓝 X] gShares4 M) ∧
    gFromSlope U X * gFromSlopeInv U X = 1 ∧
    ∀ μ ν : Fin 4,
      ricci4 (gFromSlope U) (gFromSlopeInv U) X μ ν = 0 ∧
      einstein4 (gFromSlope U) (gFromSlopeInv U) X μ ν = 0

/-- Conclusion of Step 6: classical GR tests, photon sphere, circular orbits, and global bound orbits. -/
def ClassicalTestsAndBoundOrbits (M : ℝ) : Prop :=
  (∀ b : ℝ, 0 < b → 27 * M ^ 2 < b ^ 2 →
    let Δφ := rayDeflection (M * rayU0 M b)
    0 ≤ Δφ - 4 * M / b ∧
    (6 * M ≤ b → |Δφ - 4 * M / b| ≤ (36 * Real.pi + 16) * (M / b) ^ 2)) ∧
  (∀ b x₁ x₂ : ℝ, 0 < b →
    ∫ x in x₁..x₂, (1 + 2 * M / Real.sqrt (x ^ 2 + b ^ 2)) =
      (x₂ - x₁) + 2 * M * Real.log ((x₂ + Real.sqrt (x₂ ^ 2 + b ^ 2)) /
        (x₁ + Real.sqrt (x₁ ^ 2 + b ^ 2)))) ∧
  (∀ L ρ₀ : ℝ, M / 2 < ρ₀ → L ≠ 0 → (deriv (V_null_iso M L) ρ₀ = 0 ↔ arealR M ρ₀ = 3 * M)) ∧
  (∀ ρ₀ m : ℝ, M / 2 < ρ₀ → 0 < m →
    ((∃ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion M m ρ₀ X X' X'') ↔ 3 * M < arealR M ρ₀) ∧
    (∀ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion M m ρ₀ X X' X'' →
      (0 < deriv (deriv (V_iso M (angMom4 M (X 0) (X' 0) 0 1))) ρ₀ ↔ 6 * M < arealR M ρ₀))) ∧
  (∀ p e : ℝ, 0 ≤ e → e < 1 → (6 + 2 * e) * M < p →
    let Δφ := apsidalAngle M p e - 2 * Real.pi
    (0 ≤ Δφ - 6 * Real.pi * M / p ∧
      (9 * M ≤ p → |Δφ - 6 * Real.pi * M / p| ≤ 384 * Real.pi * (M / p) ^ 2)) ∧
    ∃ X X' X'' : ℝ → Fin 4 → ℝ, ∃ ρ φ : ℝ → ℝ, ∃ τ₁ τ₂ : ℝ,
      0 < τ₁ ∧ τ₁ < τ₂ ∧
      (∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧ HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) ∧
      (∀ τ κ, geodesicEq4 M X X' X'' τ κ) ∧
      (∀ τ, M < 2 * r3 (space4 (X τ))) ∧
      metricNorm4 M (X 0) (X' 0) = -1 ∧
      E_killing4 M X X' 0 = Real.sqrt (orbitE_sq M p e) ∧
      angMom4 M (X 0) (X' 0) 0 1 = Real.sqrt (orbitL_sq M p e) ∧
      arealR M (ρ 0) = p / (1 - e) ∧
      arealR M (ρ τ₁) = p / (1 + e) ∧
      arealR M (ρ τ₂) = p / (1 - e) ∧
      φ τ₂ - φ 0 = apsidalAngle M p e)

/-- Conclusion of Step 7: no shares beyond `u = 1` and chart inversion across the `R = 2M` sphere. -/
def NothingInsideSphere (M : ℝ) : Prop :=
  (∀ E Q : ℕ, 0 < Q →
    0 ≤ (E : ℝ) / ((E : ℝ) + (Q : ℝ)) ∧
    ((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ)) ≤ 1) ∧
  (∀ u : ℝ, 1 < u → alphaU u < 0) ∧
  (alphaU 1 = 0 ∧ NU 1 = 0 ∧ psiU 1 ^ 2 = 4 ∧ arealRU M (M / 2) = 2 * M) ∧
  (∀ ρ : ℝ, 0 < ρ →
    2 * M ≤ arealRU M ρ ∧
    (arealRU M ρ = 2 * M ↔ ρ = M / 2) ∧
    arealRU M (isoInv M ρ) = arealRU M ρ ∧
    isoInv M (isoInv M ρ) = ρ ∧
    (ρ < M / 2 ↔ M / 2 < isoInv M ρ))

/-- **Step 1 (`counts → shares, u ≤ 1`):** From whole counts `(E, Q)` (`0 < Q`), form shares and `u ≤ 1`. -/
theorem step1_counts_to_shares (E Q : ℕ) (hQ : 0 < Q) :
    let α : ℝ := (E : ℝ) / ((E : ℝ) + (Q : ℝ))
    let ω : ℝ := (Q : ℝ) / ((E : ℝ) + (Q : ℝ))
    let u : ℝ := ((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ))
    SharesFromCounts E Q α ω u := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hden : (E : ℝ) + (Q : ℝ) ≠ 0 := by positivity
  refine ⟨by positivity, by positivity, by field_simp [hden], ?_, ?_, ?_⟩
  · unfold alphaU; field_simp [hden]; ring
  · unfold omegaU; field_simp [hden]; ring
  · exact (nothing_inside_one_statement (M := 1) one_pos).1 E Q hQ |>.2

/-- **Step 2 (`shares → u ∈ (-1, 1)`):** Given Step 1's shares with `0 < α`, build `Hinge` and `u`. -/
theorem step2_shares_to_u (E Q : ℕ) (hE : 0 < E) (hQ : 0 < Q)
    (_hStep1 : SharesFromCounts E Q
      ((E : ℝ) / ((E : ℝ) + (Q : ℝ)))
      ((Q : ℝ) / ((E : ℝ) + (Q : ℝ)))
      (((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ)))) :
    HingeParam E Q (hingeOfCounts E Q hE hQ) := by
  refine ⟨(up_from_counts E Q hE hQ).1, (down_formulas _).1, (down_formulas _).2.1,
    (down_formulas _).2.2.1, (down_formulas _).2.2.2.1, (down_formulas _).2.2.2.2⟩

/-- **Step 3 (`u → N, ψ, C`):** Taking Step 2's `h : Hinge` (`HingeParam E Q h`), deduce `ClockRulerAtU h.u`
    at `u = h.u` (and any `u ∈ (-1, 1)`). -/
theorem step3_u_to_clock_ruler {E Q : ℕ} {h : Hinge} (_hStep2 : HingeParam E Q h) :
    ClockRulerAtU h.u := by
  have hu1 : -1 < h.u := h.u_mem_Ioo.1
  have hu2 : h.u < 1 := h.u_mem_Ioo.2
  have hd := paper_dict_eq h.u
  have hc := cry1563_on_shares h.u hu1 hu2
  have hl := light_speed_formula h.u hu1 hu2
  refine ⟨?_, ?_, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hl.2, clock_candidates_and_bending.1⟩
  · rw [hd.2.2.2]; unfold N alpha omega
    have hpos : (0 : ℝ) < 1 + h.u := by linarith
    field_simp [hpos.ne']
  · rw [hd.2.2.1]; unfold psi omega; ring

/-- **Step 4 (`harmonic slope → exterior shares`):** **READING (harmonic slope spreading).**
    A radial harmonic slope `U` vanishing at infinity with Gauss flux `4π M` satisfies `ExteriorShares U M`. -/
theorem step4_harmonic_slope_to_exterior_shares (U : ℝ → ℝ)
    (hODE : ∀ ρ > 0, HasDerivAt (fun r => deriv U r) (-(2 / ρ) * deriv U ρ) ρ ∧
      DifferentiableAt ℝ U ρ)
    (hTop : Tendsto U atTop (𝓝 0))
    (M : ℝ) (hM : 0 ≤ M)
    (hFlux : ∃ ρ₀ > 0, -4 * Real.pi * ρ₀ ^ 2 * deriv U ρ₀ = 4 * Real.pi * M) :
    ExteriorShares U M :=
  (radial_harmonic_slope_gives_vacuum_einstein U hODE hTop M hM hFlux).1

/-- **Step 5 (`exterior shares → metric → vacuum Einstein`):** Taking Step 4's conclusion `ExteriorShares U M`,
    `gFromSlope U` agrees with `gShares4 M` near every exterior point and solves vacuum Einstein. -/
theorem step5_exterior_shares_to_metric_and_vacuum (U : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hStep4 : ExteriorShares U M) :
    MetricAndVacuum U M := by
  intro X hMr
  have hUonly : ∀ ρ > 0, U ρ = M / ρ := fun ρ hρ => (hStep4 ρ hρ).1
  have hx : space4 X ≠ 0 := by
    intro h0
    have hr0 : r3 (space4 X) = 0 := by simp [r3, h0]
    linarith
  obtain ⟨hg, hgInv⟩ := gFromSlope_eq_gShares4_near U M hUonly hx
  have hE := einstein4_gShares4 hM hMr
  refine ⟨hg, ?_, fun μ ν => ?_⟩
  · rw [hg.eq_of_nhds, hgInv.eq_of_nhds]; exact hE.1
  · rw [ricci4_congr_nhds hg hgInv μ ν, einstein4_congr_nhds hg hgInv μ ν]
    exact hE.2 μ ν

/-- **Step 6 (`vacuum metric → classical tests + global bound orbit`):** **READING (measured time
    counts events `N = α/ω`).** Taking Step 5's `MetricAndVacuum U M` (for `0 < M`), all classical
    tests and unconditional global bound-orbit existence follow. -/
theorem step6_vacuum_metric_to_classical_tests_and_orbit (U : ℝ → ℝ) (M : ℝ) (hM : 0 < M)
    (_hStep5 : MetricAndVacuum U M) :
    ClassicalTestsAndBoundOrbits M := by
  obtain ⟨_, hBend, _, hDelay, hPeri, hPhoton, hCirc⟩ := classical_tests_collected
  refine ⟨fun b hb h27 => hBend M b hM hb h27, fun b x₁ x₂ hb => hDelay M b x₁ x₂ hb,
    fun L ρ₀ hρ₀ hL => hPhoton M L ρ₀ hM hρ₀ hL,
    fun ρ₀ m hρ₀ hm => hCirc M ρ₀ m hM hρ₀ hm, fun p e he0 he1 hp => ?_⟩
  obtain ⟨X, X', X'', ρ, φ, τ₁, τ₂, h01, h12, hder, hgeo, hMr, hnorm, hEk, hAm,
    _, _, hR0, hR1, hR2, _, _, hphi2, _⟩ := bound_orbit_exists_for_geodesic4 hM he0 he1 hp
  exact ⟨hPeri M p e hM he0 he1 hp,
    ⟨X, X', X'', ρ, φ, τ₁, τ₂, h01, h12, hder, hgeo, hMr, hnorm, hEk, hAm, hR0, hR1, hR2, hphi2⟩⟩

/-- **Step 7 (`orbit/tests → nothing inside R = 2M`):** Combining `0 < M` with Step 6 yields the unified
    boundary theorem (`u ≤ 1`, `αU 1 = 0`, `NU 1 = 0`, `arealRU ≥ 2M`, and inversion). -/
theorem step7_orbit_and_bounds_to_nothing_inside (M : ℝ) (hM : 0 < M)
    (_hStep6 : ClassicalTestsAndBoundOrbits M) :
    NothingInsideSphere M :=
  nothing_inside_one_statement hM

/-- **Complete chain theorem (`counts, harmonic slope → Schwarzschild & sphere`):**
    Chains Steps 1–7 end-to-end. -/
theorem schwarzschild_full_chain (E Q : ℕ) (hE : 0 < E) (hQ : 0 < Q)
    (U : ℝ → ℝ)
    (hODE : ∀ ρ > 0, HasDerivAt (fun r => deriv U r) (-(2 / ρ) * deriv U ρ) ρ ∧
      DifferentiableAt ℝ U ρ)
    (hTop : Tendsto U atTop (𝓝 0))
    (M : ℝ) (hM : 0 < M)
    (hFlux : ∃ ρ₀ > 0, -4 * Real.pi * ρ₀ ^ 2 * deriv U ρ₀ = 4 * Real.pi * M) :
    let h := hingeOfCounts E Q hE hQ
    SharesFromCounts E Q ((E : ℝ) / ((E : ℝ) + (Q : ℝ))) ((Q : ℝ) / ((E : ℝ) + (Q : ℝ)))
      (((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ))) ∧
    HingeParam E Q h ∧
    ClockRulerAtU h.u ∧
    ExteriorShares U M ∧
    MetricAndVacuum U M ∧
    ClassicalTestsAndBoundOrbits M ∧
    NothingInsideSphere M := by
  intro h
  have s1 := step1_counts_to_shares E Q hQ
  have s2 := step2_shares_to_u E Q hE hQ s1
  have s3 := step3_u_to_clock_ruler s2
  have s4 := step4_harmonic_slope_to_exterior_shares U hODE hTop M hM.le hFlux
  have s5 := step5_exterior_shares_to_metric_and_vacuum U M hM.le s4
  have s6 := step6_vacuum_metric_to_classical_tests_and_orbit U M hM s5
  have s7 := step7_orbit_and_bounds_to_nothing_inside M hM s6
  exact ⟨s1, s2, s3, s4, s5, s6, s7⟩

end Mixed.Gravity.ChainInOneFile
