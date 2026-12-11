import Mathlib
import Mixed.Gravity.TheSlopeIntoTheMetric
import Physics.Gravity.NothingInsideOneStatement
import Mixed.Gravity.TheBoundOrbitExists
import Mixed.Gravity.TheTestsForTheSlopesMetric
import Mixed.Gravity.CountsToTheSlope

/-!
# The Chain With No Idle Step (`AChainWithNoIdleStep`)

**Records:** CRY-1688
**Shows:**
- Proves the main results (step1_counts_to_shares, step2_shares_to_hinge, step3_hinge_to_clock_ruler, step4_harmonic_slope_to_exterior_shares, partialS4_congr, christoffel4_congr_at, ricci4_congr_nhds', einstein4_congr_nhds') on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.AChainWithNoIdleStep

open Filter Topology
open Physics.Gravity.TwoRulesGiveSchwarzschild (N psi C C_eq_N_div)
open Mixed.Gravity.EinsteinAtRestFromTheShares
  (r3 r3_pos space4 ricci4 einstein4 gShares4 gShares4Inv static4 einstein4_gShares4)
open Physics.Gravity.PerihelionFromTheShares
  (arealR apsidalAngle orbitE_sq orbitL_sq N_share_pos psi_share_pos)
open Physics.Gravity.EpicyclicPrecessionFromTheShares (V_iso)
open Mixed.Gravity.GeodesicWithAngles
  (geodesicEq4 E_killing4 metricNorm4 angMom4 metricNorm4_eq_quadForm)
open Mixed.Gravity.LightBendingFromTheRay (n_tower rayU0 rayDeflection)
open Mixed.Gravity.PhotonSphereAndLastOrbit
  (V_null_iso photon_sphere_iff photon_sphere_unstable_and_impact)
open Mixed.Gravity.RadialHarmonicOnTheShares (radial_harmonic_on_the_shares)
open Mixed.Gravity.CircularOrbitsFromTheMotion (IsCircularMotion circle_forces_V_deriv_zero)
open Mixed.Gravity.ClassicalTestsCorollaries (classical_tests_collected)
open Physics.Gravity.NothingInside (isoInv)
open Mixed.Gravity.TheSlopeIntoTheMetric
  (gFromSlope gFromSlopeInv gFromSlope_eq_gShares4_near
   radial_harmonic_slope_gives_vacuum_einstein)
open Physics.Gravity.NothingInsideOneStatement
  (alphaU omegaU psiU NU arealRU paper_dict_eq arealRU_eq_arealR nothing_inside_one_statement)
open Mixed.Gravity.TheBoundOrbitExists (bound_orbit_exists_for_geodesic4)
open Mixed.Gravity.TheTestsForTheSlopesMetric
  (N_of_g psi_sq_of_g C_of_g n_of_g arealR_of_g V_null_of_g V_iso_of_g
   geodesicEq_of_g metricNorm_of_g E_killing_of_g angMom_of_g IsCircularMotion_of_g)
open Mixed.Gravity.CountsToTheSlope (IsRadialHarmonicWithFlux)

noncomputable section

/-- Step 1 conclusion: shares `(a, o)` in `(0, 1)` summing to `1` with difference `u`. -/
def SharesFromCounts (E Q : ℕ) (a o u : ℝ) : Prop :=
  a = (E : ℝ) / ((E : ℝ) + (Q : ℝ)) ∧
  o = (Q : ℝ) / ((E : ℝ) + (Q : ℝ)) ∧
  0 < a ∧ a < 1 ∧ 0 < o ∧ o < 1 ∧ a + o = 1 ∧ o - a = u

/-- Step 2 conclusion: hinge bounds `-1 < u < 1`, `u ≤ 1`, and `(a, o) = (alphaU u, omegaU u)`. -/
def HingeBounds (u a o : ℝ) : Prop :=
  -1 < u ∧ u < 1 ∧ u ≤ 1 ∧ a = alphaU u ∧ o = omegaU u

/-- Step 3 conclusion: clock rate, ruler factor, and light speed at `(u, a, o)` (**READING**). -/
def ClockRulerAtU (u a o : ℝ) : Prop :=
  0 < alphaU u ∧ 0 < omegaU u ∧ 0 < psiU u ∧ 0 < NU u ∧
  NU u = a / o ∧ psiU u = 2 * o ∧
  C (2 * u) = NU u / psiU u ^ 2 ∧
  C (2 * u) = (1 - u) / (1 + u) ^ 3

/-- Step 4 conclusion: `0 < M`, radial `1/ρ` profile `U ρ = M / ρ`, and exterior hinge bounds. -/
def ExteriorShares (U : ℝ → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ (∀ ρ > 0, U ρ = M / ρ) ∧
  (∀ ρ > M / 2, HingeBounds (U ρ / 2) (alphaU (U ρ / 2)) (omegaU (U ρ / 2)))

/-- Step 5 conclusion: local agreement with `gShares4 M`, matrix inverse, and vacuum Einstein. -/
def MetricAndVacuum (U : ℝ → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ (∀ ρ > 0, U ρ = M / ρ) ∧
  ∀ X : Fin 4 → ℝ, M < 2 * r3 (space4 X) →
    (gFromSlope U =ᶠ[𝓝 X] gShares4 M) ∧
    (gFromSlopeInv U =ᶠ[𝓝 X] gShares4Inv M) ∧
    gFromSlope U X * gFromSlopeInv U X = 1 ∧
    ∀ μ ν : Fin 4,
      ricci4 (gFromSlope U) (gFromSlopeInv U) X μ ν = 0 ∧
      einstein4 (gFromSlope U) (gFromSlopeInv U) X μ ν = 0

/-- Step 6 conclusion: all classical tests and global bound orbit for `(g, gInv)`. -/
def ClassicalTestsForMetric (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (M : ℝ) : Prop :=
  0 < M ∧
  (∀ ρ : ℝ, M / 2 < ρ →
    N_of_g g ![0, ρ, 0, 0] = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) ∧
    psi_sq_of_g g ![0, ρ, 0, 0] = (1 + M / (2 * ρ)) ^ 2 ∧
    C_of_g g ![0, ρ, 0, 0] = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) ^ 3 ∧
    n_of_g g ![0, ρ, 0, 0] = n_tower M ρ ∧
    arealR_of_g g ρ = arealR M ρ) ∧
  (∀ b : ℝ, 0 < b → 27 * M ^ 2 < b ^ 2 →
    let Δφ := rayDeflection (M * rayU0 M b)
    0 ≤ Δφ - 4 * M / b ∧
    (6 * M ≤ b → |Δφ - 4 * M / b| ≤ (36 * Real.pi + 16) * (M / b) ^ 2)) ∧
  (∀ b x₁ x₂ : ℝ, 0 < b →
    ∫ x in x₁..x₂, (1 + 2 * M / Real.sqrt (x ^ 2 + b ^ 2)) =
      (x₂ - x₁) + 2 * M * Real.log ((x₂ + Real.sqrt (x₂ ^ 2 + b ^ 2)) /
        (x₁ + Real.sqrt (x₁ ^ 2 + b ^ 2)))) ∧
  (∀ L ρ₀ : ℝ, M / 2 < ρ₀ → L ≠ 0 →
    (deriv (V_null_of_g g L) ρ₀ = 0 ↔ arealR_of_g g ρ₀ = 3 * M) ∧
    (arealR_of_g g ρ₀ = 3 * M → deriv (deriv (V_null_of_g g L)) ρ₀ < 0)) ∧
  (∀ ρ₀ m : ℝ, M / 2 < ρ₀ → 0 < m →
    ((∃ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion_of_g g gInv ρ₀ X X' X'') ↔
      3 * M < arealR_of_g g ρ₀) ∧
    (∀ X X' X'' : ℝ → Fin 4 → ℝ, IsCircularMotion_of_g g gInv ρ₀ X X' X'' →
      (0 < deriv (deriv (V_iso_of_g g (angMom_of_g g (X 0) (X' 0) 0 1))) ρ₀ ↔
        6 * M < arealR_of_g g ρ₀))) ∧
  (∀ p e : ℝ, 0 ≤ e → e < 1 → (6 + 2 * e) * M < p →
    let Δφ := apsidalAngle M p e - 2 * Real.pi
    (0 ≤ Δφ - 6 * Real.pi * M / p ∧
      (9 * M ≤ p → |Δφ - 6 * Real.pi * M / p| ≤ 384 * Real.pi * (M / p) ^ 2)) ∧
    ∃ X X' X'' : ℝ → Fin 4 → ℝ, ∃ ρ φ : ℝ → ℝ, ∃ τ₁ τ₂ : ℝ,
      0 < τ₁ ∧ τ₁ < τ₂ ∧
      (∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧ HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) ∧
      (∀ τ κ, geodesicEq_of_g g gInv X X' X'' τ κ) ∧
      (∀ τ, M < 2 * r3 (space4 (X τ))) ∧
      metricNorm_of_g g (X 0) (X' 0) = -1 ∧
      E_killing_of_g g X X' 0 = Real.sqrt (orbitE_sq M p e) ∧
      angMom_of_g g (X 0) (X' 0) 0 1 = Real.sqrt (orbitL_sq M p e) ∧
      arealR_of_g g (ρ 0) = p / (1 - e) ∧
      arealR_of_g g (ρ τ₁) = p / (1 + e) ∧
      arealR_of_g g (ρ τ₂) = p / (1 - e) ∧
      φ τ₂ - φ 0 = apsidalAngle M p e)

/-- Step 7 conclusion: barrier `u ≤ 1`, metric areal radius `> 2M` outside `M/2`, and horizon inversion. -/
def NothingInsideConclusion (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (M u : ℝ) : Prop :=
  u ≤ 1 ∧
  (∀ u' : ℝ, 1 < u' → alphaU u' < 0) ∧
  (alphaU 1 = 0 ∧ NU 1 = 0 ∧ psiU 1 ^ 2 = 4 ∧ arealRU M (M / 2) = 2 * M) ∧
  (∀ ρ > M / 2, 2 * M < arealR_of_g g ρ) ∧
  (∀ ρ > 0,
    2 * M ≤ arealRU M ρ ∧
    (arealRU M ρ = 2 * M ↔ ρ = M / 2) ∧
    arealRU M (isoInv M ρ) = arealRU M ρ ∧
    isoInv M (isoInv M ρ) = ρ ∧
    (ρ < M / 2 ↔ M / 2 < isoInv M ρ))

/-- **Step 1 (`counts → shares`):** Positive counts `(E, Q)` produce normalized shares adding to `1`. -/
theorem step1_counts_to_shares (E Q : ℕ) (hE : 0 < E) (hQ : 0 < Q) :
    SharesFromCounts E Q ((E : ℝ) / ((E : ℝ) + (Q : ℝ))) ((Q : ℝ) / ((E : ℝ) + (Q : ℝ)))
      (((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ))) := by
  have hEp : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hQp : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hSp : (0 : ℝ) < (E : ℝ) + (Q : ℝ) := by linarith
  refine ⟨rfl, rfl, div_pos hEp hSp, (div_lt_one hSp).2 (by linarith),
    div_pos hQp hSp, (div_lt_one hSp).2 (by linarith), ?_, ?_⟩
  · field_simp [hSp.ne']
  · field_simp [hSp.ne']

/-- **Step 2 (`shares → hinge`):** Actually uses `hStep1` (`0 < a, 0 < o, a + o = 1, o - a = u`). -/
theorem step2_shares_to_hinge {E Q : ℕ} {a o u : ℝ} (hStep1 : SharesFromCounts E Q a o u) :
    HingeBounds u a o := by
  rcases hStep1 with ⟨_, _, ha0, _, ho0, _, hsum, hdiff⟩
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · unfold alphaU; linarith
  · unfold omegaU; linarith

/-- **Step 3 (`hinge → clock/ruler`, READING):** Actually uses `hStep2` (`-1 < u < 1, a = α(u), o = ω(u)`). -/
theorem step3_hinge_to_clock_ruler {u a o : ℝ} (hStep2 : HingeBounds u a o) :
    ClockRulerAtU u a o := by
  rcases hStep2 with ⟨hu1, hu2, _, rfl, rfl⟩
  have hcoll := classical_tests_collected.1 u hu1 hu2
  have ha : 0 < alphaU u := by unfold alphaU; linarith
  have ho : 0 < omegaU u := by unfold omegaU; linarith
  have hψ : 0 < psiU u := by unfold psiU; linarith
  have hN : 0 < NU u := by unfold NU; exact div_pos ha ho
  refine ⟨ha, ho, hψ, hN, rfl, ?_, ?_, hcoll.2⟩
  · unfold psiU omegaU; ring
  · rw [hcoll.1, (paper_dict_eq u).2.2.2, (paper_dict_eq u).2.2.1]

/-- **Step 4 (`harmonic slope → exterior shares`, READING):** Uses `IsRadialHarmonicWithFlux U M`. -/
theorem step4_harmonic_slope_to_exterior_shares (U : ℝ → ℝ) (M : ℝ)
    (hHarm : IsRadialHarmonicWithFlux U M) :
    ExteriorShares U M := by
  have hVac := radial_harmonic_slope_gives_vacuum_einstein U hHarm.1 hHarm.2.1 M hHarm.2.2.1.le hHarm.2.2.2
  have hU : ∀ ρ > 0, U ρ = M / ρ := fun ρ hρ => (hVac.1 ρ hρ).1
  refine ⟨hHarm.2.2.1, hU, fun ρ hρ₀ => ?_⟩
  have hM : 0 < M := hHarm.2.2.1
  have hρ : 0 < ρ := by linarith
  have hu : U ρ / 2 = M / (2 * ρ) := by rw [hU ρ hρ]; ring
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · have : 0 < M / (2 * ρ) := by positivity
    rw [hu]; linarith
  · rw [hu]; exact (div_lt_one (by positivity)).2 (by linarith)
  · rw [hu]; exact ((div_lt_one (by positivity)).2 (by linarith)).le

private lemma partialS4_congr {f f' : (Fin 4 → ℝ) → ℝ} {X : Fin 4 → ℝ}
    (hf : f =ᶠ[𝓝 X] f') (a : Fin 4) :
    Mixed.Gravity.EinsteinAtRestFromTheShares.partialS4 f a X =
    Mixed.Gravity.EinsteinAtRestFromTheShares.partialS4 f' a X := by
  unfold Mixed.Gravity.EinsteinAtRestFromTheShares.partialS4
  have hc' : ContinuousAt (fun s => Mixed.Gravity.EinsteinAtRestFromTheShares.update4 X a s) (X a) := by
    refine (continuous_pi fun j => ?_).continuousAt
    by_cases h : j = a
    · simp [Mixed.Gravity.EinsteinAtRestFromTheShares.update4, h]; exact continuous_id
    · simp [Mixed.Gravity.EinsteinAtRestFromTheShares.update4, h]; exact continuous_const
  have ht' : Tendsto (fun s => Mixed.Gravity.EinsteinAtRestFromTheShares.update4 X a s)
      (𝓝 (X a)) (𝓝 X) := by
    simpa [Mixed.Gravity.EinsteinAtRestFromTheShares.update4_eq_self] using hc'.tendsto
  exact Filter.EventuallyEq.deriv_eq (ht'.eventually hf)

private lemma christoffel4_congr_at {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {Y : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 Y] g') (hInv : gInv =ᶠ[𝓝 Y] gInv') (κ α β : Fin 4) :
    Mixed.Gravity.EinsteinAtRestFromTheShares.christoffel4 g gInv Y κ α β =
    Mixed.Gravity.EinsteinAtRestFromTheShares.christoffel4 g' gInv' Y κ α β := by
  unfold Mixed.Gravity.EinsteinAtRestFromTheShares.christoffel4
  have hI : gInv Y = gInv' Y := hInv.eq_of_nhds
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  have hp : ∀ a μ ν : Fin 4,
      Mixed.Gravity.EinsteinAtRestFromTheShares.partial4 g a Y μ ν =
      Mixed.Gravity.EinsteinAtRestFromTheShares.partial4 g' a Y μ ν := fun a μ ν =>
    partialS4_congr (hg.mono fun Z hZ => congrFun (congrFun hZ μ) ν) a
  rw [hI, hp α β lam, hp β α lam, hp lam α β]

private lemma ricci4_congr_nhds' {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 X] g') (hInv : gInv =ᶠ[𝓝 X] gInv') (μ ν : Fin 4) :
    ricci4 g gInv X μ ν = ricci4 g' gInv' X μ ν := by
  have hc : ∀ κ α β : Fin 4,
      (fun Y => Mixed.Gravity.EinsteinAtRestFromTheShares.christoffel4 g gInv Y κ α β) =ᶠ[𝓝 X]
      (fun Y => Mixed.Gravity.EinsteinAtRestFromTheShares.christoffel4 g' gInv' Y κ α β) := by
    intro κ α β
    filter_upwards [hg.eventually_nhds, hInv.eventually_nhds] with Y hgY hInvY
    exact christoffel4_congr_at hgY hInvY κ α β
  unfold ricci4
  congr 1
  · refine Finset.sum_congr rfl fun κ _ => ?_
    rw [partialS4_congr (hc κ μ ν) κ, partialS4_congr (hc κ μ κ) ν]
  · refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun lam _ => ?_
    rw [(hc κ κ lam).eq_of_nhds, (hc lam μ ν).eq_of_nhds,
      (hc κ ν lam).eq_of_nhds, (hc lam μ κ).eq_of_nhds]

private lemma einstein4_congr_nhds' {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 X] g') (hInv : gInv =ᶠ[𝓝 X] gInv') (μ ν : Fin 4) :
    einstein4 g gInv X μ ν = einstein4 g' gInv' X μ ν := by
  unfold einstein4 Mixed.Gravity.EinsteinAtRestFromTheShares.scalarCurv4
  have hR : ∀ a b : Fin 4, ricci4 g gInv X a b = ricci4 g' gInv' X a b :=
    fun a b => ricci4_congr_nhds' hg hInv a b
  have hS : ∑ a : Fin 4, ∑ b : Fin 4, gInv' X a b * ricci4 g gInv X a b =
      ∑ a : Fin 4, ∑ b : Fin 4, gInv' X a b * ricci4 g' gInv' X a b := by
    simp_rw [hR]
  rw [hR μ ν, hg.eq_of_nhds, hInv.eq_of_nhds, hS]

/-- **Step 5 (`exterior shares → metric & vacuum Einstein`):** Actually uses `hStep4` (`0 < M` and `∀ ρ > 0, U ρ = M / ρ`). -/
theorem step5_exterior_shares_to_metric_and_vacuum (U : ℝ → ℝ) (M : ℝ)
    (hStep4 : ExteriorShares U M) :
    MetricAndVacuum U M := by
  rcases hStep4 with ⟨hM, hU, _⟩
  refine ⟨hM, hU, fun X hMr => ?_⟩
  have hx : space4 X ≠ 0 := by
    intro h0; have hr0 : r3 (space4 X) = 0 := by simp [r3, h0]
    linarith
  obtain ⟨hg, hgInv⟩ := gFromSlope_eq_gShares4_near U M hU hx
  have hE := einstein4_gShares4 hM.le hMr
  refine ⟨hg, hgInv, ?_, fun μ ν => ?_⟩
  · rw [hg.eq_of_nhds, hgInv.eq_of_nhds]; exact hE.1
  · rw [ricci4_congr_nhds' hg hgInv μ ν, einstein4_congr_nhds' hg hgInv μ ν]
    exact hE.2 μ ν

private lemma r3_radPt (ρ : ℝ) (hρ : 0 < ρ) : r3 (space4 ![0, ρ, 0, 0]) = ρ := by
  unfold r3 space4; simp; exact Real.sqrt_sq hρ.le

private lemma metric_quant_shares {M : ℝ} (hM : 0 ≤ M) {X : Fin 4 → ℝ}
    (hMr : M < 2 * r3 (space4 X)) :
    N_of_g (gShares4 M) X = N (M / r3 (space4 X)) ∧
    psi_sq_of_g (gShares4 M) X = psi (M / r3 (space4 X)) ^ 2 := by
  have hx0 : space4 X ≠ 0 := by
    intro h0; have hr0 : r3 (space4 X) = 0 := by simp [r3, h0]
    linarith
  have hposR : 0 < r3 (space4 X) := r3_pos hx0
  have hNpos : 0 < N (M / r3 (space4 X)) := N_share_pos hM hposR hMr
  constructor
  · unfold N_of_g gShares4 static4; simp; exact Real.sqrt_sq hNpos.le
  · unfold psi_sq_of_g gShares4 static4; simp
    have h4 : psi (M / r3 (space4 X)) ^ 4 = (psi (M / r3 (space4 X)) ^ 2) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (by positivity)]

private lemma geod_congr_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X X' X'' : ℝ → Fin 4 → ℝ} {τ : ℝ}
    (hg : g =ᶠ[𝓝 (X τ)] g') (hInv : gInv =ᶠ[𝓝 (X τ)] gInv') (κ : Fin 4) :
    geodesicEq_of_g g gInv X X' X'' τ κ ↔ geodesicEq_of_g g' gInv' X X' X'' τ κ := by
  unfold geodesicEq_of_g
  have hc : ∀ α β : Fin 4,
      Mixed.Gravity.EinsteinAtRestFromTheShares.christoffel4 g gInv (X τ) κ α β =
      Mixed.Gravity.EinsteinAtRestFromTheShares.christoffel4 g' gInv' (X τ) κ α β := by
    intro α β
    unfold Mixed.Gravity.EinsteinAtRestFromTheShares.christoffel4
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

private lemma rad_bridge_from_loc {U : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hLoc : ∀ X : Fin 4 → ℝ, M < 2 * r3 (space4 X) →
      (gFromSlope U =ᶠ[𝓝 X] gShares4 M) ∧ (gFromSlopeInv U =ᶠ[𝓝 X] gShares4Inv M))
    {ρ₀ : ℝ} (hρ₀ : M / 2 < ρ₀) :
    (fun ρ => N_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => N (M / ρ)) ∧
    (fun ρ => psi_sq_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => psi (M / ρ) ^ 2) ∧
    (fun ρ => C_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => C (M / ρ)) ∧
    (fun ρ => arealR_of_g (gFromSlope U) ρ) =ᶠ[𝓝 ρ₀] (fun ρ => arealR M ρ) ∧
    (∀ L : ℝ, V_null_of_g (gFromSlope U) L =ᶠ[𝓝 ρ₀] V_null_iso M L) ∧
    (∀ L : ℝ, V_iso_of_g (gFromSlope U) L =ᶠ[𝓝 ρ₀] V_iso M L) := by
  have hρpos : 0 < ρ₀ := by linarith
  have hdom : ∀ᶠ ρ in 𝓝 ρ₀, M / 2 < ρ ∧ 0 < ρ :=
    Filter.inter_mem (isOpen_Ioi.mem_nhds hρ₀) (isOpen_Ioi.mem_nhds hρpos)
  have hNψ : (fun ρ => N_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => N (M / ρ)) ∧
      (fun ρ => psi_sq_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => psi (M / ρ) ^ 2) := by
    refine ⟨hdom.mono fun ρ ⟨hMρ, hρ⟩ => ?_, hdom.mono fun ρ ⟨hMρ, hρ⟩ => ?_⟩
    · have hMr : M < 2 * r3 (space4 (![0, ρ, 0, 0] : Fin 4 → ℝ)) := by rw [r3_radPt ρ hρ]; linarith
      obtain ⟨hg', _⟩ := hLoc ![0, ρ, 0, 0] hMr
      have hm := (metric_quant_shares hM hMr).1
      rw [r3_radPt ρ hρ] at hm
      unfold N_of_g at hm ⊢; dsimp only at hm ⊢; rw [hg'.eq_of_nhds]; exact hm
    · have hMr : M < 2 * r3 (space4 (![0, ρ, 0, 0] : Fin 4 → ℝ)) := by rw [r3_radPt ρ hρ]; linarith
      obtain ⟨hg', _⟩ := hLoc ![0, ρ, 0, 0] hMr
      have hm := (metric_quant_shares hM hMr).2
      rw [r3_radPt ρ hρ] at hm
      unfold psi_sq_of_g at hm ⊢; dsimp only at hm ⊢; rw [hg'.eq_of_nhds]; exact hm
  have hC : (fun ρ => C_of_g (gFromSlope U) ![0, ρ, 0, 0]) =ᶠ[𝓝 ρ₀] (fun ρ => C (M / ρ)) := by
    filter_upwards [hdom, hNψ.1, hNψ.2] with ρ ⟨hMρ, hρ⟩ hN hψ
    unfold C_of_g; rw [hN, hψ]
    have h0le : 0 ≤ M / ρ := by positivity
    have h1 : -2 < M / ρ := by linarith
    have h2 : M / ρ < 2 := (div_lt_iff₀ hρ).2 (by linarith)
    exact (C_eq_N_div h1 h2).symm
  have hR : (fun ρ => arealR_of_g (gFromSlope U) ρ) =ᶠ[𝓝 ρ₀] (fun ρ => arealR M ρ) := by
    filter_upwards [hNψ.2] with ρ hψ; unfold arealR_of_g arealR; rw [hψ]
  have hVn : ∀ L : ℝ, V_null_of_g (gFromSlope U) L =ᶠ[𝓝 ρ₀] V_null_iso M L := by
    intro L; filter_upwards [hNψ.1, hNψ.2] with ρ hN hψ
    unfold V_null_of_g C_of_g V_null_iso; rw [hN, hψ]; ring
  have hVi : ∀ L : ℝ, V_iso_of_g (gFromSlope U) L =ᶠ[𝓝 ρ₀] V_iso M L := by
    intro L; filter_upwards [hNψ.1, hNψ.2] with ρ hN hψ
    unfold V_iso_of_g V_iso; rw [hN, hψ]
    have hsq : (psi (M / ρ) ^ 2) ^ 2 = psi (M / ρ) ^ 4 := by ring
    rw [hsq]
  exact ⟨hNψ.1, hNψ.2, hC, hR, hVn, hVi⟩

/-- **Step 6 (`metric & vacuum → classical tests & bound orbits`):**
    Actually uses `hStep5` (`0 < M` and `gFromSlope U =ᶠ gShares4 M`) with NO extra ODE assumption. -/
theorem step6_metric_and_vacuum_to_tests (U : ℝ → ℝ) (M : ℝ)
    (hStep5 : MetricAndVacuum U M) :
    ClassicalTestsForMetric (gFromSlope U) (gFromSlopeInv U) M := by
  rcases hStep5 with ⟨hM, _, hVac⟩
  have hLoc : ∀ X : Fin 4 → ℝ, M < 2 * r3 (space4 X) →
      (gFromSlope U =ᶠ[𝓝 X] gShares4 M) ∧ (gFromSlopeInv U =ᶠ[𝓝 X] gShares4Inv M) :=
    fun X hMr => ⟨(hVac X hMr).1, (hVac X hMr).2.1⟩
  have hColl := classical_tests_collected
  refine ⟨hM, ?_, fun b hb h27 => hColl.2.1 M b hM hb h27, fun b x₁ x₂ hb => hColl.2.2.2.1 M b x₁ x₂ hb, ?_, ?_, ?_⟩
  · intro ρ hρ₀
    have hρ : 0 < ρ := by linarith
    have hbr := rad_bridge_from_loc hM.le hLoc hρ₀
    have hN := hbr.1.eq_of_nhds
    have hψ := hbr.2.1.eq_of_nhds
    have hC := hbr.2.2.1.eq_of_nhds
    have hR := hbr.2.2.2.1.eq_of_nhds
    have hpsidef : psi (M / ρ) = 1 + M / (2 * ρ) := by
      unfold psi Physics.Gravity.TwoRulesGiveSchwarzschild.omega; ring
    have hNdef : N (M / ρ) = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) := by
      unfold N Physics.Gravity.TwoRulesGiveSchwarzschild.alpha
        Physics.Gravity.TwoRulesGiveSchwarzschild.omega
      have hne1 : 1 + M / (2 * ρ) ≠ 0 := by positivity
      have hne2 : 1 / 2 + M / ρ * (1 / 4) ≠ 0 := by positivity
      field_simp
    have hdivpos : 0 < M / (2 * ρ) := by positivity
    have hlc := hColl.1 (M / (2 * ρ)) (by linarith) (by rw [div_lt_one (by positivity)]; linarith)
    have h2m : 2 * (M / (2 * ρ)) = M / ρ := by field_simp [hρ.ne']
    rw [h2m] at hlc
    refine ⟨by rw [hN, hNdef], by rw [hψ, hpsidef], by rw [hC, hlc.2], ?_, hR⟩
    unfold n_of_g C_of_g n_tower
    show 1 / (N_of_g (gFromSlope U) ![0, ρ, 0, 0] / psi_sq_of_g (gFromSlope U) ![0, ρ, 0, 0]) = 1 / C (M / ρ)
    rw [← hC]; rfl
  · intro L ρ₀ hρ₀ hL
    have hbr := rad_bridge_from_loc hM.le hLoc hρ₀
    have hd1 : deriv (V_null_of_g (gFromSlope U) L) ρ₀ = deriv (V_null_iso M L) ρ₀ := hbr.2.2.2.2.1 L |>.deriv_eq
    have hd2 : deriv (deriv (V_null_of_g (gFromSlope U) L)) ρ₀ =
        deriv (deriv (V_null_iso M L)) ρ₀ := (hbr.2.2.2.2.1 L).deriv.deriv_eq
    rw [hd1, hd2, hbr.2.2.2.1.eq_of_nhds]
    exact ⟨(photon_sphere_iff M L ρ₀ hM hρ₀ hL).1, fun h3 =>
      (photon_sphere_unstable_and_impact M L ρ₀ hM hρ₀ h3 hL).2.1⟩
  · intro ρ₀ m hρ₀ _hm
    have hbr := rad_bridge_from_loc hM.le hLoc hρ₀
    have hR := hbr.2.2.2.1.eq_of_nhds
    have heqv : ∀ X X' X'' : ℝ → Fin 4 → ℝ,
        IsCircularMotion_of_g (gFromSlope U) (gFromSlopeInv U) ρ₀ X X' X'' ↔
        ((∀ τ μ, HasDerivAt (fun s => X s μ) (X' τ μ) τ ∧ HasDerivAt (fun s => X' s μ) (X'' τ μ) τ) ∧
         (∀ τ κ, geodesicEq4 M X X' X'' τ κ) ∧
         (∀ τ, metricNorm4 M (X τ) (X' τ) = -1) ∧
         (∀ τ, r3 (space4 (X τ)) = ρ₀) ∧ (∀ τ, X τ 3 = 0) ∧ 0 < X' 0 0) := by
      intro X X' X''
      constructor <;> rintro ⟨hder, hgeo, hnorm, hrad, hpl, hpos⟩ <;> refine ⟨hder, ?_, ?_, hrad, hpl, hpos⟩
      · intro τ κ
        have hMr : M < 2 * r3 (space4 (X τ)) := by rw [hrad τ]; linarith
        obtain ⟨hg, hInv⟩ := hLoc (X τ) hMr
        exact (geod_congr_nhds hg hInv κ).mp (hgeo τ κ)
      · intro τ
        have hMr : M < 2 * r3 (space4 (X τ)) := by rw [hrad τ]; linarith
        obtain ⟨hg, _⟩ := hLoc (X τ) hMr
        rw [← hnorm τ, metricNorm4_eq_quadForm]; unfold metricNorm_of_g; rw [hg.eq_of_nhds]
      · intro τ κ
        have hMr : M < 2 * r3 (space4 (X τ)) := by rw [hrad τ]; linarith
        obtain ⟨hg, hInv⟩ := hLoc (X τ) hMr
        exact (geod_congr_nhds hg hInv κ).mpr (hgeo τ κ)
      · intro τ
        have hMr : M < 2 * r3 (space4 (X τ)) := by rw [hrad τ]; linarith
        obtain ⟨hg, _⟩ := hLoc (X τ) hMr
        rw [← hnorm τ, metricNorm4_eq_quadForm]; unfold metricNorm_of_g; rw [hg.eq_of_nhds]
    have hang_eq : ∀ X X' : ℝ → Fin 4 → ℝ, r3 (space4 (X 0)) = ρ₀ →
        angMom_of_g (gFromSlope U) (X 0) (X' 0) 0 1 = angMom4 M (X 0) (X' 0) 0 1 := by
      intro X X' hrad0
      have hMr0 : M < 2 * r3 (space4 (X 0)) := by rw [hrad0]; linarith
      obtain ⟨hg, _⟩ := hLoc (X 0) hMr0
      unfold angMom_of_g angMom4
      rw [show psi_sq_of_g (gFromSlope U) (X 0) = psi_sq_of_g (gShares4 M) (X 0) by
        unfold psi_sq_of_g; rw [hg.eq_of_nhds]]
      rw [(metric_quant_shares hM.le hMr0).2]
      have h4 : (psi (M / r3 (space4 (X 0))) ^ 2) ^ 2 = psi (M / r3 (space4 (X 0))) ^ 4 := by ring
      rw [h4]; rfl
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
      have hVi2 : deriv (deriv (V_iso_of_g (gFromSlope U) L)) ρ₀ = deriv (deriv (V_iso M L)) ρ₀ :=
        (hbr.2.2.2.2.2 L).deriv.deriv_eq
      rw [hang_eq X X' (hrad 0), hVi2]
      exact (Mixed.Gravity.PhotonSphereAndLastOrbit.V_iso_stable_iff M L ρ₀ hM hρ₀ hV).1
  · intro p e he0 he1 hp
    obtain ⟨X, X', X'', ρ, φ, τ₁, τ₂, ht1, ht2, hder, hgeo, hMr, hnorm0, hEkill, hang, hpl, hpol,
      hR0, hR1, hR2, _, _, hphi2, ⟨Δφ, hΔφ, _, hrem⟩⟩ := bound_orbit_exists_for_geodesic4 hM he0 he1 hp
    have hr3_eq : ∀ τ : ℝ, r3 (space4 (X τ)) = ρ τ := by
      intro τ
      obtain ⟨hρp, hx1, hx2, _, _⟩ := hpol τ
      have hx3 := (hpl τ).1
      unfold r3 space4; simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
      rw [h3, hx1, hx2, hx3]
      have hs : (ρ τ * Real.cos (φ τ)) ^ 2 + (ρ τ * Real.sin (φ τ)) ^ 2 + 0 ^ 2 = ρ τ ^ 2 := by
        linear_combination ρ τ ^ 2 * Real.cos_sq_add_sin_sq (φ τ)
      rw [hs, Real.sqrt_sq hρp.le]
    have hR_eq : ∀ τ : ℝ, arealR_of_g (gFromSlope U) (ρ τ) = arealR M (ρ τ) := by
      intro τ
      have hMρ : M / 2 < ρ τ := by have := hMr τ; rw [hr3_eq τ] at this; linarith
      exact (rad_bridge_from_loc hM.le hLoc hMρ).2.2.2.1.eq_of_nhds
    refine ⟨?_, X, X', X'', ρ, φ, τ₁, τ₂, ht1, ht2, hder, ?_, hMr, ?_, ?_, ?_, ?_, ?_, ?_, hphi2⟩
    · rw [← hΔφ]; exact ⟨hrem.1, hrem.2.2⟩
    · intro τ κ; obtain ⟨hg, hInv⟩ := hLoc (X τ) (hMr τ)
      exact (geod_congr_nhds hg hInv κ).mpr (hgeo τ κ)
    · obtain ⟨hg, _⟩ := hLoc (X 0) (hMr 0)
      unfold metricNorm_of_g; rw [hg.eq_of_nhds, ← metricNorm4_eq_quadForm]; exact hnorm0
    · obtain ⟨hg, _⟩ := hLoc (X 0) (hMr 0)
      unfold E_killing_of_g; rw [hg.eq_of_nhds]
      have h00 : -gShares4 M (X 0) 0 0 = N (M / r3 (space4 (X 0))) ^ 2 := by unfold gShares4 static4; simp
      rw [h00]; exact hEkill
    · obtain ⟨hg, _⟩ := hLoc (X 0) (hMr 0)
      unfold angMom_of_g
      rw [show psi_sq_of_g (gFromSlope U) (X 0) = psi_sq_of_g (gShares4 M) (X 0) by
        unfold psi_sq_of_g; rw [hg.eq_of_nhds]]
      rw [(metric_quant_shares hM.le (hMr 0)).2]
      have h4 : (psi (M / r3 (space4 (X 0))) ^ 2) ^ 2 = psi (M / r3 (space4 (X 0))) ^ 4 := by ring
      rw [h4]; exact hang
    · rw [hR_eq 0]; exact hR0
    · rw [hR_eq τ₁]; exact hR1
    · rw [hR_eq τ₂]; exact hR2

/-- **Step 7 (`tests + u ≤ 1 → nothing inside R = 2M`):**
    Actually uses BOTH `hStep2` (`u ≤ 1`) AND `hStep6` (`0 < M` and `arealR_of_g = arealR`). -/
theorem step7_tests_to_nothing_inside (U : ℝ → ℝ) (M u a o : ℝ)
    (hStep2 : HingeBounds u a o)
    (hStep6 : ClassicalTestsForMetric (gFromSlope U) (gFromSlopeInv U) M) :
    NothingInsideConclusion (gFromSlope U) M u := by
  obtain ⟨_, _, hu_le, _, _⟩ := hStep2
  obtain ⟨hM, hRad, _, _, _, _, _⟩ := hStep6
  obtain ⟨_, hb1, hb2, hb3⟩ := nothing_inside_one_statement hM
  refine ⟨hu_le, hb1, hb2, fun ρ hρ₀ => ?_, hb3⟩
  have hρ : 0 < ρ := by linarith
  have hReq := (hRad ρ hρ₀).2.2.2.2
  have hge := (hb3 ρ hρ).1
  have heq := (hb3 ρ hρ).2.1
  rw [hReq, ← arealRU_eq_arealR]
  rcases lt_or_eq_of_le hge with h | h
  · exact h
  · exfalso; have hhalf : ρ = M / 2 := heq.mp h.symm; linarith

/-- **Complete chain (`G3`, Queue `G3`):** chains Steps 1–7 with zero unused hypotheses. -/
theorem schwarzschild_chain_no_idle_step (E Q : ℕ) (hE : 0 < E) (hQ : 0 < Q)
    (U : ℝ → ℝ) (M : ℝ) (hHarm : IsRadialHarmonicWithFlux U M) :
    let a := (E : ℝ) / ((E : ℝ) + (Q : ℝ))
    let o := (Q : ℝ) / ((E : ℝ) + (Q : ℝ))
    let u := ((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ))
    SharesFromCounts E Q a o u ∧
    HingeBounds u a o ∧
    ClockRulerAtU u a o ∧
    ExteriorShares U M ∧
    MetricAndVacuum U M ∧
    ClassicalTestsForMetric (gFromSlope U) (gFromSlopeInv U) M ∧
    NothingInsideConclusion (gFromSlope U) M u := by
  have s1 := step1_counts_to_shares E Q hE hQ
  have s2 := step2_shares_to_hinge s1
  have s3 := step3_hinge_to_clock_ruler s2
  have s4 := step4_harmonic_slope_to_exterior_shares U M hHarm
  have s5 := step5_exterior_shares_to_metric_and_vacuum U M s4
  have s6 := step6_metric_and_vacuum_to_tests U M s5
  have s7 := step7_tests_to_nothing_inside U M _ _ _ s2 s6
  exact ⟨s1, s2, s3, s4, s5, s6, s7⟩

/-- **Non-vacuity certificate:** `E = 1, Q = 2, M = 1, U(ρ) = 1 / ρ` satisfies EVERY hypothesis
    of `schwarzschild_chain_no_idle_step`, so none of the step predicates are vacuous. -/
theorem chain_is_nonvacuous :
    ∃ (E Q : ℕ) (hE : 0 < E) (hQ : 0 < Q) (U : ℝ → ℝ) (M : ℝ),
      IsRadialHarmonicWithFlux U M ∧
      (SharesFromCounts E Q ((E : ℝ) / ((E : ℝ) + (Q : ℝ))) ((Q : ℝ) / ((E : ℝ) + (Q : ℝ)))
          (((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ))) ∧
       HingeBounds (((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ)))
         ((E : ℝ) / ((E : ℝ) + (Q : ℝ))) ((Q : ℝ) / ((E : ℝ) + (Q : ℝ))) ∧
       ClockRulerAtU (((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ)))
         ((E : ℝ) / ((E : ℝ) + (Q : ℝ))) ((Q : ℝ) / ((E : ℝ) + (Q : ℝ))) ∧
       ExteriorShares U M ∧
       MetricAndVacuum U M ∧
       ClassicalTestsForMetric (gFromSlope U) (gFromSlopeInv U) M ∧
       NothingInsideConclusion (gFromSlope U) M (((Q : ℝ) - (E : ℝ)) / ((E : ℝ) + (Q : ℝ)))) := by
  let U : ℝ → ℝ := fun ρ => 1 / ρ
  have hHarm : IsRadialHarmonicWithFlux U 1 := by
    have hd : ∀ r : ℝ, 0 < r → HasDerivAt U (-1 / r ^ 2) r := by
      intro r hr
      have h1 := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id r) hr.ne'
      rw [show U = (fun x : ℝ => 1) / id from rfl]
      exact h1.congr_deriv (by simp)
    have hderiv : ∀ r, r ∈ Set.Ioi (0 : ℝ) → deriv U r = -1 / r ^ 2 :=
      fun r hr => (hd r (Set.mem_Ioi.mp hr)).deriv
    refine ⟨fun ρ hρ => ⟨?_, (hd ρ hρ).differentiableAt⟩, ?_, one_pos, ⟨1, one_pos, ?_⟩⟩
    · have hfn : (fun r => deriv U r) =ᶠ[𝓝 ρ] (fun r => -1 / r ^ 2) :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hρ)) hderiv
      have hd2 : HasDerivAt (fun r : ℝ => -1 / r ^ 2) (-(2 / ρ) * (-1 / ρ ^ 2)) ρ := by
        have hp := (hasDerivAt_const ρ (-1 : ℝ)).div (hasDerivAt_pow 2 ρ) (pow_ne_zero 2 hρ.ne')
        refine hp.congr_deriv ?_
        field_simp [hρ.ne']
        ring
      rw [hderiv ρ (Set.mem_Ioi.mpr hρ)]
      exact hd2.congr_of_eventuallyEq hfn
    · simpa [U] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
    · rw [hderiv 1 (Set.mem_Ioi.mpr one_pos)]; ring
  exact ⟨1, 2, one_pos, two_pos, U, 1, hHarm,
    schwarzschild_chain_no_idle_step 1 2 one_pos two_pos U 1 hHarm⟩

end
end Mixed.Gravity.AChainWithNoIdleStep
