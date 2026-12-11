import Mathlib
import Mixed.Gravity.RadialHarmonicOnTheShares
import Mixed.Gravity.EinsteinAtRestFromTheShares
import Mixed.Gravity.ChainToSchwarzschild

/-!
# The Harmonic Slope Substituted into the Shares' Metric (`TheSlopeIntoTheMetric`)

**Records:** CRY-1668
**Shows:**
- Proves the main results (continuous_space4, continuous_update4, partial4_congr_nhds, partialS4_congr_nhds, christoffel4_congr_nhds, ricci4_congr_nhds, scalarCurv4_congr_nhds, einstein4_congr_nhds) on the module's objects.
**Does not show:**
- Does not derive why `U` is radial and harmonic (`CRY-775`) or the two rules `N = α/ω`, `ψ = 2ω` (`CRY-640`).
**Rests on:** ClockAndRulerRules, HarmonicShares, RadialHarmonicExcess
-/

namespace Mixed.Gravity.TheSlopeIntoTheMetric

open Filter Topology
open Physics.Gravity.TwoRulesGiveSchwarzschild (alpha omega N psi)
open Mixed.Gravity.RadialHarmonicOnTheShares (radial_harmonic_on_the_shares)
open Mixed.Gravity.EinsteinAtRestFromTheShares
  (r3 r3_pos continuous_r3 space4 update4 update4_eq_self partial4 partialS4 christoffel4
   ricci4 scalarCurv4 einstein4 static4 static4Inv gShares4 gShares4Inv einstein4_gShares4)

/-- 4D static isotropic metric built directly from an arbitrary slope `U : ℝ → ℝ` via `N(U(r))`
    and `ψ(U(r))`. -/
noncomputable def gFromSlope (U : ℝ → ℝ) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  static4 (fun x => N (U (r3 x))) (fun x => psi (U (r3 x)))

/-- Inverse 4D static isotropic metric built directly from `U : ℝ → ℝ`. -/
noncomputable def gFromSlopeInv (U : ℝ → ℝ) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  static4Inv (fun x => N (U (r3 x))) (fun x => psi (U (r3 x)))

private lemma continuous_space4 : Continuous space4 :=
  continuous_pi fun i => continuous_apply i.succ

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
  have hInv0 : gInv X = gInv' X := hInv.eq_of_nhds
  have hsum :
      (∑ lam : Fin 4, gInv X κ lam *
        (partial4 g μ X ν lam + partial4 g ν X μ lam - partial4 g lam X μ ν)) =
      (∑ lam : Fin 4, gInv' X κ lam *
        (partial4 g' μ X ν lam + partial4 g' ν X μ lam - partial4 g' lam X μ ν)) := by
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [hInv0, partial4_congr_nhds hg μ ν lam, partial4_congr_nhds hg ν μ lam,
      partial4_congr_nhds hg lam μ ν]
  rw [hsum]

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

private lemma scalarCurv4_congr_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 X] g') (hInv : gInv =ᶠ[𝓝 X] gInv') :
    scalarCurv4 g gInv X = scalarCurv4 g' gInv' X := by
  unfold scalarCurv4
  have hInv0 : gInv X = gInv' X := hInv.eq_of_nhds
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [hInv0, ricci4_congr_nhds hg hInv μ ν]

private lemma einstein4_congr_nhds {g g' gInv gInv' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {X : Fin 4 → ℝ} (hg : g =ᶠ[𝓝 X] g') (hInv : gInv =ᶠ[𝓝 X] gInv') (μ ν : Fin 4) :
    einstein4 g gInv X μ ν = einstein4 g' gInv' X μ ν := by
  unfold einstein4
  rw [ricci4_congr_nhds hg hInv μ ν, scalarCurv4_congr_nhds hg hInv, hg.eq_of_nhds]

/-- **Substitution lemma:** whenever `U ρ = M / ρ` on `(0, ∞)`, `gFromSlope U` and
    `gFromSlopeInv U` agree with `gShares4 M` and `gShares4Inv M` on a neighbourhood of every
    point `X` with `space4 X ≠ 0`. -/
theorem gFromSlope_eq_gShares4_near (U : ℝ → ℝ) (M : ℝ)
    (hU : ∀ ρ > 0, U ρ = M / ρ) {X : Fin 4 → ℝ} (hx : space4 X ≠ 0) :
    (gFromSlope U =ᶠ[𝓝 X] gShares4 M) ∧ (gFromSlopeInv U =ᶠ[𝓝 X] gShares4Inv M) := by
  have hopen : IsOpen {Y : Fin 4 → ℝ | space4 Y ≠ 0} :=
    isOpen_ne.preimage continuous_space4
  have hnhds : ∀ᶠ Y in 𝓝 X, space4 Y ≠ 0 := hopen.mem_nhds hx
  refine ⟨hnhds.mono fun Y hY => ?_, hnhds.mono fun Y hY => ?_⟩
  · unfold gFromSlope gShares4 static4
    dsimp only
    rw [hU (r3 (space4 Y)) (r3_pos hY)]
  · unfold gFromSlopeInv gShares4Inv static4Inv
    dsimp only
    rw [hU (r3 (space4 Y)) (r3_pos hY)]

/-- **Closed link from radial harmonic slope to 4D vacuum Einstein (`B67`):**
    If `U : ℝ → ℝ` solves `U'' + (2/ρ) U' = 0` on `(0, ∞)`, vanishes at infinity, and has
    Gauss flux `4 π M` (`0 ≤ M`), then `U(ρ) = M / ρ` (`u = M / (2ρ)`), and the metric
    `gFromSlope U = diag(-N(U)², ψ(U)⁴, ψ(U)⁴, ψ(U)⁴)` built directly from `U` equals
    `gShares4 M` near every point `X` outside the horizon `M < 2 r3 (space4 X)`, is invertible,
    and has all `16` components of its Ricci and Einstein tensors equal to `0`. -/
theorem radial_harmonic_slope_gives_vacuum_einstein
    (U : ℝ → ℝ)
    (hODE : ∀ ρ > 0, HasDerivAt (fun r => deriv U r) (-(2 / ρ) * deriv U ρ) ρ ∧
      DifferentiableAt ℝ U ρ)
    (hTop : Tendsto U atTop (𝓝 0))
    (M : ℝ) (hM : 0 ≤ M)
    (hFlux : ∃ ρ₀ > 0, -4 * Real.pi * ρ₀ ^ 2 * deriv U ρ₀ = 4 * Real.pi * M) :
    (∀ ρ > 0,
      U ρ = M / ρ ∧
      alpha (U ρ) = (1 - M / (2 * ρ)) / 2 ∧
      omega (U ρ) = (1 + M / (2 * ρ)) / 2 ∧
      psi (U ρ) = 1 + M / (2 * ρ) ∧
      (-2 < M / ρ → N (U ρ) = (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)))) ∧
    (∀ X : Fin 4 → ℝ, M < 2 * r3 (space4 X) →
      (gFromSlope U =ᶠ[𝓝 X] gShares4 M) ∧
      gFromSlope U X * gFromSlopeInv U X = 1 ∧
      ∀ μ ν : Fin 4,
        ricci4 (gFromSlope U) (gFromSlopeInv U) X μ ν = 0 ∧
        einstein4 (gFromSlope U) (gFromSlopeInv U) X μ ν = 0) := by
  have hRad := (radial_harmonic_on_the_shares U hODE).2 hTop M hFlux
  have hUeq : ∀ ρ > 0, U ρ = M / ρ := fun ρ hρ => (hRad ρ hρ).1
  refine ⟨fun ρ hρ => ?_, fun X hMr => ?_⟩
  · obtain ⟨hU, _, ha, ho, hp, hN, _⟩ := hRad ρ hρ
    exact ⟨hU, ha, ho, hp, hN⟩
  · have hx : space4 X ≠ 0 := by
      intro h0
      have hr0 : r3 (space4 X) = 0 := by simp [r3, h0]
      linarith
    obtain ⟨hg, hgInv⟩ := gFromSlope_eq_gShares4_near U M hUeq hx
    have hE := einstein4_gShares4 hM hMr
    refine ⟨hg, ?_, fun μ ν => ?_⟩
    · rw [hg.eq_of_nhds, hgInv.eq_of_nhds]
      exact hE.1
    · rw [ricci4_congr_nhds hg hgInv μ ν, einstein4_congr_nhds hg hgInv μ ν]
      exact hE.2 μ ν

end Mixed.Gravity.TheSlopeIntoTheMetric
