import Mathlib
import Physics.SpaceTime.Core
import Reached.DiscreteCosmology
import Physics.Gravity.E10KasnerBilliard
import Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking
import Reached.PlancksLaw
import Reached.Photon
import Reached.LightConeAndLocality
import Reached.QuantumMotionAndTunnelling
import Reached.Why3Plus1SpinStatisticsAndEverettLoopholes

/-!
# Clean-lattice Cosmology Closure: Big Bang Singularity & `FCC12` UV Ceiling (`CRY-131`), de Sitter Heat Death (`CRY-132`), CMB Recombination & Acoustic Peaks (`CRY-133`), and Janus Arrow of Time

**Records:** CRY-131, CRY-132, CRY-133, CRY-142, CRY-482
**Shows:**
- **`BigBang_FLRWPastSingularity_Kretschmann_And_FCC12UVCeiling_CRY131` (`CRY-131`):**
- From `DiscreteCosmology` §1's `4 x 4` FLRW Einstein equation `G = (8 * pi * G) * T_FLRW4` and the strong energy condition `StrongEnergyCond rho P` (`0 <= rho + 3 P`), proves `a'' <= 0`.
- Proves via `HasDerivAt` monotonicity (`antitoneOn_of_hasDerivWithinAt_nonpos`) and MVT (`Convex.mul_sub_le_image_sub_of_le_deriv`) BOTH: (a) the finite positive past-span bound `t0 - a t0 / a' t0 < t_min` (`t0 - t_min < 1 / H_0`) whenever `0 < a` on `[t_min, t0]`, and (b) a non-vacuous concavity IVT zero-crossing (`a.
- Exact power-law ages `1 / (2 H_0)` (radiation `w = 1/3`) and `2 / (3 H_0)` (dust `w = 0`), with `rho_eos -> +infty`, `T(a) -> +infty`, and reduced flat-FLRW Kretschmann scalar `kretschmannFLRW4 = 12 * ((a''/a)^2 + (a'/a)^4) -> +infty` as `t -> 0+` (algebraic expression rather than contracted componentwise from.
- Clean-lattice `FCC12` UV ceiling `Photon.omegaFCC k <= 2` globally (attained at `(pi, 0, 0)` and `FCCBrillouin864` mode `(6, 0, 0)`), finite zero-point energy per site `FCC12ZeroPointPerSite <= 2`, and linear high-`T` thermal energy bound `E_FCC12_thermal (1/T) / 864 < (863 / 432) * T`, paired with.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Gravity/E10KasnerBilliard, Reached/BigBangHeatDeathCMBAndArrowOfTime, Reached/RiemannBigBangBounceThomsonCMBAndKacEnsembleArrow] is a top-down target specification (continuum.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/BigBangHeatDeathCMBAndArrowOfTime] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/BigBangHeatDeathCMBAndArrowOfTime, Reached/DiscreteCosmology, Reached/RiemannBigBangBounceThomsonCMBAndKacEnsembleArrow] is a top-down target specification (continuum.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Gravity/E10KasnerBilliard, Reached/BigBangHeatDeathCMBAndArrowOfTime, Reached/CasiniBekensteinSecondLawAndHolography,.
**Rests on:** none (mathematics only)
-/

namespace Reached.BigBangHeatDeathCMBAndArrowOfTime

open Matrix BigOperators Filter Topology MeasureTheory Set intervalIntegral
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core
open Reached.DiscreteCosmology
open Physics.Gravity.E10KasnerBilliard
open Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking
open Reached.PlancksLaw
open Reached.Photon
open Reached.LightConeAndLocality
open Reached.UnruhEffect
open Reached.Why3Plus1SpinStatisticsAndEverettLoopholes

/-! ## §0 Shared Finite-Index & Calculus Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp


/-! ## §1 The Big Bang: FLRW Past-Singularity Theorem vs `FCC12` UV Ceiling & `E_{10}` Kasner (`CRY-131`) -/

/-- Strong energy condition `rho + 3 * P >= 0` for a cosmological perfect fluid (`shape, not a result`). -/
def StrongEnergyCond (ρ P : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ ρ t + 3 * P t

/-- Reduced flat `4D` FLRW Kretschmann algebraic expression `K = 12 * ((a''/a)^2 + (a'/a)^4)`
(not contracted componentwise from `riemann4`). -/
noncomputable def kretschmannFLRW4 (a a' a'' : ℝ) : ℝ :=
  12 * ((a'' / a) ^ 2 + (a' / a) ^ 4)

/-- Total `FCC12` two-polarization zero-point photon energy per site on `864`-site `FCCBrillouin864`. -/
noncomputable def FCC12ZeroPointPerSite : ℝ :=
  (∑ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0), omegaFCC_grid k) / 864

private lemma flrw_sec_forces_concavity {G t : ℝ} {a a' a'' ρ P : ℝ → ℝ}
    (hG : 0 < G) (ha : 0 < a t) (hSEC : StrongEnergyCond ρ P)
    (hE :
      let gam := gammaFLRW4 (a t) (a' t)
      let dgam := dgammaFLRW4 (a t) (a' t) (a'' t)
      let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
      let Rscal := ricciScalarFLRW4 (gFLRW4Inv (a t)) Rmat
      let Gmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a t)) Rmat Rscal)
      Gmat = (8 * Real.pi * G) • T_FLRW4 (a t) (ρ t) (P t)) :
    a'' t ≤ 0 := by
  have hiff := Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions.2.2.1
    G (a t) (a' t) (a'' t) (ρ t) (P t) ha.ne'
  have hF2 : a'' t / a t = -(4 * Real.pi * G / 3) * (ρ t + 3 * P t) := (hiff.mp hE).2
  have ha'' : a'' t = -(4 * Real.pi * G / 3) * a t * (ρ t + 3 * P t) := by
    have hm := congrArg (fun x => x * a t) hF2
    rw [div_mul_cancel₀ _ ha.ne'] at hm
    rw [hm]; ring
  have hpref : 0 ≤ (4 * Real.pi * G / 3) * a t := by positivity
  have hsec := hSEC t
  nlinarith

private lemma flrw_concavity_past_singularity
    (a a' a'' : ℝ → ℝ) (t0 t_min : ℝ)
    (ht_le : t_min ≤ t0) (ha0 : 0 < a t0) (ha'0 : 0 < a' t0)
    (hderiv : ∀ t ∈ Set.Icc t_min t0,
      HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t ∧ a'' t ≤ 0) :
    (∀ t ∈ Set.Icc t_min t0, a t ≤ a t0 * (1 + (a' t0 / a t0) * (t - t0))) ∧
    (t_min ≤ t0 - a t0 / a' t0 →
      a (t0 - a t0 / a' t0) ≤ 0 ∧
      ∃ t_BB ∈ Set.Ico (t0 - a t0 / a' t0) t0, a t_BB = 0) := by
  have ha'_anti : AntitoneOn a' (Set.Icc t_min t0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := a'') (convex_Icc t_min t0) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).2.1.continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).2.1.hasDerivWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).2.2
  have ha_cont : ContinuousOn a (Set.Icc t_min t0) :=
    fun t ht => (hderiv t ht).1.continuousAt.continuousWithinAt
  have ha_diff : DifferentiableOn ℝ a (interior (Set.Icc t_min t0)) :=
    fun t ht => (hderiv t (interior_subset ht)).1.differentiableAt.differentiableWithinAt
  have hle_deriv : ∀ s ∈ interior (Set.Icc t_min t0), a' t0 ≤ deriv a s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc t_min t0 := interior_subset hs
    rw [(hderiv s hs_icc).1.deriv]
    exact ha'_anti hs_icc ⟨ht_le, le_rfl⟩ hs_icc.2
  have hbound : ∀ t ∈ Set.Icc t_min t0, a t ≤ a t0 * (1 + (a' t0 / a t0) * (t - t0)) := by
    intro t ht
    have hmvt := (convex_Icc t_min t0).mul_sub_le_image_sub_of_le_deriv
      ha_cont ha_diff hle_deriv t ht t0 ⟨ht_le, le_rfl⟩ ht.2
    have hcalc : a t0 * (1 + (a' t0 / a t0) * (t - t0)) = a t0 - a' t0 * (t0 - t) := by
      field_simp [ha0.ne']; ring
    rw [hcalc]
    linarith
  refine ⟨hbound, fun ht_min => ?_⟩
  have hspan_pos : 0 < a t0 / a' t0 := div_pos ha0 ha'0
  let t_end := t0 - a t0 / a' t0
  have ht_end_lt : t_end < t0 := by dsimp [t_end]; linarith
  have ht_end_mem : t_end ∈ Set.Icc t_min t0 := ⟨ht_min, ht_end_lt.le⟩
  have ha_end_le : a t_end ≤ 0 := by
    have hb := hbound t_end ht_end_mem
    have hzero : a t0 * (1 + (a' t0 / a t0) * (t_end - t0)) = 0 := by
      dsimp [t_end]
      field_simp [ha0.ne', ha'0.ne']
      ring
    linarith
  have hcont_end : ContinuousOn a (Set.Icc t_end t0) :=
    ha_cont.mono (Set.Icc_subset_Icc_left ht_end_mem.1)
  obtain ⟨t_BB, ht_BB_mem, ha_BB⟩ :=
    intermediate_value_Icc ht_end_lt.le hcont_end ⟨ha_end_le, ha0.le⟩
  have hne : t_BB ≠ t0 := by
    intro heq
    rw [heq] at ha_BB
    linarith
  exact ⟨ha_end_le, t_BB, ⟨ht_BB_mem.1, lt_of_le_of_ne ht_BB_mem.2 hne⟩, ha_BB⟩

private lemma tendsto_inv_pow_nhdsGT_zero (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun t : ℝ => (t⁻¹) ^ n) (𝓝[>] 0) atTop :=
  (tendsto_pow_atTop hn).comp tendsto_inv_nhdsGT_zero

private lemma bigbang_rad_dust_singularities (t0 G ρ0 T0 : ℝ)
    (ht0 : 0 < t0) (hG : 0 < G) (hρ0 : 0 < ρ0) (hT0 : 0 < T0) :
    (hubbleRate (a_rad t0 t0) (a_rad' t0 t0) = 1 / (2 * t0) ∧
      t0 - 0 = 1 / (2 * hubbleRate (a_rad t0 t0) (a_rad' t0 t0)) ∧
      a_rad t0 0 = 0 ∧
      Tendsto (a_rad t0) (𝓝[>] 0) (𝓝 0) ∧
      (∀ t : ℝ, 0 < t →
        let gam := gammaFLRW4 (a_rad t0 t) (a_rad' t0 t)
        let dgam := dgammaFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t)
        let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
        ricciScalarFLRW4 (gFLRW4Inv (a_rad t0 t)) Rmat = 0 ∧
        kretschmannFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t) = 3 / (2 * t ^ 4)) ∧
      Tendsto (fun t : ℝ => kretschmannFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t)) (𝓝[>] 0) atTop ∧
      Tendsto (fun t : ℝ => rho_eos ρ0 (1 / 3) (a_rad t0 t)) (𝓝[>] 0) atTop ∧
      Tendsto (fun t : ℝ => T0 * (a_rad t0 t0 / a_rad t0 t)) (𝓝[>] 0) atTop) ∧
    (hubbleRate (a_dust t0 t0) (a_dust' t0 t0) = 2 / (3 * t0) ∧
      t0 - 0 = 2 / (3 * hubbleRate (a_dust t0 t0) (a_dust' t0 t0)) ∧
      a_dust t0 0 = 0 ∧
      Tendsto (a_dust t0) (𝓝[>] 0) (𝓝 0) ∧
      (∀ t : ℝ, 0 < t →
        let gam := gammaFLRW4 (a_dust t0 t) (a_dust' t0 t)
        let dgam := dgammaFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t)
        let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
        ricciScalarFLRW4 (gFLRW4Inv (a_dust t0 t)) Rmat = 4 / (3 * t ^ 2) ∧
        kretschmannFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t) = 80 / (27 * t ^ 4)) ∧
      Tendsto (fun t : ℝ => ricciScalarFLRW4 (gFLRW4Inv (a_dust t0 t))
        (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dust t0 t) (a_dust' t0 t))
          (dgammaFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t))))) (𝓝[>] 0) atTop ∧
      Tendsto (fun t : ℝ => kretschmannFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t)) (𝓝[>] 0) atTop ∧
      Tendsto (fun t : ℝ => rho_eos ρ0 0 (a_dust t0 t)) (𝓝[>] 0) atTop ∧
      Tendsto (fun t : ℝ => T0 * (a_dust t0 t0 / a_dust t0 t)) (𝓝[>] 0) atTop) := by
  have hF := Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions
  obtain ⟨_, hEinst, _, _, _, hW, hSols, _⟩ := hF
  -- Radiation
  have har_H : hubbleRate (a_rad t0 t0) (a_rad' t0 t0) = 1 / (2 * t0) := by
    unfold hubbleRate
    exact (hSols t0 t0 1 1 G ht0 ht0 one_pos hG).1.2.2.2.1
  have har_age : t0 - 0 = 1 / (2 * hubbleRate (a_rad t0 t0) (a_rad' t0 t0)) := by
    rw [har_H]; field_simp [ht0.ne']; ring
  have har_0 : a_rad t0 0 = 0 := by
    simp [a_rad]
  have har_lim : Tendsto (a_rad t0) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (a_rad t0) 0 := by
      unfold a_rad
      exact (continuous_id.div_const t0).continuousAt.rpow_const (Or.inr (by norm_num))
    simpa [har_0] using (hcont.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have har_curv : ∀ t : ℝ, 0 < t →
      let gam := gammaFLRW4 (a_rad t0 t) (a_rad' t0 t)
      let dgam := dgammaFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t)
      let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
      ricciScalarFLRW4 (gFLRW4Inv (a_rad t0 t)) Rmat = 0 ∧
      kretschmannFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t) = 3 / (2 * t ^ 4) := by
    intro t ht
    obtain ⟨har_pos, har_d, har'_d, har_Ht, _, _, _⟩ := (hSols t0 t 1 1 G ht0 ht one_pos hG).1
    obtain ⟨_, _, _, _, _, _, hRscal, _⟩ :=
      hEinst (a_rad t0) (a_rad' t0) (a_rad'' t0) t har_pos.ne' har_d har'_d
    have hratio1 : a_rad' t0 t / a_rad t0 t = 1 / (2 * t) := har_Ht
    have hratio2 : a_rad'' t0 t / a_rad t0 t = -(1 / (4 * t ^ 2)) := by
      unfold a_rad''; field_simp [har_pos.ne', ht.ne']
    refine ⟨?_, ?_⟩
    · rw [hRscal, hratio1, hratio2]; field_simp [ht.ne']; ring
    · unfold kretschmannFLRW4; rw [hratio1, hratio2]; field_simp [ht.ne']; ring
  have har_K_lim : Tendsto (fun t : ℝ => kretschmannFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t))
      (𝓝[>] 0) atTop := by
    have hlim : Tendsto (fun t : ℝ => (3 / 2 : ℝ) * (t⁻¹) ^ 4) (𝓝[>] 0) atTop :=
      (tendsto_inv_pow_nhdsGT_zero 4 (by norm_num)).const_mul_atTop (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [(har_curv t ht).2]
    field_simp [ht.ne']
  have har_rho_lim : Tendsto (fun t : ℝ => rho_eos ρ0 (1 / 3) (a_rad t0 t)) (𝓝[>] 0) atTop := by
    have hlim : Tendsto (fun t : ℝ => (ρ0 * t0 ^ 2) * (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
      (tendsto_inv_pow_nhdsGT_zero 2 (by norm_num)).const_mul_atTop (by positivity)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have har_pos := (hSols t0 t 1 1 G ht0 ht one_pos hG).1.1
    have hr := (hW ρ0 (a_rad t0 t) har_pos).1
    rw [hr]
    have ha4 : a_rad t0 t ^ 4 = (t / t0) ^ 2 := by
      unfold a_rad
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ht ht0).le,
        show ((1 : ℝ) / 2) * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [ha4]
    field_simp [ht.ne', ht0.ne']
  have har_T_lim : Tendsto (fun t : ℝ => T0 * (a_rad t0 t0 / a_rad t0 t)) (𝓝[>] 0) atTop := by
    have hlim : Tendsto (fun t : ℝ => (T0 * Real.sqrt t0) * t ^ (-(1 : ℝ) / 2)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 : ℝ) / 2 < 0)).const_mul_atTop
        (mul_pos hT0 (Real.sqrt_pos.mpr ht0))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ha0 : a_rad t0 t0 = 1 := by simp [a_rad, div_self ht0.ne']
    have hdiv : (t / t0) ^ ((1 : ℝ) / 2) = t ^ ((1 : ℝ) / 2) / Real.sqrt t0 := by
      rw [Real.div_rpow ht.le ht0.le ((1 : ℝ) / 2), Real.sqrt_eq_rpow]
    have hinv_t : t ^ (-(1 : ℝ) / 2) = (t ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht.le]
    have ht_pos_pow : 0 < t ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos ht _
    rw [ha0, a_rad, hdiv, hinv_t]
    field_simp [ht_pos_pow.ne', (Real.sqrt_pos.mpr ht0).ne']
  -- Dust
  have had_H : hubbleRate (a_dust t0 t0) (a_dust' t0 t0) = 2 / (3 * t0) := by
    unfold hubbleRate
    exact (hSols t0 t0 1 1 G ht0 ht0 one_pos hG).2.1.2.2.2.1
  have had_age : t0 - 0 = 2 / (3 * hubbleRate (a_dust t0 t0) (a_dust' t0 t0)) := by
    rw [had_H]; field_simp [ht0.ne']; ring
  have had_0 : a_dust t0 0 = 0 := by
    simp [a_dust]
  have had_lim : Tendsto (a_dust t0) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (a_dust t0) 0 := by
      unfold a_dust
      exact (continuous_id.div_const t0).continuousAt.rpow_const (Or.inr (by norm_num))
    simpa [had_0] using (hcont.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have had_curv : ∀ t : ℝ, 0 < t →
      let gam := gammaFLRW4 (a_dust t0 t) (a_dust' t0 t)
      let dgam := dgammaFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t)
      let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
      ricciScalarFLRW4 (gFLRW4Inv (a_dust t0 t)) Rmat = 4 / (3 * t ^ 2) ∧
      kretschmannFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t) = 80 / (27 * t ^ 4) := by
    intro t ht
    obtain ⟨had_pos, had_d, had'_d, had_Ht, _, _, _⟩ := (hSols t0 t 1 1 G ht0 ht one_pos hG).2.1
    obtain ⟨_, _, _, _, _, _, hRscal, _⟩ :=
      hEinst (a_dust t0) (a_dust' t0) (a_dust'' t0) t had_pos.ne' had_d had'_d
    have hratio1 : a_dust' t0 t / a_dust t0 t = 2 / (3 * t) := had_Ht
    have hratio2 : a_dust'' t0 t / a_dust t0 t = -(2 / (9 * t ^ 2)) := by
      unfold a_dust''; field_simp [had_pos.ne', ht.ne']
    refine ⟨?_, ?_⟩
    · rw [hRscal, hratio1, hratio2]; field_simp [ht.ne']; ring
    · unfold kretschmannFLRW4; rw [hratio1, hratio2]; field_simp [ht.ne']; ring
  have had_R_lim : Tendsto (fun t : ℝ => ricciScalarFLRW4 (gFLRW4Inv (a_dust t0 t))
      (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dust t0 t) (a_dust' t0 t))
        (dgammaFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t))))) (𝓝[>] 0) atTop := by
    have hlim : Tendsto (fun t : ℝ => (4 / 3 : ℝ) * (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
      (tendsto_inv_pow_nhdsGT_zero 2 (by norm_num)).const_mul_atTop (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [(had_curv t ht).1]
    field_simp [ht.ne']
  have had_K_lim : Tendsto (fun t : ℝ => kretschmannFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t))
      (𝓝[>] 0) atTop := by
    have hlim : Tendsto (fun t : ℝ => (80 / 27 : ℝ) * (t⁻¹) ^ 4) (𝓝[>] 0) atTop :=
      (tendsto_inv_pow_nhdsGT_zero 4 (by norm_num)).const_mul_atTop (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [(had_curv t ht).2]
    field_simp [ht.ne']
  have had_rho_lim : Tendsto (fun t : ℝ => rho_eos ρ0 0 (a_dust t0 t)) (𝓝[>] 0) atTop := by
    have hlim : Tendsto (fun t : ℝ => (ρ0 * t0 ^ 2) * (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
      (tendsto_inv_pow_nhdsGT_zero 2 (by norm_num)).const_mul_atTop (by positivity)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have had_pos := (hSols t0 t 1 1 G ht0 ht one_pos hG).2.1.1
    have hr := (hW ρ0 (a_dust t0 t) had_pos).2.1
    rw [hr]
    have ha3 : a_dust t0 t ^ 3 = (t / t0) ^ 2 := by
      unfold a_dust
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ht ht0).le,
        show ((2 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [ha3]
    field_simp [ht.ne', ht0.ne']
  have had_T_lim : Tendsto (fun t : ℝ => T0 * (a_dust t0 t0 / a_dust t0 t)) (𝓝[>] 0) atTop := by
    have ht023_pos : 0 < t0 ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos ht0 _
    have hlim : Tendsto (fun t : ℝ => (T0 * t0 ^ ((2 : ℝ) / 3)) * t ^ (-(2 : ℝ) / 3)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(2 : ℝ) / 3 < 0)).const_mul_atTop
        (mul_pos hT0 ht023_pos)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ha0 : a_dust t0 t0 = 1 := by simp [a_dust, div_self ht0.ne']
    have hdiv : (t / t0) ^ ((2 : ℝ) / 3) = t ^ ((2 : ℝ) / 3) / t0 ^ ((2 : ℝ) / 3) :=
      Real.div_rpow ht.le ht0.le ((2 : ℝ) / 3)
    have hinv_t : t ^ (-(2 : ℝ) / 3) = (t ^ ((2 : ℝ) / 3))⁻¹ := by
      rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg ht.le]
    have ht23_pos : 0 < t ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos ht _
    rw [ha0, a_dust, hdiv, hinv_t]
    field_simp [ht23_pos.ne', ht023_pos.ne']
  exact ⟨⟨har_H, har_age, har_0, har_lim, har_curv, har_K_lim, har_rho_lim, har_T_lim⟩,
    ⟨had_H, had_age, had_0, had_lim, had_curv, had_R_lim, had_K_lim, had_rho_lim, had_T_lim⟩⟩

private lemma omegaFCC_uv_ceiling (kx ky kz : ℝ) :
    omegaFCC kx ky kz ≤ 2 ∧
    omegaFCC Real.pi 0 0 = 2 ∧
    omegaFCC_grid (6, 0, 0) = 2 := by
  have hcf :=
    QuantumMotionAndTunnelling.CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1
  have hdisp_le : 3 * QuantumMotionAndTunnelling.fccDisp kx ky kz ≤ 4 := by
    have hax := Real.abs_cos_le_one kx
    have hay := Real.abs_cos_le_one ky
    have haz := Real.abs_cos_le_one kz
    obtain ⟨hax1, hax2⟩ := abs_le.mp hax
    obtain ⟨hay1, hay2⟩ := abs_le.mp hay
    obtain ⟨haz1, haz2⟩ := abs_le.mp haz
    have hp1 : 0 ≤ (1 + Real.cos kx) * (1 + Real.cos ky) * (1 + Real.cos kz) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hp2 : 0 ≤ (1 - Real.cos kx) * (1 - Real.cos ky) * (1 - Real.cos kz) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hsum : (1 + Real.cos kx) * (1 + Real.cos ky) * (1 + Real.cos kz) +
        (1 - Real.cos kx) * (1 - Real.cos ky) * (1 - Real.cos kz) =
        2 * (1 + Real.cos kx * Real.cos ky + Real.cos kx * Real.cos kz + Real.cos ky * Real.cos kz) := by
      ring
    have hge : -1 ≤ Real.cos kx * Real.cos ky + Real.cos kx * Real.cos kz + Real.cos ky * Real.cos kz := by
      linarith
    rw [hcf kx ky kz]
    linarith
  have hle2 : omegaFCC kx ky kz ≤ 2 := by
    unfold omegaFCC
    calc Real.sqrt (3 * QuantumMotionAndTunnelling.fccDisp kx ky kz)
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hdisp_le
      _ = Real.sqrt (2 ^ 2) := by congr 1; norm_num
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hpi : omegaFCC Real.pi 0 0 = 2 := by
    unfold omegaFCC
    rw [hcf Real.pi 0 0, Real.cos_pi, Real.cos_zero]
    rw [show (3 : ℝ) * (1 - (1 / 3 : ℝ) * (-1 * 1 + -1 * 1 + 1 * 1)) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hgrid : omegaFCC_grid (6, 0, 0) = 2 := by
    unfold omegaFCC_grid
    have h6 : (6 : Fin 12).val = 6 := by decide
    have h0_12 : (0 : Fin 12).val = 0 := by decide
    have h0_6 : (0 : Fin 6).val = 0 := by decide
    have h1 : 2 * Real.pi * ((6 : Fin 12).val : ℝ) / 12 = Real.pi := by rw [h6]; norm_num; ring
    have h2 : 2 * Real.pi * ((0 : Fin 12).val : ℝ) / 12 = 0 := by rw [h0_12]; norm_num
    have h3 : 2 * Real.pi * ((0 : Fin 6).val : ℝ) / 12 = 0 := by rw [h0_6]; norm_num
    rw [h1, h2, h3, hpi]
  exact ⟨hle2, hpi, hgrid⟩

private lemma fcc12_zpe_and_thermal_bounds :
    0 < FCC12ZeroPointPerSite ∧
    FCC12ZeroPointPerSite ≤ 863 / 432 ∧
    FCC12ZeroPointPerSite < 2 ∧
    (∀ T : ℝ, 0 < T →
      E_FCC12_thermal (1 / T) / 864 < (863 / 432 : ℝ) * T ∧
      E_FCC12_thermal (1 / T) / 864 ≤ (863 / 432 : ℝ) * T) := by
  have hFCC := FCC12_Discrete_Blackbody_Sum
  have hcard : ((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).card = 863 := hFCC.1
  have hsum_pos : 0 < ∑ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0), omegaFCC_grid k := by
    refine Finset.sum_pos (fun k hk => hFCC.2.2.1 k (Finset.mem_erase.mp hk).1) ?_
    rw [← Finset.card_pos, hcard]; norm_num
  have hzpe_pos : 0 < FCC12ZeroPointPerSite := by
    unfold FCC12ZeroPointPerSite; positivity
  have hsum_le : (∑ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0), omegaFCC_grid k) ≤
      863 * 2 := by
    calc (∑ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0), omegaFCC_grid k)
        ≤ ∑ _k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0), (2 : ℝ) :=
          Finset.sum_le_sum fun k _ => (omegaFCC_uv_ceiling _ _ _).1
      _ = 863 * 2 := by rw [Finset.sum_const, hcard]; norm_num
  have hzpe_le : FCC12ZeroPointPerSite ≤ 863 / 432 := by
    unfold FCC12ZeroPointPerSite; linarith
  have hzpe_lt2 : FCC12ZeroPointPerSite < 2 := by linarith
  refine ⟨hzpe_pos, hzpe_le, hzpe_lt2, fun T hT => ?_⟩
  have hbd := (hFCC.2.2.2.1 (1 / T) (one_div_pos.mpr hT)).2
  have hbd_rhs : (863 : ℝ) * (2 / (1 / T)) = 863 * (2 * T) := by field_simp [hT.ne']
  rw [hbd_rhs] at hbd
  have hlt : E_FCC12_thermal (1 / T) / 864 < (863 / 432 : ℝ) * T := by linarith
  exact ⟨hlt, hlt.le⟩

/-- **Section 1 Headline Theorem (`CRY-131`, `shape, not a result`):**
1. **FLRW Strong-Energy Past-Singularity Theorem (Split Non-Vacuously):**
   - **(a) Positive FLRW Past-Span Bound:** From `DiscreteCosmology` §1's `4 x 4` FLRW Einstein
     equation `G = 8 pi G T`, `StrongEnergyCond` (`rho + 3 P >= 0`), and `0 < a` on `[t_min, t0]`,
     proves `a'' <= 0`, `a t <= a t0 * (1 + (a' t0 / a t0) * (t - t0))`, and finite past duration
     `t0 - a t0 / a' t0 < t_min` (`t0 - 1 / H_0 < t_min`).
   - **(b) Non-Vacuous Concavity IVT Zero-Crossing:** For any `C^2` expanding concave `a` on
     `[t_min, t0]` (`a t0 > 0`, `a' t0 > 0`, `a'' <= 0`, without assuming `0 < a` on `[t_min, t0]`),
     if `t_min <= t0 - a t0 / a' t0` then `a (t0 - a t0 / a' t0) <= 0` and there exists a finite
     Big Bang zero `t_BB in [t0 - a t0 / a' t0, t0)` with `a t_BB = 0`.
2. **Exact Power-Law Ages & Curvature Singularities:** Radiation (`1 / (2 H_0)`, `ricciScalarFLRW4 = 0`,
   `kretschmannFLRW4 = 3 / (2 t^4) -> +infty`) and dust (`2 / (3 H_0)`, `R = 4 / (3 t^2) -> +infty`,
   `K = 80 / (27 t^4) -> +infty`), with `rho_eos -> +infty` and `T(a) -> +infty` as `t -> 0+`
   (where `kretschmannFLRW4` is the reduced flat-FLRW algebraic formula `12 * ((a''/a)^2 + (a'/a)^4)`,
   not contracted componentwise from `riemann4`).
3. **Clean-Crystal `FCC12` UV Ceiling & `E_{10}` Kasner Contrast:** `Photon.omegaFCC <= 2` globally
   (attained at `(pi, 0, 0)` and `FCCBrillouin864` mode `(6, 0, 0)`), finite zero-point energy per
   site `0 < FCC12ZeroPointPerSite <= 863 / 432 < 2`, linear high-`T` bound
   `E_FCC12_thermal (1 / T) / 864 < (863 / 432) * T`, no isotropic vacuum Kasner for `d >= 2`, and
   anisotropic `3 + 1` BKL Gauss-map reflections (`bklReflect4`) with `V_Kasner4 u t -> 0`. -/
theorem BigBang_FLRWPastSingularity_Kretschmann_And_FCC12UVCeiling_CRY131 :
    ((∀ (G : ℝ) (a a' a'' ρ P : ℝ → ℝ) (t0 t_min : ℝ),
        0 < G → t_min ≤ t0 → 0 < a t0 → 0 < a' t0 →
        StrongEnergyCond ρ P →
        (∀ t ∈ Set.Icc t_min t0,
          0 < a t ∧ HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t ∧
          Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a t))
            (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
              (dgammaFLRW4 (a t) (a' t) (a'' t))))
            (ricciScalarFLRW4 (gFLRW4Inv (a t))
              (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
                (dgammaFLRW4 (a t) (a' t) (a'' t)))))) =
            (8 * Real.pi * G) • T_FLRW4 (a t) (ρ t) (P t)) →
        (∀ t ∈ Set.Icc t_min t0, a'' t ≤ 0) ∧
        (∀ t ∈ Set.Icc t_min t0, a t ≤ a t0 * (1 + (a' t0 / a t0) * (t - t0))) ∧
        t0 - a t0 / a' t0 < t_min ∧
        t0 - 1 / (a' t0 / a t0) < t_min) ∧
      (∀ (a a' a'' : ℝ → ℝ) (t0 t_min : ℝ),
        t_min ≤ t0 → 0 < a t0 → 0 < a' t0 →
        (∀ t ∈ Set.Icc t_min t0,
          HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t ∧ a'' t ≤ 0) →
        (∀ t ∈ Set.Icc t_min t0, a t ≤ a t0 * (1 + (a' t0 / a t0) * (t - t0))) ∧
        (t_min ≤ t0 - a t0 / a' t0 →
          a (t0 - a t0 / a' t0) ≤ 0 ∧
          ∃ t_BB ∈ Set.Ico (t0 - a t0 / a' t0) t0, a t_BB = 0))) ∧
    (∀ (t0 G ρ0 T0 : ℝ), 0 < t0 → 0 < G → 0 < ρ0 → 0 < T0 →
      (hubbleRate (a_rad t0 t0) (a_rad' t0 t0) = 1 / (2 * t0) ∧
        t0 - 0 = 1 / (2 * hubbleRate (a_rad t0 t0) (a_rad' t0 t0)) ∧
        a_rad t0 0 = 0 ∧
        Tendsto (a_rad t0) (𝓝[>] 0) (𝓝 0) ∧
        (∀ t : ℝ, 0 < t →
          let gam := gammaFLRW4 (a_rad t0 t) (a_rad' t0 t)
          let dgam := dgammaFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t)
          let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
          ricciScalarFLRW4 (gFLRW4Inv (a_rad t0 t)) Rmat = 0 ∧
          kretschmannFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t) = 3 / (2 * t ^ 4)) ∧
        Tendsto (fun t : ℝ => kretschmannFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t)) (𝓝[>] 0) atTop ∧
        Tendsto (fun t : ℝ => rho_eos ρ0 (1 / 3) (a_rad t0 t)) (𝓝[>] 0) atTop ∧
        Tendsto (fun t : ℝ => T0 * (a_rad t0 t0 / a_rad t0 t)) (𝓝[>] 0) atTop) ∧
      (hubbleRate (a_dust t0 t0) (a_dust' t0 t0) = 2 / (3 * t0) ∧
        t0 - 0 = 2 / (3 * hubbleRate (a_dust t0 t0) (a_dust' t0 t0)) ∧
        a_dust t0 0 = 0 ∧
        Tendsto (a_dust t0) (𝓝[>] 0) (𝓝 0) ∧
        (∀ t : ℝ, 0 < t →
          let gam := gammaFLRW4 (a_dust t0 t) (a_dust' t0 t)
          let dgam := dgammaFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t)
          let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
          ricciScalarFLRW4 (gFLRW4Inv (a_dust t0 t)) Rmat = 4 / (3 * t ^ 2) ∧
          kretschmannFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t) = 80 / (27 * t ^ 4)) ∧
        Tendsto (fun t : ℝ => ricciScalarFLRW4 (gFLRW4Inv (a_dust t0 t))
          (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dust t0 t) (a_dust' t0 t))
            (dgammaFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t))))) (𝓝[>] 0) atTop ∧
        Tendsto (fun t : ℝ => kretschmannFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t)) (𝓝[>] 0) atTop ∧
        Tendsto (fun t : ℝ => rho_eos ρ0 0 (a_dust t0 t)) (𝓝[>] 0) atTop ∧
        Tendsto (fun t : ℝ => T0 * (a_dust t0 t0 / a_dust t0 t)) (𝓝[>] 0) atTop)) ∧
    ((∀ kx ky kz : ℝ, omegaFCC kx ky kz ≤ 2) ∧
      omegaFCC Real.pi 0 0 = 2 ∧
      omegaFCC_grid (6, 0, 0) = 2 ∧
      0 < FCC12ZeroPointPerSite ∧
      FCC12ZeroPointPerSite ≤ 863 / 432 ∧
      FCC12ZeroPointPerSite < 2 ∧
      (∀ T : ℝ, 0 < T →
        E_FCC12_thermal (1 / T) / 864 < (863 / 432 : ℝ) * T ∧
        E_FCC12_thermal (1 / T) / 864 ≤ (863 / 432 : ℝ) * T)) ∧
    ((∀ (d : ℕ), 2 ≤ d → ∀ (p : Fin d → ℝ) (c : ℝ), (∀ i, p i = c) → ¬ IsKasner d p) ∧
      (∀ u : ℝ, 1 ≤ u → IsKasner 3 (pKasner4 u) ∧ pKasner4 u 0 < 0 ∧ 0 < pKasner4 u 1) ∧
      (∀ u : ℝ, 2 ≤ u →
        (bklReflect4 (pKasner4 u) 1, bklReflect4 (pKasner4 u) 0, bklReflect4 (pKasner4 u) 2) =
          (pKasner4 (u - 1) 0, pKasner4 (u - 1) 1, pKasner4 (u - 1) 2)) ∧
      (∀ u : ℝ, 1 < u → u < 2 →
        (bklReflect4 (pKasner4 u) 1, bklReflect4 (pKasner4 u) 2, bklReflect4 (pKasner4 u) 0) =
          (pKasner4 (1 / (u - 1)) 0, pKasner4 (1 / (u - 1)) 1, pKasner4 (1 / (u - 1)) 2)) ∧
      (∀ u : ℝ, Tendsto (V_Kasner4 u) (𝓝[>] 0) (𝓝 0))) := by
  have hBKL := D4BKL_KasnerParam_GaussMap_And_VolumeLaw
  have hE10 := E10KasnerSphere_WeylReflections_And_Cusp
  have hFCC := fcc12_zpe_and_thermal_bounds
  refine ⟨⟨fun G a a' a'' ρ P t0 t_min hG ht_le ha0 ha'0 hSEC hE => ?_,
      fun a a' a'' t0 t_min ht_le ha0 ha'0 hderiv =>
        flrw_concavity_past_singularity a a' a'' t0 t_min ht_le ha0 ha'0 hderiv⟩,
    fun t0 G ρ0 T0 ht0 hG hρ0 hT0 => bigbang_rad_dust_singularities t0 G ρ0 T0 ht0 hG hρ0 hT0,
    ⟨fun kx ky kz => (omegaFCC_uv_ceiling kx ky kz).1,
      (omegaFCC_uv_ceiling 0 0 0).2.1,
      (omegaFCC_uv_ceiling 0 0 0).2.2,
      hFCC.1, hFCC.2.1, hFCC.2.2.1, hFCC.2.2.2⟩,
    ⟨hE10.2.2.1,
      fun u hu => let hk := hBKL.1 u hu; ⟨hk.1, hk.2.1, hk.2.2.1⟩,
      fun u hu => (hBKL.2.2.2.1 u).2.2.1 hu,
      fun u hu1 hu2 => (hBKL.2.2.2.1 u).2.2.2 hu1 hu2,
      fun u => (hBKL.2.2.2.2 u).2.2⟩⟩
  have ha''_le : ∀ t ∈ Set.Icc t_min t0, a'' t ≤ 0 := fun t ht =>
    flrw_sec_forces_concavity hG (hE t ht).1 hSEC (hE t ht).2.2.2
  have hconc := flrw_concavity_past_singularity a a' a'' t0 t_min ht_le ha0 ha'0
    (fun t ht => ⟨(hE t ht).2.1, (hE t ht).2.2.1, ha''_le t ht⟩)
  have hlt_min : t0 - a t0 / a' t0 < t_min := by
    by_contra hle
    have hle' : t_min ≤ t0 - a t0 / a' t0 := not_lt.mp hle
    have ha_end_le : a (t0 - a t0 / a' t0) ≤ 0 := (hconc.2 hle').1
    have hspan : 0 < a t0 / a' t0 := div_pos ha0 ha'0
    have ht_end_mem : t0 - a t0 / a' t0 ∈ Set.Icc t_min t0 := ⟨hle', by linarith⟩
    have ha_pos := (hE (t0 - a t0 / a' t0) ht_end_mem).1
    linarith
  have hlt_min_H : t0 - 1 / (a' t0 / a t0) < t_min := by
    have hinv : 1 / (a' t0 / a t0) = a t0 / a' t0 := by field_simp [ha0.ne', ha'0.ne']
    rw [hinv]; exact hlt_min
  exact ⟨ha''_le, hconc.1, hlt_min, hlt_min_H⟩


/-! ## §2 Heat Death: Exact Flat Dust + `Λ` FLRW, `16`-Component Static de Sitter, & Gibbons-Hawking (`CRY-132`) -/

/-- Exact flat dust + positive cosmological constant FLRW scale factor
`a(t) = c * sinh((3/2) * H_dS * t)^(2/3)`. -/
noncomputable def a_dustLambda (c H_dS t : ℝ) : ℝ :=
  c * (Real.sinh ((3 / 2 : ℝ) * H_dS * t)) ^ ((2 : ℝ) / 3)

/-- Exact first time derivative of `a_dustLambda`. -/
noncomputable def a_dustLambda' (c H_dS t : ℝ) : ℝ :=
  c * H_dS * Real.cosh ((3 / 2 : ℝ) * H_dS * t) *
    (Real.sinh ((3 / 2 : ℝ) * H_dS * t)) ^ (-(1 : ℝ) / 3)

/-- Exact second time derivative of `a_dustLambda`. -/
noncomputable def a_dustLambda'' (c H_dS t : ℝ) : ℝ :=
  a_dustLambda c H_dS t * H_dS ^ 2 * (1 - (1 / 2 : ℝ) * (c / a_dustLambda c H_dS t) ^ 3)

/-- Dust density `rho_m(t) = rho_Lambda * (c / a(t))^3` in flat dust + `Lambda` FLRW. -/
noncomputable def rho_dustLambda (G c H_dS t : ℝ) : ℝ :=
  (3 * H_dS ^ 2 / (8 * Real.pi * G)) * (c / a_dustLambda c H_dS t) ^ 3

/-- Vacuum dark-energy density `rho_Lambda = 3 H_dS^2 / (8 pi G)` (`Lambda = 3 H_dS^2`). -/
noncomputable def rho_Lambda (G H_dS : ℝ) : ℝ :=
  3 * H_dS ^ 2 / (8 * Real.pi * G)

/-- Static de Sitter metric lapse `f_dS(r) = 1 - H_dS^2 * r^2`. -/
noncomputable def f_dS (H_dS r : ℝ) : ℝ :=
  1 - H_dS ^ 2 * r ^ 2

/-- First radial derivative `f_dS'(r) = -2 H_dS^2 r`. -/
noncomputable def f_dS' (H_dS r : ℝ) : ℝ :=
  -(2 * H_dS ^ 2 * r)

/-- Second radial derivative `f_dS''(r) = -2 H_dS^2`. -/
noncomputable def f_dS'' (H_dS : ℝ) : ℝ :=
  -(2 * H_dS ^ 2)

/-- Static de Sitter `4 x 4` metric `diag(-f_dS, f_dS^{-1}, r^2, r^2 sin^2 theta)`. -/
noncomputable def gStaticDS4 (H_dS r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  gSphTD4 (f_dS H_dS r) (f_dS H_dS r)⁻¹ r θ

/-- Inverse `4 x 4` static de Sitter metric. -/
noncomputable def gStaticDS4Inv (H_dS r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  gSphTD4Inv (f_dS H_dS r) (f_dS H_dS r)⁻¹ r θ

/-- Cosmic horizon surface gravity `kappa_dS = |f_dS'(1 / H_dS)| / 2`. -/
noncomputable def kappa_dS (H_dS : ℝ) : ℝ :=
  |f_dS' H_dS (1 / H_dS)| / 2

/-- Gibbons-Hawking horizon temperature `T_GH = H_dS / (2 pi)`. -/
noncomputable def T_GH (H_dS : ℝ) : ℝ :=
  H_dS / (2 * Real.pi)

/-- Cosmic de Sitter horizon area `A_dS = 4 pi / H_dS^2`. -/
noncomputable def area_dS (H_dS : ℝ) : ℝ :=
  4 * Real.pi / H_dS ^ 2

/-- Maximum de Sitter horizon entropy `S_dS = A_dS / (4 G) = pi / (G H_dS^2)`. -/
noncomputable def S_dS (G H_dS : ℝ) : ℝ :=
  area_dS H_dS / (4 * G)

/-- Cosmological horizon Misner-Sharp energy `E_dS = r_dS / (2 G) = 1 / (2 G H_dS)`. -/
noncomputable def E_dS (G H_dS : ℝ) : ℝ :=
  (1 / H_dS) / (2 * G)

private lemma a_dustLambda_derivs_and_friedmann {c H_dS G t : ℝ}
    (hc : 0 < c) (hH : 0 < H_dS) (hG : 0 < G) (ht : 0 < t) :
    0 < a_dustLambda c H_dS t ∧
    HasDerivAt (a_dustLambda c H_dS) (a_dustLambda' c H_dS t) t ∧
    HasDerivAt (a_dustLambda' c H_dS) (a_dustLambda'' c H_dS t) t ∧
    (a_dustLambda' c H_dS t / a_dustLambda c H_dS t) ^ 2 =
      H_dS ^ 2 * (1 + (c / a_dustLambda c H_dS t) ^ 3) ∧
    (a_dustLambda' c H_dS t / a_dustLambda c H_dS t) ^ 2 =
      (8 * Real.pi * G / 3) * (rho_dustLambda G c H_dS t + rho_Lambda G H_dS) ∧
    a_dustLambda'' c H_dS t / a_dustLambda c H_dS t =
      -(4 * Real.pi * G / 3) * (rho_dustLambda G c H_dS t + rho_Lambda G H_dS + 3 * (-rho_Lambda G H_dS)) := by
  set x : ℝ := (3 / 2 : ℝ) * H_dS * t
  have hx_pos : 0 < x := by positivity
  have hs_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
  have ha_pos : 0 < a_dustLambda c H_dS t := by
    unfold a_dustLambda
    exact mul_pos hc (Real.rpow_pos_of_pos hs_pos _)
  have hlin : HasDerivAt (fun s : ℝ => (3 / 2 : ℝ) * H_dS * s) ((3 / 2 : ℝ) * H_dS) t := by
    simpa using (hasDerivAt_id' t).const_mul ((3 / 2 : ℝ) * H_dS)
  have hsinh : HasDerivAt (fun s : ℝ => Real.sinh ((3 / 2 : ℝ) * H_dS * s))
      (Real.cosh x * ((3 / 2 : ℝ) * H_dS)) t := hlin.sinh
  have hcosh : HasDerivAt (fun s : ℝ => Real.cosh ((3 / 2 : ℝ) * H_dS * s))
      (Real.sinh x * ((3 / 2 : ℝ) * H_dS)) t := hlin.cosh
  have hd1 : HasDerivAt (a_dustLambda c H_dS) (a_dustLambda' c H_dS t) t := by
    have hrp := (hsinh.rpow_const (p := (2 : ℝ) / 3) (Or.inl hs_pos.ne')).const_mul c
    have hfun : (fun s => c * Real.sinh ((3 / 2 : ℝ) * H_dS * s) ^ ((2 : ℝ) / 3)) =
        a_dustLambda c H_dS := rfl
    rw [hfun] at hrp
    refine hrp.congr_deriv ?_
    rw [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num]
    unfold a_dustLambda'
    ring
  have hs_pow_m13 : Real.sinh x ^ ((2 : ℝ) / 3) = Real.sinh x * Real.sinh x ^ (-(1 : ℝ) / 3) := by
    calc Real.sinh x ^ ((2 : ℝ) / 3)
        = Real.sinh x ^ ((1 : ℝ) + (-(1 : ℝ) / 3)) := by norm_num
      _ = Real.sinh x ^ (1 : ℝ) * Real.sinh x ^ (-(1 : ℝ) / 3) := Real.rpow_add hs_pos _ _
      _ = Real.sinh x * Real.sinh x ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
  have hs_pow_m43 : Real.sinh x ^ (-(4 : ℝ) / 3) * Real.sinh x ^ (2 : ℝ) = Real.sinh x ^ ((2 : ℝ) / 3) := by
    calc Real.sinh x ^ (-(4 : ℝ) / 3) * Real.sinh x ^ (2 : ℝ)
        = Real.sinh x ^ (-(4 : ℝ) / 3 + 2) := (Real.rpow_add hs_pos _ _).symm
      _ = Real.sinh x ^ ((2 : ℝ) / 3) := by norm_num
  have hca3 : (c / a_dustLambda c H_dS t) ^ 3 = (Real.sinh x ^ (2 : ℝ))⁻¹ := by
    unfold a_dustLambda
    have hs23_ne : Real.sinh x ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
    calc (c / (c * Real.sinh x ^ ((2 : ℝ) / 3))) ^ 3
        = ((Real.sinh x ^ ((2 : ℝ) / 3))⁻¹) ^ (3 : ℕ) := by field_simp [hc.ne', hs23_ne]
      _ = (Real.sinh x ^ (-((2 : ℝ) / 3))) ^ (3 : ℝ) := by
            rw [Real.rpow_neg hs_pos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      _ = Real.sinh x ^ (-((2 : ℝ) / 3) * 3) := (Real.rpow_mul hs_pos.le _ _).symm
      _ = (Real.sinh x ^ (2 : ℝ))⁻¹ := by
            rw [show -((2 : ℝ) / 3) * 3 = -(2 : ℝ) by norm_num, Real.rpow_neg hs_pos.le]
  have hs_m43_rel : Real.sinh x ^ ((2 : ℝ) / 3) * (c / a_dustLambda c H_dS t) ^ 3 =
      Real.sinh x ^ (-(4 : ℝ) / 3) := by
    rw [hca3, ← Real.rpow_neg hs_pos.le, ← Real.rpow_add hs_pos]
    norm_num
  have hd2 : HasDerivAt (a_dustLambda' c H_dS) (a_dustLambda'' c H_dS t) t := by
    have hrp : HasDerivAt (fun s => Real.sinh ((3 / 2 : ℝ) * H_dS * s) ^ (-(1 : ℝ) / 3))
        (-(1 / 2 : ℝ) * H_dS * Real.cosh x * Real.sinh x ^ (-(4 : ℝ) / 3)) t := by
      refine (hsinh.rpow_const (p := -(1 : ℝ) / 3) (Or.inl hs_pos.ne')).congr_deriv ?_
      rw [show -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 by norm_num]
      ring
    have hprod := (hcosh.const_mul (c * H_dS)).fun_mul hrp
    have hfun : (fun s => c * H_dS * Real.cosh ((3 / 2 : ℝ) * H_dS * s) *
        Real.sinh ((3 / 2 : ℝ) * H_dS * s) ^ (-(1 : ℝ) / 3)) = a_dustLambda' c H_dS := rfl
    rw [hfun] at hprod
    refine hprod.congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq x
    have hcosh2 : Real.cosh x ^ 2 = 1 + Real.sinh x ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith
    have heq : Real.sinh x ^ ((2 : ℝ) / 3) * (c / (c * Real.sinh x ^ ((2 : ℝ) / 3))) ^ 3 =
        Real.sinh x ^ (-(4 : ℝ) / 3) := hs_m43_rel
    have hx : (3 / 2 : ℝ) * H_dS * t = x := rfl
    unfold a_dustLambda'' a_dustLambda
    rw [hx]
    calc (c * H_dS * (Real.sinh x * ((3 / 2 : ℝ) * H_dS))) * Real.sinh x ^ (-(1 : ℝ) / 3) +
          (c * H_dS * Real.cosh x) *
            (-(1 / 2 : ℝ) * H_dS * Real.cosh x * Real.sinh x ^ (-(4 : ℝ) / 3))
        = c * H_dS ^ 2 * ((3 / 2 : ℝ) * (Real.sinh x * Real.sinh x ^ (-(1 : ℝ) / 3)) -
            (1 / 2 : ℝ) * (Real.cosh x ^ 2 * Real.sinh x ^ (-(4 : ℝ) / 3))) := by ring
      _ = c * H_dS ^ 2 * ((3 / 2 : ℝ) * Real.sinh x ^ ((2 : ℝ) / 3) -
            (1 / 2 : ℝ) * ((1 + Real.sinh x ^ (2 : ℝ)) * Real.sinh x ^ (-(4 : ℝ) / 3))) := by
            rw [← hs_pow_m13, hcosh2]
      _ = c * H_dS ^ 2 * ((3 / 2 : ℝ) * Real.sinh x ^ ((2 : ℝ) / 3) -
            (1 / 2 : ℝ) * (Real.sinh x ^ (-(4 : ℝ) / 3) +
              Real.sinh x ^ (-(4 : ℝ) / 3) * Real.sinh x ^ (2 : ℝ))) := by ring
      _ = c * H_dS ^ 2 * (Real.sinh x ^ ((2 : ℝ) / 3) - (1 / 2 : ℝ) * Real.sinh x ^ (-(4 : ℝ) / 3)) := by
            rw [hs_pow_m43]; ring
      _ = c * Real.sinh x ^ ((2 : ℝ) / 3) * H_dS ^ 2 *
            (1 - 1 / 2 * (c / (c * Real.sinh x ^ ((2 : ℝ) / 3))) ^ 3) := by
            linear_combination (1 / 2 : ℝ) * c * H_dS ^ 2 * heq
  have hH_eq : a_dustLambda' c H_dS t / a_dustLambda c H_dS t = H_dS * Real.cosh x / Real.sinh x := by
    have hx : (3 / 2 : ℝ) * H_dS * t = x := rfl
    unfold a_dustLambda' a_dustLambda
    rw [hx]
    have hs_m13_ne : Real.sinh x ^ (-(1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
    rw [hs_pow_m13]
    field_simp [hc.ne', hs_pos.ne', hs_m13_ne]
  have hF1_geom : (a_dustLambda' c H_dS t / a_dustLambda c H_dS t) ^ 2 =
      H_dS ^ 2 * (1 + (c / a_dustLambda c H_dS t) ^ 3) := by
    rw [hH_eq, hca3]
    have hcs := Real.cosh_sq_sub_sinh_sq x
    have hcosh2 : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by linarith
    have hs2_eq : Real.sinh x ^ 2 = Real.sinh x ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_pow, mul_pow, hcosh2, hs2_eq]
    have hs2_ne : Real.sinh x ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
    field_simp [hs2_ne]
    ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hF1_phys : (a_dustLambda' c H_dS t / a_dustLambda c H_dS t) ^ 2 =
      (8 * Real.pi * G / 3) * (rho_dustLambda G c H_dS t + rho_Lambda G H_dS) := by
    rw [hF1_geom]
    unfold rho_dustLambda rho_Lambda
    field_simp [hpi, hG.ne']
    ring
  have hF2_phys : a_dustLambda'' c H_dS t / a_dustLambda c H_dS t =
      -(4 * Real.pi * G / 3) * (rho_dustLambda G c H_dS t + rho_Lambda G H_dS + 3 * (-rho_Lambda G H_dS)) := by
    unfold a_dustLambda'' rho_dustLambda rho_Lambda
    field_simp [ha_pos.ne', hpi, hG.ne']
    ring
  exact ⟨ha_pos, hd1, hd2, hF1_geom, hF1_phys, hF2_phys⟩

private lemma dustLambda_asymptotics_and_horizon (c a0 H_dS G ρr0 t0 : ℝ)
    (hc : 0 < c) (ha0 : 0 < a0) (hH : 0 < H_dS) (_hG : 0 < G) :
    Tendsto (a_dustLambda c H_dS) atTop atTop ∧
    Tendsto (rho_dustLambda G c H_dS) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => ρr0 * (a_dustLambda c H_dS t) ^ (-4 : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => hubbleRate (a_dustLambda c H_dS t) (a_dustLambda' c H_dS t))
      atTop (𝓝 H_dS) ∧
    (∀ T : ℝ,
      a_dS a0 H_dS t0 * ∫ s in t0..T, (a_dS a0 H_dS s)⁻¹ =
        (1 - Real.exp (-H_dS * (T - t0))) / H_dS) ∧
    Tendsto (fun T : ℝ => a_dS a0 H_dS t0 * ∫ s in t0..T, (a_dS a0 H_dS s)⁻¹)
      atTop (𝓝 (1 / H_dS)) := by
  have hlin_top : Tendsto (fun t : ℝ => (3 / 2 : ℝ) * H_dS * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hexp_top : Tendsto (fun t : ℝ => Real.exp ((3 / 2 : ℝ) * H_dS * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin_top
  have hexp_neg0 : Tendsto (fun t : ℝ => Real.exp (-((3 / 2 : ℝ) * H_dS * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin_top
  have hsinh_top : Tendsto (fun t : ℝ => Real.sinh ((3 / 2 : ℝ) * H_dS * t)) atTop atTop := by
    have hneg_ge : ∀ᶠ t : ℝ in atTop, (-1 : ℝ) ≤ -Real.exp (-((3 / 2 : ℝ) * H_dS * t)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
      have hnonneg : 0 ≤ (3 / 2 : ℝ) * H_dS * t := by positivity
      have hle : Real.exp (-((3 / 2 : ℝ) * H_dS * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hsub : Tendsto (fun t : ℝ => (Real.exp ((3 / 2 : ℝ) * H_dS * t) +
        -Real.exp (-((3 / 2 : ℝ) * H_dS * t))) / 2) atTop atTop :=
      (tendsto_atTop_add_right_of_le' atTop (-1) hexp_top hneg_ge).atTop_div_const (by norm_num)
    refine hsub.congr fun t => ?_
    rw [Real.sinh_eq, sub_eq_add_neg]
  have ha_top : Tendsto (a_dustLambda c H_dS) atTop atTop := by
    have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hsinh_top
    exact hpow.const_mul_atTop hc
  have ha_inv0 : Tendsto (fun t : ℝ => (a_dustLambda c H_dS t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ha_top
  have hrho_m0 : Tendsto (rho_dustLambda G c H_dS) atTop (𝓝 0) := by
    have hca : Tendsto (fun t : ℝ => (3 * H_dS ^ 2 / (8 * Real.pi * G)) * (c * (a_dustLambda c H_dS t)⁻¹) ^ 3)
        atTop (𝓝 ((3 * H_dS ^ 2 / (8 * Real.pi * G)) * (c * 0) ^ 3)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul ha_inv0).pow 3)
    rw [mul_zero, zero_pow (by norm_num), mul_zero] at hca
    refine hca.congr fun t => ?_
    unfold rho_dustLambda
    simp only [div_eq_mul_inv]
  have hrho_r0 : Tendsto (fun t : ℝ => ρr0 * (a_dustLambda c H_dS t) ^ (-4 : ℝ)) atTop (𝓝 0) := by
    have hm := (tendsto_const_nhds (x := ρr0)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)).comp ha_top)
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    rfl
  have hH_lim : Tendsto (fun t : ℝ => hubbleRate (a_dustLambda c H_dS t) (a_dustLambda' c H_dS t))
      atTop (𝓝 H_dS) := by
    have hlin2 : Tendsto (fun t : ℝ => 2 * ((3 / 2 : ℝ) * H_dS * t)) atTop atTop :=
      hlin_top.const_mul_atTop (by norm_num)
    have he2 : Tendsto (fun t : ℝ => Real.exp (-(2 * ((3 / 2 : ℝ) * H_dS * t)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin2
    have hq : Tendsto (fun t : ℝ => H_dS * (1 + Real.exp (-(2 * ((3 / 2 : ℝ) * H_dS * t)))) /
        (1 - Real.exp (-(2 * ((3 / 2 : ℝ) * H_dS * t))))) atTop (𝓝 (H_dS * (1 + 0) / (1 - 0))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add he2)).div (tendsto_const_nhds.sub he2) (by norm_num)
    rw [add_zero, sub_zero, mul_one, div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    set x : ℝ := (3 / 2 : ℝ) * H_dS * t
    have hx_pos : 0 < x := by positivity
    have hs_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
    have ha_pos : 0 < a_dustLambda c H_dS t := by
      unfold a_dustLambda; exact mul_pos hc (Real.rpow_pos_of_pos hs_pos _)
    have hs_pow_m13 : Real.sinh x ^ ((2 : ℝ) / 3) = Real.sinh x * Real.sinh x ^ (-(1 : ℝ) / 3) := by
      calc Real.sinh x ^ ((2 : ℝ) / 3)
          = Real.sinh x ^ ((1 : ℝ) + (-(1 : ℝ) / 3)) := by norm_num
        _ = Real.sinh x ^ (1 : ℝ) * Real.sinh x ^ (-(1 : ℝ) / 3) := Real.rpow_add hs_pos _ _
        _ = Real.sinh x * Real.sinh x ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
    have hH_eq : hubbleRate (a_dustLambda c H_dS t) (a_dustLambda' c H_dS t) = H_dS * Real.cosh x / Real.sinh x := by
      have hx : (3 / 2 : ℝ) * H_dS * t = x := rfl
      unfold hubbleRate a_dustLambda' a_dustLambda
      rw [hx]
      have hs_m13_ne : Real.sinh x ^ (-(1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
      rw [hs_pow_m13]
      field_simp [hc.ne', hs_pos.ne', hs_m13_ne]
    rw [hH_eq, Real.cosh_eq, Real.sinh_eq]
    have hex : Real.exp x - Real.exp (-x) ≠ 0 := by
      intro h0
      have hs0 : Real.sinh x = 0 := by rw [Real.sinh_eq, h0, zero_div]
      linarith
    have he2x : Real.exp (-(2 * x)) = Real.exp (-x) / Real.exp x := by
      rw [show -(2 * x) = -x + -x by ring, Real.exp_add, Real.exp_neg]; ring
    have h1m : 1 - Real.exp (-(2 * x)) ≠ 0 := by
      have hpos : 0 < 2 * x := by positivity
      have hlt : Real.exp (-(2 * x)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    rw [he2x]
    field_simp [(Real.exp_pos x).ne', hex, h1m]
  have hEH_eq : ∀ T : ℝ,
      a_dS a0 H_dS t0 * ∫ s in t0..T, (a_dS a0 H_dS s)⁻¹ =
        (1 - Real.exp (-H_dS * (T - t0))) / H_dS := by
    intro T
    let F : ℝ → ℝ := fun s => -(1 / (a0 * H_dS)) * Real.exp (-H_dS * s)
    have hF : ∀ s ∈ Set.uIcc t0 T, HasDerivAt F (a_dS a0 H_dS s)⁻¹ s := by
      intro s _
      have hlin : HasDerivAt (fun u : ℝ => -H_dS * u) (-H_dS) s := by
        simpa using (hasDerivAt_id' s).const_mul (-H_dS)
      refine (hlin.exp.const_mul (-(1 / (a0 * H_dS)))).congr_deriv ?_
      unfold a_dS
      rw [show -H_dS * s = -(H_dS * s) by ring, Real.exp_neg]
      field_simp [ha0.ne', hH.ne', (Real.exp_pos (H_dS * s)).ne']
    have hcont : ContinuousOn (fun s => (a_dS a0 H_dS s)⁻¹) (Set.uIcc t0 T) := by
      refine ContinuousOn.inv₀ ?_ (fun s _ => (mul_pos ha0 (Real.exp_pos (H_dS * s))).ne')
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    dsimp [F, a_dS]
    have hprod : Real.exp (H_dS * t0) * Real.exp (-H_dS * T) = Real.exp (-H_dS * (T - t0)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod0 : Real.exp (H_dS * t0) * Real.exp (-H_dS * t0) = 1 := by
      rw [← Real.exp_add, show H_dS * t0 + -H_dS * t0 = 0 by ring, Real.exp_zero]
    calc a0 * Real.exp (H_dS * t0) *
          (-(1 / (a0 * H_dS)) * Real.exp (-H_dS * T) - -(1 / (a0 * H_dS)) * Real.exp (-H_dS * t0))
        = ((Real.exp (H_dS * t0) * Real.exp (-H_dS * t0)) -
            (Real.exp (H_dS * t0) * Real.exp (-H_dS * T))) / H_dS := by
          field_simp [ha0.ne', hH.ne']; ring
      _ = (1 - Real.exp (-H_dS * (T - t0))) / H_dS := by rw [hprod0, hprod]
  have hEH_lim : Tendsto (fun T : ℝ => a_dS a0 H_dS t0 * ∫ s in t0..T, (a_dS a0 H_dS s)⁻¹)
      atTop (𝓝 (1 / H_dS)) := by
    have hlin_T : Tendsto (fun T : ℝ => H_dS * (T - t0)) atTop atTop :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -t0))).const_mul_atTop hH
    have hexp_T : Tendsto (fun T : ℝ => Real.exp (-(H_dS * (T - t0)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin_T
    have hdiv : Tendsto (fun T : ℝ => (1 - Real.exp (-(H_dS * (T - t0)))) / H_dS)
        atTop (𝓝 ((1 - 0) / H_dS)) :=
      (tendsto_const_nhds.sub hexp_T).div_const H_dS
    rw [sub_zero] at hdiv
    refine hdiv.congr fun T => ?_
    rw [hEH_eq T, show -H_dS * (T - t0) = -(H_dS * (T - t0)) by ring]
  exact ⟨ha_top, hrho_m0, hrho_r0, hH_lim, hEH_eq, hEH_lim⟩

private lemma f_dS_derivs (H_dS r : ℝ) :
    HasDerivAt (f_dS H_dS) (f_dS' H_dS r) r ∧
    HasDerivAt (f_dS' H_dS) (f_dS'' H_dS) r := by
  have hid := hasDerivAt_id' r
  have hr2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * r) r :=
    (hid.fun_pow 2).congr_deriv (by simp [Nat.cast_ofNat])
  refine ⟨?_, ?_⟩
  · have h1 := (hr2.const_mul (H_dS ^ 2)).const_sub 1
    refine h1.congr_deriv ?_
    unfold f_dS'; ring
  · have h2 := (hid.const_mul (-(2 * H_dS ^ 2)))
    have hfn : (fun ρ => -(2 * H_dS ^ 2) * ρ) = f_dS' H_dS := by
      funext ρ; unfold f_dS'; ring
    rw [hfn] at h2
    refine h2.congr_deriv ?_
    unfold f_dS''; ring

private lemma staticSph_10 (f ar br arr brr r θ : ℝ) (hf : f ≠ 0) (_hr : r ≠ 0) :
    einstein4 (gSphTD4 f f⁻¹ r θ) (gSphTD4Inv f f⁻¹ r θ)
      (gammaSphTD4 f f⁻¹ 0 ar 0 br r θ)
      (dgammaSphTD4 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ) 1 0 = 0 := by
  have hfinv : f⁻¹ ≠ 0 := inv_ne_zero hf
  simp only [einstein4, ricciScalar4, ricci4, gSphTD4, gSphTD4Inv, gammaSphTD4, dgammaSphTD4,
    Fin.sum_univ_four]
  simp

private lemma staticSph_offdiag_other (f ar br arr brr r θ : ℝ)
    (mu nu : Fin 4) (hne : mu ≠ nu) (hn01 : ¬ (mu = 0 ∧ nu = 1)) (hn10 : ¬ (mu = 1 ∧ nu = 0)) :
    einstein4 (gSphTD4 f f⁻¹ r θ) (gSphTD4Inv f f⁻¹ r θ)
      (gammaSphTD4 f f⁻¹ 0 ar 0 br r θ)
      (dgammaSphTD4 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ) mu nu = 0 := by
  have hg0 : gSphTD4 f f⁻¹ r θ mu nu = 0 := by simp [gSphTD4, hne]
  dsimp only [einstein4]
  rw [hg0, mul_zero, zero_mul, sub_zero]
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact absurd ⟨rfl, rfl⟩ hn01
  · simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]
  · simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]
  · exact absurd ⟨rfl, rfl⟩ hn10
  · exact absurd rfl hne
  · simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]
  · simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]
  · simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]
  · simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]; ring
  · exact absurd rfl hne
  · simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]
  · simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]
  · simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]
  · simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]
  · exact absurd rfl hne

private lemma staticSph_22_33_and_R (f ar br arr brr r θ : ℝ)
    (hf : f ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    let g := gSphTD4 f f⁻¹ r θ
    let gInv := gSphTD4Inv f f⁻¹ r θ
    let gam := gammaSphTD4 f f⁻¹ 0 ar 0 br r θ
    let dgam := dgammaSphTD4 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ
    (gInv 2 2 * einstein4 g gInv gam dgam 2 2 =
      f * (arr + ar ^ 2 - ar * br + (ar - br) / r)) ∧
    (gInv 3 3 * einstein4 g gInv gam dgam 3 3 =
      f * (arr + ar ^ 2 - ar * br + (ar - br) / r)) ∧
    ricciScalar4 gInv (ricci4 gam dgam) =
      -(gInv 0 0 * einstein4 g gInv gam dgam 0 0 + gInv 1 1 * einstein4 g gInv gam dgam 1 1 +
        gInv 2 2 * einstein4 g gInv gam dgam 2 2 + gInv 3 3 * einstein4 g gInv gam dgam 3 3) := by
  intro g gInv gam dgam
  have hfinv : f⁻¹ ≠ 0 := inv_ne_zero hf
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have h22 : gInv 2 2 * einstein4 g gInv gam dgam 2 2 =
      f * (arr + ar ^ 2 - ar * br + (ar - br) / r) := by
    simp only [einstein4, ricciScalar4, ricci4, g, gInv, gam, dgam, gSphTD4, gSphTD4Inv,
      gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]
    simp
    field_simp [hf, hfinv, hr, hs]
    rw [hcos]; ring
  have h33 : gInv 3 3 * einstein4 g gInv gam dgam 3 3 =
      f * (arr + ar ^ 2 - ar * br + (ar - br) / r) := by
    simp only [einstein4, ricciScalar4, ricci4, g, gInv, gam, dgam, gSphTD4, gSphTD4Inv,
      gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]
    simp
    field_simp [hf, hfinv, hr, hs]
    rw [hcos]; ring
  have hR : ricciScalar4 gInv (ricci4 gam dgam) =
      -(gInv 0 0 * einstein4 g gInv gam dgam 0 0 + gInv 1 1 * einstein4 g gInv gam dgam 1 1 +
        gInv 2 2 * einstein4 g gInv gam dgam 2 2 + gInv 3 3 * einstein4 g gInv gam dgam 3 3) := by
    simp only [einstein4, ricciScalar4, g, gInv, gSphTD4, gSphTD4Inv, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    simp
    field_simp [hf, hfinv, hr, hs]
    ring
  exact ⟨h22, h33, hR⟩

private lemma staticDS4_einstein_16comp (H_dS r θ : ℝ)
    (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) (hf : f_dS H_dS r ≠ 0) :
    let f := f_dS H_dS r
    let f' := f_dS' H_dS r
    let f'' := f_dS'' H_dS
    let ar := f' / (2 * f)
    let br := -ar
    let arr := (f * f'' - f' ^ 2) / (2 * f ^ 2)
    let brr := -arr
    let g := gStaticDS4 H_dS r θ
    let gInv := gStaticDS4Inv H_dS r θ
    let gam := gammaSphTD4 f f⁻¹ 0 ar 0 br r θ
    let dgam := dgammaSphTD4 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ
    g * gInv = 1 ∧
    (∀ lam mu nu : Fin 4,
      koszul4 gInv (dgSphTD4 f f⁻¹ 0 ar 0 br r θ) lam mu nu = gam lam mu nu) ∧
    ricciScalar4 gInv (ricci4 gam dgam) = 12 * H_dS ^ 2 ∧
    (∀ mu nu : Fin 4,
      einstein4 g gInv gam dgam mu nu + (3 * H_dS ^ 2) * g mu nu = 0) := by
  intro f f' f'' ar br arr brr g gInv gam dgam
  have hf' : f ≠ 0 := hf
  have hGR := ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring.1.1
    f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ hf (inv_ne_zero hf) hr hs
  have h01 : einstein4 g gInv gam dgam 0 1 = 0 := by
    simpa [g, gInv, gam, dgam, gStaticDS4, gStaticDS4Inv] using hGR.2.2.1
  have h10 : einstein4 g gInv gam dgam 1 0 = 0 := by
    simpa [g, gInv, gam, dgam, gStaticDS4, gStaticDS4Inv] using
      staticSph_10 f ar br arr brr r θ hf hr
  have hm0 : gInv 0 0 * einstein4 g gInv gam dgam 0 0 = -(3 * H_dS ^ 2) := by
    have h := hGR.2.2.2.1
    change gInv 0 0 * einstein4 g gInv gam dgam 0 0 = _ at h
    calc gInv 0 0 * einstein4 g gInv gam dgam 0 0
        = -(f⁻¹⁻¹) * (2 * br / r - 1 / r ^ 2) - 1 / r ^ 2 := h
      _ = f' / r + (f - 1) / r ^ 2 := by
            simp only [inv_inv, br, ar]; field_simp [hf', hr]; ring
      _ = -(3 * H_dS ^ 2) := by
            dsimp only [f, f', f_dS, f_dS']; field_simp [hr]; ring
  have hm1 : gInv 1 1 * einstein4 g gInv gam dgam 1 1 = -(3 * H_dS ^ 2) := by
    have hdiff := hGR.2.2.2.2
    change gInv 1 1 * einstein4 g gInv gam dgam 1 1 -
      gInv 0 0 * einstein4 g gInv gam dgam 0 0 = (2 / r) * f⁻¹⁻¹ * (ar + br) at hdiff
    have hab : ar + br = 0 := by dsimp [br]; ring
    rw [hab, mul_zero, sub_eq_zero] at hdiff
    rw [hdiff, hm0]
  obtain ⟨h22_raw, h33_raw, hR_raw⟩ := staticSph_22_33_and_R f ar br arr brr r θ hf hr hs
  have h22_raw' : gInv 2 2 * einstein4 g gInv gam dgam 2 2 =
      f * (arr + ar ^ 2 - ar * br + (ar - br) / r) := h22_raw
  have h33_raw' : gInv 3 3 * einstein4 g gInv gam dgam 3 3 =
      f * (arr + ar ^ 2 - ar * br + (ar - br) / r) := h33_raw
  have hR_raw' : ricciScalar4 gInv (ricci4 gam dgam) =
      -(gInv 0 0 * einstein4 g gInv gam dgam 0 0 + gInv 1 1 * einstein4 g gInv gam dgam 1 1 +
        gInv 2 2 * einstein4 g gInv gam dgam 2 2 + gInv 3 3 * einstein4 g gInv gam dgam 3 3) := hR_raw
  have hm2 : gInv 2 2 * einstein4 g gInv gam dgam 2 2 = -(3 * H_dS ^ 2) := by
    calc gInv 2 2 * einstein4 g gInv gam dgam 2 2
        = f * (arr + ar ^ 2 - ar * br + (ar - br) / r) := h22_raw'
      _ = f'' / 2 + f' / r := by dsimp only [arr, ar, br]; field_simp [hf', hr]; ring
      _ = -(3 * H_dS ^ 2) := by dsimp only [f', f'', f_dS', f_dS'']; field_simp [hr]; ring
  have hm3 : gInv 3 3 * einstein4 g gInv gam dgam 3 3 = -(3 * H_dS ^ 2) := by
    calc gInv 3 3 * einstein4 g gInv gam dgam 3 3
        = f * (arr + ar ^ 2 - ar * br + (ar - br) / r) := h33_raw'
      _ = f'' / 2 + f' / r := by dsimp only [arr, ar, br]; field_simp [hf', hr]; ring
      _ = -(3 * H_dS ^ 2) := by dsimp only [f', f'', f_dS', f_dS'']; field_simp [hr]; ring
  have hRscal : ricciScalar4 gInv (ricci4 gam dgam) = 12 * H_dS ^ 2 := by
    rw [hR_raw', hm0, hm1, hm2, hm3]; ring
  have hoff : ∀ mu nu : Fin 4, mu ≠ nu → ¬ (mu = 0 ∧ nu = 1) → ¬ (mu = 1 ∧ nu = 0) →
      einstein4 g gInv gam dgam mu nu = 0 := fun mu nu hne h01n h10n =>
    staticSph_offdiag_other f ar br arr brr r θ mu nu hne h01n h10n
  refine ⟨hGR.1, hGR.2.1, hRscal, fun mu nu => ?_⟩
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl
  · have hg00 : gInv 0 0 = -f⁻¹ := by simp [gInv, gStaticDS4Inv, gSphTD4Inv, f]
    have hg00_d : g 0 0 = -f := by simp [g, gStaticDS4, gSphTD4, f]
    have hG00 : einstein4 g gInv gam dgam 0 0 = (-f) * (-(3 * H_dS ^ 2)) := by
      calc einstein4 g gInv gam dgam 0 0
          = (-f) * (gInv 0 0 * einstein4 g gInv gam dgam 0 0) := by
              rw [hg00]; field_simp [hf']
        _ = (-f) * (-(3 * H_dS ^ 2)) := by rw [hm0]
    rw [hG00, hg00_d]; ring
  · rw [h01]; simp [g, gStaticDS4, gSphTD4]
  · rw [hoff 0 2 (by decide) (by simp) (by simp)]; simp [g, gStaticDS4, gSphTD4]
  · rw [hoff 0 3 (by decide) (by simp) (by simp)]; simp [g, gStaticDS4, gSphTD4]
  · rw [h10]; simp [g, gStaticDS4, gSphTD4]
  · have hg11 : gInv 1 1 = f := by simp [gInv, gStaticDS4Inv, gSphTD4Inv, f]
    have hg11_d : g 1 1 = f⁻¹ := by simp [g, gStaticDS4, gSphTD4, f]
    have hG11 : einstein4 g gInv gam dgam 1 1 = f⁻¹ * (-(3 * H_dS ^ 2)) := by
      calc einstein4 g gInv gam dgam 1 1
          = f⁻¹ * (gInv 1 1 * einstein4 g gInv gam dgam 1 1) := by
              rw [hg11]; field_simp [hf']
        _ = f⁻¹ * (-(3 * H_dS ^ 2)) := by rw [hm1]
    rw [hG11, hg11_d]; ring
  · rw [hoff 1 2 (by decide) (by simp) (by simp)]; simp [g, gStaticDS4, gSphTD4]
  · rw [hoff 1 3 (by decide) (by simp) (by simp)]; simp [g, gStaticDS4, gSphTD4]
  · rw [hoff 2 0 (by decide) (by simp) (by simp)]; simp [g, gStaticDS4, gSphTD4]
  · rw [hoff 2 1 (by decide) (by simp) (by simp)]; simp [g, gStaticDS4, gSphTD4]
  · have hg22 : gInv 2 2 = (r ^ 2)⁻¹ := by simp [gInv, gStaticDS4Inv, gSphTD4Inv]
    have hg22_d : g 2 2 = r ^ 2 := by simp [g, gStaticDS4, gSphTD4]
    have hG22 : einstein4 g gInv gam dgam 2 2 = r ^ 2 * (-(3 * H_dS ^ 2)) := by
      calc einstein4 g gInv gam dgam 2 2
          = r ^ 2 * (gInv 2 2 * einstein4 g gInv gam dgam 2 2) := by
              rw [hg22]; field_simp [hr]
        _ = r ^ 2 * (-(3 * H_dS ^ 2)) := by rw [hm2]
    rw [hG22, hg22_d]; ring
  · rw [hoff 2 3 (by decide) (by simp) (by simp)]; simp [g, gStaticDS4, gSphTD4]
  · rw [hoff 3 0 (by decide) (by simp) (by simp)]; simp [g, gStaticDS4, gSphTD4]
  · rw [hoff 3 1 (by decide) (by simp) (by simp)]; simp [g, gStaticDS4, gSphTD4]
  · rw [hoff 3 2 (by decide) (by simp) (by simp)]; simp [g, gStaticDS4, gSphTD4]
  · have hg33 : gInv 3 3 = (r ^ 2 * Real.sin θ ^ 2)⁻¹ := by simp [gInv, gStaticDS4Inv, gSphTD4Inv]
    have hg33_d : g 3 3 = r ^ 2 * Real.sin θ ^ 2 := by simp [g, gStaticDS4, gSphTD4]
    have hG33 : einstein4 g gInv gam dgam 3 3 = (r ^ 2 * Real.sin θ ^ 2) * (-(3 * H_dS ^ 2)) := by
      calc einstein4 g gInv gam dgam 3 3
          = (r ^ 2 * Real.sin θ ^ 2) * (gInv 3 3 * einstein4 g gInv gam dgam 3 3) := by
              rw [hg33]; field_simp [hr, hs]
        _ = (r ^ 2 * Real.sin θ ^ 2) * (-(3 * H_dS ^ 2)) := by rw [hm3]
    rw [hG33, hg33_d]; ring

private lemma gibbons_hawking_thermodynamics (G H_dS T0 a0 : ℝ)
    (hG : 0 < G) (hH : 0 < H_dS) :
    f_dS H_dS (1 / H_dS) = 0 ∧
    kappa_dS H_dS = H_dS ∧
    T_GH H_dS = UnruhEffect.tempUnruh H_dS ∧
    0 < T_GH H_dS ∧
    S_dS G H_dS = Real.pi / (G * H_dS ^ 2) ∧
    0 < S_dS G H_dS ∧
    E_dS G H_dS - T_GH H_dS * S_dS G H_dS = 0 ∧
    (∀ S : ℝ, S ≤ S_dS G H_dS →
      0 ≤ E_dS G H_dS - T_GH H_dS * S ∧
      (E_dS G H_dS - T_GH H_dS * S = 0 ↔ S = S_dS G H_dS)) ∧
    Tendsto (fun a : ℝ => T0 * (a0 / a)) atTop (𝓝 0) ∧
    Tendsto (fun a : ℝ => -(Real.pi ^ 2 / 45) * (T0 * (a0 / a)) ^ 4) atTop (𝓝 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf0 : f_dS H_dS (1 / H_dS) = 0 := by
    unfold f_dS; field_simp [hH.ne']; ring
  have hkap : kappa_dS H_dS = H_dS := by
    unfold kappa_dS f_dS'
    have heq : -(2 * H_dS ^ 2 * (1 / H_dS)) = -(2 * H_dS) := by field_simp [hH.ne']
    rw [heq, abs_neg, abs_of_pos (by positivity)]
    ring
  have hTGH_eq : T_GH H_dS = UnruhEffect.tempUnruh H_dS := rfl
  have hTGH_pos : 0 < T_GH H_dS := by unfold T_GH; positivity
  have hS_eq : S_dS G H_dS = Real.pi / (G * H_dS ^ 2) := by
    unfold S_dS area_dS; field_simp [hG.ne', hH.ne']
  have hS_pos : 0 < S_dS G H_dS := by rw [hS_eq]; positivity
  have hF0 : E_dS G H_dS - T_GH H_dS * S_dS G H_dS = 0 := by
    unfold E_dS T_GH
    rw [hS_eq]
    field_simp [hG.ne', hH.ne', hpi.ne']
    ring
  have hF_def : ∀ S : ℝ, S ≤ S_dS G H_dS →
      0 ≤ E_dS G H_dS - T_GH H_dS * S ∧
      (E_dS G H_dS - T_GH H_dS * S = 0 ↔ S = S_dS G H_dS) := by
    intro S hSle
    have hid : E_dS G H_dS - T_GH H_dS * S = T_GH H_dS * (S_dS G H_dS - S) := by
      linarith [hF0]
    rw [hid]
    refine ⟨mul_nonneg hTGH_pos.le (sub_nonneg.mpr hSle), ?_⟩
    constructor
    · intro h0
      have hs0 := (mul_eq_zero.mp h0).resolve_left hTGH_pos.ne'
      linarith
    · intro heq; rw [heq, sub_self, mul_zero]
  have hT_lim : Tendsto (fun a : ℝ => T0 * (a0 / a)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := T0)).mul ((tendsto_const_nhds (x := a0)).mul tendsto_inv_atTop_zero)
    rw [mul_zero, mul_zero] at h
    refine h.congr fun a => by rw [div_eq_mul_inv]
  have hF_lim : Tendsto (fun a : ℝ => -(Real.pi ^ 2 / 45) * (T0 * (a0 / a)) ^ 4) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := -(Real.pi ^ 2 / 45))).mul (hT_lim.pow 4)
    rw [zero_pow (by norm_num : 4 ≠ 0), mul_zero] at h
    exact h
  exact ⟨hf0, hkap, hTGH_eq, hTGH_pos, hS_eq, hS_pos, hF0, hF_def, hT_lim, hF_lim⟩

/-- **Section 2 Headline Theorem (`CRY-132`, `shape, not a result`):**
1. **Exact Flat Dust + `Lambda > 0` FLRW:** `a_dustLambda c H_dS t` solves exact `HasDerivAt`
   Friedmann 1 & 2 and `DiscreteCosmology`'s `4 x 4` FLRW Einstein equation `G = 8 pi G T`,
   with exponential dilution `rho_m(t) -> 0`, `rho_r(t) -> 0`, `hubbleRate -> H_dS`, and exact
   pure-de-Sitter cosmic event horizon `a_dS(t) int_t^T ds/a_dS(s) -> 1 / H_dS`.
2. **Full `16`-Component Static de Sitter Vacuum Einstein:** `gStaticDS4 H_dS r theta` with
   `f_dS H_dS r = 1 - H_dS^2 r^2` satisfies `g * gInv = 1`, `koszul4 = gammaSphTD4`,
   `ricciScalar4 = 12 * H_dS^2 = 4 * (3 * H_dS^2)`, and `einstein4 + 3 H_dS^2 gStaticDS4 = 0`
   across ALL `16` components (`f_dS'` and `f_dS''` are linked via `HasDerivAt`, while `dgSphTD4`
   and `dgammaSphTD4` are algebraic closed-form derivative tensors, not linked via `HasDerivAt`
   inside Theorem 2; verified numerically to `< 10^{-11}` against central finite differences).
3. **Gibbons-Hawking Horizon Equilibrium:** Cosmic horizon `r_dS = 1 / H_dS` (`f_dS = 0`),
   surface gravity `kappa_dS = H_dS`, Gibbons-Hawking temperature `T_GH = H_dS / (2 pi) = tempUnruh H_dS`,
   finite maximum entropy `S_dS = pi / (G H_dS^2)`, zero remaining free energy `E_dS - T_GH S_dS = 0`
   (`E_dS - T_GH S = 0 <-> S = S_dS`), and matter/radiation cooling `T_m(a) -> 0` and `fRadCMB -> 0`. -/
theorem HeatDeath_DustLambdaFLRW_StaticDeSitter16Comp_And_GibbonsHawking_CRY132 :
    (∀ c H_dS G t : ℝ, 0 < c → 0 < H_dS → 0 < G → 0 < t →
      0 < a_dustLambda c H_dS t ∧
      HasDerivAt (a_dustLambda c H_dS) (a_dustLambda' c H_dS t) t ∧
      HasDerivAt (a_dustLambda' c H_dS) (a_dustLambda'' c H_dS t) t ∧
      (a_dustLambda' c H_dS t / a_dustLambda c H_dS t) ^ 2 =
        H_dS ^ 2 * (1 + (c / a_dustLambda c H_dS t) ^ 3) ∧
      (a_dustLambda' c H_dS t / a_dustLambda c H_dS t) ^ 2 =
        (8 * Real.pi * G / 3) * (rho_dustLambda G c H_dS t + rho_Lambda G H_dS) ∧
      a_dustLambda'' c H_dS t / a_dustLambda c H_dS t =
        -(4 * Real.pi * G / 3) * (rho_dustLambda G c H_dS t + rho_Lambda G H_dS + 3 * (-rho_Lambda G H_dS)) ∧
      Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a_dustLambda c H_dS t))
        (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dustLambda c H_dS t) (a_dustLambda' c H_dS t))
          (dgammaFLRW4 (a_dustLambda c H_dS t) (a_dustLambda' c H_dS t) (a_dustLambda'' c H_dS t))))
        (ricciScalarFLRW4 (gFLRW4Inv (a_dustLambda c H_dS t))
          (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dustLambda c H_dS t) (a_dustLambda' c H_dS t))
            (dgammaFLRW4 (a_dustLambda c H_dS t) (a_dustLambda' c H_dS t) (a_dustLambda'' c H_dS t)))))) =
        (8 * Real.pi * G) •
          T_FLRW4 (a_dustLambda c H_dS t) (rho_dustLambda G c H_dS t + rho_Lambda G H_dS) (-rho_Lambda G H_dS)) ∧
    (∀ c a0 H_dS G ρr0 t0 : ℝ, 0 < c → 0 < a0 → 0 < H_dS → 0 < G →
      Tendsto (a_dustLambda c H_dS) atTop atTop ∧
      Tendsto (rho_dustLambda G c H_dS) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => ρr0 * (a_dustLambda c H_dS t) ^ (-4 : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => hubbleRate (a_dustLambda c H_dS t) (a_dustLambda' c H_dS t))
        atTop (𝓝 H_dS) ∧
      (∀ T : ℝ,
        a_dS a0 H_dS t0 * ∫ s in t0..T, (a_dS a0 H_dS s)⁻¹ =
          (1 - Real.exp (-H_dS * (T - t0))) / H_dS) ∧
      Tendsto (fun T : ℝ => a_dS a0 H_dS t0 * ∫ s in t0..T, (a_dS a0 H_dS s)⁻¹)
        atTop (𝓝 (1 / H_dS))) ∧
    (∀ H_dS r θ : ℝ, r ≠ 0 → Real.sin θ ≠ 0 → f_dS H_dS r ≠ 0 →
      let f := f_dS H_dS r
      let f' := f_dS' H_dS r
      let f'' := f_dS'' H_dS
      let ar := f' / (2 * f)
      let br := -ar
      let arr := (f * f'' - f' ^ 2) / (2 * f ^ 2)
      let brr := -arr
      let g := gStaticDS4 H_dS r θ
      let gInv := gStaticDS4Inv H_dS r θ
      let gam := gammaSphTD4 f f⁻¹ 0 ar 0 br r θ
      let dgam := dgammaSphTD4 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ
      HasDerivAt (f_dS H_dS) f' r ∧
      HasDerivAt (f_dS' H_dS) f'' r ∧
      g * gInv = 1 ∧
      (∀ lam mu nu : Fin 4,
        koszul4 gInv (dgSphTD4 f f⁻¹ 0 ar 0 br r θ) lam mu nu = gam lam mu nu) ∧
      ricciScalar4 gInv (ricci4 gam dgam) = 12 * H_dS ^ 2 ∧
      (∀ mu nu : Fin 4,
        einstein4 g gInv gam dgam mu nu + (3 * H_dS ^ 2) * g mu nu = 0)) ∧
    (∀ G H_dS T0 a0 : ℝ, 0 < G → 0 < H_dS →
      f_dS H_dS (1 / H_dS) = 0 ∧
      kappa_dS H_dS = H_dS ∧
      T_GH H_dS = UnruhEffect.tempUnruh H_dS ∧
      0 < T_GH H_dS ∧
      S_dS G H_dS = Real.pi / (G * H_dS ^ 2) ∧
      0 < S_dS G H_dS ∧
      E_dS G H_dS - T_GH H_dS * S_dS G H_dS = 0 ∧
      (∀ S : ℝ, S ≤ S_dS G H_dS →
        0 ≤ E_dS G H_dS - T_GH H_dS * S ∧
        (E_dS G H_dS - T_GH H_dS * S = 0 ↔ S = S_dS G H_dS)) ∧
      Tendsto (fun a : ℝ => T0 * (a0 / a)) atTop (𝓝 0) ∧
      Tendsto (fun a : ℝ => -(Real.pi ^ 2 / 45) * (T0 * (a0 / a)) ^ 4) atTop (𝓝 0)) := by
  refine ⟨fun c H_dS G t hc hH hG ht => ?_,
    fun c a0 H_dS G ρr0 t0 hc ha0 hH hG => dustLambda_asymptotics_and_horizon c a0 H_dS G ρr0 t0 hc ha0 hH hG,
    fun H_dS r θ hr hs hf => ?_,
    fun G H_dS T0 a0 hG hH => gibbons_hawking_thermodynamics G H_dS T0 a0 hG hH⟩
  · obtain ⟨ha_pos, hd1, hd2, hF1_g, hF1_p, hF2_p⟩ := a_dustLambda_derivs_and_friedmann hc hH hG ht
    have hE := (Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions.2.2.1
      G (a_dustLambda c H_dS t) (a_dustLambda' c H_dS t) (a_dustLambda'' c H_dS t)
      (rho_dustLambda G c H_dS t + rho_Lambda G H_dS) (-rho_Lambda G H_dS) ha_pos.ne').mpr
      ⟨hF1_p, hF2_p⟩
    exact ⟨ha_pos, hd1, hd2, hF1_g, hF1_p, hF2_p, hE⟩
  · obtain ⟨hfd1, hfd2⟩ := f_dS_derivs H_dS r
    obtain ⟨hginv, hkosz, hR, hE⟩ := staticDS4_einstein_16comp H_dS r θ hr hs hf
    exact ⟨hfd1, hfd2, hginv, hkosz, hR, hE⟩


/-! ## §3 The Microwave Background: Saha Recombination, Acoustic Peaks, Sachs-Wolfe, & Fixed-Lattice Relaxation (`CRY-133`) -/

/-- Cosmological Saha ionization factor `A * t^(-3/2) * exp(-1/t)` (`t = T / B_H`, `n_B ~ T^3`). -/
noncomputable def sahaFactorCosmo (A t : ℝ) : ℝ :=
  A * t ^ (-(3 : ℝ) / 2) * Real.exp (-1 / t)

/-- Fixed-density Saha ionization factor `A * t^(3/2) * exp(-1/t)` (`n_B = const`). -/
noncomputable def sahaFactorFixed (A t : ℝ) : ℝ :=
  A * t ^ ((3 : ℝ) / 2) * Real.exp (-1 / t)

/-- Closed-form Saha ionization fraction `X_e(S) = 2 / (1 + sqrt(1 + 4 / S))`. -/
noncomputable def xeSaha (s : ℝ) : ℝ :=
  2 / (1 + Real.sqrt (1 + 4 / s))

/-- Baryon-photon plasma sound speed `c_s(R_b) = 1 / sqrt(3 (1 + R_b))`. -/
noncomputable def c_s (Rb : ℝ) : ℝ :=
  1 / Real.sqrt (3 * (1 + Rb))

/-- Tight-coupling acoustic monopole solution `Theta_0(eta) = ((1/3 + R_b) cos(k c_s eta) - (1 + R_b)) Phi`. -/
noncomputable def theta0Osc (Rb Φ k η : ℝ) : ℝ :=
  ((1 / 3 + Rb) * Real.cos (k * c_s Rb * η) - (1 + Rb)) * Φ

/-- First conformal-time derivative of `theta0Osc`. -/
noncomputable def theta0Osc' (Rb Φ k η : ℝ) : ℝ :=
  -(k * c_s Rb * (1 / 3 + Rb) * Real.sin (k * c_s Rb * η)) * Φ

/-- Second conformal-time derivative of `theta0Osc`. -/
noncomputable def theta0Osc'' (Rb Φ k η : ℝ) : ℝ :=
  -((k * c_s Rb) ^ 2 * (1 / 3 + Rb) * Real.cos (k * c_s Rb * η)) * Φ

/-- Effective Sachs-Wolfe + acoustic temperature anisotropy `Theta_0(eta) + Phi`. -/
noncomputable def deltaT_CMB (Rb Φ k η : ℝ) : ℝ :=
  theta0Osc Rb Φ k η + Φ

/-- Silk diffusion damping envelope `exp(-(k / k_D)^2)`. -/
noncomputable def silkEnvelope (k kD : ℝ) : ℝ :=
  Real.exp (-(k / kD) ^ 2)

/-- Continuum blackbody Helmholtz free-energy density `F/V = -(pi^2 / 45) T^4`. -/
noncomputable def fRadCMB (T : ℝ) : ℝ :=
  -(Real.pi ^ 2 / 45 : ℝ) * T ^ 4

/-- Fixed-spacing physical lattice wavenumber `r_phys(a) = (a_rec / a) * r_rec` in lattice units. -/
noncomputable def rPhysFCC (a_rec r_rec a : ℝ) : ℝ :=
  (a_rec / a) * r_rec

private lemma xeSaha_laws {s : ℝ} (hs : 0 < s) :
    0 < xeSaha s ∧ xeSaha s < 1 ∧ (xeSaha s) ^ 2 / (1 - xeSaha s) = s := by
  have h4s : 0 < 4 / s := by positivity
  have h1s : 1 < 1 + 4 / s := by linarith
  have hsqrt_gt : 1 < Real.sqrt (1 + 4 / s) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 / s) := Real.sqrt_lt_sqrt (by norm_num) h1s
  have hsqrt_sq : Real.sqrt (1 + 4 / s) ^ 2 = 1 + 4 / s := Real.sq_sqrt (by linarith)
  have hden_gt2 : 2 < 1 + Real.sqrt (1 + 4 / s) := by linarith
  have hxe_pos : 0 < xeSaha s := by unfold xeSaha; positivity
  have hxe_lt1 : xeSaha s < 1 := by
    unfold xeSaha
    exact (div_lt_one (by linarith)).mpr hden_gt2
  have hmass : (xeSaha s) ^ 2 / (1 - xeSaha s) = s := by
    set r := Real.sqrt (1 + 4 / s)
    have hr_gt1 : 1 < r := hsqrt_gt
    have hr1_ne : 1 + r ≠ 0 := by linarith
    have hrm1_ne : r - 1 ≠ 0 := by linarith
    have hid : r ^ 2 - 1 = 4 / s := by linarith [hsqrt_sq]
    have hr2m1_ne : r ^ 2 - 1 ≠ 0 := by rw [hid]; positivity
    have h1m_eq : 1 - 2 / (1 + r) = (r - 1) / (1 + r) := by field_simp [hr1_ne]; ring
    unfold xeSaha
    change (2 / (1 + r)) ^ 2 / (1 - 2 / (1 + r)) = s
    calc (2 / (1 + r)) ^ 2 / (1 - 2 / (1 + r))
        = (4 / (1 + r) ^ 2) / ((r - 1) / (1 + r)) := by
            rw [h1m_eq]; field_simp [hr1_ne, hrm1_ne]; ring
      _ = 4 / (r ^ 2 - 1) := by field_simp [hr1_ne, hrm1_ne, hr2m1_ne]; ring
      _ = 4 / (4 / s) := by rw [hid]
      _ = s := by field_simp [hs.ne']
  exact ⟨hxe_pos, hxe_lt1, hmass⟩

private lemma xeSaha_strictMonoOn : StrictMonoOn xeSaha (Set.Ioi 0) := by
  intro s1 hs1 s2 hs2 hlt
  have hs1' : 0 < s1 := hs1
  have hs2' : 0 < s2 := hs2
  have hdiv : 4 / s2 < 4 / s1 := div_lt_div_of_pos_left (by norm_num) hs1' hlt
  have hsqrt : Real.sqrt (1 + 4 / s2) < Real.sqrt (1 + 4 / s1) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hden1 : 0 < 1 + Real.sqrt (1 + 4 / s2) := by positivity
  unfold xeSaha
  exact div_lt_div_of_pos_left (by norm_num) hden1 (by linarith)

private lemma sahaFactors_deriv_and_mono {A : ℝ} (hA : 0 < A) :
    (∀ t : ℝ, 0 < t →
      HasDerivAt (sahaFactorCosmo A)
        (A * t ^ (-(7 : ℝ) / 2) * (1 - (3 / 2 : ℝ) * t) * Real.exp (-1 / t)) t ∧
      HasDerivAt (sahaFactorFixed A)
        (A * t ^ (-(1 : ℝ) / 2) * (1 + (3 / 2 : ℝ) * t) * Real.exp (-1 / t)) t) ∧
    StrictMonoOn (sahaFactorCosmo A) (Set.Ioo 0 (2 / 3)) ∧
    StrictMonoOn (sahaFactorFixed A) (Set.Ioi 0) := by
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt (sahaFactorCosmo A)
        (A * t ^ (-(7 : ℝ) / 2) * (1 - (3 / 2 : ℝ) * t) * Real.exp (-1 / t)) t ∧
      HasDerivAt (sahaFactorFixed A)
        (A * t ^ (-(1 : ℝ) / 2) * (1 + (3 / 2 : ℝ) * t) * Real.exp (-1 / t)) t := by
    intro t ht
    have hid := hasDerivAt_id' t
    have hinv : HasDerivAt (fun s : ℝ => -1 / s) (1 / t ^ 2) t := by
      have hd := (hasDerivAt_const t (-1 : ℝ)).fun_div hid ht.ne'
      refine hd.congr_deriv ?_
      field_simp [ht.ne']; ring
    have hexp := hinv.exp
    have hm52 : t ^ (-(3 : ℝ) / 2 - 1) = t ^ (-(7 : ℝ) / 2) * t := by
      rw [show -(3 : ℝ) / 2 - 1 = -(7 : ℝ) / 2 + 1 by norm_num, Real.rpow_add ht, Real.rpow_one]
    have hm32_inv2 : t ^ (-(3 : ℝ) / 2) * (1 / t ^ 2) = t ^ (-(7 : ℝ) / 2) := by
      rw [one_div, show t ^ 2 = t ^ (2 : ℝ) by norm_num, ← Real.rpow_neg ht.le,
        ← Real.rpow_add ht]
      norm_num
    have hp12 : t ^ ((3 : ℝ) / 2 - 1) = t ^ (-(1 : ℝ) / 2) * t := by
      rw [show (3 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add ht, Real.rpow_one]
    have hp32_inv2 : t ^ ((3 : ℝ) / 2) * (1 / t ^ 2) = t ^ (-(1 : ℝ) / 2) := by
      rw [one_div, show t ^ 2 = t ^ (2 : ℝ) by norm_num, ← Real.rpow_neg ht.le,
        ← Real.rpow_add ht]
      norm_num
    refine ⟨?_, ?_⟩
    · have hp := (hid.rpow_const (p := -(3 : ℝ) / 2) (Or.inl ht.ne')).const_mul A
      have hprod := hp.fun_mul hexp
      have hfn : (fun s => A * s ^ (-(3 : ℝ) / 2) * Real.exp (-1 / s)) = sahaFactorCosmo A := rfl
      rw [hfn] at hprod
      refine hprod.congr_deriv ?_
      rw [hm52]
      linear_combination A * Real.exp (-1 / t) * hm32_inv2
    · have hp := (hid.rpow_const (p := (3 : ℝ) / 2) (Or.inl ht.ne')).const_mul A
      have hprod := hp.fun_mul hexp
      have hfn : (fun s => A * s ^ ((3 : ℝ) / 2) * Real.exp (-1 / s)) = sahaFactorFixed A := rfl
      rw [hfn] at hprod
      refine hprod.congr_deriv ?_
      rw [hp12]
      linear_combination A * Real.exp (-1 / t) * hp32_inv2
  have hmono_c : StrictMonoOn (sahaFactorCosmo A) (Set.Ioo 0 (2 / 3)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun t => A * t ^ (-(7 : ℝ) / 2) * (1 - (3 / 2 : ℝ) * t) * Real.exp (-1 / t))
      (convex_Ioo 0 (2 / 3)) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht.1).1.continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht).1).1.hasDerivWithinAt
    · intro t ht
      have hti : t ∈ Set.Ioo (0 : ℝ) (2 / 3) := interior_subset ht
      have htp : 0 < t := hti.1
      have hfac : 0 < 1 - (3 / 2 : ℝ) * t := by linarith [hti.2]
      have hrp : 0 < t ^ (-(7 : ℝ) / 2) := Real.rpow_pos_of_pos htp _
      have hexp : 0 < Real.exp (-1 / t) := Real.exp_pos _
      positivity
  have hmono_f : StrictMonoOn (sahaFactorFixed A) (Set.Ioi 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun t => A * t ^ (-(1 : ℝ) / 2) * (1 + (3 / 2 : ℝ) * t) * Real.exp (-1 / t))
      (convex_Ioi 0) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).2.continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).2.hasDerivWithinAt
    · intro t ht
      have htp : 0 < t := interior_subset ht
      have hrp : 0 < t ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos htp _
      have hexp : 0 < Real.exp (-1 / t) := Real.exp_pos _
      positivity
  exact ⟨hderiv, hmono_c, hmono_f⟩

private lemma saha_recombination_limits_and_delay (A : ℝ) (hA : 0 < A) :
    Tendsto (fun t : ℝ => xeSaha (sahaFactorCosmo A t)) (𝓝[>] 0) (𝓝 0) ∧
    (Real.exp 2 ≤ A →
      let t_hi := 1 / Real.log A
      0 < t_hi ∧ t_hi ≤ 1 / 2 ∧ t_hi < 2 / 3 ∧
      1 < sahaFactorCosmo A t_hi ∧
      (1 / 2 : ℝ) < xeSaha (sahaFactorCosmo A t_hi) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (2 / 3), xeSaha (sahaFactorCosmo A t) = 1 / 2 → t < t_hi)) ∧
    Tendsto (fun a_big : ℝ => 1 / Real.log a_big) atTop (𝓝 0) := by
  have hsaha_0 : Tendsto (sahaFactorCosmo A) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h2 : Tendsto (fun u : ℝ => A * (u ^ 2 * Real.exp (-u))) atTop (𝓝 0) := by
        simpa [mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul A
      have hcomp : Tendsto (fun t : ℝ => A * ((t⁻¹) ^ 2 * Real.exp (-(t⁻¹)))) (𝓝[>] 0) (𝓝 0) :=
        h2.comp tendsto_inv_nhdsGT_zero
      refine squeeze_zero' ?_ ?_ hcomp
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        unfold sahaFactorCosmo
        have hrp : 0 < t ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos ht _
        positivity
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
        have ht0 : 0 < t := ht.1
        have ht1 : t < 1 := ht.2
        have hinv_ge1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht1.le
        have hrp_le : (t⁻¹) ^ ((3 : ℝ) / 2) ≤ (t⁻¹) ^ 2 := by
          calc (t⁻¹) ^ ((3 : ℝ) / 2)
              ≤ (t⁻¹) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hinv_ge1 (by norm_num)
            _ = (t⁻¹) ^ 2 := by norm_num
        have hrew : sahaFactorCosmo A t = A * ((t⁻¹) ^ ((3 : ℝ) / 2) * Real.exp (-(t⁻¹))) := by
          unfold sahaFactorCosmo
          rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg_eq_inv_rpow,
            show -1 / t = -(t⁻¹) by ring]
          ring
        rw [hrew]
        gcongr
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      change 0 < sahaFactorCosmo A t
      unfold sahaFactorCosmo
      exact mul_pos (mul_pos hA (Real.rpow_pos_of_pos ht _)) (Real.exp_pos _)
  have hxe_0 : Tendsto xeSaha (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro eps heps
    let M : ℝ := 2 / eps + 1
    have hM : 0 < M := by positivity
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 4 / M ^ 2)] with s hs
    have hs0 : 0 < s := hs.1
    have hs_ub : s < 4 / M ^ 2 := hs.2
    have hM2_lt : M ^ 2 < 1 + 4 / s := by
      have h1 : M ^ 2 < 4 / s := (lt_div_iff₀ hs0).mpr (by
        have := (lt_div_iff₀ (sq_pos_of_pos hM)).mp hs_ub
        linarith)
      linarith
    have hM_lt_sqrt : M < Real.sqrt (1 + 4 / s) := by
      rw [← Real.sqrt_sq hM.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg M) hM2_lt
    have hxe_pos : 0 < xeSaha s := (xeSaha_laws hs0).1
    have hxe_lt : xeSaha s < eps := by
      unfold xeSaha
      have hden : 2 / eps < 1 + Real.sqrt (1 + 4 / s) := by dsimp [M] at hM_lt_sqrt; linarith
      calc 2 / (1 + Real.sqrt (1 + 4 / s))
          < 2 / (2 / eps) := div_lt_div_of_pos_left (by norm_num) (by positivity) hden
        _ = eps := by field_simp [heps.ne']
    rw [Real.dist_eq, sub_zero, abs_of_pos hxe_pos]
    exact hxe_lt
  have hdelay : Real.exp 2 ≤ A →
      let t_hi := 1 / Real.log A
      0 < t_hi ∧ t_hi ≤ 1 / 2 ∧ t_hi < 2 / 3 ∧
      1 < sahaFactorCosmo A t_hi ∧
      (1 / 2 : ℝ) < xeSaha (sahaFactorCosmo A t_hi) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (2 / 3), xeSaha (sahaFactorCosmo A t) = 1 / 2 → t < t_hi) := by
    intro hAe t_hi
    have hlog_ge2 : 2 ≤ Real.log A := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log A := Real.log_le_log (Real.exp_pos 2) hAe
    have hlog_pos : 0 < Real.log A := by linarith
    have ht_pos : 0 < t_hi := one_div_pos.mpr hlog_pos
    have ht_le : t_hi ≤ 1 / 2 := by
      dsimp [t_hi]
      rw [one_div_le hlog_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have ht_lt23 : t_hi < 2 / 3 := by linarith
    have hs_val : sahaFactorCosmo A t_hi = (Real.log A) ^ ((3 : ℝ) / 2) := by
      unfold sahaFactorCosmo
      have h1t : -1 / t_hi = -Real.log A := by dsimp [t_hi]; field_simp [hlog_pos.ne']
      have hexp : Real.exp (-1 / t_hi) = A⁻¹ := by
        rw [h1t, Real.exp_neg, Real.exp_log hA]
      have hrp : t_hi ^ (-(3 : ℝ) / 2) = (Real.log A) ^ ((3 : ℝ) / 2) := by
        dsimp [t_hi]
        rw [one_div, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
          Real.rpow_neg_eq_inv_rpow, inv_inv]
      rw [hrp, hexp, mul_assoc, mul_comm _ A⁻¹, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
    have hs_gt1 : 1 < sahaFactorCosmo A t_hi := by
      rw [hs_val]
      have h1 : (1 : ℝ) < Real.log A := by linarith
      calc (1 : ℝ) = (1 : ℝ) ^ ((3 : ℝ) / 2) := (Real.one_rpow _).symm
        _ < (Real.log A) ^ ((3 : ℝ) / 2) := Real.rpow_lt_rpow (by norm_num) h1 (by norm_num)
    have hxe_gt_half : (1 / 2 : ℝ) < xeSaha (sahaFactorCosmo A t_hi) := by
      have hxe1 : (1 / 2 : ℝ) < xeSaha 1 := by
        unfold xeSaha
        have hsqrt5 : Real.sqrt (1 + 4 / (1 : ℝ)) < 3 := by
          rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        rw [lt_div_iff₀ (by positivity)]
        linarith
      exact lt_trans hxe1 (xeSaha_strictMonoOn (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
        (Set.mem_Ioi.mpr (by linarith)) hs_gt1)
    have ht_lt : ∀ t ∈ Set.Ioo (0 : ℝ) (2 / 3), xeSaha (sahaFactorCosmo A t) = 1 / 2 → t < t_hi := by
      intro t ht hhalf
      by_contra hge
      have hle : t_hi ≤ t := not_lt.mp hge
      have hs_mono := (sahaFactors_deriv_and_mono hA).2.1.monotoneOn ⟨ht_pos, ht_lt23⟩ ht hle
      have hsc_pos : 0 < sahaFactorCosmo A t_hi := by linarith
      have hst_pos : 0 < sahaFactorCosmo A t := lt_of_lt_of_le hsc_pos hs_mono
      have hxe_le : xeSaha (sahaFactorCosmo A t_hi) ≤ xeSaha (sahaFactorCosmo A t) :=
        xeSaha_strictMonoOn.monotoneOn hsc_pos hst_pos hs_mono
      linarith
    exact ⟨ht_pos, ht_le, ht_lt23, hs_gt1, hxe_gt_half, ht_lt⟩
  have hlog_inv_0 : Tendsto (fun a_big : ℝ => 1 / Real.log a_big) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    refine h.congr fun x => (one_div (Real.log x)).symm
  exact ⟨hxe_0.comp hsaha_0, hdelay, hlog_inv_0⟩

private lemma acoustic_oscillator_and_peaks (Rb Φ k η : ℝ) (hRb : -1 < Rb) :
    0 < c_s Rb ∧
    c_s Rb ^ 2 = 1 / (3 * (1 + Rb)) ∧
    HasDerivAt (theta0Osc Rb Φ k) (theta0Osc' Rb Φ k η) η ∧
    HasDerivAt (theta0Osc' Rb Φ k) (theta0Osc'' Rb Φ k η) η ∧
    theta0Osc'' Rb Φ k η + c_s Rb ^ 2 * k ^ 2 * theta0Osc Rb Φ k η = -(k ^ 2 / 3) * Φ ∧
    theta0Osc Rb Φ k 0 = -(2 / 3 : ℝ) * Φ ∧
    theta0Osc' Rb Φ k 0 = 0 ∧
    deltaT_CMB Rb Φ k η = ((1 / 3 + Rb) * Real.cos (k * c_s Rb * η) - Rb) * Φ ∧
    deltaT_CMB Rb Φ 0 η = (1 / 3 : ℝ) * Φ := by
  have h1Rb : 0 < 1 + Rb := by linarith
  have hcs_pos : 0 < c_s Rb := by unfold c_s; positivity
  have hcs_sq : c_s Rb ^ 2 = 1 / (3 * (1 + Rb)) := by
    unfold c_s
    rw [_root_.one_div_pow, Real.sq_sqrt (by positivity)]
  have hid := hasDerivAt_id' η
  have harg : HasDerivAt (fun s : ℝ => k * c_s Rb * s) (k * c_s Rb) η := by
    simpa using hid.const_mul (k * c_s Rb)
  have hd1 : HasDerivAt (theta0Osc Rb Φ k) (theta0Osc' Rb Φ k η) η := by
    have h := ((harg.cos.const_mul (1 / 3 + Rb)).sub_const (1 + Rb)).mul_const Φ
    have hfn : (fun s => ((1 / 3 + Rb) * Real.cos (k * c_s Rb * s) - (1 + Rb)) * Φ) =
        theta0Osc Rb Φ k := rfl
    rw [hfn] at h
    refine h.congr_deriv ?_
    unfold theta0Osc'; ring
  have hd2 : HasDerivAt (theta0Osc' Rb Φ k) (theta0Osc'' Rb Φ k η) η := by
    have h := ((harg.sin.const_mul (-(k * c_s Rb * (1 / 3 + Rb)))).mul_const Φ)
    have hfn : (fun s => -(k * c_s Rb * (1 / 3 + Rb)) * Real.sin (k * c_s Rb * s) * Φ) =
        theta0Osc' Rb Φ k := by
      funext s; unfold theta0Osc'; ring
    rw [hfn] at h
    refine h.congr_deriv ?_
    unfold theta0Osc''; ring
  have hode : theta0Osc'' Rb Φ k η + c_s Rb ^ 2 * k ^ 2 * theta0Osc Rb Φ k η = -(k ^ 2 / 3) * Φ := by
    unfold theta0Osc'' theta0Osc
    rw [mul_pow, hcs_sq]
    field_simp [h1Rb.ne']
    ring
  have hic0 : theta0Osc Rb Φ k 0 = -(2 / 3 : ℝ) * Φ := by
    unfold theta0Osc; simp; ring
  have hic'0 : theta0Osc' Rb Φ k 0 = 0 := by
    unfold theta0Osc'; simp
  have hdT : deltaT_CMB Rb Φ k η = ((1 / 3 + Rb) * Real.cos (k * c_s Rb * η) - Rb) * Φ := by
    unfold deltaT_CMB theta0Osc; ring
  have hSW : deltaT_CMB Rb Φ 0 η = (1 / 3 : ℝ) * Φ := by
    unfold deltaT_CMB theta0Osc; simp; ring
  exact ⟨hcs_pos, hcs_sq, hd1, hd2, hode, hic0, hic'0, hdT, hSW⟩

private lemma acoustic_peaks_baryon_and_silk (Rb Φ η_star kD : ℝ)
    (hRb_nn : 0 ≤ Rb) (hη : 0 < η_star) (hkD : 0 < kD) :
    let rs := c_s Rb * η_star
    0 < rs ∧
    (∀ m : ℕ,
      let k_even := (2 * m : ℝ) * Real.pi / rs
      let k_odd := (2 * m + 1 : ℝ) * Real.pi / rs
      deltaT_CMB Rb Φ k_even η_star = (1 / 3 : ℝ) * Φ ∧
      deltaT_CMB Rb Φ k_odd η_star = -(1 / 3 + 2 * Rb) * Φ ∧
      HasDerivAt (fun k : ℝ => deltaT_CMB Rb Φ k η_star) 0 k_even ∧
      HasDerivAt (fun k : ℝ => deltaT_CMB Rb Φ k η_star) 0 k_odd) ∧
    (∀ k η : ℝ, |deltaT_CMB Rb Φ k η| ≤ (1 / 3 + 2 * Rb) * |Φ|) ∧
    (0 < Rb → Φ ≠ 0 → (-(1 / 3 + 2 * Rb) * Φ) ^ 2 > ((1 / 3 : ℝ) * Φ) ^ 2) ∧
    StrictAntiOn (fun k => silkEnvelope k kD) (Set.Ici 0) ∧
    Tendsto (fun k => silkEnvelope k kD) atTop (𝓝 0) := by
  intro rs
  have h1Rb : -1 < Rb := by linarith
  have hcs_pos : 0 < c_s Rb := (acoustic_oscillator_and_peaks Rb Φ 0 0 h1Rb).1
  have hrs_pos : 0 < rs := mul_pos hcs_pos hη
  have hpeaks : ∀ m : ℕ,
      let k_even := (2 * m : ℝ) * Real.pi / rs
      let k_odd := (2 * m + 1 : ℝ) * Real.pi / rs
      deltaT_CMB Rb Φ k_even η_star = (1 / 3 : ℝ) * Φ ∧
      deltaT_CMB Rb Φ k_odd η_star = -(1 / 3 + 2 * Rb) * Φ ∧
      HasDerivAt (fun k : ℝ => deltaT_CMB Rb Φ k η_star) 0 k_even ∧
      HasDerivAt (fun k : ℝ => deltaT_CMB Rb Φ k η_star) 0 k_odd := by
    intro m k_even k_odd
    have hke_arg : k_even * c_s Rb * η_star = ((m : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [k_even, rs]; field_simp [hrs_pos.ne']
    have hke_arg2 : k_even * c_s Rb * η_star = (((2 * m : ℕ) : ℝ)) * Real.pi := by
      rw [hke_arg]; push_cast; ring
    have hko_arg : k_odd * c_s Rb * η_star = ((m : ℕ) : ℝ) * (2 * Real.pi) + Real.pi := by
      dsimp [k_odd, rs]; field_simp [hrs_pos.ne']
    have hko_arg2 : k_odd * c_s Rb * η_star = (((2 * m + 1 : ℕ) : ℝ)) * Real.pi := by
      rw [hko_arg]; push_cast; ring
    have hcos_e : Real.cos (k_even * c_s Rb * η_star) = 1 := by
      rw [hke_arg, Real.cos_nat_mul_two_pi]
    have hsin_e : Real.sin (k_even * c_s Rb * η_star) = 0 := by
      rw [hke_arg2, Real.sin_nat_mul_pi]
    have hcos_o : Real.cos (k_odd * c_s Rb * η_star) = -1 := by
      rw [hko_arg, Real.cos_nat_mul_two_pi_add_pi]
    have hsin_o : Real.sin (k_odd * c_s Rb * η_star) = 0 := by
      rw [hko_arg2, Real.sin_nat_mul_pi]
    have hd_k : ∀ k0 : ℝ, HasDerivAt (fun k : ℝ => deltaT_CMB Rb Φ k η_star)
        (-(1 / 3 + Rb) * rs * Real.sin (k0 * c_s Rb * η_star) * Φ) k0 := by
      intro k0
      have harg : HasDerivAt (fun k : ℝ => k * (c_s Rb * η_star)) (c_s Rb * η_star) k0 := by
        simpa using (hasDerivAt_id' k0).mul_const (c_s Rb * η_star)
      have hc := ((harg.cos.const_mul (1 / 3 + Rb)).sub_const Rb).mul_const Φ
      have hfn : (fun k : ℝ => ((1 / 3 + Rb) * Real.cos (k * (c_s Rb * η_star)) - Rb) * Φ) =
          (fun k : ℝ => deltaT_CMB Rb Φ k η_star) := by
        funext k
        rw [(acoustic_oscillator_and_peaks Rb Φ k η_star h1Rb).2.2.2.2.2.2.2.1, mul_assoc]
      rw [hfn] at hc
      refine hc.congr_deriv ?_
      dsimp [rs]
      rw [show k0 * (c_s Rb * η_star) = k0 * c_s Rb * η_star from (mul_assoc _ _ _).symm]
      ring1
    have hd_e : HasDerivAt (fun k : ℝ => deltaT_CMB Rb Φ k η_star) 0 k_even := by
      simpa [hsin_e] using hd_k k_even
    have hd_o : HasDerivAt (fun k : ℝ => deltaT_CMB Rb Φ k η_star) 0 k_odd := by
      simpa [hsin_o] using hd_k k_odd
    refine ⟨?_, ?_, hd_e, hd_o⟩
    · rw [(acoustic_oscillator_and_peaks Rb Φ k_even η_star h1Rb).2.2.2.2.2.2.2.1, hcos_e]; ring
    · rw [(acoustic_oscillator_and_peaks Rb Φ k_odd η_star h1Rb).2.2.2.2.2.2.2.1, hcos_o]; ring
  have hglobal : ∀ k η : ℝ, |deltaT_CMB Rb Φ k η| ≤ (1 / 3 + 2 * Rb) * |Φ| := by
    intro k η
    rw [(acoustic_oscillator_and_peaks Rb Φ k η h1Rb).2.2.2.2.2.2.2.1, abs_mul]
    have hcos := Real.abs_cos_le_one (k * c_s Rb * η)
    have htri : |(1 / 3 + Rb) * Real.cos (k * c_s Rb * η) - Rb| ≤ 1 / 3 + 2 * Rb := by
      calc |(1 / 3 + Rb) * Real.cos (k * c_s Rb * η) - Rb|
          ≤ |(1 / 3 + Rb) * Real.cos (k * c_s Rb * η)| + |Rb| := abs_sub _ _
        _ = (1 / 3 + Rb) * |Real.cos (k * c_s Rb * η)| + Rb := by
            rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hRb_nn]
        _ ≤ (1 / 3 + Rb) * 1 + Rb := by nlinarith
        _ = 1 / 3 + 2 * Rb := by ring
    exact mul_le_mul_of_nonneg_right htri (abs_nonneg Φ)
  have hbaryon : 0 < Rb → Φ ≠ 0 → (-(1 / 3 + 2 * Rb) * Φ) ^ 2 > ((1 / 3 : ℝ) * Φ) ^ 2 := by
    intro hRb_pos hPhi
    have hPhi2 : 0 < Φ ^ 2 := sq_pos_of_ne_zero hPhi
    have hdiff : (-(1 / 3 + 2 * Rb) * Φ) ^ 2 - ((1 / 3 : ℝ) * Φ) ^ 2 =
        4 * Rb * (1 / 3 + Rb) * Φ ^ 2 := by ring
    have hpos_diff : 0 < 4 * Rb * (1 / 3 + Rb) * Φ ^ 2 := by positivity
    linarith
  have hsilk_anti : StrictAntiOn (fun k => silkEnvelope k kD) (Set.Ici 0) := by
    intro k1 hk1 k2 hk2 h12
    have h1 : 0 ≤ k1 / kD := div_nonneg hk1 hkD.le
    have hlt : k1 / kD < k2 / kD := div_lt_div_of_pos_right h12 hkD
    have hsq : (k1 / kD) ^ 2 < (k2 / kD) ^ 2 := by nlinarith
    unfold silkEnvelope
    exact Real.exp_lt_exp.mpr (by linarith)
  have hsilk_lim : Tendsto (fun k => silkEnvelope k kD) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℝ => (k / kD) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_div_const hkD)
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).congr fun _ => rfl
  exact ⟨hrs_pos, hpeaks, hglobal, hbaryon, hsilk_anti, hsilk_lim⟩

private lemma cmb_thermo_and_fixed_lattice_relaxation (a_rec r_rec : ℝ) (u : Fin 3 → ℝ)
    (ha_rec : 0 < a_rec) (hr_rec0 : 0 < r_rec) (hr_rec1 : r_rec ≤ 1) (hu : dot3R u u = 1) :
    (∀ T : ℝ,
      HasDerivAt fRadCMB (-sRadCMB T) T ∧
      rhoRadCMB T = fRadCMB T + T * sRadCMB T) ∧
    (∀ T : ℝ, 0 < T →
      (∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T) ω) = rhoRadCMB T) ∧
    (∀ a : ℝ, a_rec ≤ a →
      0 < rPhysFCC a_rec r_rec a ∧
      rPhysFCC a_rec r_rec a ≤ 1 ∧
      |rPhysFCC a_rec r_rec a -
          omegaFCCNorm (rPhysFCC a_rec r_rec a * u 0)
            (rPhysFCC a_rec r_rec a * u 1)
            (rPhysFCC a_rec r_rec a * u 2)| / rPhysFCC a_rec r_rec a ≤
        (1 / 18 + 1 / 20 : ℝ) * (a_rec / a) ^ 2 * r_rec ^ 2) ∧
    Tendsto (fun a : ℝ =>
      |rPhysFCC a_rec r_rec a -
          omegaFCCNorm (rPhysFCC a_rec r_rec a * u 0)
            (rPhysFCC a_rec r_rec a * u 1)
            (rPhysFCC a_rec r_rec a * u 2)| / rPhysFCC a_rec r_rec a)
      atTop (𝓝 0) := by
  have hCMB := MicrowaveBackground_AdiabaticPlanck_FCC12Bath_And_O3Distortion
  obtain ⟨_, ⟨_, hSB_pair, _⟩, _, _, ⟨_, hC3_pair⟩, _, _, hO5_all, _⟩ := hCMB
  have hc3_ub : c3FCC u ≤ 1 / 18 := (hC3_pair u hu).2
  have hc3_lb : 1 / 24 ≤ c3FCC u := (hC3_pair u hu).1
  have hO5 := (hO5_all u hu).1
  have hthermo : ∀ T : ℝ,
      HasDerivAt fRadCMB (-sRadCMB T) T ∧
      rhoRadCMB T = fRadCMB T + T * sRadCMB T := by
    intro T
    have hid := hasDerivAt_id' T
    have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * T ^ 3) T :=
      (hid.fun_pow 4).congr_deriv (by simp [Nat.cast_ofNat])
    have hd := h4.const_mul (-(Real.pi ^ 2 / 45 : ℝ))
    have hfn : (fun x : ℝ => -(Real.pi ^ 2 / 45 : ℝ) * x ^ 4) = fRadCMB := rfl
    rw [hfn] at hd
    refine ⟨hd.congr_deriv (by unfold sRadCMB; ring), ?_⟩
    unfold rhoRadCMB fRadCMB sRadCMB; ring
  have hSB : ∀ T : ℝ, 0 < T →
      (∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T) ω) = rhoRadCMB T :=
    fun T hT => (hSB_pair T hT).1
  have hrel : ∀ a : ℝ, a_rec ≤ a →
      0 < rPhysFCC a_rec r_rec a ∧
      rPhysFCC a_rec r_rec a ≤ 1 ∧
      |rPhysFCC a_rec r_rec a -
          omegaFCCNorm (rPhysFCC a_rec r_rec a * u 0)
            (rPhysFCC a_rec r_rec a * u 1)
            (rPhysFCC a_rec r_rec a * u 2)| / rPhysFCC a_rec r_rec a ≤
        (1 / 18 + 1 / 20 : ℝ) * (a_rec / a) ^ 2 * r_rec ^ 2 := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le ha_rec ha
    set r := rPhysFCC a_rec r_rec a
    have hr_pos : 0 < r := by dsimp [r, rPhysFCC]; positivity
    have hdiv_le1 : a_rec / a ≤ 1 := (div_le_one ha_pos).mpr ha
    have hr_le1 : r ≤ 1 := by
      calc r = (a_rec / a) * r_rec := rfl
        _ ≤ 1 * 1 := mul_le_mul hdiv_le1 hr_rec1 hr_rec0.le (by norm_num)
        _ = 1 := by norm_num
    obtain ⟨_, _, hrem⟩ := hO5 r hr_pos hr_le1
    set ω := omegaFCCNorm (r * u 0) (r * u 1) (r * u 2)
    have htri : |(r - ω) / r ^ 3| ≤ c3FCC u + (1 / 20 : ℝ) * r ^ 2 := by
      have h1 := abs_sub_abs_le_abs_sub ((r - ω) / r ^ 3) (c3FCC u)
      have hc3_abs : |c3FCC u| = c3FCC u := abs_of_nonneg (by linarith)
      linarith
    have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith
    have hcub : |(r - ω) / r ^ 3| ≤ (1 / 18 + 1 / 20 : ℝ) := by
      nlinarith
    have hmul_eq : |r - ω| / r = r ^ 2 * |(r - ω) / r ^ 3| := by
      rw [abs_div, abs_of_pos (pow_pos hr_pos 3)]
      field_simp [hr_pos.ne']
    have hbd : |r - ω| / r ≤ (1 / 18 + 1 / 20 : ℝ) * r ^ 2 := by
      rw [hmul_eq]
      calc r ^ 2 * |(r - ω) / r ^ 3|
          ≤ r ^ 2 * (1 / 18 + 1 / 20 : ℝ) := mul_le_mul_of_nonneg_left hcub (sq_nonneg r)
        _ = (1 / 18 + 1 / 20 : ℝ) * r ^ 2 := by ring
    have hr2_eq : r ^ 2 = (a_rec / a) ^ 2 * r_rec ^ 2 := by
      dsimp [r, rPhysFCC]; ring
    rw [hr2_eq] at hbd
    exact ⟨hr_pos, hr_le1, by simpa only [← mul_assoc] using hbd⟩
  have hlim : Tendsto (fun a : ℝ =>
      |rPhysFCC a_rec r_rec a -
          omegaFCCNorm (rPhysFCC a_rec r_rec a * u 0)
            (rPhysFCC a_rec r_rec a * u 1)
            (rPhysFCC a_rec r_rec a * u 2)| / rPhysFCC a_rec r_rec a)
      atTop (𝓝 0) := by
    have hub : Tendsto (fun a : ℝ => (1 / 18 + 1 / 20 : ℝ) * (a_rec / a) ^ 2 * r_rec ^ 2)
        atTop (𝓝 0) := by
      have ha_inv : Tendsto (fun a : ℝ => a_rec / a) atTop (𝓝 (a_rec * 0)) := by
        refine ((tendsto_const_nhds (x := a_rec)).mul tendsto_inv_atTop_zero).congr fun a => ?_
        rw [div_eq_mul_inv]
      rw [mul_zero] at ha_inv
      have hsq : Tendsto (fun a : ℝ => (1 / 18 + 1 / 20 : ℝ) * (a_rec / a) ^ 2 * r_rec ^ 2)
          atTop (𝓝 ((1 / 18 + 1 / 20 : ℝ) * 0 ^ 2 * r_rec ^ 2)) :=
        ((ha_inv.pow 2).const_mul (1 / 18 + 1 / 20 : ℝ)).mul_const (r_rec ^ 2)
      simpa using hsq
    refine squeeze_zero' ?_ ?_ hub
    · filter_upwards [eventually_ge_atTop a_rec] with a ha
      have ha_pos := lt_of_lt_of_le ha_rec ha
      have hr_pos : 0 < rPhysFCC a_rec r_rec a := by unfold rPhysFCC; positivity
      exact div_nonneg (abs_nonneg _) hr_pos.le
    · filter_upwards [eventually_ge_atTop a_rec] with a ha
      exact (hrel a ha).2.2
  exact ⟨hthermo, hSB, hrel, hlim⟩

/-- **Section 3 Headline Theorem (`CRY-133`, `shape, not a result`):**
1. **Saha Recombination Equilibrium:** `0 < xeSaha s < 1`, `(xeSaha s)^2 / (1 - xeSaha s) = s`,
   `StrictMonoOn xeSaha (Ioi 0)`, `HasDerivAt` monotonicity `StrictMonoOn (sahaFactorCosmo A) (Ioo 0 (2/3))`
   and `StrictMonoOn (sahaFactorFixed A) (Ioi 0)`, complete recombination `xeSaha(sahaFactorCosmo A t) -> 0`
   as `t -> 0+`, and recombination delay `T_rec < B_H / log A << B_H` (`A >= exp 2`).
2. **Tight-Coupling Acoustic Oscillator, Sachs-Wolfe, Baryon Loading, & Silk Damping:**
   `theta0Osc` solves `Theta_0'' + c_s^2 k^2 Theta_0 = -(k^2/3) Phi` (`Theta_0(0) = -(2/3) Phi, Theta_0'(0) = 0`),
   exact `1/3` Sachs-Wolfe plateau (`k = 0`), harmonic peaks at `k_n r_s = n pi` (`1 : 2 : 3`),
   baryon-loading odd-peak compression enhancement `((1/3 + 2 R_b) Phi)^2 > ((1/3) Phi)^2`,
   and monotone Silk damping `exp(-(k/k_D)^2) -> 0`.
3. **Thermodynamic Entropy Derivation & Fixed-Lattice Relaxation:**
   `HasDerivAt fRadCMB (-sRadCMB T) T`, `rhoRadCMB = fRadCMB + T sRadCMB = ∫ uPlanck`, adiabatic
   `T1 = T0 (a0 / a1)`, and `(a_rec / a)^2 -> 0` late-time decay of `FCC12` dispersion distortion
   on a fixed physical lattice spacing (`rPhysFCC = (a_rec / a) * r_rec`). -/
theorem CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133 :
    ((∀ s : ℝ, 0 < s → 0 < xeSaha s ∧ xeSaha s < 1 ∧ (xeSaha s) ^ 2 / (1 - xeSaha s) = s) ∧
      StrictMonoOn xeSaha (Set.Ioi 0) ∧
      (∀ A : ℝ, 0 < A →
        (∀ t : ℝ, 0 < t →
          HasDerivAt (sahaFactorCosmo A)
            (A * t ^ (-(7 : ℝ) / 2) * (1 - (3 / 2 : ℝ) * t) * Real.exp (-1 / t)) t ∧
          HasDerivAt (sahaFactorFixed A)
            (A * t ^ (-(1 : ℝ) / 2) * (1 + (3 / 2 : ℝ) * t) * Real.exp (-1 / t)) t) ∧
        StrictMonoOn (sahaFactorCosmo A) (Set.Ioo 0 (2 / 3)) ∧
        StrictMonoOn (sahaFactorFixed A) (Set.Ioi 0) ∧
        Tendsto (fun t : ℝ => xeSaha (sahaFactorCosmo A t)) (𝓝[>] 0) (𝓝 0) ∧
        (Real.exp 2 ≤ A →
          let t_hi := 1 / Real.log A
          0 < t_hi ∧ t_hi ≤ 1 / 2 ∧ t_hi < 2 / 3 ∧
          1 < sahaFactorCosmo A t_hi ∧
          (1 / 2 : ℝ) < xeSaha (sahaFactorCosmo A t_hi) ∧
          (∀ t ∈ Set.Ioo (0 : ℝ) (2 / 3), xeSaha (sahaFactorCosmo A t) = 1 / 2 → t < t_hi))) ∧
      Tendsto (fun a_big : ℝ => 1 / Real.log a_big) atTop (𝓝 0)) ∧
    ((∀ Rb Φ k η : ℝ, -1 < Rb →
        0 < c_s Rb ∧
        c_s Rb ^ 2 = 1 / (3 * (1 + Rb)) ∧
        HasDerivAt (theta0Osc Rb Φ k) (theta0Osc' Rb Φ k η) η ∧
        HasDerivAt (theta0Osc' Rb Φ k) (theta0Osc'' Rb Φ k η) η ∧
        theta0Osc'' Rb Φ k η + c_s Rb ^ 2 * k ^ 2 * theta0Osc Rb Φ k η = -(k ^ 2 / 3) * Φ ∧
        theta0Osc Rb Φ k 0 = -(2 / 3 : ℝ) * Φ ∧
        theta0Osc' Rb Φ k 0 = 0 ∧
        deltaT_CMB Rb Φ k η = ((1 / 3 + Rb) * Real.cos (k * c_s Rb * η) - Rb) * Φ ∧
        deltaT_CMB Rb Φ 0 η = (1 / 3 : ℝ) * Φ) ∧
      (∀ Rb Φ η_star kD : ℝ, 0 ≤ Rb → 0 < η_star → 0 < kD →
        let rs := c_s Rb * η_star
        0 < rs ∧
        (∀ m : ℕ,
          let k_even := (2 * m : ℝ) * Real.pi / rs
          let k_odd := (2 * m + 1 : ℝ) * Real.pi / rs
          deltaT_CMB Rb Φ k_even η_star = (1 / 3 : ℝ) * Φ ∧
          deltaT_CMB Rb Φ k_odd η_star = -(1 / 3 + 2 * Rb) * Φ ∧
          HasDerivAt (fun k : ℝ => deltaT_CMB Rb Φ k η_star) 0 k_even ∧
          HasDerivAt (fun k : ℝ => deltaT_CMB Rb Φ k η_star) 0 k_odd) ∧
        (∀ k η : ℝ, |deltaT_CMB Rb Φ k η| ≤ (1 / 3 + 2 * Rb) * |Φ|) ∧
        (0 < Rb → Φ ≠ 0 → (-(1 / 3 + 2 * Rb) * Φ) ^ 2 > ((1 / 3 : ℝ) * Φ) ^ 2) ∧
        StrictAntiOn (fun k => silkEnvelope k kD) (Set.Ici 0) ∧
        Tendsto (fun k => silkEnvelope k kD) atTop (𝓝 0))) ∧
    ((∀ T : ℝ,
        HasDerivAt fRadCMB (-sRadCMB T) T ∧
        rhoRadCMB T = fRadCMB T + T * sRadCMB T) ∧
      (∀ T : ℝ, 0 < T →
        (∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T) ω) = rhoRadCMB T) ∧
      (∀ ω₀ T₀ a₀ a₁ T₁ : ℝ, 0 < ω₀ → 0 < T₀ → 0 < a₀ → 0 < a₁ → 0 < T₁ →
        (nBose (1 / T₁) ((a₀ / a₁) * ω₀) = nBose (1 / T₀) ω₀ ↔ T₁ = T₀ * (a₀ / a₁))) ∧
      (∀ a_rec r_rec : ℝ, ∀ u : Fin 3 → ℝ,
        0 < a_rec → 0 < r_rec → r_rec ≤ 1 → dot3R u u = 1 →
        (∀ a : ℝ, a_rec ≤ a →
          0 < rPhysFCC a_rec r_rec a ∧
          rPhysFCC a_rec r_rec a ≤ 1 ∧
          |rPhysFCC a_rec r_rec a -
              omegaFCCNorm (rPhysFCC a_rec r_rec a * u 0)
                (rPhysFCC a_rec r_rec a * u 1)
                (rPhysFCC a_rec r_rec a * u 2)| / rPhysFCC a_rec r_rec a ≤
            (1 / 18 + 1 / 20 : ℝ) * (a_rec / a) ^ 2 * r_rec ^ 2) ∧
        Tendsto (fun a : ℝ =>
          |rPhysFCC a_rec r_rec a -
              omegaFCCNorm (rPhysFCC a_rec r_rec a * u 0)
                (rPhysFCC a_rec r_rec a * u 1)
                (rPhysFCC a_rec r_rec a * u 2)| / rPhysFCC a_rec r_rec a)
          atTop (𝓝 0))) := by
  have hCMB := MicrowaveBackground_AdiabaticPlanck_FCC12Bath_And_O3Distortion
  refine ⟨⟨fun s hs => xeSaha_laws hs, xeSaha_strictMonoOn, fun A hA => ?_, ?_⟩,
    ⟨fun Rb Φ k η hRb => acoustic_oscillator_and_peaks Rb Φ k η hRb,
      fun Rb Φ η_star kD hRb hη hkD => acoustic_peaks_baryon_and_silk Rb Φ η_star kD hRb hη hkD⟩,
    ⟨fun T => (cmb_thermo_and_fixed_lattice_relaxation 1 1 ![1, 0, 0] one_pos one_pos le_rfl
        (by simp [dot3R, Fin.sum_univ_three])).1 T,
      fun T hT => (cmb_thermo_and_fixed_lattice_relaxation 1 1 ![1, 0, 0] one_pos one_pos le_rfl
        (by simp [dot3R, Fin.sum_univ_three])).2.1 T hT,
      hCMB.1,
      fun a_rec r_rec u har hrr1 hrr2 hu =>
        let ht := cmb_thermo_and_fixed_lattice_relaxation a_rec r_rec u har hrr1 hrr2 hu
        ⟨ht.2.2.1, ht.2.2.2⟩⟩⟩
  · obtain ⟨hd, hmc, hmf⟩ := sahaFactors_deriv_and_mono hA
    obtain ⟨hlim, hdel, _⟩ := saha_recombination_limits_and_delay A hA
    exact ⟨hd, hmc, hmf, hlim, hdel⟩
  · exact (saha_recombination_limits_and_delay 1 one_pos).2.2


/-! ## §4 The Arrow of Time: Janus Boltzmann Past-Hypothesis Theorem, Kac-`20` Ring, & 4-Arrow Unification (`CRY-142`) -/

/-- Coarse-grained Boltzmann entropy `S_B(x) = log |macroOf^{-1}(macroOf x)|`. -/
noncomputable def boltzEntropy {Ω : Type*} [Fintype Ω] {K : ℕ}
    (macroOf : Ω → Fin K) (x : Ω) : ℝ :=
  Real.log (Fintype.card {y : Ω // macroOf y = macroOf x})

private lemma abstract_janus_boltzmann {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K : ℕ}
    (U F : Equiv.Perm Ω) (macroOf : Ω → Fin K)
    (hFF : F * F = 1) (hrev : F * U * F = U⁻¹) (hmacro : ∀ x : Ω, macroOf (F x) = macroOf x) :
    (∀ x : Ω, 0 ≤ boltzEntropy macroOf x) ∧
    (∀ x : Ω, ∀ t : ℤ,
      boltzEntropy macroOf ((U ^ (-t)) (F x)) = boltzEntropy macroOf ((U ^ t) x)) ∧
    (∀ x0 : Ω, Fintype.card {y : Ω // macroOf y = macroOf x0} = 1 →
      boltzEntropy macroOf x0 = 0 ∧
      ∀ t : ℤ, 0 = boltzEntropy macroOf x0 ∧ boltzEntropy macroOf x0 ≤ boltzEntropy macroOf ((U ^ t) x0)) := by
  have hnonneg : ∀ x : Ω, 0 ≤ boltzEntropy macroOf x := by
    intro x
    have hpos : 0 < Fintype.card {y : Ω // macroOf y = macroOf x} :=
      Fintype.card_pos_iff.mpr ⟨⟨x, rfl⟩⟩
    have hge1 : (1 : ℝ) ≤ (Fintype.card {y : Ω // macroOf y = macroOf x} : ℝ) := by
      exact_mod_cast hpos
    unfold boltzEntropy
    exact Real.log_nonneg hge1
  have hFinv : F⁻¹ = F := inv_eq_of_mul_eq_one_left hFF
  have hconj : ∀ t : ℤ, F * U ^ t * F = U ^ (-t) := by
    intro t
    calc F * U ^ t * F
        = F * U ^ t * F⁻¹ := by rw [hFinv]
      _ = (F * U * F⁻¹) ^ t := (conj_zpow (i := t) (a := F) (b := U)).symm
      _ = (F * U * F) ^ t := by rw [hFinv]
      _ = (U⁻¹) ^ t := by rw [hrev]
      _ = U ^ (-t) := inv_zpow' U t
  have hsymm : ∀ x : Ω, ∀ t : ℤ,
      boltzEntropy macroOf ((U ^ (-t)) (F x)) = boltzEntropy macroOf ((U ^ t) x) := by
    intro x t
    have hstate : (U ^ (-t)) (F x) = F ((U ^ t) x) := by
      have hFFx : F (F x) = x := by
        calc F (F x) = (F * F) x := rfl
          _ = (1 : Equiv.Perm Ω) x := by rw [hFF]
          _ = x := rfl
      calc (U ^ (-t)) (F x)
          = (F * U ^ t * F) (F x) := by rw [hconj t]
        _ = F ((U ^ t) (F (F x))) := rfl
        _ = F ((U ^ t) x) := by rw [hFFx]
    unfold boltzEntropy
    rw [hstate, hmacro ((U ^ t) x)]
  refine ⟨hnonneg, hsymm, fun x0 huniq => ?_⟩
  have hb0 : boltzEntropy macroOf x0 = 0 := by
    unfold boltzEntropy; rw [huniq]; simp
  exact ⟨hb0, fun t => ⟨hb0.symm, hb0 ▸ hnonneg ((U ^ t) x0)⟩⟩

/-- Concrete `20`-site Kac ring configuration `Fin 20 -> Bool`. -/
abbrev Kac20State := Fin 20 → Bool

/-- Five equally spaced Kac ring scatterers at sites `{0, 4, 8, 12, 16}`. -/
def kacScatterer20 (i : Fin 20) : Bool :=
  decide (i.val % 4 = 0)

/-- Clockwise site shift `(i + 1) mod 20` on the `20`-site Kac ring. -/
def kacNext (i : Fin 20) : Fin 20 :=
  ⟨(i.val + 1) % 20, Nat.mod_lt _ (by decide)⟩

/-- Counter-clockwise site shift `(i - 1) mod 20` on the `20`-site Kac ring. -/
def kacPrev (i : Fin 20) : Fin 20 :=
  ⟨(i.val + 19) % 20, Nat.mod_lt _ (by decide)⟩

/-- Forward Kac ring evolution step: shift `+1` and flip spin if arriving at a scatterer. -/
def kacStepFun (x : Kac20State) : Kac20State :=
  fun i => xor (x (kacPrev i)) (kacScatterer20 i)

/-- Inverse Kac ring evolution step: unflip at site `i + 1` and shift `-1`. -/
def kacInvFun (x : Kac20State) : Kac20State :=
  fun i => xor (x (kacNext i)) (kacScatterer20 (kacNext i))

private lemma kacPrev_kacNext : ∀ i : Fin 20, kacPrev (kacNext i) = i := by decide
private lemma kacNext_kacPrev : ∀ i : Fin 20, kacNext (kacPrev i) = i := by decide
private lemma kac_rev_prev_rev : ∀ i : Fin 20, Fin.rev (kacPrev (Fin.rev i)) = kacNext i := by decide
private lemma kac_scatterer_rev : ∀ i : Fin 20, kacScatterer20 (Fin.rev i) = kacScatterer20 (kacNext i) := by
  decide

/-- Exact reversible evolution permutation `U_kac20` on `Kac20State`. -/
def U_kac20 : Equiv.Perm Kac20State where
  toFun := kacStepFun
  invFun := kacInvFun
  left_inv x := by
    ext i
    simp [kacInvFun, kacStepFun, kacPrev_kacNext]
  right_inv x := by
    ext i
    simp [kacInvFun, kacStepFun, kacNext_kacPrev]

/-- Exact spatial reflection involution `F_kac20` (`i |-> 19 - i`) on `Kac20State`. -/
def F_kac20 : Equiv.Perm Kac20State where
  toFun x i := x (Fin.rev i)
  invFun x i := x (Fin.rev i)
  left_inv x := by ext i; simp [Fin.rev_rev]
  right_inv x := by ext i; simp [Fin.rev_rev]

/-- Macrostate observable `n_+ in Fin 21`: count of `true` (`+1`) spins on the `20`-site Kac ring. -/
def kacCountPlus (x : Kac20State) : Fin 21 :=
  ⟨((Finset.univ : Finset (Fin 20)).filter (fun i => x i = true)).card, by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin 20)) (fun i => x i = true)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega⟩

/-- Unique maximum-order initial state `b_0 = (+1)^20` (`n_+ = 20`, `S_B = 0`). -/
def kacAllPlus : Kac20State :=
  fun _ => true

private lemma kac_symm_and_macro_card :
    F_kac20 * F_kac20 = 1 ∧
    F_kac20 * U_kac20 * F_kac20 = U_kac20⁻¹ ∧
    (∀ x : Kac20State, kacCountPlus (F_kac20 x) = kacCountPlus x) ∧
    (∀ k : Fin 21, Fintype.card {y : Kac20State // kacCountPlus y = k} = Nat.choose 20 k.val) := by
  have hFF : F_kac20 * F_kac20 = 1 := by
    ext x i; simp [F_kac20, Fin.rev_rev]
  have hrev : F_kac20 * U_kac20 * F_kac20 = U_kac20⁻¹ := by
    ext x i
    change xor (x (Fin.rev (kacPrev (Fin.rev i)))) (kacScatterer20 (Fin.rev i)) =
      xor (x (kacNext i)) (kacScatterer20 (kacNext i))
    rw [kac_rev_prev_rev, kac_scatterer_rev]
  have hmacro : ∀ x : Kac20State, kacCountPlus (F_kac20 x) = kacCountPlus x := by
    intro x
    apply Fin.ext
    change ((Finset.univ : Finset (Fin 20)).filter (fun i => x (Fin.rev i) = true)).card =
      ((Finset.univ : Finset (Fin 20)).filter (fun i => x i = true)).card
    refine Finset.card_bij (fun i _ => Fin.rev i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i1 _ i2 _ heq
      exact Fin.rev_injective heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
      exact hj
  have hcard : ∀ k : Fin 21,
      Fintype.card {y : Kac20State // kacCountPlus y = k} = Nat.choose 20 k.val := by
    intro k
    let toSet : Kac20State ≃ Finset (Fin 20) :=
      { toFun := fun y => (Finset.univ : Finset (Fin 20)).filter (fun i => y i = true)
        invFun := fun s i => decide (i ∈ s)
        left_inv := fun y => by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases y i <;> simp
        right_inv := fun s => by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] }
    have hiff : ∀ y : Kac20State, kacCountPlus y = k ↔ (toSet y).card = k.val := fun y => by
      constructor
      · intro h; exact congrArg Fin.val h
      · intro h; exact Fin.ext h
    let eSub : {y : Kac20State // kacCountPlus y = k} ≃
        {s : Finset (Fin 20) // s ∈ (Finset.univ : Finset (Fin 20)).powersetCard k.val} :=
      { toFun := fun ⟨y, hy⟩ => ⟨toSet y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hiff y).mp hy⟩⟩
        invFun := fun ⟨s, hs⟩ =>
          ⟨toSet.symm s, (hiff (toSet.symm s)).mpr (by rw [toSet.apply_symm_apply]; exact (Finset.mem_powersetCard.mp hs).2)⟩
        left_inv := fun ⟨y, _⟩ => Subtype.ext (toSet.symm_apply_apply y)
        right_inv := fun ⟨s, _⟩ => Subtype.ext (toSet.apply_symm_apply s) }
    rw [Fintype.card_congr eSub, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  exact ⟨hFF, hrev, hmacro, hcard⟩

private lemma kac20_count_step0 : (kacCountPlus kacAllPlus).val = 20 := by decide
private lemma kac20_count_step1 : (kacCountPlus (kacStepFun kacAllPlus)).val = 15 := by decide
private lemma kac20_count_step2 : (kacCountPlus (kacStepFun (kacStepFun kacAllPlus))).val = 10 := by decide
private lemma choose_20_20 : Nat.choose 20 20 = 1 := by decide
private lemma choose_20_15 : Nat.choose 20 15 = 15504 := by
  rw [← Nat.choose_symm (by decide : 15 ≤ 20)]
  decide
private lemma choose_20_10 : Nat.choose 20 10 = 184756 := by decide

private lemma kac20_entropy_witness :
    (F_kac20 * F_kac20 = 1 ∧ F_kac20 * U_kac20 * F_kac20 = U_kac20⁻¹) ∧
    (kacCountPlus kacAllPlus).val = 20 ∧
    (kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus)).val = 15 ∧
    (kacCountPlus ((U_kac20 ^ (-1 : ℤ)) kacAllPlus)).val = 15 ∧
    (kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus)).val = 10 ∧
    (kacCountPlus ((U_kac20 ^ (-2 : ℤ)) kacAllPlus)).val = 10 ∧
    Fintype.card {y : Kac20State // kacCountPlus y = kacCountPlus kacAllPlus} = 1 ∧
    Fintype.card {y : Kac20State // kacCountPlus y = kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus)} = 15504 ∧
    Fintype.card {y : Kac20State // kacCountPlus y = kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus)} = 184756 ∧
    boltzEntropy kacCountPlus kacAllPlus = 0 ∧
    boltzEntropy kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus) = Real.log 15504 ∧
    boltzEntropy kacCountPlus ((U_kac20 ^ (-1 : ℤ)) kacAllPlus) = Real.log 15504 ∧
    0 < boltzEntropy kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus) ∧
    boltzEntropy kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus) = Real.log 184756 ∧
    boltzEntropy kacCountPlus ((U_kac20 ^ (-2 : ℤ)) kacAllPlus) = Real.log 184756 ∧
    boltzEntropy kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus) <
      boltzEntropy kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus) := by
  obtain ⟨hFF, hrev, hmacro, hcard⟩ := kac_symm_and_macro_card
  have hJ := abstract_janus_boltzmann U_kac20 F_kac20 kacCountPlus hFF hrev hmacro
  have hFall : F_kac20 kacAllPlus = kacAllPlus := by ext i; rfl
  have h1_eq : (U_kac20 ^ (1 : ℤ)) kacAllPlus = kacStepFun kacAllPlus := by simp [U_kac20]
  have h2_eq : (U_kac20 ^ (2 : ℤ)) kacAllPlus = kacStepFun (kacStepFun kacAllPlus) := by
    rw [show (2 : ℤ) = (2 : ℕ) by norm_num, zpow_natCast, sq]
    rfl
  have hState : ∀ t : ℤ,
      kacCountPlus ((U_kac20 ^ (-t)) kacAllPlus) = kacCountPlus ((U_kac20 ^ t) kacAllPlus) := by
    intro t
    have hFinv : F_kac20⁻¹ = F_kac20 := inv_eq_of_mul_eq_one_left hFF
    have hconj : F_kac20 * U_kac20 ^ t * F_kac20 = U_kac20 ^ (-t) := by
      calc F_kac20 * U_kac20 ^ t * F_kac20
          = F_kac20 * U_kac20 ^ t * F_kac20⁻¹ := by rw [hFinv]
        _ = (F_kac20 * U_kac20 * F_kac20⁻¹) ^ t := (conj_zpow (i := t) (a := F_kac20) (b := U_kac20)).symm
        _ = (F_kac20 * U_kac20 * F_kac20) ^ t := by rw [hFinv]
        _ = (U_kac20⁻¹) ^ t := by rw [hrev]
        _ = U_kac20 ^ (-t) := inv_zpow' U_kac20 t
    have heq : (U_kac20 ^ (-t)) kacAllPlus = F_kac20 ((U_kac20 ^ t) kacAllPlus) := by
      calc (U_kac20 ^ (-t)) kacAllPlus
          = (F_kac20 * U_kac20 ^ t * F_kac20) kacAllPlus := by rw [hconj]
        _ = F_kac20 ((U_kac20 ^ t) (F_kac20 kacAllPlus)) := rfl
        _ = F_kac20 ((U_kac20 ^ t) kacAllPlus) := by rw [hFall]
    rw [heq, hmacro]
  have hn0 : (kacCountPlus kacAllPlus).val = 20 := kac20_count_step0
  have hn1 : (kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus)).val = 15 := by
    rw [h1_eq]; exact kac20_count_step1
  have hnm1 : (kacCountPlus ((U_kac20 ^ (-1 : ℤ)) kacAllPlus)).val = 15 := by
    rw [show (-1 : ℤ) = -(1 : ℤ) by rfl, hState 1]; exact hn1
  have hn2 : (kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus)).val = 10 := by
    rw [h2_eq]; exact kac20_count_step2
  have hnm2 : (kacCountPlus ((U_kac20 ^ (-2 : ℤ)) kacAllPlus)).val = 10 := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by rfl, hState 2]; exact hn2
  have hc0 : Fintype.card {y : Kac20State // kacCountPlus y = kacCountPlus kacAllPlus} = 1 := by
    rw [hcard, hn0]; exact choose_20_20
  have hc1 : Fintype.card {y : Kac20State // kacCountPlus y = kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus)} = 15504 := by
    rw [hcard, hn1]; exact choose_20_15
  have hc2 : Fintype.card {y : Kac20State // kacCountPlus y = kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus)} = 184756 := by
    rw [hcard, hn2]; exact choose_20_10
  have hS0 : boltzEntropy kacCountPlus kacAllPlus = 0 := by
    unfold boltzEntropy; rw [hc0]; simp
  have hS1 : boltzEntropy kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus) = Real.log 15504 := by
    unfold boltzEntropy; rw [hc1]; norm_num
  have hSm1 : boltzEntropy kacCountPlus ((U_kac20 ^ (-1 : ℤ)) kacAllPlus) = Real.log 15504 := by
    have hs := hJ.2.1 kacAllPlus 1
    rw [hFall] at hs
    rw [show (-1 : ℤ) = -(1 : ℤ) by rfl]
    exact hs.trans hS1
  have hS2 : boltzEntropy kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus) = Real.log 184756 := by
    unfold boltzEntropy; rw [hc2]; norm_num
  have hSm2 : boltzEntropy kacCountPlus ((U_kac20 ^ (-2 : ℤ)) kacAllPlus) = Real.log 184756 := by
    have hs := hJ.2.1 kacAllPlus 2
    rw [hFall] at hs
    rw [show (-2 : ℤ) = -(2 : ℤ) by rfl]
    exact hs.trans hS2
  have hS1_pos : 0 < boltzEntropy kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus) := by
    rw [hS1]; exact Real.log_pos (by norm_num)
  have hS1_lt_S2 : boltzEntropy kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus) <
      boltzEntropy kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus) := by
    rw [hS1, hS2]; exact Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨⟨hFF, hrev⟩, hn0, hn1, hnm1, hn2, hnm2, hc0, hc1, hc2, hS0, hS1, hSm1, hS1_pos, hS2, hSm2, hS1_lt_S2⟩

private lemma e10_arrow_witness :
    Physics.Billiard.ChiralCliffordAndKasner.MD10.det = 1 ∧
    (∀ n : ℕ,
      Physics.Billiard.ChiralCliffordAndKasner.F10Mat *
        Physics.Billiard.ChiralCliffordAndKasner.MD10 ^ n *
        Physics.Billiard.ChiralCliffordAndKasner.F10Mat *
        Physics.Billiard.ChiralCliffordAndKasner.MD10 ^ n = 1) ∧
    ∃ lam : ℝ, 1 < lam ∧ lam < 2 ∧ P_Lehmer lam = 0 ∧
      (∀ n : ℕ, (Physics.Billiard.ChiralCliffordAndKasner.MD10.map (Int.cast : ℤ → ℝ) ^ n) *ᵥ vLehmer lam =
        (lam ^ n) • vLehmer lam) ∧
      Tendsto (fun n : ℕ =>
        ((Physics.Billiard.ChiralCliffordAndKasner.MD10.map (Int.cast : ℤ → ℝ) ^ n) *ᵥ vLehmer lam) 0)
        atTop atTop := by
  have hE10 := RecurrenceAndLoschmidt_E8E9E10_Dichotomy
  obtain ⟨_, _, hdet, hrev, _, ⟨lam, hlam1, hlam2, hlamP, _, _, _, heigpow, _, htend, _⟩⟩ :=
    hE10.2.2.2.2
  exact ⟨hdet, fun n => (hrev n).2, lam, hlam1, hlam2, hlamP, heigpow, htend⟩

private lemma gmh_arrow_witness :
    (∀ (c0 c1 : ℂ) (θ : ℝ) (N : ℕ),
      ‖decohGMH c0 c1 θ N 0 1‖ = (1 / 2 : ℝ) * ‖c0‖ * ‖c1‖ * |Real.cos (2 * θ)| ^ N ∧
      (‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 →
        cNormSq (psiGMH c0 c1 θ N) = 1 ∧
        Matrix.trace (outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N) *
          outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N)) = 1)) ∧
    (∀ (c0 c1 : ℂ) (θ : ℝ), |Real.cos (2 * θ)| < 1 →
      Tendsto (fun N : ℕ => ‖decohGMH c0 c1 θ N 0 1‖) atTop (𝓝 0)) := by
  have hEverett := CleanCrystal_BellLoopholes_EverettDecoherence_And_HaydenPreskill.2.1
  refine ⟨fun c0 c1 θ N => ?_, fun c0 c1 θ hcos => (hEverett.2.1 c0 c1 θ hcos).2⟩
  have hgmh := hEverett.1 c0 c1 θ N
  exact ⟨hgmh.2.2.2.2.2.1, hgmh.2.2.2.2.2.2⟩

/-- **Section 4 Headline Theorem (`CRY-142`, `shape, not a result`):**
1. **Abstract Janus Boltzmann Symmetry Theorem:** For any finite reversible bijection `U`,
   time-reversal involution `F` (`F^2 = 1`, `F U F = U^{-1}`), and `F`-invariant coarse-graining
   `macroOf`, `boltzEntropy macroOf (U^{-t} (F x)) = boltzEntropy macroOf (U^t x)` identically, and any
   unique-microstate Past Hypothesis (`|macroOf^{-1}(macroOf x0)| = 1`) yields `S_B(x0) = 0 <= S_B(U^t x0)`
   in BOTH `+t` and `-t` directions.
2. **Concrete `20`-Site Reversible Kac Ring Witness:** `5` periodic scatterers at `{0, 4, 8, 12, 16}`,
   bijection `U_kac20`, reflection `F_kac20`, `S_B(0) = 0`, `S_B(+-1) = log 15504 > 0`, and
   `S_B(+-2) = log 184756 > S_B(+-1)` (note `Kac20` with scatterers `i % 4 = 0` is strictly
   finite-period `8`, returning to `S_B = 0` at `t = +-4`, illustrating finite-size Poincare return
   right after initial `t = +-1, +-2` growth).
3. **4-Arrow Clean-Crystal Alignment:** Bundles four distinct clean-crystal arrow ingredients
   (`CRY-131` to `CRY-132` cosmological arrow, `E_{10}` Loschmidt involution + Lehmer escape,
   `FCC12` `1`-hop causal lightcone, and `GMH` decoherence arrow) as an alignment rather than
   deriving them from a single common mechanism. -/
theorem ArrowOfTime_JanusBoltzmann_KacRing_And_FourArrowUnification_CRY142 :
    (∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {K : ℕ}
        (U F : Equiv.Perm Ω) (macroOf : Ω → Fin K),
      F * F = 1 → F * U * F = U⁻¹ → (∀ x : Ω, macroOf (F x) = macroOf x) →
      (∀ x : Ω, 0 ≤ boltzEntropy macroOf x) ∧
      (∀ x : Ω, ∀ t : ℤ,
        boltzEntropy macroOf ((U ^ (-t)) (F x)) = boltzEntropy macroOf ((U ^ t) x)) ∧
      (∀ x0 : Ω, Fintype.card {y : Ω // macroOf y = macroOf x0} = 1 →
        boltzEntropy macroOf x0 = 0 ∧
        ∀ t : ℤ, 0 = boltzEntropy macroOf x0 ∧ boltzEntropy macroOf x0 ≤ boltzEntropy macroOf ((U ^ t) x0))) ∧
    ((F_kac20 * F_kac20 = 1 ∧ F_kac20 * U_kac20 * F_kac20 = U_kac20⁻¹) ∧
      (kacCountPlus kacAllPlus).val = 20 ∧
      (kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus)).val = 15 ∧
      (kacCountPlus ((U_kac20 ^ (-1 : ℤ)) kacAllPlus)).val = 15 ∧
      (kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus)).val = 10 ∧
      (kacCountPlus ((U_kac20 ^ (-2 : ℤ)) kacAllPlus)).val = 10 ∧
      Fintype.card {y : Kac20State // kacCountPlus y = kacCountPlus kacAllPlus} = 1 ∧
      Fintype.card {y : Kac20State // kacCountPlus y = kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus)} = 15504 ∧
      Fintype.card {y : Kac20State // kacCountPlus y = kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus)} = 184756 ∧
      boltzEntropy kacCountPlus kacAllPlus = 0 ∧
      boltzEntropy kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus) = Real.log 15504 ∧
      boltzEntropy kacCountPlus ((U_kac20 ^ (-1 : ℤ)) kacAllPlus) = Real.log 15504 ∧
      0 < boltzEntropy kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus) ∧
      boltzEntropy kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus) = Real.log 184756 ∧
      boltzEntropy kacCountPlus ((U_kac20 ^ (-2 : ℤ)) kacAllPlus) = Real.log 184756 ∧
      boltzEntropy kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus) <
        boltzEntropy kacCountPlus ((U_kac20 ^ (2 : ℤ)) kacAllPlus)) ∧
    ((∀ c H_dS G t0 : ℝ, 0 < c → 0 < H_dS → 0 < G → 0 < t0 →
        Tendsto (a_dust t0) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (a_dustLambda c H_dS) atTop atTop ∧
        Tendsto (rho_dustLambda G c H_dS) atTop (𝓝 0) ∧
        0 < S_dS G H_dS) ∧
      (Physics.Billiard.ChiralCliffordAndKasner.MD10.det = 1 ∧
        (∀ n : ℕ,
          Physics.Billiard.ChiralCliffordAndKasner.F10Mat *
            Physics.Billiard.ChiralCliffordAndKasner.MD10 ^ n *
            Physics.Billiard.ChiralCliffordAndKasner.F10Mat *
            Physics.Billiard.ChiralCliffordAndKasner.MD10 ^ n = 1) ∧
        ∃ lam : ℝ, 1 < lam ∧ lam < 2 ∧ P_Lehmer lam = 0 ∧
          (∀ n : ℕ, (Physics.Billiard.ChiralCliffordAndKasner.MD10.map (Int.cast : ℤ → ℝ) ^ n) *ᵥ vLehmer lam =
            (lam ^ n) • vLehmer lam) ∧
          Tendsto (fun n : ℕ =>
            ((Physics.Billiard.ChiralCliffordAndKasner.MD10.map (Int.cast : ℤ → ℝ) ^ n) *ᵥ vLehmer lam) 0)
            atTop atTop) ∧
      (∀ (k : ℚ) (δ src : ℕ → FCC12 → ℚ) (T : ℕ) (x : FCC12),
        (∀ s y, ReachableWithin fccAdj T x y → δ s y = 0) →
        (∀ s y, ReachableWithin fccAdj T x y → src s y = 0) →
        (∀ t ≤ T + 1, ufWeightedS1 (fccWeights k) k δ t x = 0) ∧
        (∀ t ≤ T + 2, waveWeightedU (fccWeights k) k src t x = 0)) ∧
      ((∀ (c0 c1 : ℂ) (θ : ℝ) (N : ℕ),
          ‖decohGMH c0 c1 θ N 0 1‖ = (1 / 2 : ℝ) * ‖c0‖ * ‖c1‖ * |Real.cos (2 * θ)| ^ N ∧
          (‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 →
            cNormSq (psiGMH c0 c1 θ N) = 1 ∧
            Matrix.trace (outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N) *
              outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N)) = 1)) ∧
        (∀ (c0 c1 : ℂ) (θ : ℝ), |Real.cos (2 * θ)| < 1 →
          Tendsto (fun N : ℕ => ‖decohGMH c0 c1 θ N 0 1‖) atTop (𝓝 0)))) := by
  have hLC :=
    CleanCrystal_S1_And_Walk_Strict_LightCone_LiebRobinson.{0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.1.2.1
  refine ⟨fun U F macroOf hFF hrev hmacro => abstract_janus_boltzmann U F macroOf hFF hrev hmacro,
    kac20_entropy_witness,
    ⟨fun c H_dS G t0 hc hH hG ht0 => ?_, e10_arrow_witness, hLC, gmh_arrow_witness⟩⟩
  have hBB := (bigbang_rad_dust_singularities t0 G 1 1 ht0 hG one_pos one_pos).2.2.2.2.1
  have hHD := dustLambda_asymptotics_and_horizon c 1 H_dS G 1 t0 hc one_pos hH hG
  have hGH := gibbons_hawking_thermodynamics G H_dS 1 1 hG hH
  exact ⟨hBB, hHD.1, hHD.2.1, hGH.2.2.2.2.2.1⟩


/-! ## §5 Master Cosmology Closure Theorem & Axiom Verification -/

/-- **Master Clean-Crystal Cosmology Theorem (`CRY-131`, `CRY-132`, `CRY-133`, `CRY-142`, `shape, not a result`):**
Bundles all four clean-crystal cosmology summit theorems into a single verified master theorem:
1. **`CRY-131` (Big Bang):** Positive FLRW strong-energy-condition concavity + past-span bound
   (`t0 - a t0 / a' t0 < t_min`), non-vacuous concavity IVT zero-crossing (`a (t0 - a t0 / a' t0) <= 0`
   and `t_BB in [t0 - a t0 / a' t0, t0)` with `a t_BB = 0`), `FCC12` UV ceiling `omegaFCC <= 2`
   (`0 < FCC12ZeroPointPerSite < 2`, `E_FCC12_thermal / 864 < (863/432) T`), and `E_{10}` / `D = 4`
   BKL Kasner anisotropy.
2. **`CRY-132` (Heat Death):** Exact flat dust + `Lambda > 0` FLRW (`a_dustLambda`, `rho_m -> 0`,
   `hubbleRate -> H_dS`, `r_EH -> 1 / H_dS`), full `16`-component static de Sitter vacuum Einstein
   `einstein4 + 3 H_dS^2 gStaticDS4 = 0` (`R = 12 H_dS^2`, with algebraic `dgSphTD4`/`dgammaSphTD4`),
   and Gibbons-Hawking `T_GH = H_dS / (2 pi)` with `S_dS = pi / (G H_dS^2)` and `E_dS - T_GH S_dS = 0`.
3. **`CRY-133` (CMB):** Exact Saha mass-action equilibrium (`xeSaha^2 / (1 - xeSaha) = s`,
   `StrictMonoOn (sahaFactorCosmo A) (Ioo 0 (2/3))`, `xeSaha -> 0`, `T_rec << B_H` delay),
   tight-coupling acoustic oscillator ODE, `1/3` Sachs-Wolfe plateau, `1 : 2 : 3` harmonic peaks with
   baryon-loading odd-peak compression enhancement, Silk damping, `HasDerivAt fRadCMB (-sRadCMB T) T`,
   and `(a_rec / a)^2 -> 0` fixed-spacing `FCC12` UV relaxation.
4. **`CRY-142` (Arrow of Time):** Abstract Janus Boltzmann symmetry theorem + `20`-site finite-period
   reversible Kac ring (`S_B(0) = 0 < S_B(+-1) = log 15504 < S_B(+-2) = log 184756`) + `4`-arrow
   alignment across cosmological, `E_{10}` Loschmidt, `FCC12` lightcone, and GMH decoherence arrows. -/
theorem BigBang_HeatDeath_CMB_And_ArrowOfTime_master :
    (((∀ (G : ℝ) (a a' a'' ρ P : ℝ → ℝ) (t0 t_min : ℝ),
          0 < G → t_min ≤ t0 → 0 < a t0 → 0 < a' t0 →
          StrongEnergyCond ρ P →
          (∀ t ∈ Set.Icc t_min t0,
            0 < a t ∧ HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t ∧
            Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a t))
              (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
                (dgammaFLRW4 (a t) (a' t) (a'' t))))
              (ricciScalarFLRW4 (gFLRW4Inv (a t))
                (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a t) (a' t))
                  (dgammaFLRW4 (a t) (a' t) (a'' t)))))) =
              (8 * Real.pi * G) • T_FLRW4 (a t) (ρ t) (P t)) →
          (∀ t ∈ Set.Icc t_min t0, a t ≤ a t0 * (1 + (a' t0 / a t0) * (t - t0))) ∧
          t0 - a t0 / a' t0 < t_min) ∧
        (∀ (a a' a'' : ℝ → ℝ) (t0 t_min : ℝ),
          t_min ≤ t0 → 0 < a t0 → 0 < a' t0 →
          (∀ t ∈ Set.Icc t_min t0,
            HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t ∧ a'' t ≤ 0) →
          t_min ≤ t0 - a t0 / a' t0 →
          a (t0 - a t0 / a' t0) ≤ 0 ∧
          ∃ t_BB ∈ Set.Ico (t0 - a t0 / a' t0) t0, a t_BB = 0)) ∧
      (∀ kx ky kz : ℝ, omegaFCC kx ky kz ≤ 2) ∧
      FCC12ZeroPointPerSite < 2 ∧
      (∀ T : ℝ, 0 < T → E_FCC12_thermal (1 / T) / 864 < (863 / 432 : ℝ) * T) ∧
      (∀ (d : ℕ), 2 ≤ d → ∀ (p : Fin d → ℝ) (c : ℝ), (∀ i, p i = c) → ¬ IsKasner d p)) ∧
    ((∀ c H_dS G t : ℝ, 0 < c → 0 < H_dS → 0 < G → 0 < t →
        (a_dustLambda' c H_dS t / a_dustLambda c H_dS t) ^ 2 =
          (8 * Real.pi * G / 3) * (rho_dustLambda G c H_dS t + rho_Lambda G H_dS) ∧
        a_dustLambda'' c H_dS t / a_dustLambda c H_dS t =
          -(4 * Real.pi * G / 3) *
            (rho_dustLambda G c H_dS t + rho_Lambda G H_dS + 3 * (-rho_Lambda G H_dS))) ∧
      (∀ H_dS r θ : ℝ, r ≠ 0 → Real.sin θ ≠ 0 → f_dS H_dS r ≠ 0 →
        let f := f_dS H_dS r
        let f' := f_dS' H_dS r
        let f'' := f_dS'' H_dS
        let ar := f' / (2 * f)
        let arr := (f * f'' - f' ^ 2) / (2 * f ^ 2)
        let g := gStaticDS4 H_dS r θ
        let gInv := gStaticDS4Inv H_dS r θ
        let gam := gammaSphTD4 f f⁻¹ 0 ar 0 (-ar) r θ
        let dgam := dgammaSphTD4 f f⁻¹ 0 ar 0 (-ar) 0 0 arr 0 0 (-arr) r θ
        ricciScalar4 gInv (ricci4 gam dgam) = 12 * H_dS ^ 2 ∧
        (∀ mu nu : Fin 4, einstein4 g gInv gam dgam mu nu + (3 * H_dS ^ 2) * g mu nu = 0)) ∧
      (∀ G H_dS : ℝ, 0 < G → 0 < H_dS →
        T_GH H_dS = UnruhEffect.tempUnruh H_dS ∧
        S_dS G H_dS = Real.pi / (G * H_dS ^ 2) ∧
        E_dS G H_dS - T_GH H_dS * S_dS G H_dS = 0)) ∧
    ((∀ s : ℝ, 0 < s → 0 < xeSaha s ∧ xeSaha s < 1 ∧ (xeSaha s) ^ 2 / (1 - xeSaha s) = s) ∧
      (∀ A : ℝ, 0 < A →
        StrictMonoOn (sahaFactorCosmo A) (Set.Ioo 0 (2 / 3)) ∧
        Tendsto (fun t : ℝ => xeSaha (sahaFactorCosmo A t)) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ Rb Φ k η : ℝ, -1 < Rb →
        theta0Osc'' Rb Φ k η + c_s Rb ^ 2 * k ^ 2 * theta0Osc Rb Φ k η = -(k ^ 2 / 3) * Φ ∧
        deltaT_CMB Rb Φ 0 η = (1 / 3 : ℝ) * Φ) ∧
      (∀ Rb Φ η_star : ℝ, 0 < Rb → Φ ≠ 0 → 0 < η_star →
        let rs := c_s Rb * η_star
        (-(1 / 3 + 2 * Rb) * Φ) ^ 2 > ((1 / 3 : ℝ) * Φ) ^ 2 ∧
        deltaT_CMB Rb Φ (2 * Real.pi / rs) η_star = (1 / 3 : ℝ) * Φ ∧
        deltaT_CMB Rb Φ (Real.pi / rs) η_star = -(1 / 3 + 2 * Rb) * Φ) ∧
      (∀ T : ℝ, HasDerivAt fRadCMB (-sRadCMB T) T) ∧
      (∀ a_rec r_rec : ℝ, ∀ u : Fin 3 → ℝ,
        0 < a_rec → 0 < r_rec → r_rec ≤ 1 → dot3R u u = 1 →
        Tendsto (fun a : ℝ =>
          |rPhysFCC a_rec r_rec a -
              omegaFCCNorm (rPhysFCC a_rec r_rec a * u 0)
                (rPhysFCC a_rec r_rec a * u 1)
                (rPhysFCC a_rec r_rec a * u 2)| / rPhysFCC a_rec r_rec a)
          atTop (𝓝 0))) ∧
    ((∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {K : ℕ}
        (U F : Equiv.Perm Ω) (macroOf : Ω → Fin K),
      F * F = 1 → F * U * F = U⁻¹ → (∀ x : Ω, macroOf (F x) = macroOf x) →
      (∀ x : Ω, ∀ t : ℤ,
        boltzEntropy macroOf ((U ^ (-t)) (F x)) = boltzEntropy macroOf ((U ^ t) x)) ∧
      (∀ x0 : Ω, Fintype.card {y : Ω // macroOf y = macroOf x0} = 1 →
        ∀ t : ℤ, 0 = boltzEntropy macroOf x0 ∧ boltzEntropy macroOf x0 ≤ boltzEntropy macroOf ((U ^ t) x0))) ∧
      (F_kac20 * U_kac20 * F_kac20 = U_kac20⁻¹ ∧
        boltzEntropy kacCountPlus kacAllPlus = 0 ∧
        boltzEntropy kacCountPlus ((U_kac20 ^ (1 : ℤ)) kacAllPlus) = Real.log 15504 ∧
        boltzEntropy kacCountPlus ((U_kac20 ^ (-1 : ℤ)) kacAllPlus) = Real.log 15504) ∧
      (∀ n : ℕ,
        Physics.Billiard.ChiralCliffordAndKasner.F10Mat *
          Physics.Billiard.ChiralCliffordAndKasner.MD10 ^ n *
          Physics.Billiard.ChiralCliffordAndKasner.F10Mat *
          Physics.Billiard.ChiralCliffordAndKasner.MD10 ^ n = 1) ∧
      (∀ (c0 c1 : ℂ) (θ : ℝ), |Real.cos (2 * θ)| < 1 →
        Tendsto (fun N : ℕ => ‖decohGMH c0 c1 θ N 0 1‖) atTop (𝓝 0))) := by
  have h1 := BigBang_FLRWPastSingularity_Kretschmann_And_FCC12UVCeiling_CRY131
  have h2 := HeatDeath_DustLambdaFLRW_StaticDeSitter16Comp_And_GibbonsHawking_CRY132
  have h3 := CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133
  have h4 := ArrowOfTime_JanusBoltzmann_KacRing_And_FourArrowUnification_CRY142
  obtain ⟨⟨h1_flrw, h1_ivt⟩, _, ⟨h1_omega, _, _, _, _, h1_zpe_lt, h1_therm⟩, h1_bkl⟩ := h1
  obtain ⟨h2_flrw, _, h2_ds, h2_gh⟩ := h2
  obtain ⟨⟨h3_xe, _, h3_sahaA, _⟩, ⟨h3_osc, h3_peaks⟩, ⟨h3_thermo, _, _, h3_fcc⟩⟩ := h3
  obtain ⟨h4_abs, ⟨⟨_, hKacRev⟩, _, _, _, _, _, _, _, _, hS0, hS1, hSm1, _⟩,
    ⟨_, ⟨_, hE10Rev, _⟩, _, ⟨_, hGMH⟩⟩⟩ := h4
  refine ⟨⟨⟨fun G a a' a'' ρ P t0 t_min hG ht_le ha0 ha'0 hSEC hE =>
        let res := h1_flrw G a a' a'' ρ P t0 t_min hG ht_le ha0 ha'0 hSEC hE
        ⟨res.2.1, res.2.2.1⟩,
        fun a a' a'' t0 t_min ht_le ha0 ha'0 hderiv hmin =>
        (h1_ivt a a' a'' t0 t_min ht_le ha0 ha'0 hderiv).2 hmin⟩,
      h1_omega, h1_zpe_lt, fun T hT => (h1_therm T hT).1, h1_bkl.1⟩,
    ⟨fun c H_dS G t hc hH hG ht =>
      let res := h2_flrw c H_dS G t hc hH hG ht
      ⟨res.2.2.2.2.1, res.2.2.2.2.2.1⟩,
      fun H_dS r θ hr hs hf =>
      let res := h2_ds H_dS r θ hr hs hf
      ⟨res.2.2.2.2.1, res.2.2.2.2.2⟩,
      fun G H_dS hG hH =>
      let res := h2_gh G H_dS 1 1 hG hH
      ⟨res.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2.2.1⟩⟩,
    ⟨h3_xe, fun A hA =>
      let res := h3_sahaA A hA
      ⟨res.2.1, res.2.2.2.1⟩,
      fun Rb Φ k η hRb =>
      let res := h3_osc Rb Φ k η hRb
      ⟨res.2.2.2.2.1, res.2.2.2.2.2.2.2.2⟩,
      fun Rb Φ η_star hRb hPhi hη => by
      intro rs
      let res := h3_peaks Rb Φ η_star 1 hRb.le hη one_pos
      exact ⟨res.2.2.2.1 hRb hPhi,
        (by simpa [rs] using (res.2.1 1).1),
        (by simpa [rs] using (res.2.1 0).2.1)⟩,
      fun T => (h3_thermo T).1,
      fun a_rec r_rec u har hrr1 hrr2 hu => (h3_fcc a_rec r_rec u har hrr1 hrr2 hu).2⟩,
    ⟨fun U F macroOf hFF hrev hmacro =>
      let res := h4_abs U F macroOf hFF hrev hmacro
      ⟨res.2.1, fun x0 hx0 => (res.2.2 x0 hx0).2⟩,
      ⟨hKacRev, hS0, hS1, hSm1⟩,
      hE10Rev,
      hGMH⟩⟩

#print axioms BigBang_FLRWPastSingularity_Kretschmann_And_FCC12UVCeiling_CRY131
#print axioms HeatDeath_DustLambdaFLRW_StaticDeSitter16Comp_And_GibbonsHawking_CRY132
#print axioms CMB_SahaRecombination_AcousticPeaks_SachsWolfe_And_FCC12Relaxation_CRY133
#print axioms ArrowOfTime_JanusBoltzmann_KacRing_And_FourArrowUnification_CRY142
#print axioms BigBang_HeatDeath_CMB_And_ArrowOfTime_master

end Reached.BigBangHeatDeathCMBAndArrowOfTime
