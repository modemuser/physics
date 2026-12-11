import Mathlib
import Reached.QuantumMotionAndTunnelling
import Reached.Photon

/-!
# Planck's Law (`CRY-167` / `QUA-111`): Bose-Einstein Photon Thermodynamics, Stefan-Boltzmann `π^2 / 15` Law, and `FCC12` Brillouin-Zone Blackbody Sum

**Records:** CRY-167, CRY-439
**Shows:**
- Proves the main results (exp_neg_mul_lt_one, Z_bose_hasSum, E_bose_num_hasSum, nBose_eq, BoseEinstein_SingleMode_And_TwoPol_Partition, meanModeE_lt_rayleigh_jeans, uPlanck_rayleigh_jeans_limit, uPlanck_wien_bound_and_tendsto) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/PlancksLaw] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the bottom-up.
**Rests on:** none (mathematics only)
-/

namespace Reached.PlancksLaw

open Matrix BigOperators Filter Topology MeasureTheory Set
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Reached.QuantumMotionAndTunnelling
open Physics.Particles.StandardModelBase
open Physics.Particles.WeinbergAngle
open Reached.HiggsAndPhoton
open Reached.Photon

/-! ## §2a Exact Geometric Bose-Einstein Partition Function & Occupation (`CRY-167`) -/

/-- Single-mode Bose-Einstein canonical partition sum `∑' n, exp(-β ω n)` above vacuum. -/
noncomputable def Z_bose (β ω : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-β * ω * (n : ℝ))

/-- Numerator `∑' n, n * exp(-β ω n)` of the single-mode mean photon number. -/
noncomputable def E_bose_num (β ω : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * Real.exp (-β * ω * (n : ℝ))

/-- Bose-Einstein mean photon occupation number `⟨n⟩ = E_bose_num / Z_bose`. -/
noncomputable def nBose (β ω : ℝ) : ℝ :=
  E_bose_num β ω / Z_bose β ω

/-- Single-mode thermal photon energy `ω * ⟨n⟩` (and `2 * meanModeE` across the `2` TT polarizations). -/
noncomputable def meanModeE (β ω : ℝ) : ℝ :=
  ω * nBose β ω

/-- Helmholtz free energy `F = -(1/β) log Z_bose` of a Bose mode. -/
noncomputable def F_bose (β ω : ℝ) : ℝ :=
  -(1 / β) * Real.log (Z_bose β ω)

/-- Mode thermal entropy `S = β ⟨E⟩ + log Z_bose`. -/
noncomputable def S_bose (β ω : ℝ) : ℝ :=
  β * meanModeE β ω + Real.log (Z_bose β ω)

private lemma exp_neg_mul_lt_one {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
    0 < Real.exp (-β * ω) ∧ Real.exp (-β * ω) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩

private lemma Z_bose_hasSum {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
    HasSum (fun n : ℕ => Real.exp (-β * ω * (n : ℝ))) (1 / (1 - Real.exp (-β * ω))) := by
  obtain ⟨hr0, hr1⟩ := exp_neg_mul_lt_one hβ hω
  have hgeo := hasSum_geometric_of_lt_one hr0.le hr1
  rw [one_div]
  convert hgeo using 1
  ext n
  rw [← Real.exp_nat_mul]
  congr 1; ring

private lemma E_bose_num_hasSum {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
    HasSum (fun n : ℕ => (n : ℝ) * Real.exp (-β * ω * (n : ℝ)))
      (Real.exp (-β * ω) / (1 - Real.exp (-β * ω)) ^ 2) := by
  obtain ⟨hr0, hr1⟩ := exp_neg_mul_lt_one hβ hω
  have hnorm : ‖Real.exp (-β * ω)‖ < 1 := by
    rw [Real.norm_of_nonneg hr0.le]; exact hr1
  have hmul := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  convert hmul using 1
  ext n
  rw [← Real.exp_nat_mul]
  congr 2; ring

private lemma nBose_eq {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
    nBose β ω = 1 / (Real.exp (β * ω) - 1) := by
  obtain ⟨hr0, hr1⟩ := exp_neg_mul_lt_one hβ hω
  have hZ : Z_bose β ω = 1 / (1 - Real.exp (-β * ω)) := (Z_bose_hasSum hβ hω).tsum_eq
  have hE : E_bose_num β ω = Real.exp (-β * ω) / (1 - Real.exp (-β * ω)) ^ 2 :=
    (E_bose_num_hasSum hβ hω).tsum_eq
  have h1r : 1 - Real.exp (-β * ω) ≠ 0 := by linarith
  have hexp_gt : 1 < Real.exp (β * ω) := Real.one_lt_exp_iff.mpr (mul_pos hβ hω)
  have hexp_ne : Real.exp (β * ω) - 1 ≠ 0 := by linarith
  have hneg : Real.exp (-β * ω) = (Real.exp (β * ω))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  unfold nBose
  rw [hE, hZ, hneg]
  field_simp [h1r, hexp_ne, (Real.exp_pos (β * ω)).ne']

/-- **Bose-Einstein Single-Mode & Two-TT-Polarization Thermodynamics (`CRY-167`):**
Exact `HasSum` values for `Z_bose`, `E_bose_num`, `2`-polarization `TTPhotonFock` partition sum `Z_bose^2`,
closed-form Planck occupation `nBose = 1 / (exp(β ω) - 1)`, Helmholtz free energy `F_bose`, and entropy `S_bose`. -/
theorem BoseEinstein_SingleMode_And_TwoPol_Partition :
    ∀ (β ω : ℝ), 0 < β → 0 < ω →
      HasSum (fun n : ℕ => Real.exp (-β * ω * (n : ℝ))) (1 / (1 - Real.exp (-β * ω))) ∧
      HasSum (fun n : ℕ => (n : ℝ) * Real.exp (-β * ω * (n : ℝ)))
        (Real.exp (-β * ω) / (1 - Real.exp (-β * ω)) ^ 2) ∧
      1 < Z_bose β ω ∧
      nBose β ω = 1 / (Real.exp (β * ω) - 1) ∧
      2 * meanModeE β ω = 2 * ω / (Real.exp (β * ω) - 1) ∧
      F_bose β ω = (1 / β) * Real.log (1 - Real.exp (-β * ω)) ∧
      S_bose β ω = β * ω / (Real.exp (β * ω) - 1) - Real.log (1 - Real.exp (-β * ω)) ∧
      (∑' p : ℕ × ℕ, Real.exp (-β * (ω * ((p.1 : ℝ) + (p.2 : ℝ))))) = Z_bose β ω ^ 2 := by
  intro β ω hβ hω
  obtain ⟨hr0, hr1⟩ := exp_neg_mul_lt_one hβ hω
  have hZ_has := Z_bose_hasSum hβ hω
  have hE_has := E_bose_num_hasSum hβ hω
  have hZ_eq : Z_bose β ω = 1 / (1 - Real.exp (-β * ω)) := hZ_has.tsum_eq
  have hn : nBose β ω = 1 / (Real.exp (β * ω) - 1) := nBose_eq hβ hω
  have hZ_gt : 1 < Z_bose β ω := by
    rw [hZ_eq]
    exact (one_lt_div (by linarith)).mpr (by linarith)
  have hF : F_bose β ω = (1 / β) * Real.log (1 - Real.exp (-β * ω)) := by
    unfold F_bose
    rw [hZ_eq, one_div (1 - Real.exp (-β * ω)), Real.log_inv]
    ring
  have hS : S_bose β ω = β * ω / (Real.exp (β * ω) - 1) - Real.log (1 - Real.exp (-β * ω)) := by
    unfold S_bose meanModeE
    rw [hn, hZ_eq, one_div (1 - Real.exp (-β * ω)), Real.log_inv]
    ring
  have h2pol : (∑' p : ℕ × ℕ, Real.exp (-β * (ω * ((p.1 : ℝ) + (p.2 : ℝ))))) = Z_bose β ω ^ 2 := by
    have hf_sum : Summable (fun n : ℕ => Real.exp (-β * ω * (n : ℝ))) := hZ_has.summable
    have hf_norm : Summable (fun n : ℕ => ‖Real.exp (-β * ω * (n : ℝ))‖) := by
      simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hf_sum
    have hmul : Z_bose β ω ^ 2 = ∑' x : ℕ × ℕ, Real.exp (-β * ω * (x.1 : ℝ)) * Real.exp (-β * ω * (x.2 : ℝ)) := by
      rw [sq, Z_bose]
      exact tsum_mul_tsum_of_summable_norm hf_norm hf_norm
    rw [hmul]
    congr 1
    ext ⟨n1, n2⟩
    rw [← Real.exp_add]
    congr 1; ring
  exact ⟨hZ_has, hE_has, hZ_gt, hn, by unfold meanModeE; rw [hn]; ring, hF, hS, h2pol⟩


/-! ## §2b Continuum Planck Spectral Radiance, Rayleigh-Jeans, Wien Cutoff, and Stefan-Boltzmann `T^4` (`QUA-111`) -/

/-- Exact `3D` blackbody spectral energy density `u(β, ω) = (ω^3 / π^2) / (exp(β ω) - 1)` (`ħ = c = 1`). -/
noncomputable def uPlanck (β ω : ℝ) : ℝ :=
  (ω ^ 3 / Real.pi ^ 2) / (Real.exp (β * ω) - 1)

private lemma meanModeE_lt_rayleigh_jeans {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
    meanModeE β ω < 1 / β := by
  have hbw : 0 < β * ω := mul_pos hβ hω
  have hexp : 1 + β * ω < Real.exp (β * ω) := by
    simpa [add_comm] using Real.add_one_lt_exp hbw.ne'
  have hden : β * ω < Real.exp (β * ω) - 1 := by linarith
  rw [meanModeE, nBose_eq hβ hω, mul_one_div]
  calc ω / (Real.exp (β * ω) - 1)
      < ω / (β * ω) := div_lt_div_of_pos_left hω hbw hden
    _ = 1 / β := by field_simp [hβ.ne', hω.ne']

private lemma uPlanck_rayleigh_jeans_limit {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ω => uPlanck β ω / (ω ^ 2 / (Real.pi ^ 2 * β))) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun ω : ℝ => Real.exp (β * ω)) β 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).const_mul β).exp
    simpa [mul_zero, Real.exp_zero] using h0
  have hslope : Tendsto (fun ω : ℝ => ω⁻¹ * (Real.exp (β * ω) - 1)) (𝓝[>] 0) (𝓝 β) := by
    simpa [mul_zero, Real.exp_zero, zero_add] using hd.tendsto_slope_zero_right
  have hdiv : Tendsto (fun ω : ℝ => (Real.exp (β * ω) - 1) / (β * ω)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun ω : ℝ => (ω⁻¹ * (Real.exp (β * ω) - 1)) / β) (𝓝[>] 0) (𝓝 (β / β)) :=
      hslope.div_const β
    rw [div_self hβ.ne'] at h1
    refine h1.congr fun ω => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hinv : Tendsto (fun ω : ℝ => (β * ω) / (Real.exp (β * ω) - 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa [inv_div] using hdiv.inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hω0 : 0 < ω := hω
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : Real.exp (β * ω) - 1 ≠ 0 := by
    have : 1 < Real.exp (β * ω) := Real.one_lt_exp_iff.mpr (mul_pos hβ hω0)
    linarith
  unfold uPlanck
  field_simp [hpi, hβ.ne', hω0.ne', hexp]

private lemma uPlanck_wien_bound_and_tendsto {β : ℝ} (hβ : 0 < β) :
    (∀ ω : ℝ, 1 / β ≤ ω → uPlanck β ω ≤ (2 / Real.pi ^ 2) * (ω ^ 3 * Real.exp (-β * ω))) ∧
    Tendsto (fun ω => uPlanck β ω) atTop (𝓝 0) := by
  have hbound : ∀ ω : ℝ, 1 / β ≤ ω → uPlanck β ω ≤ (2 / Real.pi ^ 2) * (ω ^ 3 * Real.exp (-β * ω)) := by
    intro ω hω
    have hbw : 1 ≤ β * ω := by
      have hmul := mul_le_mul_of_nonneg_left hω hβ.le
      rwa [mul_one_div_cancel hβ.ne'] at hmul
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hexp_ge : (2 : ℝ) ≤ Real.exp (β * ω) := hexp1.trans (Real.exp_le_exp.mpr hbw)
    have hneg_le : Real.exp (-β * ω) ≤ 1 / 2 := by
      have hpos : 0 < Real.exp (β * ω) := Real.exp_pos _
      rw [show -β * ω = -(β * ω) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)
    have hden_ge : 1 / 2 ≤ 1 - Real.exp (-β * ω) := by linarith
    have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity) hω
    have hrewrite : uPlanck β ω = (ω ^ 3 / Real.pi ^ 2) * (Real.exp (-β * ω) / (1 - Real.exp (-β * ω))) := by
      have hne1 : Real.exp (β * ω) - 1 ≠ 0 := by linarith
      have hne2 : 1 - Real.exp (-β * ω) ≠ 0 := by linarith
      unfold uPlanck
      rw [show -β * ω = -(β * ω) by ring, Real.exp_neg]
      field_simp [Real.pi_ne_zero, hne1, hne2, (Real.exp_pos (β * ω)).ne']
    rw [hrewrite]
    have hfrac : Real.exp (-β * ω) / (1 - Real.exp (-β * ω)) ≤ 2 * Real.exp (-β * ω) := by
      calc Real.exp (-β * ω) / (1 - Real.exp (-β * ω))
          ≤ Real.exp (-β * ω) / (1 / 2) := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hden_ge
        _ = 2 * Real.exp (-β * ω) := by ring
    calc (ω ^ 3 / Real.pi ^ 2) * (Real.exp (-β * ω) / (1 - Real.exp (-β * ω)))
        ≤ (ω ^ 3 / Real.pi ^ 2) * (2 * Real.exp (-β * ω)) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (2 / Real.pi ^ 2) * (ω ^ 3 * Real.exp (-β * ω)) := by ring
  have hlim_aux : Tendsto (fun ω : ℝ => (2 / Real.pi ^ 2) * (ω ^ 3 * Real.exp (-β * ω))) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp (tendsto_id.const_mul_atTop hβ)
    have h1 : Tendsto (fun ω : ℝ => (2 / Real.pi ^ 2) * ((1 / β ^ 3) * ((β * ω) ^ 3 * Real.exp (-(β * ω))))) atTop (𝓝 0) := by
      have hmul := (h0.const_mul (1 / β ^ 3)).const_mul (2 / Real.pi ^ 2)
      simpa [mul_zero] using hmul
    refine h1.congr fun ω => ?_
    rw [show -(β * ω) = -β * ω by ring]
    field_simp [hβ.ne', Real.pi_ne_zero]
  have hlim : Tendsto (fun ω => uPlanck β ω) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlim_aux
    · filter_upwards [eventually_ge_atTop (1 / β)] with ω hω
      have hω0 : 0 < ω := lt_of_lt_of_le (by positivity) hω
      have hexp : 0 < Real.exp (β * ω) - 1 := by
        have := Real.one_lt_exp_iff.mpr (mul_pos hβ hω0)
        linarith
      unfold uPlanck
      positivity
    · filter_upwards [eventually_ge_atTop (1 / β)] with ω hω
      exact hbound ω hω
  exact ⟨hbound, hlim⟩

private lemma stefan_boltzmann_integral {β : ℝ} (hβ : 0 < β) :
    (∫ ω in Set.Ioi (0 : ℝ), uPlanck β ω) = (Real.pi ^ 2 / 15) * (1 / β) ^ 4 := by
  let F : ℕ → ℝ → ℝ := fun m ω => (ω ^ 3 / Real.pi ^ 2) * Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω)
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hterm_eq : ∀ (m : ℕ), (∫ ω in Set.Ioi (0 : ℝ), F m ω) =
      (6 / (Real.pi ^ 2 * β ^ 4)) * (1 / ((m + 1 : ℕ) : ℝ) ^ 4) := by
    intro m
    let c : ℝ := ((m + 1 : ℕ) : ℝ) * β
    have hc : 0 < c := by positivity
    have hpow : Set.EqOn (fun ω : ℝ => ω ^ ((4 : ℝ) - 1) * Real.exp (-(c * ω)))
        (fun ω : ℝ => ω ^ 3 * Real.exp (-(c * ω))) (Set.Ioi 0) := by
      intro ω _
      dsimp only
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hI0 : (∫ ω in Set.Ioi (0 : ℝ), ω ^ 3 * Real.exp (-(c * ω))) = 6 / c ^ 4 := by
      rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpow,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hc]
      have hG4 : Real.Gamma (4 : ℝ) = 6 := by
        rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num [Nat.factorial]
      have hp4 : (1 / c) ^ (4 : ℝ) = 1 / c ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, _root_.one_div_pow]
      rw [hG4, hp4]
      ring
    have hF_eq : F m = fun ω => (1 / Real.pi ^ 2) * (ω ^ 3 * Real.exp (-(c * ω))) := by
      ext ω; dsimp only [F, c]
      rw [show -(((m + 1 : ℕ) : ℝ) * β) * ω = -(((m + 1 : ℕ) : ℝ) * β * ω) by ring]
      ring
    rw [hF_eq, MeasureTheory.integral_const_mul, hI0]
    dsimp only [c]
    field_simp [Real.pi_ne_zero, hβ.ne']
  have hF_int : ∀ m : ℕ, MeasureTheory.Integrable (F m) μ := by
    intro m
    refine MeasureTheory.Integrable.of_integral_ne_zero ?_
    change (∫ ω in Set.Ioi (0 : ℝ), F m ω) ≠ 0
    rw [hterm_eq m]
    positivity
  have hnorm_eq : ∀ m : ℕ, (∫ ω, ‖F m ω‖ ∂μ) = (6 / (Real.pi ^ 2 * β ^ 4)) * (1 / ((m + 1 : ℕ) : ℝ) ^ 4) := by
    intro m
    have hnn : Set.EqOn (fun ω => ‖F m ω‖) (F m) (Set.Ioi 0) := by
      intro ω hω
      have hω0 : 0 < ω := hω
      exact Real.norm_of_nonneg (by dsimp only [F]; positivity)
    change (∫ ω in Set.Ioi (0 : ℝ), ‖F m ω‖) = _
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hnn, hterm_eq m]
  have hzeta_shift : HasSum (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
    have hz := _root_.hasSum_zeta_four
    rw [← hasSum_nat_add_iff' 1] at hz
    simpa [Finset.sum_range_one] using hz
  have hsum_val : HasSum (fun m : ℕ => ∫ ω, ‖F m ω‖ ∂μ) ((Real.pi ^ 2 / 15) * (1 / β) ^ 4) := by
    simp_rw [hnorm_eq]
    have hs := hzeta_shift.mul_left (6 / (Real.pi ^ 2 * β ^ 4))
    convert hs using 1
    field_simp [Real.pi_ne_zero, hβ.ne']
    norm_num
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_val.summable
  have hpt_eq : Set.EqOn (fun ω => ∑' m : ℕ, F m ω) (uPlanck β) (Set.Ioi 0) := by
    intro ω hω
    have hω0 : 0 < ω := hω
    obtain ⟨hr0, hr1⟩ := exp_neg_mul_lt_one hβ hω0
    have hgeo := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (Real.exp (-β * ω))
    have hgeo_shift : HasSum (fun m : ℕ => Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω))
        (1 / (Real.exp (β * ω) - 1)) := by
      have hexp_eq : (1 / (Real.exp (β * ω) - 1)) = Real.exp (-β * ω) * (1 - Real.exp (-β * ω))⁻¹ := by
        have hexp_gt : 1 < Real.exp (β * ω) := Real.one_lt_exp_iff.mpr (mul_pos hβ hω0)
        have h1r : 1 - Real.exp (-β * ω) ≠ 0 := by linarith
        have hne : Real.exp (β * ω) - 1 ≠ 0 := by linarith
        rw [show -β * ω = -(β * ω) by ring, Real.exp_neg]
        field_simp [h1r, hne, (Real.exp_pos (β * ω)).ne']
      rw [hexp_eq]
      convert hgeo using 1
      ext m
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have hmul := hgeo_shift.mul_left (ω ^ 3 / Real.pi ^ 2)
    have hu : (ω ^ 3 / Real.pi ^ 2) * (1 / (Real.exp (β * ω) - 1)) = uPlanck β ω := by
      unfold uPlanck; ring
    rw [hu] at hmul
    exact hmul.tsum_eq
  have hsum_signed : (∑' m : ℕ, ∫ ω, F m ω ∂μ) = (Real.pi ^ 2 / 15) * (1 / β) ^ 4 := by
    have hs : (fun m : ℕ => ∫ ω, F m ω ∂μ) = fun m : ℕ => ∫ ω, ‖F m ω‖ ∂μ := by
      ext m
      change (∫ ω in Set.Ioi (0 : ℝ), F m ω) = ∫ ω in Set.Ioi (0 : ℝ), ‖F m ω‖
      have hnn : Set.EqOn (F m) (fun ω => ‖F m ω‖) (Set.Ioi 0) := fun ω hω => by
        have hω0 : 0 < ω := hω
        exact (Real.norm_of_nonneg (by dsimp only [F]; positivity)).symm
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hnn
    rw [hs]
    exact hsum_val.tsum_eq
  calc (∫ ω in Set.Ioi (0 : ℝ), uPlanck β ω)
      = ∫ ω in Set.Ioi (0 : ℝ), (∑' m : ℕ, F m ω) :=
          (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt_eq).symm
    _ = ∑' m : ℕ, ∫ ω, F m ω ∂μ := htsum_int.symm
    _ = (Real.pi ^ 2 / 15) * (1 / β) ^ 4 := hsum_signed

/-- **Continuum Planck Spectrum, Rayleigh-Jeans Limit, Wien Cutoff, and Exact `T^4` Stefan-Boltzmann Law (`QUA-111`):**
1. Positivity `0 < uPlanck β ω` and strict Rayleigh-Jeans upper bound `meanModeE β ω < 1 / β`,
   `uPlanck β ω < ω^2 / (π^2 β)` for ALL `β > 0, ω > 0`.
2. Exact low-frequency Rayleigh-Jeans limit `uPlanck β ω / (ω^2 / (π^2 β)) → 1` as `ω → 0⁺`.
3. Exact UV Wien exponential bound `uPlanck β ω ≤ (2 / π^2) ω^3 exp(-β ω)` for `ω ≥ 1/β` and `uPlanck β ω → 0` as `ω → ∞`.
4. Exact total Stefan-Boltzmann blackbody energy density `∫_0^∞ uPlanck β ω dω = (π^2 / 15) (1 / β)^4`. -/
theorem Planck_Spectrum_RayleighJeans_Wien_And_StefanBoltzmann :
    (∀ β ω : ℝ, 0 < β → 0 < ω →
      0 < uPlanck β ω ∧
      meanModeE β ω < 1 / β ∧
      uPlanck β ω < ω ^ 2 / (Real.pi ^ 2 * β)) ∧
    (∀ β : ℝ, 0 < β →
      Tendsto (fun ω => uPlanck β ω / (ω ^ 2 / (Real.pi ^ 2 * β))) (𝓝[>] 0) (𝓝 1) ∧
      (∀ ω : ℝ, 1 / β ≤ ω → uPlanck β ω ≤ (2 / Real.pi ^ 2) * (ω ^ 3 * Real.exp (-β * ω))) ∧
      Tendsto (fun ω => uPlanck β ω) atTop (𝓝 0) ∧
      (∫ ω in Set.Ioi (0 : ℝ), uPlanck β ω) = (Real.pi ^ 2 / 15) * (1 / β) ^ 4) := by
  refine ⟨fun β ω hβ hω => ?_, fun β hβ => ?_⟩
  · have hexp_pos : 0 < Real.exp (β * ω) - 1 := by
      have := Real.one_lt_exp_iff.mpr (mul_pos hβ hω); linarith
    have hu : 0 < uPlanck β ω := by unfold uPlanck; positivity
    have hm : meanModeE β ω < 1 / β := meanModeE_lt_rayleigh_jeans hβ hω
    have hrj : uPlanck β ω < ω ^ 2 / (Real.pi ^ 2 * β) := by
      have hbw : β * ω < Real.exp (β * ω) - 1 := by
        simpa [add_comm] using (sub_lt_sub_right (Real.add_one_lt_exp (mul_pos hβ hω).ne') 1)
      have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      calc uPlanck β ω = (ω ^ 3 / Real.pi ^ 2) / (Real.exp (β * ω) - 1) := rfl
        _ < (ω ^ 3 / Real.pi ^ 2) / (β * ω) :=
            div_lt_div_of_pos_left (by positivity) (mul_pos hβ hω) hbw
        _ = ω ^ 2 / (Real.pi ^ 2 * β) := by field_simp [Real.pi_ne_zero, hβ.ne', hω.ne']
    exact ⟨hu, hm, hrj⟩
  · obtain ⟨hwb, hwl⟩ := uPlanck_wien_bound_and_tendsto hβ
    exact ⟨uPlanck_rayleigh_jeans_limit hβ, hwb, hwl, stefan_boltzmann_integral hβ⟩


/-! ## §2c `FCC12` (`864`-Site) Brillouin-Zone Discrete Blackbody Sum (`CRY-167` / `QUA-111`) -/

/-- `864`-point `FCC12` momentum Brillouin-zone index `Fin 12 × Fin 12 × Fin 6`. -/
abbrev FCCBrillouin864 := Fin 12 × Fin 12 × Fin 6

/-- Discrete `FCC12` photon frequency `ω_FCC(k) = √(3 fccDisp(2π k / 12))` on `FCCBrillouin864`. -/
noncomputable def omegaFCC_grid (k : FCCBrillouin864) : ℝ :=
  omegaFCC (2 * Real.pi * (k.1.val : ℝ) / 12) (2 * Real.pi * (k.2.1.val : ℝ) / 12)
    (2 * Real.pi * (k.2.2.val : ℝ) / 12)

/-- Exact total discrete `FCC12` two-polarization thermal photon energy across all `863` nonzero modes. -/
noncomputable def E_FCC12_thermal (β : ℝ) : ℝ :=
  ∑ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
    2 * meanModeE β (omegaFCC_grid k)

private lemma cos_2pi_div12_eq_one_iff {n : ℕ} (hn : n < 12) :
    Real.cos (2 * Real.pi * (n : ℝ) / 12) = 1 ↔ n = 0 := by
  constructor
  · intro hcos
    by_contra hn0
    set θ : ℝ := 2 * Real.pi * (n : ℝ) / 12
    have hpos : 0 < θ := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      dsimp only [θ]; positivity
    have hlt : θ < 2 * Real.pi := by
      have : (n : ℝ) < 12 := by exact_mod_cast hn
      dsimp only [θ]; nlinarith [Real.pi_pos]
    have hlt1 : Real.cos θ < 1 := by
      by_cases hle : θ ≤ Real.pi
      · simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hpos
      · have hgt : Real.pi < θ := lt_of_not_ge hle
        rw [← Real.cos_two_pi_sub θ]
        have hlt2 : Real.cos (2 * Real.pi - θ) < Real.cos 0 :=
          Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
        simpa [Real.cos_zero] using hlt2
    linarith
  · rintro rfl; simp

private lemma omegaFCC_grid_pos {k : FCCBrillouin864} (hk : k ≠ (0, 0, 0)) :
    0 < omegaFCC_grid k := by
  have hcf := CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1
  let θx : ℝ := 2 * Real.pi * (k.1.val : ℝ) / 12
  let θy : ℝ := 2 * Real.pi * (k.2.1.val : ℝ) / 12
  let θz : ℝ := 2 * Real.pi * (k.2.2.val : ℝ) / 12
  have hc_lt_pi : θz < Real.pi := by
    have hk2 : (k.2.2.val : ℝ) < 6 := by exact_mod_cast k.2.2.isLt
    dsimp only [θz]; nlinarith [Real.pi_pos]
  have hc_nonneg : 0 ≤ θz := by dsimp only [θz]; positivity
  have hc_gt_neg1 : -1 < Real.cos θz := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hc_nonneg le_rfl hc_lt_pi
    rw [Real.cos_pi] at h
    exact h
  have hax := Real.abs_cos_le_one θx
  have hay := Real.abs_cos_le_one θy
  have haz := Real.abs_cos_le_one θz
  have hdisp_pos : 0 < fccDisp θx θy θz := by
    rw [hcf θx θy θz]
    have hne : Real.cos θx * Real.cos θy + Real.cos θx * Real.cos θz + Real.cos θy * Real.cos θz < 3 := by
      have hab : Real.cos θx * Real.cos θy ≤ 1 := by nlinarith [abs_le.mp hax, abs_le.mp hay]
      have hac : Real.cos θx * Real.cos θz ≤ 1 := by nlinarith [abs_le.mp hax, abs_le.mp haz]
      have hbc : Real.cos θy * Real.cos θz ≤ 1 := by nlinarith [abs_le.mp hay, abs_le.mp haz]
      by_contra hge
      have heq3 : Real.cos θx * Real.cos θy + Real.cos θx * Real.cos θz + Real.cos θy * Real.cos θz = 3 := by
        linarith
      have h12 : Real.cos θx * Real.cos θy = 1 := by linarith
      have h13 : Real.cos θx * Real.cos θz = 1 := by linarith
      have h23 : Real.cos θy * Real.cos θz = 1 := by linarith
      have hcz1 : Real.cos θz = 1 := by
        have ha1 : (Real.cos θx) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hax]
        have hc_sq : (Real.cos θz) ^ 2 = 1 := by nlinarith
        rcases sq_eq_one_iff.mp hc_sq with hpos1 | hneg1
        · exact hpos1
        · linarith
      have hcx1 : Real.cos θx = 1 := by rw [hcz1, mul_one] at h13; exact h13
      have hcy1 : Real.cos θy = 1 := by rw [hcz1, mul_one] at h23; exact h23
      have hk0 : k.1.val = 0 := (cos_2pi_div12_eq_one_iff k.1.isLt).mp hcx1
      have hk1 : k.2.1.val = 0 := (cos_2pi_div12_eq_one_iff k.2.1.isLt).mp hcy1
      have hk2 : k.2.2.val = 0 := (cos_2pi_div12_eq_one_iff (lt_trans k.2.2.isLt (by norm_num))).mp hcz1
      apply hk
      ext <;> simp [Fin.ext_iff, hk0, hk1, hk2]
    linarith
  unfold omegaFCC_grid omegaFCC
  exact Real.sqrt_pos.mpr (by linarith)

/-- **`FCC12` Discrete Blackbody Photon Sum (`CRY-167`, `shape, not a result`):**
Over all `863` nonzero momentum modes of `FCCBrillouin864 = Fin 12 × Fin 12 × Fin 6`:
1. Every nonzero mode has strictly positive frequency `0 < omegaFCC_grid k`, while `(0, 0, 0)` has `0`.
2. Total `2`-TT-polarization thermal energy `E_FCC12_thermal β` is strictly positive, strictly increasing
   with temperature (`0 < β1 < β2 → E_FCC12_thermal β2 < E_FCC12_thermal β1`), and strictly bounded above
   by `863 * (2 / β)` (finite `FCC12` UV cutoff, with zero longitudinal photon modes). -/
theorem FCC12_Discrete_Blackbody_Sum :
    ((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).card = 863 ∧
    omegaFCC_grid (0, 0, 0) = 0 ∧
    (∀ k : FCCBrillouin864, k ≠ (0, 0, 0) → 0 < omegaFCC_grid k) ∧
    (∀ β : ℝ, 0 < β → 0 < E_FCC12_thermal β ∧ E_FCC12_thermal β < 863 * (2 / β)) ∧
    (∀ β1 β2 : ℝ, 0 < β1 → β1 < β2 → E_FCC12_thermal β2 < E_FCC12_thermal β1) := by
  have hcard : ((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).card = 863 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    norm_num [Fintype.card_prod]
  have h0 : omegaFCC_grid (0, 0, 0) = 0 := by
    unfold omegaFCC_grid omegaFCC
    simp [(FCC12_TTPhoton_Fock_Quantization.2.1 0 0 0).2.1]
  have hpos_mode : ∀ β : ℝ, 0 < β → ∀ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
      0 < 2 * meanModeE β (omegaFCC_grid k) ∧ 2 * meanModeE β (omegaFCC_grid k) < 2 / β := by
    intro β hβ k hk
    have hkne : k ≠ (0, 0, 0) := (Finset.mem_erase.mp hk).1
    have hω : 0 < omegaFCC_grid k := omegaFCC_grid_pos hkne
    have hexp : 0 < Real.exp (β * omegaFCC_grid k) - 1 := by
      have := Real.one_lt_exp_iff.mpr (mul_pos hβ hω); linarith
    have hm_pos : 0 < 2 * meanModeE β (omegaFCC_grid k) := by
      rw [meanModeE, nBose_eq hβ hω]
      positivity
    have hm_lt : 2 * meanModeE β (omegaFCC_grid k) < 2 / β := by
      have hm := meanModeE_lt_rayleigh_jeans hβ hω
      rw [show (2 / β : ℝ) = 2 * (1 / β) by ring]
      linarith
    exact ⟨hm_pos, hm_lt⟩
  refine ⟨hcard, h0, fun _ hk => omegaFCC_grid_pos hk, fun β hβ => ?_, fun β1 β2 hβ1 h12 => ?_⟩
  · have hne : ((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).Nonempty := by
      rw [← Finset.card_pos, hcard]; norm_num
    refine ⟨Finset.sum_pos (fun k hk => (hpos_mode β hβ k hk).1) hne, ?_⟩
    calc E_FCC12_thermal β
        = ∑ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
            2 * meanModeE β (omegaFCC_grid k) := rfl
      _ < ∑ _k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0), (2 / β) :=
            Finset.sum_lt_sum (fun k hk => (hpos_mode β hβ k hk).2.le)
              ⟨(1, 0, 0), Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩,
                (hpos_mode β hβ (1, 0, 0) (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)).2⟩
      _ = 863 * (2 / β) := by rw [Finset.sum_const, hcard]; norm_num
  · have hβ2 : 0 < β2 := lt_trans hβ1 h12
    have hpt : ∀ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
        2 * meanModeE β2 (omegaFCC_grid k) < 2 * meanModeE β1 (omegaFCC_grid k) := by
      intro k hk
      have hω : 0 < omegaFCC_grid k := omegaFCC_grid_pos (Finset.mem_erase.mp hk).1
      have hd1 : 0 < Real.exp (β1 * omegaFCC_grid k) - 1 := by
        have := Real.one_lt_exp_iff.mpr (mul_pos hβ1 hω); linarith
      have hlt_exp : Real.exp (β1 * omegaFCC_grid k) - 1 < Real.exp (β2 * omegaFCC_grid k) - 1 := by
        have := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h12 hω)
        linarith
      rw [meanModeE, meanModeE, nBose_eq hβ2 hω, nBose_eq hβ1 hω]
      have hdiv : 1 / (Real.exp (β2 * omegaFCC_grid k) - 1) < 1 / (Real.exp (β1 * omegaFCC_grid k) - 1) :=
        div_lt_div_of_pos_left one_pos hd1 hlt_exp
      nlinarith
    exact Finset.sum_lt_sum (fun k hk => (hpt k hk).le)
      ⟨(1, 0, 0), Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩,
        hpt (1, 0, 0) (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)⟩


/-- **Headline Wave 7 Planck's Law Theorem (`CRY-167` / `QUA-111`, `shape, not a result`):**
Combines single-mode and 2-TT-polarization Bose-Einstein photon thermodynamics (`Z_bose`, `nBose`,
`F_bose`, `S_bose`, `Z_2pol = Z_bose^2`), the exact continuum Planck spectrum (`uPlanck`, Rayleigh-Jeans
limit, Wien exponential UV suppression, and exact Stefan-Boltzmann `pi^2 / 15 * T^4` integral), and the
863-mode `FCC12` discrete blackbody thermal energy sum with UV cutoff and zero longitudinal photon modes. -/
theorem PlancksLaw_BoseEinstein_TwoTTPolarizations_WienUVCutoff_And_StefanBoltzmannT4 :
    (∀ (β ω : ℝ), 0 < β → 0 < ω →
      HasSum (fun n : ℕ => Real.exp (-β * ω * (n : ℝ))) (1 / (1 - Real.exp (-β * ω))) ∧
      HasSum (fun n : ℕ => (n : ℝ) * Real.exp (-β * ω * (n : ℝ)))
        (Real.exp (-β * ω) / (1 - Real.exp (-β * ω)) ^ 2) ∧
      1 < Z_bose β ω ∧
      nBose β ω = 1 / (Real.exp (β * ω) - 1) ∧
      2 * meanModeE β ω = 2 * ω / (Real.exp (β * ω) - 1) ∧
      F_bose β ω = (1 / β) * Real.log (1 - Real.exp (-β * ω)) ∧
      S_bose β ω = β * ω / (Real.exp (β * ω) - 1) - Real.log (1 - Real.exp (-β * ω)) ∧
      (∑' p : ℕ × ℕ, Real.exp (-β * (ω * ((p.1 : ℝ) + (p.2 : ℝ))))) = Z_bose β ω ^ 2) ∧
    ((∀ β ω : ℝ, 0 < β → 0 < ω →
        0 < uPlanck β ω ∧
        meanModeE β ω < 1 / β ∧
        uPlanck β ω < ω ^ 2 / (Real.pi ^ 2 * β)) ∧
      (∀ β : ℝ, 0 < β →
        Tendsto (fun ω => uPlanck β ω / (ω ^ 2 / (Real.pi ^ 2 * β))) (𝓝[>] 0) (𝓝 1) ∧
        (∀ ω : ℝ, 1 / β ≤ ω → uPlanck β ω ≤ (2 / Real.pi ^ 2) * (ω ^ 3 * Real.exp (-β * ω))) ∧
        Tendsto (fun ω => uPlanck β ω) atTop (𝓝 0) ∧
        (∫ ω in Set.Ioi (0 : ℝ), uPlanck β ω) = (Real.pi ^ 2 / 15) * (1 / β) ^ 4)) ∧
    (((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).card = 863 ∧
      omegaFCC_grid (0, 0, 0) = 0 ∧
      (∀ k : FCCBrillouin864, k ≠ (0, 0, 0) → 0 < omegaFCC_grid k) ∧
      (∀ β : ℝ, 0 < β → 0 < E_FCC12_thermal β ∧ E_FCC12_thermal β < 863 * (2 / β)) ∧
      (∀ β1 β2 : ℝ, 0 < β1 → β1 < β2 → E_FCC12_thermal β2 < E_FCC12_thermal β1)) :=
  ⟨BoseEinstein_SingleMode_And_TwoPol_Partition,
   Planck_Spectrum_RayleighJeans_Wien_And_StefanBoltzmann,
   FCC12_Discrete_Blackbody_Sum⟩

end Reached.PlancksLaw

#print axioms Reached.PlancksLaw.PlancksLaw_BoseEinstein_TwoTTPolarizations_WienUVCutoff_And_StefanBoltzmannT4
