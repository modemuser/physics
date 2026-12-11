import Mathlib
import Reached.GravitationalWaves
import Reached.SpecialRelativity
import Reached.NewtonAndRedshift
import Physics.SpaceTime.WebBoostAndDwell
import Reached.LightConeAndLocality
import Reached.QuantumMotionAndTunnelling
import Reached.DiscreteMaxwellFCC

/-!
# Speed of Gravity and the Geodesic Equation

**Records:** CRY-076, CRY-147, CRY-445
**Shows:**
- Proves the main results (const_of_hasDerivAt_zero, sin_slope_tendsto, cos_mul_tendsto_one, gw_minkDot_eq_sr_minkQuad, wavePhaseSpeed4_eq_one_of_null, norm3 grad and unit, SpeedOfGravity_EqualsSpeedOfLight_ContinuumAndFCC12, H_geo_derivs) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/GeodesicEquation] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the bottom-up.
**Rests on:** none (mathematics only)
-/

namespace Reached.GeodesicEquation

open Matrix BigOperators Filter Topology Set
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.WebBoostAndDwell
open Reached.LightConeAndLocality
open Reached.QuantumMotionAndTunnelling
open Reached.DiscreteMaxwellFCC
open Reached.Photon
open Reached.NewtonAndRedshift (lapseSchw E_grav E_grav_sq g_N)

/-! ## §0 Common Analytic Helpers -/

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ τ, HasDerivAt f 0 τ) (τ τ₀ : ℝ) :
    f τ = f τ₀ := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  rcases le_total τ₀ τ with hle | hle
  · exact constant_of_has_deriv_right_zero hcont.continuousOn
      (fun s _ => (hf s).hasDerivWithinAt) τ ⟨hle, le_rfl⟩
  · exact (constant_of_has_deriv_right_zero hcont.continuousOn
      (fun s _ => (hf s).hasDerivWithinAt) τ₀ ⟨hle, le_rfl⟩).symm

private lemma sin_slope_tendsto (a : ℝ) :
    Tendsto (fun ε : ℝ => Real.sin (ε * a) / ε) (𝓝[>] 0) (𝓝 a) := by
  have hid0 : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id 0
  have hd : HasDerivAt (fun ε : ℝ => Real.sin (ε * a)) a 0 := by
    simpa [zero_mul, Real.cos_zero] using (hid0.mul_const a).sin
  refine hd.tendsto_slope_zero_right.congr fun ε => ?_
  simp [div_eq_inv_mul]

private lemma cos_mul_tendsto_one (a : ℝ) :
    Tendsto (fun ε : ℝ => Real.cos (ε * a)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun ε : ℝ => Real.cos (ε * a)) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  simpa [zero_mul, Real.cos_zero] using
    (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds


/-! ## §1 Speed of Gravity Equals Speed of Light (`CRY-147`) -/

/-- Spatial `3`-wavevector norm `|k| = √(k₁^2 + k₂^2 + k₃^2)` from `k : Fin 4 → ℝ`. -/
noncomputable def spatialNorm3 (k : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2)

/-- Phase speed `|k₀| / |k|` of a `4`-wavevector `k : Fin 4 → ℝ`. -/
noncomputable def wavePhaseSpeed4 (k : Fin 4 → ℝ) : ℝ :=
  |k 0| / spatialNorm3 k

/-- Continuum electromagnetic phase speed `√(3 * fccLead2 kx ky kz) / √(kx^2 + ky^2 + kz^2)`. -/
noncomputable def c_EM_lead (kx ky kz : ℝ) : ℝ :=
  Real.sqrt (3 * fccLead2 kx ky kz) / Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2)

private lemma gw_minkDot_eq_sr_minkQuad (v : Fin 4 → ℝ) :
    GravitationalWaves.minkDot v v = SpecialRelativity.minkQuad v := by
  unfold GravitationalWaves.minkDot SpecialRelativity.minkQuad
  simp only [dotProduct, Matrix.mulVec, GravitationalWaves.eta4, SpecialRelativity.eta4,
    Matrix.diagonal_apply, Fin.sum_univ_four]
  simp

private lemma wavePhaseSpeed4_eq_one_of_null {k : Fin 4 → ℝ}
    (hnull : SpecialRelativity.minkQuad k = 0) (hk : k ≠ 0) :
    0 < k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 ∧ 0 < spatialNorm3 k ∧ wavePhaseSpeed4 k = 1 := by
  have hk0_eq : k 0 ^ 2 = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
    have hq : SpecialRelativity.minkQuad k = -(k 0 ^ 2) + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
      unfold SpecialRelativity.minkQuad SpecialRelativity.eta4
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    linarith
  have hs_pos : 0 < k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : k 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)])
    have h2 : k 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)])
    have h3 : k 3 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)])
    have h0 : k 0 = 0 := sq_eq_zero_iff.mp (by rw [hk0_eq, h1, h2, h3]; ring)
    exact hk (by ext i; fin_cases i <;> assumption)
  have hn_pos : 0 < spatialNorm3 k := Real.sqrt_pos.mpr hs_pos
  have habs : |k 0| = spatialNorm3 k := by
    unfold spatialNorm3; rw [← Real.sqrt_sq_eq_abs, hk0_eq]
  refine ⟨hs_pos, hn_pos, ?_⟩
  unfold wavePhaseSpeed4
  rw [habs, div_self hn_pos.ne']

private lemma norm3_grad_and_unit (k1 k2 k3 : ℝ) (hpos : 0 < k1 ^ 2 + k2 ^ 2 + k3 ^ 2) :
    let ω := Real.sqrt (k1 ^ 2 + k2 ^ 2 + k3 ^ 2)
    HasDerivAt (fun x => Real.sqrt (x ^ 2 + k2 ^ 2 + k3 ^ 2)) (k1 / ω) k1 ∧
    HasDerivAt (fun y => Real.sqrt (k1 ^ 2 + y ^ 2 + k3 ^ 2)) (k2 / ω) k2 ∧
    HasDerivAt (fun z => Real.sqrt (k1 ^ 2 + k2 ^ 2 + z ^ 2)) (k3 / ω) k3 ∧
    Real.sqrt ((k1 / ω) ^ 2 + (k2 / ω) ^ 2 + (k3 / ω) ^ 2) = 1 := by
  intro ω
  have hr_pos : 0 < ω := Real.sqrt_pos.mpr hpos
  have hdx : ∀ a b c : ℝ, 0 < a ^ 2 + b ^ 2 + c ^ 2 →
      HasDerivAt (fun u : ℝ => Real.sqrt (u ^ 2 + b ^ 2 + c ^ 2))
        (a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) a := fun a b c ha => by
    have hid : HasDerivAt (fun u : ℝ => u) 1 a := hasDerivAt_id a
    have harg := ((hid.fun_pow 2).add_const (b ^ 2)).add_const (c ^ 2)
    have hr := Real.sqrt_pos.mpr ha
    refine (harg.sqrt ha.ne').congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hr.ne']
  refine ⟨hdx k1 k2 k3 hpos, ?_, ?_, ?_⟩
  · have hdy := hdx k2 k1 k3 (by linarith)
    have hfun : (fun u : ℝ => Real.sqrt (u ^ 2 + k1 ^ 2 + k3 ^ 2)) =
        (fun y => Real.sqrt (k1 ^ 2 + y ^ 2 + k3 ^ 2)) := by funext y; congr 1; ring
    rw [hfun] at hdy
    refine hdy.congr_deriv ?_
    dsimp only [ω]; congr 2; ring
  · have hdz := hdx k3 k1 k2 (by linarith)
    have hfun : (fun u : ℝ => Real.sqrt (u ^ 2 + k1 ^ 2 + k2 ^ 2)) =
        (fun z => Real.sqrt (k1 ^ 2 + k2 ^ 2 + z ^ 2)) := by funext z; congr 1; ring
    rw [hfun] at hdz
    refine hdz.congr_deriv ?_
    dsimp only [ω]; congr 2; ring
  · have hsq : (k1 / ω) ^ 2 + (k2 / ω) ^ 2 + (k3 / ω) ^ 2 = 1 := by
      dsimp only [ω]
      rw [div_pow, div_pow, div_pow, Real.sq_sqrt hpos.le]
      field_simp [hpos.ne']
    rw [hsq, Real.sqrt_one]

/-- **Section Theorem 1 (`SpeedOfGravity_EqualsSpeedOfLight_ContinuumAndFCC12`, `CRY-147`):**
Continuum harmonic-gauge Einstein plane waves propagate at `c_GW = 1 = c_EM_lead`, invariant
under all `SO^+(1, 3)` transformations, and on `FCC12` both `2`-TT spin-2 `(S1)` channels and
`2`-TT photon modes share identical `fccLead2` / `fccDisp` dispersion and strict `1`-hop/tick
causal light cones (with high-`k` `fccQuart4` anisotropy disclosed). -/
theorem SpeedOfGravity_EqualsSpeedOfLight_ContinuumAndFCC12 :
    (GravitationalWaves.eta4 = SpecialRelativity.eta4 ∧
      ∀ v : Fin 4 → ℝ, GravitationalWaves.minkDot v v = SpecialRelativity.minkQuad v) ∧
    (∀ (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ), hᵀ = h →
      GravitationalWaves.harmonicGauge k (GravitationalWaves.traceRev h) →
      GravitationalWaves.einsteinPW k h = 0 → GravitationalWaves.traceRev h ≠ 0 → k ≠ 0 →
      GravitationalWaves.minkDot k k = 0 ∧ SpecialRelativity.minkQuad k = 0 ∧
      0 < spatialNorm3 k ∧ wavePhaseSpeed4 k = 1 ∧ c_EM_lead (k 1) (k 2) (k 3) = 1 ∧
      wavePhaseSpeed4 k / c_EM_lead (k 1) (k 2) (k 3) = 1 ∧
      (HasDerivAt (fun x => Real.sqrt (x ^ 2 + k 2 ^ 2 + k 3 ^ 2)) (k 1 / spatialNorm3 k) (k 1) ∧
       HasDerivAt (fun y => Real.sqrt (k 1 ^ 2 + y ^ 2 + k 3 ^ 2)) (k 2 / spatialNorm3 k) (k 2) ∧
       HasDerivAt (fun z => Real.sqrt (k 1 ^ 2 + k 2 ^ 2 + z ^ 2)) (k 3 / spatialNorm3 k) (k 3) ∧
       Real.sqrt ((k 1 / spatialNorm3 k) ^ 2 + (k 2 / spatialNorm3 k) ^ 2 + (k 3 / spatialNorm3 k) ^ 2) = 1) ∧
      ∀ M : Matrix (Fin 4) (Fin 4) ℝ, SpecialRelativity.IsSOPlus13 M →
        let k_EM : Fin 4 → ℝ := ![Real.sqrt (3 * fccLead2 (k 1) (k 2) (k 3)), k 1, k 2, k 3]
        SpecialRelativity.minkQuad (M *ᵥ k) = 0 ∧ SpecialRelativity.minkQuad (M *ᵥ k_EM) = 0 ∧
        wavePhaseSpeed4 (M *ᵥ k) = 1 ∧ wavePhaseSpeed4 (M *ᵥ k_EM) = 1) ∧
    ((∀ kx ky kz : ℝ, Real.sqrt (3 * fccLead2 kx ky kz) = Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2) ∧
        omegaFCC kx ky kz = Real.sqrt (3 * fccDisp kx ky kz) ∧
        ((kx ≠ 0 ∨ ky ≠ 0 ∨ kz ≠ 0) → c_EM_lead kx ky kz = 1)) ∧
      (∀ r : ℝ, fccPoly4 r 0 0 = fccLead2 r 0 0 + fccQuart4 r 0 0 ∧
        fccLead2 r 0 0 = r ^ 2 / 3 ∧
        (r ≠ 0 → fccQuart4 r 0 0 = -(r ^ 4) / 36 ∧ fccQuart4 r 0 0 ≠ 0)) ∧
      (∀ (hp hc : FCC12 → ℚ) (x : FCC12) (q : ℚ),
        (sym0Of (GravitationalWaves.tensorTTField hp hc x)).trace = 0 ∧
        GravitationalWaves.tensorTTField hp hc x 4 = 0 ∧
        curlA3Mat 0 0 q *ᵥ ttPol5 0 = q • ttPol5 1 ∧
        curlA3Mat 0 0 q *ᵥ ttPol5 1 = (-q) • ttPol5 0 ∧ curlA3Mat 0 0 q *ᵥ eLong5 = 0) ∧
      (∀ (k : ℚ) (δ src : Fin 2 → ℕ → FCC12 → ℚ) (T : ℕ) (x : FCC12),
        (∀ p t y, k * δ p t y = src p t y) →
        (∀ p t y, ufWeightedS1 (fccWeights k) k (δ p) t y = waveWeightedU (fccWeights k) k (src p) t y) ∧
        ((∀ p s y, ReachableWithin fccAdj T x y → δ p s y = 0) →
         (∀ p s y, ReachableWithin fccAdj T x y → src p s y = 0) →
         ∀ p : Fin 2, (∀ t ≤ T + 1, ufWeightedS1 (fccWeights k) k (δ p) t x = 0) ∧
           (∀ t ≤ T + 2, waveWeightedU (fccWeights k) k (src p) t x = 0))) ∧
      (∀ {M : Type} [AddCommMonoid M] (A0 : FCC12 → M →+ M) (A1 : FCC12 → FCC12 → M →+ M)
          (ψ₀ : FCC12 → M) (t : ℕ) (x : FCC12),
        (∀ y, ReachableWithin fccAdj t x y → ψ₀ y = 0) → (localStep fccAdj A0 A1)^[t] ψ₀ x = 0)) := by
  have hGW := GravitationalWaves.LinearizedEinstein_PlaneWave_GaugeInvariance_SpeedOne_And_TT2Count
  have hGW_fcc := GravitationalWaves.FCC12_S1_TwoTT_Spin2_WavePropagation
  have hPhot := Photon.FCC12_TTPhoton_Fock_Quantization
  have hSR := SpecialRelativity.Lorentz31D_SO13_Group_SharedLightCone_And_VelocityAddition
  have hLC := CleanCrystal_S1_And_Walk_Strict_LightCone_LiebRobinson.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  refine ⟨⟨rfl, gw_minkDot_eq_sr_minkQuad⟩, ?_, ⟨?_, ?_, ?_, ?_, hLC.2.2.2.2.1.2.2⟩⟩
  · intro k h hsym hharm hE0 htr_nz hk_nz
    have hk_null := (hGW.2.2.1 k h hsym hharm).2 hE0 htr_nz
    have hmq : SpecialRelativity.minkQuad k = 0 := by
      rw [← gw_minkDot_eq_sr_minkQuad]; exact hk_null.1
    obtain ⟨hs_pos, hn_pos, hcgw⟩ := wavePhaseSpeed4_eq_one_of_null hmq hk_nz
    have hcem : c_EM_lead (k 1) (k 2) (k 3) = 1 := by
      unfold c_EM_lead; rw [(hPhot.2.1 (k 1) (k 2) (k 3)).2.2, div_self (Real.sqrt_pos.mpr hs_pos).ne']
    refine ⟨hk_null.1, hmq, hn_pos, hcgw, hcem, by rw [hcgw, hcem, div_one],
      norm3_grad_and_unit (k 1) (k 2) (k 3) hs_pos, ?_⟩
    intro M hM k_EM
    obtain ⟨_, hM_inv⟩ := hSR.2.1.2.2.2.2 M hM
    obtain ⟨hM_eta, _, _⟩ := hM
    have injM : ∀ v : Fin 4 → ℝ, v ≠ 0 → M *ᵥ v ≠ 0 := fun v hv h0 => hv <| by
      calc v = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (SpecialRelativity.lorInv M * M) *ᵥ v := by rw [hM_inv.1]
        _ = SpecialRelativity.lorInv M *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hMk_null : SpecialRelativity.minkQuad (M *ᵥ k) = 0 := by
      rw [hSR.2.2.1.1 M hM_eta k, hmq]
    have hEM := hSR.2.2.1.2.1 M hM_eta (k 1) (k 2) (k 3)
    have hkEM_nz : k_EM ≠ 0 := fun h0 => by
      have h1 : k 1 = 0 := by simpa [k_EM] using congrFun h0 1
      have h2 : k 2 = 0 := by simpa [k_EM] using congrFun h0 2
      have h3 : k 3 = 0 := by simpa [k_EM] using congrFun h0 3
      rw [h1, h2, h3] at hs_pos; linarith
    exact ⟨hMk_null, hEM.2.1,
      (wavePhaseSpeed4_eq_one_of_null hMk_null (injM k hk_nz)).2.2,
      (wavePhaseSpeed4_eq_one_of_null hEM.2.1 (injM k_EM hkEM_nz)).2.2⟩
  · intro kx ky kz
    refine ⟨(hPhot.2.1 kx ky kz).2.2, rfl, fun hnz => ?_⟩
    have hs_pos : 0 < kx ^ 2 + ky ^ 2 + kz ^ 2 := by
      rcases hnz with h | h | h <;> nlinarith [sq_pos_iff.mpr h, sq_nonneg kx, sq_nonneg ky, sq_nonneg kz]
    have hr_pos : 0 < Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2) := Real.sqrt_pos.mpr hs_pos
    unfold c_EM_lead; rw [(hPhot.2.1 kx ky kz).2.2, div_self hr_pos.ne']
  · intro r
    refine ⟨rfl, by unfold fccLead2; ring, fun hr => ?_⟩
    have hq : fccQuart4 r 0 0 = -(r ^ 4) / 36 := by unfold fccQuart4; ring
    exact ⟨hq, by rw [hq]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hr)) (by norm_num)⟩
  · intro hp hc x q
    have htt := hGW_fcc.2.1 hp hc x q
    have hcurl := hPhot.1 q
    exact ⟨htt.1, htt.2.2.1, hcurl.1, hcurl.2.1, hcurl.2.2⟩
  · intro k δ src T x hsrc
    refine ⟨(hGW_fcc.1 k δ src hsrc).1, fun hδ hs p => ?_⟩
    exact hLC.2.2.2.2.1.2.1 k (δ p) (src p) T x (hδ p) (hs p)


/-! ## §2 The Geodesic Equation (`CRY-076`) -/

/-- Static diagonal `(1+1)`-metric dispersion Hamiltonian `H(x, p) = N(x) √(m^2 + (p / B(x))^2)`. -/
noncomputable def H_geo (N B : ℝ → ℝ) (m x p : ℝ) : ℝ :=
  N x * Real.sqrt (m ^ 2 + (p / B x) ^ 2)

/-- Momentum partial derivative `∂H_geo/∂p = N(x) (p / B(x)^2) / √(m^2 + (p / B(x))^2)`. -/
noncomputable def dH_geo_dp (N B : ℝ → ℝ) (m x p : ℝ) : ℝ :=
  N x * (p / B x ^ 2) / Real.sqrt (m ^ 2 + (p / B x) ^ 2)

/-- Spatial partial derivative `∂H_geo/∂x = N'(x) √(...) - N(x) (p^2 B'(x) / B^3) / √(...)`. -/
noncomputable def dH_geo_dx (N B N' B' : ℝ → ℝ) (m x p : ℝ) : ℝ :=
  N' x * Real.sqrt (m ^ 2 + (p / B x) ^ 2) -
    N x * (p ^ 2 * B' x / B x ^ 3) / Real.sqrt (m ^ 2 + (p / B x) ^ 2)

/-- Christoffel symbols `Γ^0_{01} = N'/N`, `Γ^1_{00} = N N'/B^2`, `Γ^1_{11} = B'/B`. -/
noncomputable def Gamma0_01 (N N' : ℝ → ℝ) (x : ℝ) : ℝ := N' x / N x
noncomputable def Gamma1_00 (N N' B : ℝ → ℝ) (x : ℝ) : ℝ := N x * N' x / B x ^ 2
noncomputable def Gamma1_11 (B B' : ℝ → ℝ) (x : ℝ) : ℝ := B' x / B x

/-- Static Killing energy `E_K = N(x)^2 t'` and metric norm `g_{μν} u^μ u^ν`. -/
def E_killing (N : ℝ → ℝ) (x t' : ℝ → ℝ) (τ : ℝ) : ℝ := N (x τ) ^ 2 * t' τ
def metricNorm2 (N B : ℝ → ℝ) (x t' x' : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -(N (x τ) ^ 2) * (t' τ) ^ 2 + B (x τ) ^ 2 * (x' τ) ^ 2

/-- Schwarzschild lapse derivative, radial metric `B_schw = 1 / lapseSchw`, and `B_schw'`. -/
noncomputable def lapseSchw' (r_s r : ℝ) : ℝ := r_s / (2 * r ^ 2 * lapseSchw r_s r)
noncomputable def B_schw (r_s r : ℝ) : ℝ := 1 / lapseSchw r_s r
noncomputable def B_schw' (r_s r : ℝ) : ℝ := -lapseSchw' r_s r / lapseSchw r_s r ^ 2

private lemma H_geo_derivs {N B N' B' : ℝ → ℝ} {m x0 p0 : ℝ}
    (hN : HasDerivAt N (N' x0) x0) (hB : HasDerivAt B (B' x0) x0)
    (hB0 : B x0 ≠ 0) (hsq : 0 < m ^ 2 + (p0 / B x0) ^ 2) :
    HasDerivAt (fun q => H_geo N B m x0 q) (dH_geo_dp N B m x0 p0) p0 ∧
    HasDerivAt (fun u => H_geo N B m u p0) (dH_geo_dx N B N' B' m x0 p0) x0 := by
  have hs_pos : 0 < Real.sqrt (m ^ 2 + (p0 / B x0) ^ 2) := Real.sqrt_pos.mpr hsq
  have hp : HasDerivAt (fun q => H_geo N B m x0 q) (dH_geo_dp N B m x0 p0) p0 := by
    have hid : HasDerivAt (fun q : ℝ => q) 1 p0 := hasDerivAt_id p0
    have hqB := hid.div_const (B x0)
    have harg := (hqB.fun_pow 2).const_add (m ^ 2)
    have hmul := (harg.sqrt hsq.ne').const_mul (N x0)
    have hfun : (fun q => N x0 * Real.sqrt (m ^ 2 + (q / B x0) ^ 2)) =
        (fun q => H_geo N B m x0 q) := rfl
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, dH_geo_dp]
    field_simp [hB0, hs_pos.ne']
  have hx : HasDerivAt (fun u => H_geo N B m u p0) (dH_geo_dx N B N' B' m x0 p0) x0 := by
    have hpB := (hasDerivAt_const x0 p0).fun_div hB hB0
    have harg := (hpB.fun_pow 2).const_add (m ^ 2)
    have hmul := hN.fun_mul (harg.sqrt hsq.ne')
    have hfun : (fun u => N u * Real.sqrt (m ^ 2 + (p0 / B u) ^ 2)) =
        (fun u => H_geo N B m u p0) := rfl
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, dH_geo_dx]
    field_simp [hB0, hs_pos.ne']; try ring
  exact ⟨hp, hx⟩

private lemma geodesic_conserved_laws {N B N' B' t' t'' x x' x'' : ℝ → ℝ}
    (hN : ∀ τ, N (x τ) ≠ 0 ∧ HasDerivAt N (N' (x τ)) (x τ))
    (hB : ∀ τ, B (x τ) ≠ 0 ∧ HasDerivAt B (B' (x τ)) (x τ))
    (hder : ∀ τ, HasDerivAt t' (t'' τ) τ ∧ HasDerivAt x (x' τ) τ ∧ HasDerivAt x' (x'' τ) τ)
    (hgeo_t : ∀ τ, t'' τ + 2 * Gamma0_01 N N' (x τ) * t' τ * x' τ = 0)
    (hgeo_x : ∀ τ, x'' τ + Gamma1_00 N N' B (x τ) * t' τ ^ 2 +
      Gamma1_11 B B' (x τ) * x' τ ^ 2 = 0) :
    ∀ τ, HasDerivAt (E_killing N x t') 0 τ ∧ E_killing N x t' τ = E_killing N x t' 0 ∧
      HasDerivAt (metricNorm2 N B x t' x') 0 τ ∧ metricNorm2 N B x t' x' τ = metricNorm2 N B x t' x' 0 := by
  have hEK_d : ∀ τ, HasDerivAt (E_killing N x t') 0 τ := fun τ => by
    obtain ⟨hN0, hNd⟩ := hN τ; obtain ⟨ht', hx, _⟩ := hder τ
    have hE := (((hNd.comp τ hx).fun_pow 2).fun_mul ht').congr_of_eventuallyEq
      (show E_killing N x t' =ᶠ[𝓝 τ] _ from Filter.Eventually.of_forall fun _ => rfl)
    refine hE.congr_deriv ?_
    have hgt := hgeo_t τ; unfold Gamma0_01 at hgt
    have ht'' : t'' τ = -(2 * (N' (x τ) / N (x τ)) * t' τ * x' τ) := by linarith
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ht'']
    field_simp [hN0]; try ring
  have hM_d : ∀ τ, HasDerivAt (metricNorm2 N B x t' x') 0 τ := fun τ => by
    obtain ⟨hN0, hNd⟩ := hN τ; obtain ⟨hB0, hBd⟩ := hB τ; obtain ⟨ht', hx, hx'⟩ := hder τ
    have hnorm := (((((hNd.comp τ hx).fun_pow 2).const_mul (-1 : ℝ)).fun_mul (ht'.fun_pow 2)).fun_add
      (((hBd.comp τ hx).fun_pow 2).fun_mul (hx'.fun_pow 2))).congr_of_eventuallyEq
      (show metricNorm2 N B x t' x' =ᶠ[𝓝 τ] _ from
        Filter.Eventually.of_forall fun s => by dsimp only [metricNorm2, Function.comp_apply]; ring)
    refine hnorm.congr_deriv ?_
    have hgt := hgeo_t τ; have hgx := hgeo_x τ
    unfold Gamma0_01 at hgt; unfold Gamma1_00 Gamma1_11 at hgx
    have ht'' : t'' τ = -(2 * (N' (x τ) / N (x τ)) * t' τ * x' τ) := by linarith
    have hx'' : x'' τ = -(N (x τ) * N' (x τ) / B (x τ) ^ 2 * t' τ ^ 2) -
        B' (x τ) / B (x τ) * x' τ ^ 2 := by linarith
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ht'', hx'']
    field_simp [hN0, hB0]; ring
  intro τ
  exact ⟨hEK_d τ, const_of_hasDerivAt_zero hEK_d τ 0, hM_d τ, const_of_hasDerivAt_zero hM_d τ 0⟩

private lemma hamiltonian_to_geodesic {N B N' B' t' t'' x x' x'' p p' : ℝ → ℝ} {m α : ℝ}
    (hα : 0 < α)
    (hN : ∀ τ, 0 < N (x τ) ∧ HasDerivAt N (N' (x τ)) (x τ))
    (hB : ∀ τ, 0 < B (x τ) ∧ HasDerivAt B (B' (x τ)) (x τ))
    (hder : ∀ τ, HasDerivAt t' (t'' τ) τ ∧ HasDerivAt x (x' τ) τ ∧
      HasDerivAt x' (x'' τ) τ ∧ HasDerivAt p (p' τ) τ)
    (hsq : ∀ τ, 0 < m ^ 2 + (p τ / B (x τ)) ^ 2)
    (ht_eq : ∀ τ, t' τ = H_geo N B m (x τ) (p τ) / (α * N (x τ) ^ 2))
    (hx_eq : ∀ τ, x' τ = dH_geo_dp N B m (x τ) (p τ) * t' τ)
    (hp_eq : ∀ τ, p' τ = -dH_geo_dx N B N' B' m (x τ) (p τ) * t' τ) :
    ∀ τ, t'' τ + 2 * Gamma0_01 N N' (x τ) * t' τ * x' τ = 0 ∧
      x'' τ + Gamma1_00 N N' B (x τ) * t' τ ^ 2 + Gamma1_11 B B' (x τ) * x' τ ^ 2 = 0 ∧
      metricNorm2 N B x t' x' τ = -(m / α) ^ 2 ∧ 0 < t' τ := by
  have hx_simp : ∀ τ, x' τ = p τ / (α * B (x τ) ^ 2) := fun τ => by
    have hs_pos := Real.sqrt_pos.mpr (hsq τ)
    rw [hx_eq τ, ht_eq τ]; unfold dH_geo_dp H_geo
    set S := Real.sqrt (m ^ 2 + (p τ / B (x τ)) ^ 2)
    have hS : S ≠ 0 := hs_pos.ne'
    field_simp [(hN τ).1.ne', (hB τ).1.ne', hα.ne', hS]
  have hH_zero : ∀ τ, HasDerivAt (fun s => H_geo N B m (x s) (p s)) 0 τ := fun τ => by
    have hB0 := (hB τ).1.ne'; have hs_pos := Real.sqrt_pos.mpr (hsq τ)
    obtain ⟨_, hx, _, hp⟩ := hder τ
    have hpB := hp.fun_div ((hB τ).2.comp τ hx) hB0
    have hH := (((hN τ).2.comp τ hx).fun_mul
      (((hpB.fun_pow 2).const_add (m ^ 2)).sqrt (hsq τ).ne')).congr_of_eventuallyEq
      (show (fun s => H_geo N B m (x s) (p s)) =ᶠ[𝓝 τ] _ from Filter.Eventually.of_forall fun _ => rfl)
    refine hH.congr_deriv ?_
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hx_eq τ, hp_eq τ]
    unfold dH_geo_dx dH_geo_dp
    set S := Real.sqrt (m ^ 2 + (p τ / B (x τ)) ^ 2)
    have hS : S ≠ 0 := hs_pos.ne'
    field_simp [hB0, hS]; try ring
  intro τ
  have hN0 := (hN τ).1.ne'; have hB0 := (hB τ).1.ne'
  have hs_pos := Real.sqrt_pos.mpr (hsq τ)
  obtain ⟨ht', hx, hx', hp⟩ := hder τ
  have haN2 := (((hN τ).2.comp τ hx).fun_pow 2).const_mul α
  have ht'_comp := ((hH_zero τ).fun_div haN2
    (mul_ne_zero hα.ne' (pow_ne_zero 2 hN0))).congr_of_eventuallyEq
    (show t' =ᶠ[𝓝 τ] _ from Filter.Eventually.of_forall fun s => by
      dsimp only [Function.comp_apply]; exact ht_eq s)
  have ht''_eq := (ht'.deriv).symm.trans ht'_comp.deriv
  have hgeo_t : t'' τ + 2 * Gamma0_01 N N' (x τ) * t' τ * x' τ = 0 := by
    rw [ht''_eq, ht_eq τ]; unfold Gamma0_01
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hN0, hα.ne']; try ring
  have haB2 := (((hB τ).2.comp τ hx).fun_pow 2).const_mul α
  have hx'_comp := (hp.fun_div haB2
    (mul_ne_zero hα.ne' (pow_ne_zero 2 hB0))).congr_of_eventuallyEq
    (show x' =ᶠ[𝓝 τ] _ from Filter.Eventually.of_forall fun s => by
      dsimp only [Function.comp_apply]; exact hx_simp s)
  have hx''_eq := (hx'.deriv).symm.trans hx'_comp.deriv
  have hsq_val : Real.sqrt (m ^ 2 + (p τ / B (x τ)) ^ 2) = α * N (x τ) * t' τ := by
    have ht := ht_eq τ; unfold H_geo at ht; rw [ht]; field_simp [hN0, hα.ne']
  have hp_val : p τ = α * B (x τ) ^ 2 * x' τ := by
    rw [hx_simp τ]; field_simp [hB0, hα.ne']
  have ht_pos : 0 < t' τ := by
    rw [ht_eq τ]; unfold H_geo
    exact div_pos (mul_pos (hN τ).1 hs_pos) (mul_pos hα (sq_pos_of_pos (hN τ).1))
  have hgeo_x : x'' τ + Gamma1_00 N N' B (x τ) * t' τ ^ 2 + Gamma1_11 B B' (x τ) * x' τ ^ 2 = 0 := by
    rw [hx''_eq, hp_eq τ]; unfold dH_geo_dx Gamma1_00 Gamma1_11; rw [hsq_val, hp_val]
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hN0, hB0, hα.ne', ht_pos.ne']; try ring
  have hnorm : metricNorm2 N B x t' x' τ = -(m / α) ^ 2 := by
    unfold metricNorm2; rw [ht_eq τ, hx_simp τ]; unfold H_geo
    have hsq2 : Real.sqrt (m ^ 2 + (p τ / B (x τ)) ^ 2) ^ 2 = m ^ 2 + (p τ / B (x τ)) ^ 2 :=
      Real.sq_sqrt (hsq τ).le
    calc -(N (x τ) ^ 2) * (N (x τ) * Real.sqrt (m ^ 2 + (p τ / B (x τ)) ^ 2) / (α * N (x τ) ^ 2)) ^ 2 +
          B (x τ) ^ 2 * (p τ / (α * B (x τ) ^ 2)) ^ 2
        = -(Real.sqrt (m ^ 2 + (p τ / B (x τ)) ^ 2) ^ 2) / α ^ 2 + (p τ / B (x τ)) ^ 2 / α ^ 2 := by
            field_simp [hN0, hB0, hα.ne']
      _ = -(m / α) ^ 2 := by rw [hsq2]; field_simp [hα.ne']; try ring
  exact ⟨hgeo_t, hgeo_x, hnorm, ht_pos⟩

private lemma geodesic_to_hamiltonian {N B N' B' t' t'' x x' x'' : ℝ → ℝ} {m α : ℝ}
    (hα : 0 < α)
    (hN : ∀ τ, 0 < N (x τ) ∧ HasDerivAt N (N' (x τ)) (x τ))
    (hB : ∀ τ, 0 < B (x τ) ∧ HasDerivAt B (B' (x τ)) (x τ))
    (hder : ∀ τ, HasDerivAt t' (t'' τ) τ ∧ HasDerivAt x (x' τ) τ ∧ HasDerivAt x' (x'' τ) τ)
    (ht_pos : ∀ τ, 0 < t' τ)
    (hnorm : ∀ τ, metricNorm2 N B x t' x' τ = -(m / α) ^ 2)
    (hgeo_x : ∀ τ, x'' τ + Gamma1_00 N N' B (x τ) * t' τ ^ 2 +
      Gamma1_11 B B' (x τ) * x' τ ^ 2 = 0) :
    let p : ℝ → ℝ := fun τ => α * B (x τ) ^ 2 * x' τ
    let p' : ℝ → ℝ := fun τ => -α * N (x τ) * N' (x τ) * t' τ ^ 2 + α * B (x τ) * B' (x τ) * x' τ ^ 2
    ∀ τ, HasDerivAt p (p' τ) τ ∧ 0 < m ^ 2 + (p τ / B (x τ)) ^ 2 ∧
      t' τ = H_geo N B m (x τ) (p τ) / (α * N (x τ) ^ 2) ∧
      x' τ = dH_geo_dp N B m (x τ) (p τ) * t' τ ∧
      p' τ = -dH_geo_dx N B N' B' m (x τ) (p τ) * t' τ := by
  intro p p' τ
  have hN0 := (hN τ).1.ne'; have hB0 := (hB τ).1.ne'
  obtain ⟨_, hx, hx'⟩ := hder τ
  have hp_der : HasDerivAt p (p' τ) τ := by
    have hB2x' := (((((hB τ).2.comp τ hx).fun_pow 2).const_mul α).fun_mul hx').congr_of_eventuallyEq
      (show p =ᶠ[𝓝 τ] _ from Filter.Eventually.of_forall fun _ => rfl)
    refine hB2x'.congr_deriv ?_
    have hgx := hgeo_x τ; unfold Gamma1_00 Gamma1_11 at hgx
    have hx'' : x'' τ = -(N (x τ) * N' (x τ) / B (x τ) ^ 2 * t' τ ^ 2) -
        B' (x τ) / B (x τ) * x' τ ^ 2 := by linarith
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hx'', p']
    field_simp [hB0]; try ring
  have harg_eq : m ^ 2 + (p τ / B (x τ)) ^ 2 = (α * N (x τ) * t' τ) ^ 2 := by
    have hn := hnorm τ; unfold metricNorm2 at hn
    have hpB : p τ / B (x τ) = α * B (x τ) * x' τ := by
      dsimp only [p]; field_simp [hB0]
    rw [hpB]
    calc m ^ 2 + (α * B (x τ) * x' τ) ^ 2
        = m ^ 2 + α ^ 2 * (B (x τ) ^ 2 * x' τ ^ 2) := by ring
      _ = m ^ 2 + α ^ 2 * (N (x τ) ^ 2 * t' τ ^ 2 - (m / α) ^ 2) := by
            rw [show B (x τ) ^ 2 * x' τ ^ 2 = N (x τ) ^ 2 * t' τ ^ 2 - (m / α) ^ 2 by linarith]
      _ = (α * N (x τ) * t' τ) ^ 2 := by field_simp [hα.ne']; ring
  have haNt_pos : 0 < α * N (x τ) * t' τ := mul_pos (mul_pos hα (hN τ).1) (ht_pos τ)
  have hsq_pos : 0 < m ^ 2 + (p τ / B (x τ)) ^ 2 := by rw [harg_eq]; exact sq_pos_of_pos haNt_pos
  have hrt_eq : Real.sqrt (m ^ 2 + (p τ / B (x τ)) ^ 2) = α * N (x τ) * t' τ := by
    rw [harg_eq, Real.sqrt_sq haNt_pos.le]
  refine ⟨hp_der, hsq_pos, ?_, ?_, ?_⟩
  · unfold H_geo; rw [hrt_eq]; field_simp [hN0, hα.ne']
  · unfold dH_geo_dp; rw [hrt_eq]; dsimp only [p]; field_simp [hN0, hB0, hα.ne', (ht_pos τ).ne']
  · unfold dH_geo_dx; rw [hrt_eq]; dsimp only [p, p']; field_simp [hN0, hB0, hα.ne', (ht_pos τ).ne']; try ring

private lemma schw_derivs_and_christoffels {r_s r : ℝ} (hrs : 0 ≤ r_s) (hrrs : r_s < r) :
    0 < r ∧ 0 < 1 - r_s / r ∧ 0 < lapseSchw r_s r ∧ 0 < B_schw r_s r ∧
    HasDerivAt (lapseSchw r_s) (lapseSchw' r_s r) r ∧
    HasDerivAt (B_schw r_s) (B_schw' r_s r) r ∧
    Gamma0_01 (lapseSchw r_s) (lapseSchw' r_s) r = r_s / (2 * r ^ 2 * (1 - r_s / r)) ∧
    Gamma1_00 (lapseSchw r_s) (lapseSchw' r_s) (B_schw r_s) r = (1 - r_s / r) * (r_s / (2 * r ^ 2)) ∧
    Gamma1_11 (B_schw r_s) (B_schw' r_s) r = -(r_s / (2 * r ^ 2 * (1 - r_s / r))) := by
  have hr_pos : 0 < r := by linarith
  have hrad_pos : 0 < 1 - r_s / r := by have : r_s / r < 1 := (div_lt_one hr_pos).mpr hrrs; linarith
  have hN_pos : 0 < lapseSchw r_s r := Real.sqrt_pos.mpr hrad_pos
  have hB_pos : 0 < B_schw r_s r := by unfold B_schw; positivity
  have hid : HasDerivAt (fun u : ℝ => u) 1 r := hasDerivAt_id r
  have hdiv : HasDerivAt (fun u : ℝ => 1 - r_s / u) (r_s / r ^ 2) r := by
    refine ((hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_const r r_s).fun_div hid hr_pos.ne')).congr_deriv ?_
    ring
  have hN_der : HasDerivAt (lapseSchw r_s) (lapseSchw' r_s r) r := by
    have hs := hdiv.sqrt hrad_pos.ne'
    have hfun : (fun u => Real.sqrt (1 - r_s / u)) = lapseSchw r_s := rfl
    rw [hfun] at hs
    refine hs.congr_deriv ?_; unfold lapseSchw' lapseSchw; ring
  have hB_der : HasDerivAt (B_schw r_s) (B_schw' r_s r) r := by
    have hd := (hasDerivAt_const r (1 : ℝ)).fun_div hN_der hN_pos.ne'
    have hfun : (fun u => 1 / lapseSchw r_s u) = B_schw r_s := rfl
    rw [hfun] at hd
    refine hd.congr_deriv ?_; unfold B_schw'; ring
  have hN2 : lapseSchw r_s r ^ 2 = 1 - r_s / r := Real.sq_sqrt hrad_pos.le
  have hG10_step : Gamma1_00 (lapseSchw r_s) (lapseSchw' r_s) (B_schw r_s) r =
      lapseSchw r_s r ^ 2 * (r_s / (2 * r ^ 2)) := by
    unfold Gamma1_00 lapseSchw' B_schw
    field_simp [hN_pos.ne', hr_pos.ne']
  have hG11_step : Gamma1_11 (B_schw r_s) (B_schw' r_s) r =
      -(r_s / (2 * r ^ 2 * lapseSchw r_s r ^ 2)) := by
    unfold Gamma1_11 B_schw B_schw' lapseSchw'
    field_simp [hN_pos.ne', hr_pos.ne']
  refine ⟨hr_pos, hrad_pos, hN_pos, hB_pos, hN_der, hB_der, ?_, ?_, ?_⟩
  · unfold Gamma0_01 lapseSchw'
    rw [div_div, show 2 * r ^ 2 * lapseSchw r_s r * lapseSchw r_s r = 2 * r ^ 2 * lapseSchw r_s r ^ 2 by ring, hN2]
  · rw [hG10_step, hN2]
  · rw [hG11_step, hN2]

/-- **Section Theorem 2 (`GeodesicEquation_StaticMetric_Hamiltonian_Christoffel_And_NullRays`, `CRY-076`):**
Static-metric dispersion `H_geo` (extending `NewtonAndRedshift.E_grav`, `SpecialRelativity.E_rel`,
and `DwellFlip_8D` `Hsin_8d` continuum scaling), exact `HasDerivAt` equivalence between Hamilton's
equations and the geodesic ODEs for timelike (`-1`) and null (`0`) trajectories, strict WEP mass
independence, Killing energy & norm conservation, and exact Schwarzschild radial free fall
`r'' = -G M / r^2` plus null radial coordinate speed `1 - r_s / r`. -/
theorem GeodesicEquation_StaticMetric_Hamiltonian_Christoffel_And_NullRays :
    ((∀ m phi x p : ℝ, 0 ≤ m → 0 < 1 + 2 * phi →
        H_geo (fun _ => Real.sqrt (1 + 2 * phi)) (fun _ => 1) m x 0 = E_grav m phi 0 ∧
        H_geo (fun _ => 1) (fun _ => 1) m x p = E_grav m 0 p ∧
        H_geo (fun _ => 1) (fun _ => 1) m x p = SpecialRelativity.E_rel m 1 ![p, 0, 0] ∧
        H_geo (fun _ => Real.sqrt (1 + 2 * phi)) (fun _ => 1) m x p ^ 2 =
          E_grav_sq m phi p + 2 * phi * p ^ 2) ∧
      (∀ (N B N' B' : ℝ → ℝ) (m x0 p0 : ℝ),
        HasDerivAt N (N' x0) x0 → HasDerivAt B (B' x0) x0 → B x0 ≠ 0 → 0 < m ^ 2 + (p0 / B x0) ^ 2 →
        HasDerivAt (fun q => H_geo N B m x0 q) (dH_geo_dp N B m x0 p0) p0 ∧
        HasDerivAt (fun u => H_geo N B m u p0) (dH_geo_dx N B N' B' m x0 p0) x0) ∧
      (∀ N0 B0 m p : ℝ, 0 < N0 → N0 ≤ 1 → 1 ≤ B0 →
        let θm := Real.arccos N0; let θs := Real.arccos (N0 / B0)
        (∀ ε : ℝ, Hsin_8d (ε * p) (ε * m) θs θm ^ 2 =
          (((Real.cos θs * Real.sin (ε * p)) ^ 2 +
            (Real.cos θm * Real.cos (ε * p) * Real.sin (ε * m)) ^ 2 : ℝ) : ℂ) • 1) ∧
        Tendsto (fun ε : ℝ => ((Real.cos θs * Real.sin (ε * p)) ^ 2 +
            (Real.cos θm * Real.cos (ε * p) * Real.sin (ε * m)) ^ 2) / ε ^ 2)
          (𝓝[>] 0) (𝓝 (H_geo (fun _ => N0) (fun _ => B0) m 0 p ^ 2)))) ∧
    ((∀ (N B N' B' t' t'' x x' x'' p p' : ℝ → ℝ) (m α : ℝ), 0 < α →
        (∀ τ, 0 < N (x τ) ∧ HasDerivAt N (N' (x τ)) (x τ)) →
        (∀ τ, 0 < B (x τ) ∧ HasDerivAt B (B' (x τ)) (x τ)) →
        (∀ τ, HasDerivAt t' (t'' τ) τ ∧ HasDerivAt x (x' τ) τ ∧
          HasDerivAt x' (x'' τ) τ ∧ HasDerivAt p (p' τ) τ) →
        (∀ τ, 0 < m ^ 2 + (p τ / B (x τ)) ^ 2) →
        (∀ τ, t' τ = H_geo N B m (x τ) (p τ) / (α * N (x τ) ^ 2)) →
        (∀ τ, x' τ = dH_geo_dp N B m (x τ) (p τ) * t' τ) →
        (∀ τ, p' τ = -dH_geo_dx N B N' B' m (x τ) (p τ) * t' τ) →
        ∀ τ, t'' τ + 2 * Gamma0_01 N N' (x τ) * t' τ * x' τ = 0 ∧
          x'' τ + Gamma1_00 N N' B (x τ) * t' τ ^ 2 + Gamma1_11 B B' (x τ) * x' τ ^ 2 = 0 ∧
          HasDerivAt (E_killing N x t') 0 τ ∧ E_killing N x t' τ = E_killing N x t' 0 ∧
          HasDerivAt (metricNorm2 N B x t' x') 0 τ ∧ metricNorm2 N B x t' x' τ = -(m / α) ^ 2 ∧ 0 < t' τ) ∧
      (∀ (N B N' B' t' t'' x x' x'' : ℝ → ℝ) (m α : ℝ), 0 < α →
        (∀ τ, 0 < N (x τ) ∧ HasDerivAt N (N' (x τ)) (x τ)) →
        (∀ τ, 0 < B (x τ) ∧ HasDerivAt B (B' (x τ)) (x τ)) →
        (∀ τ, HasDerivAt t' (t'' τ) τ ∧ HasDerivAt x (x' τ) τ ∧ HasDerivAt x' (x'' τ) τ) →
        (∀ τ, 0 < t' τ) → (∀ τ, metricNorm2 N B x t' x' τ = -(m / α) ^ 2) →
        (∀ τ, t'' τ + 2 * Gamma0_01 N N' (x τ) * t' τ * x' τ = 0) →
        (∀ τ, x'' τ + Gamma1_00 N N' B (x τ) * t' τ ^ 2 + Gamma1_11 B B' (x τ) * x' τ ^ 2 = 0) →
        let p : ℝ → ℝ := fun τ => α * B (x τ) ^ 2 * x' τ
        let p' : ℝ → ℝ := fun τ => -α * N (x τ) * N' (x τ) * t' τ ^ 2 + α * B (x τ) * B' (x τ) * x' τ ^ 2
        ∀ τ, HasDerivAt p (p' τ) τ ∧ 0 < m ^ 2 + (p τ / B (x τ)) ^ 2 ∧
          t' τ = H_geo N B m (x τ) (p τ) / (α * N (x τ) ^ 2) ∧
          x' τ = dH_geo_dp N B m (x τ) (p τ) * t' τ ∧
          p' τ = -dH_geo_dx N B N' B' m (x τ) (p τ) * t' τ)) ∧
    (∀ (N B N' B' : ℝ → ℝ) (m₁ m₂ x0 u0 v0 : ℝ),
      0 < m₁ → 0 < m₂ → 0 < N x0 → 0 < B x0 → HasDerivAt N (N' x0) x0 →
      -(N x0 ^ 2) * u0 ^ 2 + B x0 ^ 2 * v0 ^ 2 = -1 → 0 < u0 →
      (H_geo N B m₁ x0 (m₁ * B x0 ^ 2 * v0) / (m₁ * N x0 ^ 2) =
       H_geo N B m₂ x0 (m₂ * B x0 ^ 2 * v0) / (m₂ * N x0 ^ 2)) ∧
      HasDerivAt (fun q => dH_geo_dp N B m₁ x0 q) (N x0 / (m₁ * B x0 ^ 2)) 0 ∧
      -(N x0 / (m₁ * B x0 ^ 2)) * dH_geo_dx N B N' B' m₁ x0 0 = -Gamma1_00 N N' B x0) ∧
    (∀ (r_s G M : ℝ) (t' t'' r r' r'' : ℝ → ℝ),
      0 < G → 0 < M → r_s = 2 * G * M → (∀ τ, r_s < r τ) →
      (∀ τ, HasDerivAt t' (t'' τ) τ ∧ HasDerivAt r (r' τ) τ ∧ HasDerivAt r' (r'' τ) τ) →
      (∀ τ, r'' τ + Gamma1_00 (lapseSchw r_s) (lapseSchw' r_s) (B_schw r_s) (r τ) * t' τ ^ 2 +
        Gamma1_11 (B_schw r_s) (B_schw' r_s) (r τ) * r' τ ^ 2 = 0) →
      (∀ τ, HasDerivAt (lapseSchw r_s) (lapseSchw' r_s (r τ)) (r τ) ∧
        HasDerivAt (B_schw r_s) (B_schw' r_s (r τ)) (r τ) ∧
        Gamma1_00 (lapseSchw r_s) (lapseSchw' r_s) (B_schw r_s) (r τ) = (1 - r_s / r τ) * (r_s / (2 * r τ ^ 2))) ∧
      ((∀ τ, metricNorm2 (lapseSchw r_s) (B_schw r_s) r t' r' τ = -1) →
        ∀ τ, r'' τ = -(G * M / r τ ^ 2) ∧ r'' τ = -g_N G M (r τ)) ∧
      ((∀ τ, metricNorm2 (lapseSchw r_s) (B_schw r_s) r t' r' τ = 0 ∧ 0 < t' τ) →
        ∀ τ, r'' τ = 0 ∧ |r' τ / t' τ| = lapseSchw r_s (r τ) / B_schw r_s (r τ) ∧
          lapseSchw r_s (r τ) / B_schw r_s (r τ) = 1 - r_s / r τ)) := by
  have hDF := DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation
  refine ⟨⟨?_, fun N B N' B' m x0 p0 hN hB hB0 hsq => H_geo_derivs hN hB hB0 hsq, ?_⟩,
    ⟨?_, fun N B N' B' t' t'' x x' x'' m α hα hN hB hder ht_pos hnorm _ =>
      geodesic_to_hamiltonian hα hN hB hder ht_pos hnorm⟩, ?_, ?_⟩
  · intro m phi x p hm hphi
    have h1 : H_geo (fun _ => Real.sqrt (1 + 2 * phi)) (fun _ => 1) m x 0 = E_grav m phi 0 := by
      unfold H_geo E_grav
      rw [zero_div, zero_pow (by norm_num : 2 ≠ 0), add_zero, add_zero,
        Real.sqrt_sq hm, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm, mul_comm]
    have h4 : H_geo (fun _ => Real.sqrt (1 + 2 * phi)) (fun _ => 1) m x p ^ 2 =
        E_grav_sq m phi p + 2 * phi * p ^ 2 := by
      unfold H_geo E_grav_sq
      rw [div_one, mul_pow, Real.sq_sqrt hphi.le, Real.sq_sqrt (by positivity)]; ring
    exact ⟨h1, by unfold H_geo E_grav; simp, by unfold H_geo SpecialRelativity.E_rel; simp, h4⟩
  · intro N0 B0 m p hN0 hN1 hB1 θm θs
    have hcm : Real.cos θm = N0 := Real.cos_arccos (by linarith) hN1
    have hcs : Real.cos θs = N0 / B0 :=
      Real.cos_arccos (by have := div_pos hN0 (by linarith : 0 < B0); linarith)
        ((div_le_one (by linarith : 0 < B0)).mpr (by linarith))
    refine ⟨fun ε => (hDF.2 (ε * p) (ε * m) θs θm).2.2.2.1, ?_⟩
    have hsum := (((sin_slope_tendsto p).const_mul (Real.cos θs)).pow 2).add
      ((((cos_mul_tendsto_one p).const_mul (Real.cos θm)).mul (sin_slope_tendsto m)).pow 2)
    have hlim_eq : (Real.cos θs * p) ^ 2 + (Real.cos θm * 1 * m) ^ 2 =
        H_geo (fun _ => N0) (fun _ => B0) m 0 p ^ 2 := by
      rw [hcm, hcs]; unfold H_geo; dsimp only
      have hrhs : (N0 * Real.sqrt (m ^ 2 + (p / B0) ^ 2)) ^ 2 = N0 ^ 2 * (m ^ 2 + (p / B0) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hrhs]; ring
    rw [hlim_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    have h1 : (Real.cos θs * (Real.sin (ε * p) / ε)) ^ 2 =
        (Real.cos θs * Real.sin (ε * p)) ^ 2 / ε ^ 2 := by ring
    have h2 : (Real.cos θm * Real.cos (ε * p) * (Real.sin (ε * m) / ε)) ^ 2 =
        (Real.cos θm * Real.cos (ε * p) * Real.sin (ε * m)) ^ 2 / ε ^ 2 := by ring
    rw [h1, h2, add_div]
  · intro N B N' B' t' t'' x x' x'' p p' m α hα hN hB hder hsq ht_eq hx_eq hp_eq τ
    have hgeo := hamiltonian_to_geodesic hα hN hB hder hsq ht_eq hx_eq hp_eq
    have hcons := geodesic_conserved_laws (fun s => ⟨(hN s).1.ne', (hN s).2⟩)
      (fun s => ⟨(hB s).1.ne', (hB s).2⟩) (fun s => ⟨(hder s).1, (hder s).2.1, (hder s).2.2.1⟩)
      (fun s => (hgeo s).1) (fun s => (hgeo s).2.1) τ
    exact ⟨(hgeo τ).1, (hgeo τ).2.1, hcons.1, hcons.2.1, hcons.2.2.1, (hgeo τ).2.2.1, (hgeo τ).2.2.2⟩
  · intro N B N' B' m₁ m₂ x0 u0 v0 hm₁ hm₂ hN0 hB0 _hNd hnorm hu0
    have hvel : ∀ m : ℝ, 0 < m → H_geo N B m x0 (m * B x0 ^ 2 * v0) / (m * N x0 ^ 2) = u0 := fun m hm => by
      have harg : m ^ 2 + (m * B x0 ^ 2 * v0 / B x0) ^ 2 = (m * N x0 * u0) ^ 2 := by
        have h1 : B x0 ^ 2 * v0 ^ 2 = N x0 ^ 2 * u0 ^ 2 - 1 := by linarith
        have h2 : (m * B x0 ^ 2 * v0 / B x0) ^ 2 = m ^ 2 * (B x0 ^ 2 * v0 ^ 2) := by
          field_simp [hB0.ne']
        rw [h2, h1]; ring
      unfold H_geo; rw [harg, Real.sqrt_sq (mul_pos (mul_pos hm hN0) hu0).le]
      field_simp [hm.ne', hN0.ne']
    have hdp2 : HasDerivAt (fun q => dH_geo_dp N B m₁ x0 q) (N x0 / (m₁ * B x0 ^ 2)) 0 := by
      have hid : HasDerivAt (fun q : ℝ => q) 1 0 := hasDerivAt_id 0
      have hnum := (hid.div_const (B x0 ^ 2)).const_mul (N x0)
      have hm1_sq : m₁ ^ 2 + (0 / B x0) ^ 2 = m₁ ^ 2 := by simp
      have harg := ((hid.div_const (B x0)).fun_pow 2).const_add (m₁ ^ 2)
      have hden := harg.sqrt (by rw [hm1_sq]; exact (sq_pos_of_pos hm₁).ne')
      have hden0 : Real.sqrt (m₁ ^ 2 + (0 / B x0) ^ 2) = m₁ := by rw [hm1_sq, Real.sqrt_sq hm₁.le]
      have hd := hnum.fun_div hden (by rw [hden0]; exact hm₁.ne')
      have hfun : (fun q => N x0 * (q / B x0 ^ 2) / Real.sqrt (m₁ ^ 2 + (q / B x0) ^ 2)) =
          (fun q => dH_geo_dp N B m₁ x0 q) := rfl
      rw [hfun] at hd
      refine hd.congr_deriv ?_
      rw [hm1_sq, Real.sqrt_sq hm₁.le]
      simp only [zero_div, mul_zero, zero_mul, sub_zero]
      field_simp [hm₁.ne', hB0.ne']
    have hdx0 : -(N x0 / (m₁ * B x0 ^ 2)) * dH_geo_dx N B N' B' m₁ x0 0 = -Gamma1_00 N N' B x0 := by
      unfold dH_geo_dx Gamma1_00
      have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
      have hrt : Real.sqrt (m₁ ^ 2 + (0 / B x0) ^ 2) = m₁ := by
        rw [zero_div, h0, add_zero, Real.sqrt_sq hm₁.le]
      rw [hrt, h0, zero_mul, zero_div, mul_zero, zero_div, sub_zero]
      field_simp [hm₁.ne', hB0.ne']
    exact ⟨(hvel m₁ hm₁).trans (hvel m₂ hm₂).symm, hdp2, hdx0⟩
  · intro r_s G M t' t'' r r' r'' hG hM hrs_def hrrs _hder hgeo
    have hrs_pos : 0 < r_s := by rw [hrs_def]; positivity
    have hcomb_fn : ∀ τ (c : ℝ),
        (1 - r_s / r τ) * t' τ ^ 2 - 1 / (1 - r_s / r τ) * r' τ ^ 2 = c →
        r'' τ = -(r_s / (2 * r τ ^ 2)) * c := fun τ c hc => by
      have hs := schw_derivs_and_christoffels hrs_pos.le (hrrs τ)
      have hge := hgeo τ
      rw [hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2] at hge
      set w := 1 - r_s / r τ
      have hw : w ≠ 0 := hs.2.1.ne'
      have hrpp_eq : r'' τ = -w * (r_s / (2 * r τ ^ 2)) * t' τ ^ 2 +
          r_s / (2 * r τ ^ 2 * w) * r' τ ^ 2 := by linarith
      rw [hrpp_eq, ← hc]
      field_simp [hs.1.ne', hw]; try ring
    refine ⟨fun τ => let hs := schw_derivs_and_christoffels hrs_pos.le (hrrs τ);
      ⟨hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩, fun hnorm τ => ?_, fun hnorm τ => ?_⟩
    · have hs := schw_derivs_and_christoffels hrs_pos.le (hrrs τ)
      have hN2 : lapseSchw r_s (r τ) ^ 2 = 1 - r_s / r τ := Real.sq_sqrt hs.2.1.le
      have hB2 : B_schw r_s (r τ) ^ 2 = 1 / (1 - r_s / r τ) := by unfold B_schw; rw [div_pow, one_pow, hN2]
      have hn := hnorm τ; unfold metricNorm2 at hn; rw [hN2, hB2] at hn
      have hrpp := hcomb_fn τ 1 (by linarith)
      rw [mul_one, hrs_def] at hrpp
      have hsimp : -(2 * G * M / (2 * r τ ^ 2)) = -(G * M / r τ ^ 2) := by ring
      rw [hsimp] at hrpp
      exact ⟨hrpp, by unfold g_N; exact hrpp⟩
    · have hs := schw_derivs_and_christoffels hrs_pos.le (hrrs τ)
      have hN2 : lapseSchw r_s (r τ) ^ 2 = 1 - r_s / r τ := Real.sq_sqrt hs.2.1.le
      have hB2 : B_schw r_s (r τ) ^ 2 = 1 / (1 - r_s / r τ) := by unfold B_schw; rw [div_pow, one_pow, hN2]
      obtain ⟨hn, ht_pos⟩ := hnorm τ
      unfold metricNorm2 at hn; rw [hN2, hB2] at hn
      have hcomb : (1 - r_s / r τ) * t' τ ^ 2 - 1 / (1 - r_s / r τ) * r' τ ^ 2 = 0 := by linarith
      have hrpp := hcomb_fn τ 0 hcomb; rw [mul_zero] at hrpp
      have hrat2 : (r' τ / t' τ) ^ 2 = (1 - r_s / r τ) ^ 2 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 ht_pos.ne')]
        have hdiv : (1 / (1 - r_s / r τ)) * (1 - r_s / r τ) = 1 := one_div_mul_cancel hs.2.1.ne'
        linear_combination -((1 - r_s / r τ) * hcomb) - r' τ ^ 2 * hdiv
      have habs : |r' τ / t' τ| = 1 - r_s / r τ := by
        rw [← Real.sqrt_sq_eq_abs, hrat2, Real.sqrt_sq hs.2.1.le]
      have hNB : lapseSchw r_s (r τ) / B_schw r_s (r τ) = 1 - r_s / r τ := by
        unfold B_schw; rw [div_div_eq_mul_div, div_one, ← sq, hN2]
      exact ⟨hrpp, habs.trans hNB.symm, hNB⟩

#print axioms SpeedOfGravity_EqualsSpeedOfLight_ContinuumAndFCC12
#print axioms GeodesicEquation_StaticMetric_Hamiltonian_Christoffel_And_NullRays

end Reached.GeodesicEquation
