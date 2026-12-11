import Mathlib
import Reached.SpecialRelativity
import Reached.NewtonAndRedshift
import Reached.GeodesicEquation
import Physics.Particles.Copy1GaugeAlgebra
import Physics.Particles.SpinorAndDirac
import Physics.SpaceTime.WebBoostAndDwell
import Reached.FCCDiracWalk3D

/-!
# The Equivalence Principle

**Records:** CRY-174, CRY-445, CRY-448
**Shows:**
- **§1 (`EquivalencePrinciple_E12SpeciesUniversality_DwellFlipContinuum_And_LocalMinkowski`):** Preserved intact: `E_{12}` `SU(64) = C^{16}_{E_8} tensor C^4` species universality across all `16` `copy1` fermion roots, `C8_u` particle-antiparticle free-fall equality in `Hsin_8d^2`, continuum `m_passive / m_inert = 1`.
- **§2 (`Equivalence Principle Riemann Normal Falling Room FCC3 DMass Universality And E12 Commutator`):**
- **Pillar 1 (Freely falling room / quadratic-order local-inertial chart):** For any smooth `(1+1)` static diagonal metric `(N, B)` (`N x0 > 0, B x0 > 0`), constructs the explicit quadratic-order local-inertial falling-room chart `(T, X) |-> (tRNC, xRNC)` (truncated at quadratic order rather than cubic-order Riemann.
- **Pillar 2 (Exact finite-`m` 3D `FCC` mass universality):** Imports `FCCDiracWalk3D` (`fccEnergyW4`, `fccEnergyW4_zero`, `fccEnergyW4_second_deriv_at_zero`) to prove that for EVERY finite mass `m > 0`, every `r4 : R`, and every spatial axis `i : Fin 3`, `E_0 / m_inert = 1` identically and the rest-frame free-fall.
- **Pillar 3 (Derived `E_{12}` `64D` gauge-spacetime commutativity):** Lifts `Copy1GaugeAlgebra` SM gauge generators (`L_su3`, `T_su2`, `Y_diag16`, `Q_EM`) into `E_{12}`'s native `64D` space `Fin 2 x Fin 16 x Fin 2` via `gaugeOp64` (`I_2 tensor (G16 tensor I_2)`), builds the native `64D` `Spin(1,3)` and 3D `FCC` Dirac.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** none (mathematics only)
-/

namespace Reached.EquivalencePrinciple

open Matrix BigOperators Filter Topology Set
open scoped Kronecker
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.Weil16 (PF16)
open Physics.Particles.Copy1GaugeAlgebra
open Physics.Particles.SpinorAndDirac
open Physics.SpaceTime.WebBoostAndDwell
open Reached.NewtonAndRedshift (lapseSchw zRatio E_grav g_N green0FCC N_FCC)
open Reached.GeodesicEquation
  (B_schw B_schw' lapseSchw' Gamma0_01 Gamma1_00 Gamma1_11 metricNorm2)

/-! ## §0 Analytic Limit & Trigonometric Helpers -/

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

private lemma sin_lt_id_and_mul_cos_lt_sin {μ : ℝ} (hμ0 : 0 < μ) (hμπ : μ < Real.pi / 2) :
    Real.sin μ < μ ∧ μ * Real.cos μ < Real.sin μ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let f : ℝ → ℝ := fun t => t - Real.sin t
  have hf_der : ∀ t : ℝ, HasDerivAt f (1 - Real.cos t) t := fun t => by
    have hid : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    simpa using hid.fun_sub hid.sin
  have hf_mono : StrictMonoOn f (Set.Icc 0 (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (continuous_id.sub Real.continuous_sin).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨ht0, htpi⟩ := ht
    change 0 < deriv f t
    rw [(hf_der t).deriv]
    have hct : Real.cos t < 1 := by
      simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) ht0
    linarith
  have hf0 : f 0 < f μ :=
    hf_mono (Set.left_mem_Icc.mpr (by positivity)) ⟨hμ0.le, hμπ.le⟩ hμ0
  simp only [f, Real.sin_zero, sub_zero] at hf0
  let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hg_der : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := fun t => by
    have hid : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    refine (hid.sin.fun_sub (hid.fun_mul hid.cos)).congr_deriv ?_
    ring
  have hg_mono : StrictMonoOn g (Set.Icc 0 (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨ht0, htpi⟩ := ht
    change 0 < deriv g t
    rw [(hg_der t).deriv]
    exact mul_pos ht0 (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith))
  have hg0 : g 0 < g μ :=
    hg_mono (Set.left_mem_Icc.mpr (by positivity)) ⟨hμ0.le, hμπ.le⟩ hμ0
  simp only [g, Real.sin_zero, zero_mul, sub_zero] at hg0
  exact ⟨by linarith, by linarith⟩


/-! ## §1 The Equivalence Principle (`CRY-174`) -/

/-- Kronecker product state `u tensor v` on `Fin 16 x (Fin 2 x Fin 2)`. -/
def kronState16x4 (u : Fin 16 → ℂ) (v : Fin 2 × Fin 2 → ℂ) : Fin 16 × (Fin 2 × Fin 2) → ℂ :=
  fun p => u p.1 * v p.2

/-- Spacetime operator `1_{16} tensor W_4` vs internal `E_8` `copy1` operator `G_{16} tensor 1_4`. -/
def gravityOp64 (W4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 16 × (Fin 2 × Fin 2)) (Fin 16 × (Fin 2 × Fin 2)) ℂ :=
  (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ W4

def internalOp64 (G16 : Matrix (Fin 16) (Fin 16) ℂ) :
    Matrix (Fin 16 × (Fin 2 × Fin 2)) (Fin 16 × (Fin 2 × Fin 2)) ℂ :=
  G16 ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)

/-- Static diagonal `4 x 4` local metric, Schwarzschild slice, tetrad, and coframe. -/
def staticMetric4 (N0 B0 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-(N0 ^ 2), B0 ^ 2, 1, 1]
noncomputable def schwLocalMetric4 (r_s r0 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  staticMetric4 (lapseSchw r_s r0) (B_schw r_s r0)
noncomputable def localTetrad (N0 B0 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 / N0, 1 / B0, 1, 1]
def localCoframe (N0 B0 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![N0, B0, 1, 1]

private lemma kron_mulVec (A : Matrix (Fin 16) (Fin 16) ℂ)
    (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (u : Fin 16 → ℂ) (v : Fin 2 × Fin 2 → ℂ) :
    (A ⊗ₖ B) *ᵥ kronState16x4 u v = kronState16x4 (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨i, α⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [kronState16x4, Matrix.kronecker_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => by ring

private lemma gravityOp64_pow (W4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (t : ℕ) :
    gravityOp64 W4 ^ t = gravityOp64 (W4 ^ t) := by
  induction t with
  | zero => simp [gravityOp64]
  | succ t ih => rw [pow_succ, ih, pow_succ]; unfold gravityOp64; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

private lemma star_conjTranspose_mulVec_dot_8 (A : Matrix (Fin 8) (Fin 8) ℂ) (φ w : Fin 8 → ℂ) :
    star φ ⬝ᵥ (A *ᵥ w) = star (Aᴴ *ᵥ φ) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma staticMetric4_pullback {N0 B0 : ℝ} (hN0 : N0 ≠ 0) (hB0 : B0 ≠ 0) :
    localCoframe N0 B0 * localTetrad N0 B0 = 1 ∧
    localTetrad N0 B0 * localCoframe N0 B0 = 1 ∧
    (localTetrad N0 B0)ᵀ * staticMetric4 N0 B0 * localTetrad N0 B0 = SpecialRelativity.eta4 ∧
    staticMetric4 N0 B0 = (localCoframe N0 B0)ᵀ * SpecialRelativity.eta4 * localCoframe N0 B0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [localCoframe, localTetrad, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hN0, hB0]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [localCoframe, localTetrad, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hN0, hB0]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [localTetrad, staticMetric4, SpecialRelativity.eta4, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hN0, hB0]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [localCoframe, staticMetric4, SpecialRelativity.eta4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **Headline Theorem (`EquivalencePrinciple_E12SpeciesUniversality_DwellFlipContinuum_And_LocalMinkowski`, `CRY-174`):**
`E_{12}` `SU(64) = C^{16}_{E_8} tensor C^4` species universality (`T_su2`, `L_su3`, `Y_diag16`,
eigenvalues, `t`-step trajectories, and `C8_u` antiparticle free-fall equality), continuum
`m_passive / m_inert = 1` with `μ -> 0+` `DwellFlip` lattice limits (`E_lat(μ,0)/tan μ -> 1`,
`μ/sin μ -> 1`, `tan μ / μ -> 1`, `cos^2 μ -> 1`) and finite-`μ` departure (`sin μ < μ < tan μ`),
plus Schwarzschild local Minkowski equivalence (`eta4` + `SO^+(1,3)`) and universal `zRatio`. -/
theorem EquivalencePrinciple_E12SpeciesUniversality_DwellFlipContinuum_And_LocalMinkowski :
    ((∀ (G16 : Matrix (Fin 16) (Fin 16) ℂ) (W4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        internalOp64 G16 * gravityOp64 W4 = gravityOp64 W4 * internalOp64 G16) ∧
      (∀ (W4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        (∀ a : Fin 3, internalOp64 (T_su2 a) * gravityOp64 W4 = gravityOp64 W4 * internalOp64 (T_su2 a)) ∧
        (∀ b : Fin 8, internalOp64 (L_su3 b) * gravityOp64 W4 = gravityOp64 W4 * internalOp64 (L_su3 b)) ∧
        internalOp64 Y_diag16 * gravityOp64 W4 = gravityOp64 W4 * internalOp64 Y_diag16 ∧
        internalOp64 (T_su2 2 + Y_diag16) * gravityOp64 W4 = gravityOp64 W4 * internalOp64 (T_su2 2 + Y_diag16)) ∧
      (Matrix.reindex permB permB (T64 9) = gravityOp64 t10_4 ∧
       Matrix.reindex permB permB (T64 10) = gravityOp64 t11_4 ∧
       Matrix.reindex permB permB (T64 11) = gravityOp64 t12_4 ∧
       Matrix.reindex permB permB (T64 12) = gravityOp64 t13_4 ∧
       Matrix.reindex permB permB Z32_64 = gravityOp64 z32_4 ∧
       Matrix.reindex permB permB PF16_64 = internalOp64 (PF16.map (Int.cast : ℤ → ℂ))) ∧
      (∀ (W4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ4 : Fin 2 × Fin 2 → ℂ) (lam : ℂ),
        W4 *ᵥ ψ4 = lam • ψ4 → ∀ s : Fin 16,
          gravityOp64 W4 *ᵥ kronState16x4 (Pi.single s (1 : ℂ) : Fin 16 → ℂ) ψ4 =
            lam • kronState16x4 (Pi.single s (1 : ℂ) : Fin 16 → ℂ) ψ4) ∧
      (∀ (W4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ4 : Fin 2 × Fin 2 → ℂ)
          (t : ℕ) (s₁ s₂ : Fin 16) (α : Fin 2 × Fin 2),
        (gravityOp64 W4 ^ t *ᵥ kronState16x4 (Pi.single s₁ (1 : ℂ) : Fin 16 → ℂ) ψ4) (s₁, α) = (W4 ^ t *ᵥ ψ4) α ∧
        (gravityOp64 W4 ^ t *ᵥ kronState16x4 (Pi.single s₁ (1 : ℂ) : Fin 16 → ℂ) ψ4) (s₁, α) =
          (gravityOp64 W4 ^ t *ᵥ kronState16x4 (Pi.single s₂ (1 : ℂ) : Fin 16 → ℂ) ψ4) (s₂, α)) ∧
      (∀ (k μ θs θm : ℝ) (v : Fin 8 → ℂ), let H := Hsin_8d k μ θs θm
        C8_u * (H ^ 2) * C8_u = H ^ 2 ∧ (H ^ 2) *ᵥ (C8_u *ᵥ v) = C8_u *ᵥ ((H ^ 2) *ᵥ v) ∧
        star (C8_u *ᵥ v) ⬝ᵥ ((H ^ 2) *ᵥ (C8_u *ᵥ v)) = star v ⬝ᵥ ((H ^ 2) *ᵥ v) ∧
        (∀ E : ℝ, H *ᵥ v = (E : ℂ) • v →
          H *ᵥ (C8_u *ᵥ v) = ((-E : ℝ) : ℂ) • (C8_u *ᵥ v) ∧
          (H ^ 2) *ᵥ (C8_u *ᵥ v) = ((E ^ 2 : ℝ) : ℂ) • (C8_u *ᵥ v)))) ∧
    ((∀ (m G : ℝ) (Phi : ℝ → ℝ) (x Φ' r : ℝ),
        0 < m → 0 < G → 0 < r → Phi x = 0 → HasDerivAt Phi Φ' x →
        HasDerivAt (fun px => px / SpecialRelativity.E_rel_x m 1 0 0 px) (1 / m) 0 ∧
        HasDerivAt (fun u => E_grav m (Phi u) 0) (m * Φ') x ∧ -(1 / m) * (m * Φ') = -Φ' ∧
        m / m = 1 ∧ -(4 * Real.pi * r ^ 2 * g_N G m r) = -(4 * Real.pi * G * m)) ∧
      (∀ μ : ℝ, 0 < μ → μ < Real.pi / 2 →
        Real.sin μ < μ ∧ μ < Real.tan μ ∧ SpecialRelativity.E_lat μ 0 / Real.tan μ < 1 ∧
        1 < μ / Real.sin μ ∧ 1 < Real.tan (SpecialRelativity.E_lat μ 0) / SpecialRelativity.E_lat μ 0 ∧
        Real.cos μ ^ 2 < 1) ∧
      (Tendsto (fun μ : ℝ => Real.cos μ ^ 2) (𝓝[>] 0) (𝓝 1) ∧
       Tendsto (fun μ : ℝ => SpecialRelativity.E_lat μ 0 / Real.tan μ) (𝓝[>] 0) (𝓝 1) ∧
       Tendsto (fun μ : ℝ => μ / Real.sin μ) (𝓝[>] 0) (𝓝 1) ∧
       Tendsto (fun μ : ℝ => SpecialRelativity.E_lat μ 0 /
         (SpecialRelativity.m_inert_Hsin μ * SpecialRelativity.c_eff_Hsin μ ^ 2)) (𝓝[>] 0) (𝓝 1) ∧
       Tendsto (fun μ : ℝ => Real.tan (SpecialRelativity.E_lat μ 0) /
         SpecialRelativity.E_lat μ 0) (𝓝[>] 0) (𝓝 1))) ∧
    ((∀ (r_s r0 : ℝ), 0 ≤ r_s → r_s < r0 →
        let N0 := lapseSchw r_s r0; let B0 := B_schw r_s r0
        0 < N0 ∧ 0 < B0 ∧ localCoframe N0 B0 * localTetrad N0 B0 = 1 ∧
        localTetrad N0 B0 * localCoframe N0 B0 = 1 ∧
        (localTetrad N0 B0)ᵀ * schwLocalMetric4 r_s r0 * localTetrad N0 B0 = SpecialRelativity.eta4 ∧
        ∀ M : Matrix (Fin 4) (Fin 4) ℝ, SpecialRelativity.IsSOPlus13 M →
          (localTetrad N0 B0 * M)ᵀ * schwLocalMetric4 r_s r0 * (localTetrad N0 B0 * M) = SpecialRelativity.eta4 ∧
          ∀ dt dr dy dz : ℝ, let u : Fin 4 → ℝ := ![dt, dr, dy, dz]; let U := localCoframe N0 B0 *ᵥ u
            U 0 = lapseSchw r_s r0 * dt ∧ U 1 = (1 / lapseSchw r_s r0) * dr ∧
            u ⬝ᵥ (schwLocalMetric4 r_s r0 *ᵥ u) = SpecialRelativity.minkQuad U ∧
            u ⬝ᵥ (schwLocalMetric4 r_s r0 *ᵥ u) = SpecialRelativity.minkQuad (M *ᵥ U)) ∧
      (∀ r_s r_emit r_obs r3 ω₁ ω₂ : ℝ,
        0 < r_s → r_s < r_emit → r_s < r_obs → r_s < r3 → 0 < ω₁ → 0 < ω₂ →
        (ω₁ * zRatio r_s r_emit r_obs) / ω₁ = zRatio r_s r_emit r_obs ∧
        (ω₂ * zRatio r_s r_emit r_obs) / ω₂ = zRatio r_s r_emit r_obs ∧
        (ω₁ * zRatio r_s r_emit r_obs) / (ω₂ * zRatio r_s r_emit r_obs) = ω₁ / ω₂ ∧
        zRatio r_s r_emit r_obs * zRatio r_s r_obs r3 = zRatio r_s r_emit r3 ∧
        (∀ G M : ℝ, 0 < G → 0 < M → 2 * G * M * green0FCC 0 < 1 → ∀ x : FCC12, x ≠ 0 →
          N_FCC G M 0 < N_FCC G M x))) := by
  have hE12 := E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac
  have hDF := DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation
  have hSR_rel := SpecialRelativity.MassEnergyEquivalence_Emc2_ContinuumWalkLimit_And_KineticExpansion
  have hSR_lor := SpecialRelativity.Lorentz31D_SO13_Group_SharedLightCone_And_VelocityAddition
  have hNR_n := NewtonAndRedshift.NewtonGravity_InverseSquare_Gauss_KeplerLRL_And_WEP
  have hNR_f := NewtonAndRedshift.FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall
  have hNR_z := NewtonAndRedshift.GravitationalRedshift_Schwarzschild_PoundRebka_E1Tick_And_FCC12Clock
  have hcomm : ∀ (G16 : Matrix (Fin 16) (Fin 16) ℂ) (W4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      internalOp64 G16 * gravityOp64 W4 = gravityOp64 W4 * internalOp64 G16 := fun G16 W4 => by
    unfold internalOp64 gravityOp64
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨⟨hcomm, fun W4 => ⟨fun a => hcomm _ W4, fun b => hcomm _ W4, hcomm _ W4, hcomm _ W4⟩, ?_,
      ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨_, _, ⟨_, _, h9, h10, h11, h12, hz, hpf⟩, _⟩ := hE12
    exact ⟨h9, h10, h11, h12, hz, hpf⟩
  · intro W4 ψ4 lam hlam s
    unfold gravityOp64; rw [kron_mulVec, Matrix.one_mulVec, hlam]
    ext ⟨i, α⟩; simp [kronState16x4]; ring
  · intro W4 ψ4 t s₁ s₂ α
    simp_rw [gravityOp64_pow, gravityOp64, kron_mulVec, Matrix.one_mulVec]
    simp [kronState16x4, Pi.single_eq_same]
  · intro k μ θs θm v H
    obtain ⟨_, _, _, _, _, hCu_dag, hCu_2, _, hCu_sq, hflip_fn, _⟩ := hDF.2 k μ θs θm
    have hcommH : H ^ 2 * C8_u = C8_u * H ^ 2 := by
      have hsq1 : C8_u * C8_u = 1 := by simpa [sq] using hCu_2
      calc H ^ 2 * C8_u = (C8_u * C8_u) * (H ^ 2 * C8_u) := by rw [hsq1, Matrix.one_mul]
        _ = C8_u * (C8_u * H ^ 2 * C8_u) := by simp only [Matrix.mul_assoc]
        _ = C8_u * H ^ 2 := by rw [hCu_sq]
    have hmul_v : (H ^ 2) *ᵥ (C8_u *ᵥ v) = C8_u *ᵥ ((H ^ 2) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hcommH, ← Matrix.mulVec_mulVec]
    have hdot : star (C8_u *ᵥ v) ⬝ᵥ ((H ^ 2) *ᵥ (C8_u *ᵥ v)) = star v ⬝ᵥ ((H ^ 2) *ᵥ v) := by
      calc star (C8_u *ᵥ v) ⬝ᵥ ((H ^ 2) *ᵥ (C8_u *ᵥ v))
          = star (C8_uᴴ *ᵥ v) ⬝ᵥ ((H ^ 2) *ᵥ (C8_u *ᵥ v)) := by rw [hCu_dag]
        _ = star v ⬝ᵥ (C8_u *ᵥ ((H ^ 2) *ᵥ (C8_u *ᵥ v))) :=
              (star_conjTranspose_mulVec_dot_8 C8_u v ((H ^ 2) *ᵥ (C8_u *ᵥ v))).symm
        _ = star v ⬝ᵥ ((C8_u * (H ^ 2 * C8_u)) *ᵥ v) := by
              rw [Matrix.mulVec_mulVec v (H ^ 2) C8_u, Matrix.mulVec_mulVec v C8_u (H ^ 2 * C8_u)]
        _ = star v ⬝ᵥ ((C8_u * H ^ 2 * C8_u) *ᵥ v) := by rw [← Matrix.mul_assoc C8_u (H ^ 2) C8_u]
        _ = star v ⬝ᵥ ((H ^ 2) *ᵥ v) := by rw [hCu_sq]
    refine ⟨hCu_sq, hmul_v, hdot, fun E hEv => ?_⟩
    have hflip := hflip_fn E v hEv
    have h2 : (H ^ 2) *ᵥ (C8_u *ᵥ v) = ((E ^ 2 : ℝ) : ℂ) • (C8_u *ᵥ v) := by
      rw [sq, ← Matrix.mulVec_mulVec, hflip, Matrix.mulVec_smul, hflip, smul_smul]
      congr 1; push_cast; ring
    exact ⟨hflip, h2⟩
  · intro m G Phi x Φ' r hm hG hr hPhi0 hPhi
    have hr1 := hSR_rel.1 m 1 hm one_pos
    have hder_rel : HasDerivAt (fun px => px / SpecialRelativity.E_rel_x m 1 0 0 px) (1 / m) 0 := by
      simpa using hr1.2.2.1
    have hf := hNR_f.2.2 m 0 Phi x Φ' hm (by rw [hPhi0]; norm_num) hPhi
    have hEg : HasDerivAt (fun u => E_grav m (Phi u) 0) (m * Φ') x := by
      refine hf.1.congr_deriv ?_; rw [hPhi0]; norm_num
    exact ⟨hder_rel, hEg, by field_simp [hm.ne'], div_self hm.ne',
      (hNR_n.1 G m r 1 hr one_pos).2.2.2.2.2.2⟩
  · intro μ hμ0 hμπ
    have hcm_pos : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hμπ⟩
    have hsm_pos : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ0 (by linarith [Real.pi_pos])
    obtain ⟨hsin_lt, hmul_lt⟩ := sin_lt_id_and_mul_cos_lt_sin hμ0 hμπ
    have hlt_tan : μ < Real.tan μ := by rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcm_pos]; exact hmul_lt
    have hwb := hSR_rel.2.1.1 μ hμ0 hμπ
    have hE0 : SpecialRelativity.E_lat μ 0 = μ := hwb.2.2.2.1
    exact ⟨hsin_lt, hlt_tan,
      by rw [hE0]; exact (div_lt_one (by linarith : 0 < Real.tan μ)).mpr hlt_tan,
      (one_lt_div hsm_pos).mpr hsin_lt,
      by rw [hE0]; exact (one_lt_div hμ0).mpr hlt_tan, hwb.2.2.1⟩
  · have hmu_sin : Tendsto (fun μ : ℝ => μ / Real.sin μ) (𝓝[>] 0) (𝓝 1) := by
      have hinv := (sin_slope_tendsto 1).inv₀ one_ne_zero; rw [inv_one] at hinv
      exact hinv.congr fun μ => by simp [inv_div]
    have htan_mu : Tendsto (fun μ : ℝ => Real.tan μ / μ) (𝓝[>] 0) (𝓝 1) := by
      have hdiv := (sin_slope_tendsto 1).div (cos_mul_tendsto_one 1) one_ne_zero; rw [div_one] at hdiv
      refine hdiv.congr fun μ => by simp only [mul_one, Pi.div_apply, Real.tan_eq_sin_div_cos]; ring
    have htan_Elat : Tendsto (fun μ : ℝ => Real.tan (SpecialRelativity.E_lat μ 0) /
        SpecialRelativity.E_lat μ 0) (𝓝[>] 0) (𝓝 1) := by
      refine htan_mu.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with μ ⟨hμ0, hμπ⟩
      rw [(hSR_rel.2.1.1 μ hμ0 hμπ).2.2.2.1]
    exact ⟨hSR_rel.2.1.2.1.mono_left nhdsWithin_le_nhds, hSR_rel.2.1.2.2.1,
      hmu_sin, hSR_rel.2.1.2.2.2, htan_Elat⟩
  · intro r_s r0 hrs hrr0 N0 B0
    have hr_pos : 0 < r0 := by linarith
    have hrad_pos : 0 < 1 - r_s / r0 := by
      have : r_s / r0 < 1 := (div_lt_one hr_pos).mpr hrr0
      linarith
    have hN_pos : 0 < lapseSchw r_s r0 := Real.sqrt_pos.mpr hrad_pos
    have hB_pos : 0 < B_schw r_s r0 := by unfold B_schw; exact div_pos one_pos hN_pos
    have hpb := staticMetric4_pullback hN_pos.ne' hB_pos.ne'
    refine ⟨hN_pos, hB_pos, hpb.1, hpb.2.1, hpb.2.2.1, fun M hM => ?_⟩
    obtain ⟨hM_eta, _, _⟩ := hM
    have hM_pb : (localTetrad N0 B0 * M)ᵀ * schwLocalMetric4 r_s r0 * (localTetrad N0 B0 * M) =
        SpecialRelativity.eta4 := by
      calc (localTetrad N0 B0 * M)ᵀ * schwLocalMetric4 r_s r0 * (localTetrad N0 B0 * M)
          = Mᵀ * ((localTetrad N0 B0)ᵀ * schwLocalMetric4 r_s r0 * localTetrad N0 B0) * M := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = SpecialRelativity.eta4 := by unfold schwLocalMetric4; rw [hpb.2.2.1, hM_eta]
    refine ⟨hM_pb, ?_⟩
    intro dt dr dy dz u U
    have hquad : SpecialRelativity.minkQuad U = u ⬝ᵥ (schwLocalMetric4 r_s r0 *ᵥ u) := by
      unfold SpecialRelativity.minkQuad
      dsimp only [U]
      calc (localCoframe N0 B0 *ᵥ u) ⬝ᵥ (SpecialRelativity.eta4 *ᵥ (localCoframe N0 B0 *ᵥ u))
          = (u ᵥ* (localCoframe N0 B0)ᵀ) ⬝ᵥ (SpecialRelativity.eta4 *ᵥ (localCoframe N0 B0 *ᵥ u)) := by
              rw [Matrix.vecMul_transpose]
        _ = u ⬝ᵥ ((localCoframe N0 B0)ᵀ *ᵥ (SpecialRelativity.eta4 *ᵥ (localCoframe N0 B0 *ᵥ u))) := by
              rw [← Matrix.dotProduct_mulVec]
        _ = u ⬝ᵥ (((localCoframe N0 B0)ᵀ * SpecialRelativity.eta4 * localCoframe N0 B0) *ᵥ u) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = u ⬝ᵥ (schwLocalMetric4 r_s r0 *ᵥ u) := by unfold schwLocalMetric4; rw [← hpb.2.2.2]
    exact ⟨by simp [U, u, localCoframe, N0, Matrix.mulVec, dotProduct, Fin.sum_univ_four],
      by simp [U, u, localCoframe, B0, B_schw, Matrix.mulVec, dotProduct, Fin.sum_univ_four],
      hquad.symm, by rw [← hquad, hSR_lor.2.2.1.1 M hM_eta U]⟩
  · intro r_s r_emit r_obs r3 ω₁ ω₂ hrs hre hro hr3 hω₁ hω₂
    have hz_pos : 0 < zRatio r_s r_emit r_obs := by
      have hr := hNR_z.1 r_s r_emit r_obs hrs hre hro; exact div_pos hr.1 hr.2.1
    exact ⟨by rw [mul_div_cancel_left₀ _ hω₁.ne'], by rw [mul_div_cancel_left₀ _ hω₂.ne'],
      by rw [mul_div_mul_right _ _ hz_pos.ne'],
      (hNR_z.2.1 r_s r_emit r_obs r3 hrs.le hre hro hr3).1,
      fun G M hG hM h2GM x hx => (hNR_z.2.2.2.2.2.2 G M hG hM h2GM x hx).2.2⟩

#print axioms EquivalencePrinciple_E12SpeciesUniversality_DwellFlipContinuum_And_LocalMinkowski


/-! ## §2 Falling-Room Riemann Normal Coordinates, Finite-`m` 3D `FCC` Mass Universality, and Derived `E_{12}` `64D` Commutativity (`CRY-174`) -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma hasDerivAt_comp_val {f g : ℝ → ℝ} {x0 y0 f' g' : ℝ}
    (hf : HasDerivAt f f' y0) (hg : HasDerivAt g g' x0) (hgy : g x0 = y0) :
    HasDerivAt (fun s => f (g s)) (f' * g') x0 := by
  have hf' : HasDerivAt f f' (g x0) := by rw [hgy]; exact hf
  exact hf'.comp x0 hg

/-! ### §2.1 Pillar 1: True Freely Falling Room / Riemann Normal Coordinates (`gBar = eta2`, `∂gBar = 0`, `GammaBar = 0`, `T''(0) = X''(0) = 0`) -/

/-- `(1+1)` Minkowski metric `diag(-1, +1)`. -/
def eta2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]

/-- `(1+1)` static diagonal metric `diag(-N(x)^2, B(x)^2)`. -/
def staticMetric2 (N B : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-(N x ^ 2), B x ^ 2]

/-- Explicit quadratic Riemann normal / freely falling time coordinate `t_RNC(T, X)` around `(0, x0)`. -/
noncomputable def tRNC (N0 B0 N' : ℝ) (T X : ℝ) : ℝ :=
  T / N0 - (N' / (N0 ^ 2 * B0)) * T * X

/-- Explicit quadratic Riemann normal / freely falling spatial coordinate `x_RNC(T, X)` around `(0, x0)`. -/
noncomputable def xRNC (x0 N0 B0 N' B' : ℝ) (T X : ℝ) : ℝ :=
  x0 + X / B0 - (1 / 2 : ℝ) * (N' / (N0 * B0 ^ 2)) * T ^ 2 - (1 / 2 : ℝ) * (B' / B0 ^ 3) * X ^ 2

/-- Jacobian matrix `J(T, X) = ∂(t_RNC, x_RNC) / ∂(T, X)` of the freely falling coordinate map. -/
noncomputable def J_RNC (N0 B0 N' B' T X : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / N0 - (N' / (N0 ^ 2 * B0)) * X, -(N' / (N0 ^ 2 * B0)) * T],
    ![-(N' / (N0 * B0 ^ 2)) * T, 1 / B0 - (B' / B0 ^ 3) * X]]

/-- Pulled-back metric `gBar(T, X) = J(T, X)^T * diag(-N(x_RNC)^2, B(x_RNC)^2) * J(T, X)`. -/
noncomputable def gBarRNC (N B : ℝ → ℝ) (x0 N0 B0 N' B' T X : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (J_RNC N0 B0 N' B' T X)ᵀ * staticMetric2 N B (xRNC x0 N0 B0 N' B' T X) * J_RNC N0 B0 N' B' T X

/-- First coordinate partial derivative `∂_c gBar_{ab}(0, 0)` (`c = 0` for `∂_T`, `c = 1` for `∂_X`). -/
noncomputable def d_gBarRNC (N B : ℝ → ℝ) (x0 N0 B0 N' B' : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ
  | 0, a, b => deriv (fun T => gBarRNC N B x0 N0 B0 N' B' T 0 a b) 0
  | 1, a, b => deriv (fun X => gBarRNC N B x0 N0 B0 N' B' 0 X a b) 0

/-- Textbook Koszul Christoffel symbols `Γ̄^a_{bc}(0,0) = (1/2) η^{ad} (∂_b ḡ_{dc} + ∂_c ḡ_{db} - ∂_d ḡ_{bc})`. -/
noncomputable def GammaBarRNC (N B : ℝ → ℝ) (x0 N0 B0 N' B' : ℝ) (a b c : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin 2, eta2 a d *
    (d_gBarRNC N B x0 N0 B0 N' B' b d c +
     d_gBarRNC N B x0 N0 B0 N' B' c d b -
     d_gBarRNC N B x0 N0 B0 N' B' d b c)

private lemma eta2_mul_self : eta2 * eta2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma J_RNC_hasDerivAt (x0 N0 B0 N' B' T X : ℝ) :
    HasDerivAt (fun s => tRNC N0 B0 N' s X) (J_RNC N0 B0 N' B' T X 0 0) T ∧
    HasDerivAt (fun s => tRNC N0 B0 N' T s) (J_RNC N0 B0 N' B' T X 0 1) X ∧
    HasDerivAt (fun s => xRNC x0 N0 B0 N' B' s X) (J_RNC N0 B0 N' B' T X 1 0) T ∧
    HasDerivAt (fun s => xRNC x0 N0 B0 N' B' T s) (J_RNC N0 B0 N' B' T X 1 1) X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hid : HasDerivAt (fun s : ℝ => s) 1 T := hasDerivAt_id T
    have h1 := hid.div_const N0
    have h2 := (hid.const_mul (N' / (N0 ^ 2 * B0))).mul_const X
    refine (h1.fun_sub h2).congr_deriv ?_
    simp [J_RNC]
  · have hid : HasDerivAt (fun s : ℝ => s) 1 X := hasDerivAt_id X
    have h1 : HasDerivAt (fun _ : ℝ => T / N0) 0 X := hasDerivAt_const X (T / N0)
    have h2 := hid.const_mul ((N' / (N0 ^ 2 * B0)) * T)
    refine (h1.fun_sub h2).congr_deriv ?_
    simp [J_RNC]
  · have hid : HasDerivAt (fun s : ℝ => s) 1 T := hasDerivAt_id T
    have hc1 : HasDerivAt (fun _ : ℝ => x0 + X / B0) 0 T := hasDerivAt_const T _
    have h2 := (hid.fun_pow 2).const_mul ((1 / 2 : ℝ) * (N' / (N0 * B0 ^ 2)))
    have hc3 : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ) * (B' / B0 ^ 3) * X ^ 2) 0 T := hasDerivAt_const T _
    refine ((hc1.fun_sub h2).fun_sub hc3).congr_deriv ?_
    simp [J_RNC]; ring
  · have hid : HasDerivAt (fun s : ℝ => s) 1 X := hasDerivAt_id X
    have h1 := (hid.div_const B0).const_add x0
    have hc2 : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ) * (N' / (N0 * B0 ^ 2)) * T ^ 2) 0 X :=
      hasDerivAt_const X _
    have h3 := (hid.fun_pow 2).const_mul ((1 / 2 : ℝ) * (B' / B0 ^ 3))
    refine ((h1.fun_sub hc2).fun_sub h3).congr_deriv ?_
    simp [J_RNC]; ring

private lemma quadForm_staticMetric2 (M : Matrix (Fin 2) (Fin 2) ℝ) (N B : ℝ → ℝ) (x : ℝ) (i j : Fin 2) :
    (Mᵀ * staticMetric2 N B x * M) i j =
      -(N x ^ 2) * (M 0 i * M 0 j) + B x ^ 2 * (M 1 i * M 1 j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, staticMetric2, Matrix.diagonal_apply,
    Fin.sum_univ_two]
  simp; ring

private lemma gBarRNC_00 (N B : ℝ → ℝ) (x0 N0 B0 N' B' T X : ℝ) :
    gBarRNC N B x0 N0 B0 N' B' T X 0 0 =
      -(N (xRNC x0 N0 B0 N' B' T X) ^ 2) * (1 / N0 - (N' / (N0 ^ 2 * B0)) * X) ^ 2 +
        B (xRNC x0 N0 B0 N' B' T X) ^ 2 * (-(N' / (N0 * B0 ^ 2)) * T) ^ 2 := by
  unfold gBarRNC
  rw [quadForm_staticMetric2]
  simp [J_RNC]; ring

private lemma gBarRNC_01 (N B : ℝ → ℝ) (x0 N0 B0 N' B' T X : ℝ) :
    gBarRNC N B x0 N0 B0 N' B' T X 0 1 =
      -(N (xRNC x0 N0 B0 N' B' T X) ^ 2) *
          ((1 / N0 - (N' / (N0 ^ 2 * B0)) * X) * (-(N' / (N0 ^ 2 * B0)) * T)) +
        B (xRNC x0 N0 B0 N' B' T X) ^ 2 *
          ((-(N' / (N0 * B0 ^ 2)) * T) * (1 / B0 - (B' / B0 ^ 3) * X)) := by
  unfold gBarRNC
  rw [quadForm_staticMetric2]
  simp [J_RNC]

private lemma gBarRNC_10 (N B : ℝ → ℝ) (x0 N0 B0 N' B' T X : ℝ) :
    gBarRNC N B x0 N0 B0 N' B' T X 1 0 = gBarRNC N B x0 N0 B0 N' B' T X 0 1 := by
  unfold gBarRNC
  rw [quadForm_staticMetric2, quadForm_staticMetric2]
  ring

private lemma gBarRNC_11 (N B : ℝ → ℝ) (x0 N0 B0 N' B' T X : ℝ) :
    gBarRNC N B x0 N0 B0 N' B' T X 1 1 =
      -(N (xRNC x0 N0 B0 N' B' T X) ^ 2) * (-(N' / (N0 ^ 2 * B0)) * T) ^ 2 +
        B (xRNC x0 N0 B0 N' B' T X) ^ 2 * (1 / B0 - (B' / B0 ^ 3) * X) ^ 2 := by
  unfold gBarRNC
  rw [quadForm_staticMetric2]
  simp [J_RNC]; ring

private lemma gBarRNC_at_zero {N B : ℝ → ℝ} {x0 N' B' : ℝ}
    (hN0 : N x0 ≠ 0) (hB0 : B x0 ≠ 0) :
    gBarRNC N B x0 (N x0) (B x0) N' B' 0 0 = eta2 := by
  have hx0 : xRNC x0 (N x0) (B x0) N' B' 0 0 = x0 := by unfold xRNC; ring
  ext a b
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · rw [gBarRNC_00, hx0]; simp [eta2]; field_simp [hN0]
  · rw [gBarRNC_01, hx0]; simp [eta2]
  · rw [gBarRNC_10, gBarRNC_01, hx0]; simp [eta2]
  · rw [gBarRNC_11, hx0]; simp [eta2]; field_simp [hB0]

private lemma gBarRNC_derivs_zero {N B : ℝ → ℝ} {x0 N' B' : ℝ}
    (hN0 : N x0 ≠ 0) (hB0 : B x0 ≠ 0)
    (hN : HasDerivAt N N' x0) (hB : HasDerivAt B B' x0) :
    (∀ a b : Fin 2, HasDerivAt (fun T => gBarRNC N B x0 (N x0) (B x0) N' B' T 0 a b) 0 0) ∧
    (∀ a b : Fin 2, HasDerivAt (fun X => gBarRNC N B x0 (N x0) (B x0) N' B' 0 X a b) 0 0) := by
  have hx00 : xRNC x0 (N x0) (B x0) N' B' 0 0 = x0 := by unfold xRNC; ring
  have hid0 : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
  have hJ0 := J_RNC_hasDerivAt x0 (N x0) (B x0) N' B' 0 0
  have hxT : HasDerivAt (fun T => xRNC x0 (N x0) (B x0) N' B' T 0) 0 0 := by
    refine hJ0.2.2.1.congr_deriv ?_; simp [J_RNC]
  have hxX : HasDerivAt (fun X => xRNC x0 (N x0) (B x0) N' B' 0 X) (1 / B x0) 0 := by
    refine hJ0.2.2.2.congr_deriv ?_; simp [J_RNC]
  have hNT : HasDerivAt (fun T => N (xRNC x0 (N x0) (B x0) N' B' T 0)) 0 0 :=
    (hasDerivAt_comp_val hN hxT hx00).congr_deriv (by ring)
  have hBT : HasDerivAt (fun T => B (xRNC x0 (N x0) (B x0) N' B' T 0)) 0 0 :=
    (hasDerivAt_comp_val hB hxT hx00).congr_deriv (by ring)
  have hNX : HasDerivAt (fun X => N (xRNC x0 (N x0) (B x0) N' B' 0 X)) (N' * (1 / B x0)) 0 :=
    hasDerivAt_comp_val hN hxX hx00
  have hBX : HasDerivAt (fun X => B (xRNC x0 (N x0) (B x0) N' B' 0 X)) (B' * (1 / B x0)) 0 :=
    hasDerivAt_comp_val hB hxX hx00
  have hT00 : HasDerivAt (fun T => gBarRNC N B x0 (N x0) (B x0) N' B' T 0 0 0) 0 0 := by
    have h1 := ((hNT.fun_pow 2).const_mul (-1 : ℝ)).mul_const ((1 / N x0) ^ 2)
    have h2 := (hBT.fun_pow 2).fun_mul
      ((hid0.const_mul (-(N' / (N x0 * B x0 ^ 2)))).fun_pow 2)
    refine ((h1.fun_add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun T => by dsimp only; rw [gBarRNC_00]; ring)).congr_deriv ?_
    simp [hx00]
  have hT01 : HasDerivAt (fun T => gBarRNC N B x0 (N x0) (B x0) N' B' T 0 0 1) 0 0 := by
    have h1 := ((hNT.fun_pow 2).const_mul (-1 : ℝ)).fun_mul
      ((hid0.const_mul (-(N' / (N x0 ^ 2 * B x0)))).const_mul (1 / N x0))
    have h2 := (hBT.fun_pow 2).fun_mul
      ((hid0.const_mul (-(N' / (N x0 * B x0 ^ 2)))).mul_const (1 / B x0))
    refine ((h1.fun_add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun T => by dsimp only; rw [gBarRNC_01]; ring)).congr_deriv ?_
    simp only [hx00, mul_zero, zero_mul, zero_add, mul_one]
    field_simp [hN0, hB0]; ring
  have hT11 : HasDerivAt (fun T => gBarRNC N B x0 (N x0) (B x0) N' B' T 0 1 1) 0 0 := by
    have h1 := ((hNT.fun_pow 2).const_mul (-1 : ℝ)).fun_mul
      ((hid0.const_mul (-(N' / (N x0 ^ 2 * B x0)))).fun_pow 2)
    have h2 := (hBT.fun_pow 2).mul_const ((1 / B x0) ^ 2)
    refine ((h1.fun_add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun T => by dsimp only; rw [gBarRNC_11]; ring)).congr_deriv ?_
    simp [hx00]
  have hX00 : HasDerivAt (fun X => gBarRNC N B x0 (N x0) (B x0) N' B' 0 X 0 0) 0 0 := by
    have hlin := (hasDerivAt_const (0 : ℝ) (1 / N x0)).fun_sub
      (hid0.const_mul (N' / (N x0 ^ 2 * B x0)))
    have hsq := ((hNX.fun_mul hlin).fun_pow 2).const_mul (-1 : ℝ)
    refine (hsq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun X => by dsimp only; rw [gBarRNC_00]; ring)).congr_deriv ?_
    simp only [hx00, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      mul_zero, sub_zero, zero_sub, mul_one]
    field_simp [hN0, hB0]; ring
  have hX01 : HasDerivAt (fun X => gBarRNC N B x0 (N x0) (B x0) N' B' 0 X 0 1) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun X => by dsimp only; rw [gBarRNC_01]; ring)
  have hX11 : HasDerivAt (fun X => gBarRNC N B x0 (N x0) (B x0) N' B' 0 X 1 1) 0 0 := by
    have hlin := (hasDerivAt_const (0 : ℝ) (1 / B x0)).fun_sub
      (hid0.const_mul (B' / B x0 ^ 3))
    have hsq := (hBX.fun_mul hlin).fun_pow 2
    refine (hsq.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun X => by dsimp only; rw [gBarRNC_11]; ring)).congr_deriv ?_
    simp only [hx00, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      mul_zero, sub_zero, zero_sub, mul_one]
    field_simp [hB0]; ring
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · exact hT00
    · exact hT01
    · exact hT01.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun T => gBarRNC_10 N B x0 (N x0) (B x0) N' B' T 0)
    · exact hT11
  · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · exact hX00
    · exact hX01
    · exact hX01.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun X => gBarRNC_10 N B x0 (N x0) (B x0) N' B' 0 X)
    · exact hX11

private lemma GammaBarRNC_eq_zero {N B : ℝ → ℝ} {x0 N' B' : ℝ}
    (hN0 : N x0 ≠ 0) (hB0 : B x0 ≠ 0)
    (hN : HasDerivAt N N' x0) (hB : HasDerivAt B B' x0) :
    (∀ c a b : Fin 2, d_gBarRNC N B x0 (N x0) (B x0) N' B' c a b = 0) ∧
    (∀ a b c : Fin 2, GammaBarRNC N B x0 (N x0) (B x0) N' B' a b c = 0) := by
  obtain ⟨hT, hX⟩ := gBarRNC_derivs_zero hN0 hB0 hN hB
  have hd : ∀ c a b : Fin 2, d_gBarRNC N B x0 (N x0) (B x0) N' B' c a b = 0 := by
    intro c a b
    rcases fin2_cases c with rfl | rfl
    · exact (hT a b).deriv
    · exact (hX a b).deriv
  refine ⟨hd, fun a b c => ?_⟩
  unfold GammaBarRNC
  simp [hd]

private lemma rnc_geodesic_zero_accel {N B N' B' T T' T'' X X' X'' : ℝ → ℝ} {x0 : ℝ}
    (hN0 : N x0 ≠ 0) (hB0 : B x0 ≠ 0)
    (hT0 : T 0 = 0) (hX0 : X 0 = 0)
    (hTX : ∀ τ, HasDerivAt T (T' τ) τ ∧ HasDerivAt X (X' τ) τ)
    (hTX' : HasDerivAt T' (T'' 0) 0 ∧ HasDerivAt X' (X'' 0) 0) :
    let t : ℝ → ℝ := fun τ => tRNC (N x0) (B x0) (N' x0) (T τ) (X τ)
    let x : ℝ → ℝ := fun τ => xRNC x0 (N x0) (B x0) (N' x0) (B' x0) (T τ) (X τ)
    let t' : ℝ → ℝ := fun τ =>
      (1 / N x0) * T' τ - (N' x0 / (N x0 ^ 2 * B x0)) * (T' τ * X τ + T τ * X' τ)
    let x' : ℝ → ℝ := fun τ =>
      (1 / B x0) * X' τ - (N' x0 / (N x0 * B x0 ^ 2)) * (T τ * T' τ) -
        (B' x0 / B x0 ^ 3) * (X τ * X' τ)
    let t''0 : ℝ := (1 / N x0) * T'' 0 - 2 * (N' x0 / (N x0 ^ 2 * B x0)) * (T' 0 * X' 0)
    let x''0 : ℝ := (1 / B x0) * X'' 0 - (N' x0 / (N x0 * B x0 ^ 2)) * T' 0 ^ 2 -
      (B' x0 / B x0 ^ 3) * X' 0 ^ 2
    t 0 = 0 ∧ x 0 = x0 ∧
    (∀ τ, HasDerivAt t (t' τ) τ ∧ HasDerivAt x (x' τ) τ) ∧
    HasDerivAt t' t''0 0 ∧ HasDerivAt x' x''0 0 ∧
    metricNorm2 N B x t' x' 0 = -(T' 0 ^ 2) + X' 0 ^ 2 ∧
    t''0 + 2 * Gamma0_01 N N' (x 0) * t' 0 * x' 0 = T'' 0 / N x0 ∧
    x''0 + Gamma1_00 N N' B (x 0) * t' 0 ^ 2 + Gamma1_11 B B' (x 0) * x' 0 ^ 2 = X'' 0 / B x0 ∧
    (t''0 + 2 * Gamma0_01 N N' (x 0) * t' 0 * x' 0 = 0 ↔ T'' 0 = 0) ∧
    (x''0 + Gamma1_00 N N' B (x 0) * t' 0 ^ 2 + Gamma1_11 B B' (x 0) * x' 0 ^ 2 = 0 ↔ X'' 0 = 0) := by
  intro t x t' x' t''0 x''0
  have ht0 : t 0 = 0 := by dsimp only [t, tRNC]; rw [hT0, hX0]; ring
  have hx0 : x 0 = x0 := by dsimp only [x, xRNC]; rw [hT0, hX0]; ring
  have h1st : ∀ τ, HasDerivAt t (t' τ) τ ∧ HasDerivAt x (x' τ) τ := fun τ => by
    obtain ⟨hTd, hXd⟩ := hTX τ
    refine ⟨?_, ?_⟩
    · have h1 := hTd.div_const (N x0)
      have h2 := (hTd.fun_mul hXd).const_mul (N' x0 / (N x0 ^ 2 * B x0))
      refine ((h1.fun_sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by dsimp only [t, tRNC]; ring)).congr_deriv ?_
      dsimp only [t']; ring
    · have h1 := (hXd.div_const (B x0)).const_add x0
      have h2 := (hTd.fun_pow 2).const_mul ((1 / 2 : ℝ) * (N' x0 / (N x0 * B x0 ^ 2)))
      have h3 := (hXd.fun_pow 2).const_mul ((1 / 2 : ℝ) * (B' x0 / B x0 ^ 3))
      refine ((h1.fun_sub h2).fun_sub h3).congr_deriv ?_
      simp only [x', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  obtain ⟨hTd0, hXd0⟩ := hTX 0
  obtain ⟨hT'd0, hX'd0⟩ := hTX'
  have ht'd : HasDerivAt t' t''0 0 := by
    have h1 := hT'd0.const_mul (1 / N x0)
    have h2 := ((hT'd0.fun_mul hXd0).fun_add (hTd0.fun_mul hX'd0)).const_mul (N' x0 / (N x0 ^ 2 * B x0))
    refine (h1.fun_sub h2).congr_deriv ?_
    dsimp only [t''0]; rw [hT0, hX0]; ring
  have hx'd : HasDerivAt x' x''0 0 := by
    have h1 := hX'd0.const_mul (1 / B x0)
    have h2 := (hTd0.fun_mul hT'd0).const_mul (N' x0 / (N x0 * B x0 ^ 2))
    have h3 := (hXd0.fun_mul hX'd0).const_mul (B' x0 / B x0 ^ 3)
    refine ((h1.fun_sub h2).fun_sub h3).congr_deriv ?_
    dsimp only [x''0]; rw [hT0, hX0]; ring
  have hnorm : metricNorm2 N B x t' x' 0 = -(T' 0 ^ 2) + X' 0 ^ 2 := by
    unfold metricNorm2; rw [hx0]; dsimp only [t', x']; rw [hT0, hX0]
    field_simp [hN0, hB0]; try ring
  have hgt_eq : t''0 + 2 * Gamma0_01 N N' (x 0) * t' 0 * x' 0 = T'' 0 / N x0 := by
    rw [hx0]; unfold Gamma0_01; dsimp only [t''0, t', x']; rw [hT0, hX0]
    field_simp [hN0, hB0]; try ring
  have hgx_eq : x''0 + Gamma1_00 N N' B (x 0) * t' 0 ^ 2 + Gamma1_11 B B' (x 0) * x' 0 ^ 2 =
      X'' 0 / B x0 := by
    rw [hx0]; unfold Gamma1_00 Gamma1_11; dsimp only [x''0, t', x']; rw [hT0, hX0]
    field_simp [hN0, hB0]; try ring
  exact ⟨ht0, hx0, h1st, ht'd, hx'd, hnorm, hgt_eq, hgx_eq,
    by rw [hgt_eq]; exact div_eq_zero_iff.trans (or_iff_left hN0),
    by rw [hgx_eq]; exact div_eq_zero_iff.trans (or_iff_left hB0)⟩

private lemma schw_rnc_and_tidal_contrast {G M r0 : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hrr : 2 * G * M < r0) :
    let r_s := 2 * G * M
    let N := lapseSchw r_s
    let N' := lapseSchw' r_s
    let B := B_schw r_s
    let B' := B_schw' r_s
    0 < N r0 ∧ 0 < B r0 ∧ HasDerivAt N (N' r0) r0 ∧ HasDerivAt B (B' r0) r0 ∧
    gBarRNC N B r0 (N r0) (B r0) (N' r0) (B' r0) 0 0 = eta2 ∧
    (∀ c a b : Fin 2, d_gBarRNC N B r0 (N r0) (B r0) (N' r0) (B' r0) c a b = 0) ∧
    (∀ a b c : Fin 2, GammaBarRNC N B r0 (N r0) (B r0) (N' r0) (B' r0) a b c = 0) ∧
    Gamma1_00 N N' B r0 = (1 - r_s / r0) * (G * M / r0 ^ 2) ∧
    0 < Gamma1_00 N N' B r0 ∧
    HasDerivAt (fun r => Gamma1_00 N N' B r) (-r_s / r0 ^ 3 + 3 * r_s ^ 2 / (2 * r0 ^ 4)) r0 ∧
    ((-r_s / r0 ^ 3 + 3 * r_s ^ 2 / (2 * r0 ^ 4)) +
        Gamma1_11 B B' r0 * Gamma1_00 N N' B r0 -
        Gamma1_00 N N' B r0 * Gamma0_01 N N' r0) / (N r0 ^ 2) = -(2 * G * M / r0 ^ 3) ∧
    -(2 * G * M / r0 ^ 3) < 0 ∧
    HasDerivAt (fun r => -(G * M / r ^ 2)) (2 * G * M / r0 ^ 3) r0 ∧
    0 < 2 * G * M / r0 ^ 3 := by
  intro r_s N N' B B'
  have hrs_pos : 0 < r_s := by dsimp only [r_s]; positivity
  have hr0_pos : 0 < r0 := by linarith
  have hrad0 : 0 < 1 - r_s / r0 := by
    have : r_s / r0 < 1 := (div_lt_one hr0_pos).mpr hrr
    linarith
  have hN0_pos : 0 < N r0 := Real.sqrt_pos.mpr hrad0
  have hB0_pos : 0 < B r0 := by dsimp only [B, B_schw]; exact div_pos one_pos hN0_pos
  have hid : HasDerivAt (fun u : ℝ => u) 1 r0 := hasDerivAt_id r0
  have hdiv : HasDerivAt (fun u : ℝ => 1 - r_s / u) (r_s / r0 ^ 2) r0 := by
    refine ((hasDerivAt_const r0 (1 : ℝ)).fun_sub ((hasDerivAt_const r0 r_s).fun_div hid hr0_pos.ne')).congr_deriv ?_
    ring
  have hN_der : HasDerivAt N (N' r0) r0 := by
    have hs := hdiv.sqrt hrad0.ne'
    have hfun : (fun u => Real.sqrt (1 - r_s / u)) = N := rfl
    rw [hfun] at hs
    refine hs.congr_deriv ?_; dsimp only [N', N, lapseSchw', lapseSchw]; ring
  have hB_der : HasDerivAt B (B' r0) r0 := by
    have hd := (hasDerivAt_const r0 (1 : ℝ)).fun_div hN_der hN0_pos.ne'
    have hfun : (fun u => 1 / N u) = B := rfl
    rw [hfun] at hd
    refine hd.congr_deriv ?_; dsimp only [B', N', N, B_schw']; ring
  have hG_any : ∀ r : ℝ, r_s < r →
      Gamma0_01 N N' r = r_s / (2 * r ^ 2 * (1 - r_s / r)) ∧
      Gamma1_00 N N' B r = (1 - r_s / r) * (r_s / (2 * r ^ 2)) ∧
      Gamma1_11 B B' r = -(r_s / (2 * r ^ 2 * (1 - r_s / r))) := by
    intro r hr
    have hrp : 0 < r := by linarith
    have hrad : 0 < 1 - r_s / r := by
      have : r_s / r < 1 := (div_lt_one hrp).mpr hr
      linarith
    have hNp : 0 < lapseSchw r_s r := Real.sqrt_pos.mpr hrad
    have hN2 : lapseSchw r_s r ^ 2 = 1 - r_s / r := Real.sq_sqrt hrad.le
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [N, N']; unfold Gamma0_01 lapseSchw'
      rw [div_div,
        show 2 * r ^ 2 * lapseSchw r_s r * lapseSchw r_s r = 2 * r ^ 2 * lapseSchw r_s r ^ 2 by ring,
        hN2]
    · have h1 : Gamma1_00 N N' B r = lapseSchw r_s r ^ 2 * (r_s / (2 * r ^ 2)) := by
        dsimp only [N, N', B]; unfold Gamma1_00 lapseSchw' B_schw
        field_simp [hNp.ne', hrp.ne']
      rw [h1, hN2]
    · have h1 : Gamma1_11 B B' r = -(r_s / (2 * r ^ 2 * lapseSchw r_s r ^ 2)) := by
        dsimp only [B, B']; unfold Gamma1_11 B_schw B_schw' lapseSchw'
        field_simp [hNp.ne', hrp.ne']
      rw [h1, hN2]
  obtain ⟨hd_zero, hGam_zero⟩ := GammaBarRNC_eq_zero hN0_pos.ne' hB0_pos.ne' hN_der hB_der
  obtain ⟨hG01_0, hG100_0, hG111_0⟩ := hG_any r0 hrr
  have hG100_GM : Gamma1_00 N N' B r0 = (1 - r_s / r0) * (G * M / r0 ^ 2) := by
    rw [hG100_0]; dsimp only [r_s]; ring
  have hG100_pos : 0 < Gamma1_00 N N' B r0 := by
    rw [hG100_GM]; exact mul_pos hrad0 (div_pos (mul_pos hG hM) (sq_pos_of_pos hr0_pos))
  have hG100_der : HasDerivAt (fun r => Gamma1_00 N N' B r)
      (-r_s / r0 ^ 3 + 3 * r_s ^ 2 / (2 * r0 ^ 4)) r0 := by
    have h2r2_ne : (2 : ℝ) * r0 ^ 2 ≠ 0 := by positivity
    have hf2 : HasDerivAt (fun r : ℝ => r_s / (2 * r ^ 2)) (-r_s / r0 ^ 3) r0 := by
      refine ((hasDerivAt_const r0 r_s).fun_div ((hid.fun_pow 2).const_mul 2) h2r2_ne).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [hr0_pos.ne']; try ring
    have hprod : HasDerivAt (fun r : ℝ => (1 - r_s / r) * (r_s / (2 * r ^ 2)))
        (-r_s / r0 ^ 3 + 3 * r_s ^ 2 / (2 * r0 ^ 4)) r0 := by
      refine (hdiv.fun_mul hf2).congr_deriv ?_
      field_simp [hr0_pos.ne']; try ring
    exact hprod.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hrr) fun r hr => (hG_any r hr).2.1)
  have hR_ortho : ((-r_s / r0 ^ 3 + 3 * r_s ^ 2 / (2 * r0 ^ 4)) +
      Gamma1_11 B B' r0 * Gamma1_00 N N' B r0 -
      Gamma1_00 N N' B r0 * Gamma0_01 N N' r0) / (N r0 ^ 2) = -(2 * G * M / r0 ^ 3) := by
    have hN2 : N r0 ^ 2 = 1 - r_s / r0 := Real.sq_sqrt hrad0.le
    rw [hG01_0, hG100_0, hG111_0, hN2]
    dsimp only [r_s] at hrad0 ⊢
    field_simp [hr0_pos.ne', hrad0.ne']; try ring
  have htidal_pos : 0 < 2 * G * M / r0 ^ 3 := by positivity
  have hdev_der : HasDerivAt (fun r : ℝ => -(G * M / r ^ 2)) (2 * G * M / r0 ^ 3) r0 := by
    have hr2_ne : r0 ^ 2 ≠ 0 := pow_ne_zero 2 hr0_pos.ne'
    have h1 := ((hasDerivAt_const r0 (G * M)).fun_div (hid.fun_pow 2) hr2_ne).const_mul (-1 : ℝ)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by ring)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hr0_pos.ne']; try ring
  exact ⟨hN0_pos, hB0_pos, hN_der, hB_der, gBarRNC_at_zero hN0_pos.ne' hB0_pos.ne',
    hd_zero, hGam_zero, hG100_GM, hG100_pos, hG100_der, hR_ortho,
    neg_lt_zero.mpr htidal_pos, hdev_der, htidal_pos⟩


/-! ### §2.2 Pillar 2: Exact Finite-`m` 3D `FCC` Mass Universality (Resolving `QUA-080`) -/

/-- Inverse inertial mass `d²E/dk_i² |_{k=0}` of the 3D `FCC` Wilson-4 Dirac walk along axis `i`. -/
noncomputable def fccInvInertMass (r4 m : ℝ) (i : Fin 3) : ℝ :=
  deriv (fun s => deriv (fun t => FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i t)) s) 0

/-- Inertial mass `m_inert = (d²E/dk_i² |_{k=0})⁻¹` of the 3D `FCC` Wilson-4 Dirac walk along axis `i`. -/
noncomputable def fccInertMass (r4 m : ℝ) (i : Fin 3) : ℝ :=
  (fccInvInertMass r4 m i)⁻¹

/-- Rest-frame gravitational force `F_grav = -d/dx E_FCC(m √(1 + 2 Φ(x)), 0) |_{x = x0}`. -/
noncomputable def fccGravForce (r4 m : ℝ) (Phi : ℝ → ℝ) (x0 : ℝ) : ℝ :=
  -deriv (fun x => FCCDiracWalk3D.fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0) x0

private lemma fcc3D_finite_mass_universality {r4 m x0 gPhi : ℝ} {Phi : ℝ → ℝ}
    (hm : 0 < m) (hPhi0 : Phi x0 = 0) (hPhi : HasDerivAt Phi gPhi x0) (i : Fin 3) :
    FCCDiracWalk3D.fccEnergyW4 r4 m 0 = m ∧
    HasDerivAt (fun s => deriv (fun t => FCCDiracWalk3D.fccEnergyW4 r4 m (Function.update 0 i t)) s) (1 / m) 0 ∧
    fccInvInertMass r4 m i = 1 / m ∧
    fccInertMass r4 m i = m ∧
    FCCDiracWalk3D.fccEnergyW4 r4 m 0 / fccInertMass r4 m i = 1 ∧
    HasDerivAt (fun x => FCCDiracWalk3D.fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0) (m * gPhi) x0 ∧
    fccGravForce r4 m Phi x0 = -(m * gPhi) ∧
    fccInvInertMass r4 m i * fccGravForce r4 m Phi x0 = -gPhi := by
  have hE0 : FCCDiracWalk3D.fccEnergyW4 r4 m 0 = m := FCCDiracWalk3D.fccEnergyW4_zero r4 m hm.le
  have h2nd := FCCDiracWalk3D.fccEnergyW4_second_deriv_at_zero r4 m hm i
  have hinv : fccInvInertMass r4 m i = 1 / m := h2nd.deriv
  have hmi : fccInertMass r4 m i = m := by unfold fccInertMass; rw [hinv, one_div, inv_inv]
  have hratio : FCCDiracWalk3D.fccEnergyW4 r4 m 0 / fccInertMass r4 m i = 1 := by
    rw [hE0, hmi, div_self hm.ne']
  have hfun_eq : (fun x => FCCDiracWalk3D.fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0) =
      (fun x => m * Real.sqrt (1 + 2 * Phi x)) := by
    funext x
    exact FCCDiracWalk3D.fccEnergyW4_zero r4 _ (mul_nonneg hm.le (Real.sqrt_nonneg _))
  have hder_E : HasDerivAt (fun x => FCCDiracWalk3D.fccEnergyW4 r4 (m * Real.sqrt (1 + 2 * Phi x)) 0)
      (m * gPhi) x0 := by
    rw [hfun_eq]
    have h1 : HasDerivAt (fun x => 1 + 2 * Phi x) (2 * gPhi) x0 := (hPhi.const_mul 2).const_add 1
    have hpos : 1 + 2 * Phi x0 ≠ 0 := by rw [hPhi0]; norm_num
    have h2 : HasDerivAt (fun x => Real.sqrt (1 + 2 * Phi x)) gPhi x0 := by
      refine (h1.sqrt hpos).congr_deriv ?_
      rw [hPhi0, mul_zero, add_zero, Real.sqrt_one, mul_one]; ring
    exact h2.const_mul m
  have hF : fccGravForce r4 m Phi x0 = -(m * gPhi) := by
    unfold fccGravForce; rw [hder_E.deriv]
  have hacc : fccInvInertMass r4 m i * fccGravForce r4 m Phi x0 = -gPhi := by
    rw [hinv, hF]; field_simp [hm.ne']
  exact ⟨hE0, h2nd, hinv, hmi, hratio, hder_E, hF, hacc⟩


/-! ### §2.3 Pillar 3: Derived `E_{12}` `64D` Gauge-Spacetime Commutativity and 16-Species Free Fall -/

/-- Explicit `64 x 64` unitary permutation matrix implementing `SpinorAndDirac.permB`. -/
def permBMat : Matrix (Fin 16 × (Fin 2 × Fin 2)) (Fin 2 × Fin 16 × Fin 2) ℂ :=
  Matrix.of fun y x => if x = permB.symm y then 1 else 0

/-- Native `E_{12}` `64D` lift `I_2 ⊗ (G16 ⊗ I_2)` of an `E_8` `copy1` gauge generator `G16`
(matching `T64 0..7` and `PF16_64` on `Fin 2 × Fin 16 × Fin 2`). -/
def gaugeOp64 (G16 : Matrix (Fin 16) (Fin 16) ℂ) :
    Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (G16 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Native `64D` `E_{12}` `Spin(1,3)` rotation generators built directly from `T64 10, T64 11`. -/
noncomputable def J_su2_64 : Fin 3 → Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ
  | 0 => (1 / 2 : ℂ) • T64 10
  | 1 => (1 / 2 : ℂ) • T64 11
  | 2 => (1 / 2 : ℂ) • (T64 10 * T64 11)

/-- Native `64D` `E_{12}` `Spin(1,3)` boost generators built directly from `T64 9, T64 10, T64 11`. -/
noncomputable def K_boost_64 : Fin 3 → Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ
  | 0 => (1 / 2 : ℂ) • (Complex.I • (T64 9 * T64 10 * T64 11))
  | 1 => (1 / 2 : ℂ) • (Complex.I • T64 9)
  | 2 => (1 / 2 : ℂ) • ((-Complex.I) • (T64 9 * T64 10))

/-- Native `64D` `E_{12}` Dirac gamma matrices built directly from `Z32_64` and `K_boost_64`. -/
noncomputable def gamma_p_64 : Fin 4 → Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ
  | 0 => Z32_64
  | 1 => (2 : ℕ) • (Z32_64 * K_boost_64 0)
  | 2 => (2 : ℕ) • (Z32_64 * K_boost_64 1)
  | 3 => (2 : ℕ) • (Z32_64 * K_boost_64 2)

/-- Native `64D` `E_{12}` Dirac alpha matrices `α_i = γ^0 γ^{i+1}` built directly from `T64 9..11, Z32_64`. -/
noncomputable def alpha_p_64 (i : Fin 3) :
    Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ :=
  gamma_p_64 0 * gamma_p_64 ⟨i.val + 1, by omega⟩

/-- `4D` spinor Dirac alpha matrices `α_i = γ_p 0 * γ_p (i + 1)` from `SpinorAndDirac.gamma_p`. -/
noncomputable def alpha_p_4 (i : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  gamma_p 0 * gamma_p ⟨i.val + 1, by omega⟩

/-- Native `64D` `E_{12}` 3D `FCC` Wilson-4 Dirac Hamiltonian built directly from `T64 9..11`,
`Z32_64`, `FCCDiracWalk3D.fccSinVec`, and `FCCDiracWalk3D.fccWilson4`. -/
noncomputable def H_FCC_E12_64 (r4 m : ℝ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ :=
  ∑ i : Fin 3, (FCCDiracWalk3D.fccSinVec k i : ℂ) • alpha_p_64 i +
    ((m + FCCDiracWalk3D.fccWilson4 r4 k : ℝ) : ℂ) • Z32_64

/-- `4D` spinor block of `H_FCC_E12_64` built from `SpinorAndDirac.gamma_p`. -/
noncomputable def H_FCC_E12_4 (r4 m : ℝ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ i : Fin 3, (FCCDiracWalk3D.fccSinVec k i : ℂ) • alpha_p_4 i +
    ((m + FCCDiracWalk3D.fccWilson4 r4 k : ℝ) : ℂ) • gamma0_p

/-- `64D` `E_{12}` pullback of `FCCDiracWalk3D.H_FCC_W4` via `permB⁻¹`. -/
noncomputable def H_FCC_W4_64 (r4 m : ℝ) (k : Fin 3 → ℝ) :
    Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ :=
  Matrix.reindex permB.symm permB.symm
    ((1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ FCCDiracWalk3D.H_FCC_W4 r4 m k)

/-- Native `64D` single-species state for `E_8` `copy1` fermion root `s : Fin 16` and `4`-spinor `ψ4`. -/
def speciesState64 (s : Fin 16) (ψ4 : Fin 2 × Fin 2 → ℂ) : Fin 2 × Fin 16 × Fin 2 → ℂ :=
  fun x => kronState16x4 (Pi.single s (1 : ℂ) : Fin 16 → ℂ) ψ4 (permB x)

private lemma reindex_permB_kron_C
    (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 16) (Fin 16) ℂ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex permB permB (X ⊗ₖ (Y ⊗ₖ Z)) = Y ⊗ₖ (X ⊗ₖ Z) := by
  ext ⟨b1, a1, c1⟩ ⟨b2, a2, c2⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, permB, Equiv.coe_fn_symm_mk,
    Matrix.kronecker_apply]
  ring

private lemma reindex_permB_mul
    (A B : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ) :
    Matrix.reindex permB permB (A * B) =
      Matrix.reindex permB permB A * Matrix.reindex permB permB B := by
  rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ permB]
  exact map_mul (Matrix.reindexAlgEquiv ℂ ℂ permB) A B

private lemma reindex_permB_add
    (A B : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ) :
    Matrix.reindex permB permB (A + B) =
      Matrix.reindex permB permB A + Matrix.reindex permB permB B := by
  rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ permB]
  exact map_add (Matrix.reindexAlgEquiv ℂ ℂ permB) A B

private lemma reindex_permB_smul (c : ℂ)
    (A : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ) :
    Matrix.reindex permB permB (c • A) = c • Matrix.reindex permB permB A := by
  rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ permB]
  exact map_smul (Matrix.reindexAlgEquiv ℂ ℂ permB) c A

private lemma reindex_permB_one :
    Matrix.reindex permB permB (1 : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ) = 1 := by
  rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ permB]
  exact map_one (Matrix.reindexAlgEquiv ℂ ℂ permB)

private lemma reindex_permB_pow
    (A : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ) (n : ℕ) :
    Matrix.reindex permB permB (A ^ n) = (Matrix.reindex permB permB A) ^ n := by
  rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ permB]
  exact map_pow (Matrix.reindexAlgEquiv ℂ ℂ permB) A n

private lemma reindex_permB_conjTranspose
    (A : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ) :
    Matrix.reindex permB permB Aᴴ = (Matrix.reindex permB permB A)ᴴ := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.conjTranspose_apply]

private lemma permBMat_props :
    permBMatᴴ = permBMatᵀ ∧
    permBMat * permBMatᵀ = 1 ∧
    permBMatᵀ * permBMat = 1 ∧
    (∀ A : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ,
      permBMat * A * permBMatᵀ = Matrix.reindex permB permB A) ∧
    (∀ B : Matrix (Fin 16 × (Fin 2 × Fin 2)) (Fin 16 × (Fin 2 × Fin 2)) ℂ,
      permBMatᵀ * B * permBMat = Matrix.reindex permB.symm permB.symm B) := by
  have hdag : permBMatᴴ = permBMatᵀ := by
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, permBMat, Matrix.of_apply]
    split_ifs <;> simp
  have hmulL : ∀ A : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ,
      ∀ y z, (permBMat * A) y z = A (permB.symm y) z := by
    intro A y z
    simp only [Matrix.mul_apply, permBMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hconj : ∀ A : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ,
      permBMat * A * permBMatᵀ = Matrix.reindex permB permB A := by
    intro A
    ext y w
    rw [Matrix.mul_apply]
    simp_rw [hmulL]
    simp only [Matrix.transpose_apply, permBMat, Matrix.of_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.reindex_apply, Matrix.submatrix_apply]
  have hPPt : permBMat * permBMatᵀ = 1 := by
    have h1 := hconj 1
    rw [Matrix.mul_one] at h1
    rw [h1, reindex_permB_one]
  have hPtP : permBMatᵀ * permBMat = 1 := by
    ext x z
    have hiff : ∀ u : Fin 2 × Fin 16 × Fin 2, ∀ y : Fin 16 × (Fin 2 × Fin 2),
        (u = permB.symm y) ↔ (y = permB u) := fun u y =>
      ⟨fun h => by rw [h, permB.apply_symm_apply], fun h => by rw [h, permB.symm_apply_apply]⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, permBMat, Matrix.of_apply, hiff,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      permB.injective.eq_iff, Matrix.one_apply]
  have hconj_inv : ∀ B : Matrix (Fin 16 × (Fin 2 × Fin 2)) (Fin 16 × (Fin 2 × Fin 2)) ℂ,
      permBMatᵀ * B * permBMat = Matrix.reindex permB.symm permB.symm B := by
    intro B
    have h1 := hconj (Matrix.reindex permB.symm permB.symm B)
    have hinv : Matrix.reindex permB permB (Matrix.reindex permB.symm permB.symm B) = B := by
      ext y w; simp [Matrix.reindex_apply]
    rw [hinv] at h1
    calc permBMatᵀ * B * permBMat
        = permBMatᵀ * (permBMat * Matrix.reindex permB.symm permB.symm B * permBMatᵀ) * permBMat := by
            rw [h1]
      _ = (permBMatᵀ * permBMat) * Matrix.reindex permB.symm permB.symm B * (permBMatᵀ * permBMat) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.reindex permB.symm permB.symm B := by rw [hPtP, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hdag, hPPt, hPtP, hconj, hconj_inv⟩

private lemma reindex_permB_gaugeOp64 (G16 : Matrix (Fin 16) (Fin 16) ℂ) :
    Matrix.reindex permB permB (gaugeOp64 G16) = internalOp64 G16 := by
  unfold gaugeOp64 internalOp64
  rw [reindex_permB_kron_C, Matrix.one_kronecker_one]

private lemma gaugeOp64_mul (A B : Matrix (Fin 16) (Fin 16) ℂ) :
    gaugeOp64 (A * B) = gaugeOp64 A * gaugeOp64 B := by
  unfold gaugeOp64
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private lemma gaugeOp64_sub (A B : Matrix (Fin 16) (Fin 16) ℂ) :
    gaugeOp64 (A - B) = gaugeOp64 A - gaugeOp64 B := by
  ext ⟨a1, s1, b1⟩ ⟨a2, s2, b2⟩
  simp only [gaugeOp64, Matrix.sub_apply, Matrix.kronecker_apply]; ring

private lemma gaugeOp64_smul (c : ℂ) (A : Matrix (Fin 16) (Fin 16) ℂ) :
    gaugeOp64 (c • A) = c • gaugeOp64 A := by
  ext ⟨a1, s1, b1⟩ ⟨a2, s2, b2⟩
  simp only [gaugeOp64, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply]; ring

private lemma gaugeOp64_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 16) (Fin 16) ℂ) :
    gaugeOp64 (∑ i ∈ s, f i) = ∑ i ∈ s, gaugeOp64 (f i) := by
  ext ⟨a1, s1, b1⟩ ⟨a2, s2, b2⟩
  simp only [gaugeOp64, Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum, Finset.sum_mul]

private lemma gaugeOp64_conjTranspose (A : Matrix (Fin 16) (Fin 16) ℂ) :
    (gaugeOp64 A)ᴴ = gaugeOp64 Aᴴ := by
  unfold gaugeOp64
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

private lemma reindex_permB_spin13_and_dirac :
    (∀ a : Fin 3, Matrix.reindex permB permB (J_su2_64 a) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ J_su2 a) ∧
    (∀ a : Fin 3, Matrix.reindex permB permB (K_boost_64 a) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ K_boost a) ∧
    (∀ μ : Fin 4, Matrix.reindex permB permB (gamma_p_64 μ) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ gamma_p μ) ∧
    (∀ i : Fin 3, Matrix.reindex permB permB (alpha_p_64 i) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ alpha_p_4 i) ∧
    (∀ r4 m k, Matrix.reindex permB permB (H_FCC_E12_64 r4 m k) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ H_FCC_E12_4 r4 m k) ∧
    (∀ r4 m k, Matrix.reindex permB permB (H_FCC_W4_64 r4 m k) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ FCCDiracWalk3D.H_FCC_W4 r4 m k) := by
  obtain ⟨_, _, ⟨_, _, h9, h10, h11, _, hz, _⟩, _⟩ :=
    E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac
  have hJ : ∀ a : Fin 3, Matrix.reindex permB permB (J_su2_64 a) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ J_su2 a := by
    intro a; fin_cases a
    · dsimp only [J_su2_64, J_su2]
      simp only [reindex_permB_smul, h10, Matrix.kronecker_smul]
    · dsimp only [J_su2_64, J_su2]
      simp only [reindex_permB_smul, h11, Matrix.kronecker_smul]
    · dsimp only [J_su2_64, J_su2]
      simp only [reindex_permB_smul, reindex_permB_mul, h10, h11,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kronecker_smul]
  have hK : ∀ a : Fin 3, Matrix.reindex permB permB (K_boost_64 a) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ K_boost a := by
    intro a; fin_cases a
    · dsimp only [K_boost_64, K_boost]
      simp only [reindex_permB_smul, reindex_permB_mul, h9, h10, h11,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kronecker_smul]
    · dsimp only [K_boost_64, K_boost]
      simp only [reindex_permB_smul, h9, Matrix.kronecker_smul]
    · dsimp only [K_boost_64, K_boost]
      simp only [reindex_permB_smul, reindex_permB_mul, h9, h10,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kronecker_smul]
  have hgam : ∀ μ : Fin 4, Matrix.reindex permB permB (gamma_p_64 μ) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ gamma_p μ := by
    intro μ; fin_cases μ
    · exact hz
    · dsimp only [gamma_p_64, gamma_p]
      rw [two_smul, two_smul, reindex_permB_add, reindex_permB_mul, hz, hK 0,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.kronecker_add]; rfl
    · dsimp only [gamma_p_64, gamma_p]
      rw [two_smul, two_smul, reindex_permB_add, reindex_permB_mul, hz, hK 1,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.kronecker_add]; rfl
    · dsimp only [gamma_p_64, gamma_p]
      rw [two_smul, two_smul, reindex_permB_add, reindex_permB_mul, hz, hK 2,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.kronecker_add]; rfl
  have halp : ∀ i : Fin 3, Matrix.reindex permB permB (alpha_p_64 i) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ alpha_p_4 i := by
    intro i
    unfold alpha_p_64 alpha_p_4
    rw [reindex_permB_mul, hgam 0, hgam ⟨i.val + 1, by omega⟩,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hHE : ∀ r4 m k, Matrix.reindex permB permB (H_FCC_E12_64 r4 m k) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ H_FCC_E12_4 r4 m k := by
    intro r4 m k
    unfold H_FCC_E12_64 H_FCC_E12_4
    rw [Fin.sum_univ_three, Fin.sum_univ_three,
      reindex_permB_add, reindex_permB_add, reindex_permB_add,
      reindex_permB_smul, reindex_permB_smul, reindex_permB_smul, reindex_permB_smul,
      halp 0, halp 1, halp 2, hz]
    simp only [← Matrix.kronecker_smul, ← Matrix.kronecker_add]; rfl
  have hHW : ∀ r4 m k, Matrix.reindex permB permB (H_FCC_W4_64 r4 m k) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ FCCDiracWalk3D.H_FCC_W4 r4 m k := by
    intro r4 m k
    unfold H_FCC_W4_64
    ext y w; simp [Matrix.reindex_apply]
  exact ⟨hJ, hK, hgam, halp, hHE, hHW⟩

private lemma comm_of_permB_left_right
    (A64 B64 : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ)
    (G16 : Matrix (Fin 16) (Fin 16) ℂ) (W4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : Matrix.reindex permB permB A64 = G16 ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
    (hB : Matrix.reindex permB permB B64 = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ W4) :
    A64 * B64 = B64 * A64 := by
  apply (Matrix.reindexAlgEquiv ℂ ℂ permB).injective
  change Matrix.reindex permB permB (A64 * B64) = Matrix.reindex permB permB (B64 * A64)
  rw [reindex_permB_mul, reindex_permB_mul, hA, hB,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

private lemma mulVec_speciesState64_of_permB
    (X64 : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ)
    (W4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hX : Matrix.reindex permB permB X64 = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ W4)
    (s : Fin 16) (ψ4 : Fin 2 × Fin 2 → ℂ) :
    X64 *ᵥ speciesState64 s ψ4 = speciesState64 s (W4 *ᵥ ψ4) := by
  ext x
  have h1 : (X64 *ᵥ speciesState64 s ψ4) x =
      ((Matrix.reindex permB permB X64) *ᵥ
        kronState16x4 (Pi.single s (1 : ℂ) : Fin 16 → ℂ) ψ4) (permB x) := by
    simp only [Matrix.mulVec, dotProduct, speciesState64, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp permB.symm]
    exact Finset.sum_congr rfl fun y _ => by simp
  rw [h1, hX, kron_mulVec, Matrix.one_mulVec]
  rfl

private lemma mulVec_pow_speciesState64_of_permB
    (X64 : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ)
    (W4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hX : Matrix.reindex permB permB X64 = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ W4)
    (n : ℕ) (s : Fin 16) (ψ4 : Fin 2 × Fin 2 → ℂ) :
    (X64 ^ n) *ᵥ speciesState64 s ψ4 = speciesState64 s ((W4 ^ n) *ᵥ ψ4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ih, mulVec_speciesState64_of_permB X64 W4 hX]

private lemma clifford4_sq {n : Type*} [Fintype n] [DecidableEq n]
    (A B C D : Matrix n n ℂ) (a b c d : ℂ)
    (hA : A * A = 1) (hB : B * B = 1) (hC : C * C = 1) (hD : D * D = 1)
    (hAB : A * B + B * A = 0) (hAC : A * C + C * A = 0) (hAD : A * D + D * A = 0)
    (hBC : B * C + C * B = 0) (hBD : B * D + D * B = 0) (hCD : C * D + D * C = 0) :
    (a • A + b • B + c • C + d • D) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • 1 := by
  have hBA : B * A = -(A * B) := eq_neg_of_add_eq_zero_right hAB
  have hCA : C * A = -(A * C) := eq_neg_of_add_eq_zero_right hAC
  have hDA : D * A = -(A * D) := eq_neg_of_add_eq_zero_right hAD
  have hCB : C * B = -(B * C) := eq_neg_of_add_eq_zero_right hBC
  have hDB : D * B = -(B * D) := eq_neg_of_add_eq_zero_right hBD
  have hDC : D * C = -(C * D) := eq_neg_of_add_eq_zero_right hCD
  rw [sq]
  simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hA, hB, hC, hD, hBA, hCA, hDA, hCB, hDB, hDC, smul_neg]
  rw [mul_comm b a, mul_comm c a, mul_comm d a, mul_comm c b, mul_comm d b, mul_comm d c,
    ← sq a, ← sq b, ← sq c, ← sq d, add_smul, add_smul, add_smul]
  abel

private lemma H_FCC_E12_4_herm_and_sq (r4 m : ℝ) (k : Fin 3 → ℝ) :
    (H_FCC_E12_4 r4 m k)ᴴ = H_FCC_E12_4 r4 m k ∧
    H_FCC_E12_4 r4 m k ^ 2 =
      ((∑ i : Fin 3, FCCDiracWalk3D.fccSinVec k i ^ 2 +
        (m + FCCDiracWalk3D.fccWilson4 r4 k) ^ 2 : ℝ) : ℂ) • 1 := by
  obtain ⟨_, _, _, _, _, ⟨⟨hJK_herm, _, _⟩, ⟨hCl, hHerm, _, _, _⟩, _, hgp0_sq, _, _, _⟩⟩ :=
    E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac
  have hgp0_herm : gamma0_pᴴ = gamma0_p := by
    have h0 := hHerm 0
    change gamma0_p * gamma0_pᴴ * gamma0_p = gamma0_p at h0
    calc gamma0_pᴴ = (gamma0_p * gamma0_p) * gamma0_pᴴ * (gamma0_p * gamma0_p) := by
            rw [hgp0_sq, Matrix.one_mul, Matrix.mul_one]
      _ = gamma0_p * (gamma0_p * gamma0_pᴴ * gamma0_p) * gamma0_p := by simp only [Matrix.mul_assoc]
      _ = gamma0_p * gamma0_p * gamma0_p := by rw [h0]
      _ = gamma0_p := by rw [hgp0_sq, Matrix.one_mul]
  have halp_eq_2K : ∀ i : Fin 3, alpha_p_4 i = (2 : ℕ) • K_boost i := by
    intro i; fin_cases i <;>
    · dsimp only [alpha_p_4, gamma_p]
      rw [two_smul, two_smul, mul_add, ← Matrix.mul_assoc, hgp0_sq, Matrix.one_mul]; rfl
  have halp_herm : ∀ i : Fin 3, (alpha_p_4 i)ᴴ = alpha_p_4 i := fun i => by
    rw [halp_eq_2K i, two_smul, Matrix.conjTranspose_add, (hJK_herm i).2]
  have halp_beta_anti : ∀ i : Fin 3, alpha_p_4 i * gamma0_p + gamma0_p * alpha_p_4 i = 0 := by
    intro i
    have h0i : gamma_p 0 * gamma_p ⟨i.val + 1, by omega⟩ +
        gamma_p ⟨i.val + 1, by omega⟩ * gamma_p 0 = 0 := by
      have hc := hCl 0 ⟨i.val + 1, by omega⟩
      have hne : (0 : Fin 4) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne, ↓reduceIte, zero_smul] at hc
      exact hc
    unfold alpha_p_4
    change gamma_p 0 * gamma_p ⟨i.val + 1, by omega⟩ * gamma_p 0 +
      gamma_p 0 * (gamma_p 0 * gamma_p ⟨i.val + 1, by omega⟩) = 0
    calc gamma_p 0 * gamma_p ⟨i.val + 1, by omega⟩ * gamma_p 0 +
          gamma_p 0 * (gamma_p 0 * gamma_p ⟨i.val + 1, by omega⟩)
        = gamma_p 0 * (gamma_p ⟨i.val + 1, by omega⟩ * gamma_p 0 +
            gamma_p 0 * gamma_p ⟨i.val + 1, by omega⟩) := by rw [mul_add, Matrix.mul_assoc]
      _ = gamma_p 0 * 0 := by rw [add_comm, h0i]
      _ = 0 := Matrix.mul_zero _
  have halp_anti : ∀ i j : Fin 3,
      alpha_p_4 i * alpha_p_4 j + alpha_p_4 j * alpha_p_4 i =
        (if i = j then (2 : ℂ) else 0) • 1 := by
    intro i j
    have hswap : ∀ l : Fin 3, gamma_p ⟨l.val + 1, by omega⟩ * gamma_p 0 =
        -(gamma_p 0 * gamma_p ⟨l.val + 1, by omega⟩) := fun l => by
      have hc := hCl 0 ⟨l.val + 1, by omega⟩
      have hne : (0 : Fin 4) ≠ ⟨l.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne, ↓reduceIte, zero_smul] at hc
      exact eq_neg_of_add_eq_zero_right hc
    have hprod : ∀ a b : Fin 3, alpha_p_4 a * alpha_p_4 b =
        -(gamma_p ⟨a.val + 1, by omega⟩ * gamma_p ⟨b.val + 1, by omega⟩) := fun a b => by
      unfold alpha_p_4
      calc gamma_p 0 * gamma_p ⟨a.val + 1, by omega⟩ *
            (gamma_p 0 * gamma_p ⟨b.val + 1, by omega⟩)
          = gamma_p 0 * (gamma_p ⟨a.val + 1, by omega⟩ * gamma_p 0) *
              gamma_p ⟨b.val + 1, by omega⟩ := by simp only [Matrix.mul_assoc]
        _ = gamma_p 0 * (-(gamma_p 0 * gamma_p ⟨a.val + 1, by omega⟩)) *
              gamma_p ⟨b.val + 1, by omega⟩ := by rw [hswap a]
        _ = -((gamma_p 0 * gamma_p 0) *
              (gamma_p ⟨a.val + 1, by omega⟩ * gamma_p ⟨b.val + 1, by omega⟩)) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(gamma_p ⟨a.val + 1, by omega⟩ * gamma_p ⟨b.val + 1, by omega⟩) := by
              change -((gamma0_p * gamma0_p) * _) = _; rw [hgp0_sq, Matrix.one_mul]
    rw [hprod i j, hprod j i, ← neg_add, hCl ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩]
    have hne0 : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ 0 := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have heta : etaMink ⟨i.val + 1, by omega⟩ = -1 := by unfold etaMink; simp [hne0]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, heta, mul_neg, mul_one, neg_smul, neg_neg]
    · have hij4 : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ ⟨j.val + 1, by omega⟩ := by
        intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hij, hij4, ↓reduceIte, zero_smul, neg_zero]
  have halp_sq : ∀ i : Fin 3, alpha_p_4 i * alpha_p_4 i = 1 := fun i => by
    have h := halp_anti i i
    simp only [↓reduceIte] at h
    have h2 : (2 : ℂ) • (alpha_p_4 i * alpha_p_4 i) =
        (2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      calc (2 : ℂ) • (alpha_p_4 i * alpha_p_4 i)
          = (1 + 1 : ℂ) • (alpha_p_4 i * alpha_p_4 i) := by norm_num
        _ = alpha_p_4 i * alpha_p_4 i + alpha_p_4 i * alpha_p_4 i := by rw [add_smul, one_smul]
        _ = (2 : ℂ) • 1 := h
    have h3 := congrArg ((1 / 2 : ℂ) • ·) h2
    rw [smul_smul, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, one_smul] at h3
    exact h3
  have halp_off : ∀ i j : Fin 3, i ≠ j →
      alpha_p_4 i * alpha_p_4 j + alpha_p_4 j * alpha_p_4 i = 0 := fun i j hij => by
    have h := halp_anti i j; simp only [hij, ↓reduceIte, zero_smul] at h; exact h
  refine ⟨?_, ?_⟩
  · unfold H_FCC_E12_4
    rw [Fin.sum_univ_three]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, halp_herm, hgp0_herm]
  · unfold H_FCC_E12_4
    rw [Fin.sum_univ_three]
    have hsq := clifford4_sq (alpha_p_4 0) (alpha_p_4 1) (alpha_p_4 2) gamma0_p
      (FCCDiracWalk3D.fccSinVec k 0 : ℂ) (FCCDiracWalk3D.fccSinVec k 1 : ℂ)
      (FCCDiracWalk3D.fccSinVec k 2 : ℂ) ((m + FCCDiracWalk3D.fccWilson4 r4 k : ℝ) : ℂ)
      (halp_sq 0) (halp_sq 1) (halp_sq 2) hgp0_sq
      (halp_off 0 1 (by decide)) (halp_off 0 2 (by decide)) (halp_beta_anti 0)
      (halp_off 1 2 (by decide)) (halp_beta_anti 1) (halp_beta_anti 2)
    rw [hsq]
    congr 1
    rw [Fin.sum_univ_three]
    push_cast
    ring

private lemma H_FCC_E12_64_herm_and_sq (r4 m : ℝ) (k : Fin 3 → ℝ) :
    (H_FCC_E12_64 r4 m k)ᴴ = H_FCC_E12_64 r4 m k ∧
    H_FCC_E12_64 r4 m k ^ 2 =
      ((∑ i : Fin 3, FCCDiracWalk3D.fccSinVec k i ^ 2 +
        (m + FCCDiracWalk3D.fccWilson4 r4 k) ^ 2 : ℝ) : ℂ) • 1 := by
  obtain ⟨hH4_herm, hH4_sq⟩ := H_FCC_E12_4_herm_and_sq r4 m k
  have hre := reindex_permB_spin13_and_dirac.2.2.2.2.1 r4 m k
  refine ⟨?_, ?_⟩
  · apply (Matrix.reindexAlgEquiv ℂ ℂ permB).injective
    change Matrix.reindex permB permB (H_FCC_E12_64 r4 m k)ᴴ =
      Matrix.reindex permB permB (H_FCC_E12_64 r4 m k)
    rw [reindex_permB_conjTranspose, hre, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, hH4_herm]
  · apply (Matrix.reindexAlgEquiv ℂ ℂ permB).injective
    change Matrix.reindex permB permB (H_FCC_E12_64 r4 m k ^ 2) =
      Matrix.reindex permB permB
        (((∑ i : Fin 3, FCCDiracWalk3D.fccSinVec k i ^ 2 +
          (m + FCCDiracWalk3D.fccWilson4 r4 k) ^ 2 : ℝ) : ℂ) • 1)
    rw [reindex_permB_pow, hre, sq, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← sq,
      hH4_sq, Matrix.kronecker_smul, Matrix.one_kronecker_one,
      reindex_permB_smul, reindex_permB_one]

/-- **Upgraded Headline Theorem (`EquivalencePrinciple_RiemannNormalFallingRoom_FCC3DMassUniversality_And_E12Commutator`, `CRY-174`):**
Closes all three Audit BQ / Read BP Section 3B.10-12 blockers while preserving Section 1 intact:
1. **Freely falling room / quadratic-order local-inertial chart (`STA-075`, Read BP Section 3B.12):**
   For any smooth `(1+1)` static diagonal metric `(N, B)` (`N x0 > 0, B x0 > 0`), the explicit
   quadratic-order local-inertial chart `(T, X) |-> (tRNC, xRNC)` (truncated at quadratic order
   rather than cubic-order Riemann normal coordinates) satisfies `gBarRNC(0,0) = eta2`, ALL `8`
   first partial derivatives `d_c gBarRNC(0,0) = 0`, ALL `8` Koszul Christoffel symbols
   `GammaBarRNC(0,0) = 0`, exact equivalence between `GeodesicEquation` Christoffel ODEs and zero
   falling-room acceleration `T''(0) = 0` and `X''(0) = 0`, and explicit Schwarzschild instantiation
   contrasting vanishing falling-room Christoffels with both static `Gamma1_00(r0) > 0` and
   non-vanishing radial tidal curvature `-(2 * G * M / r0 ^ 3) < 0` proved via the exact
   static-coordinate orthonormal Riemann formula
   `(d_r Gamma1_00 + Gamma1_11 * Gamma1_00 - Gamma1_00 * Gamma0_01) / N(r0)^2` (not by
   differentiating `gBarRNC` to second order).
2. **Exact finite-`m` 3D `FCC` mass universality (`QUA-080`, Read BP Section 3B.11):** For EVERY
   finite mass `m > 0`, every `r4 : R`, and every spatial axis `i : Fin 3`, `fccEnergyW4 r4 m 0 = m`,
   `fccInertMass r4 m i = m`, `E_0 / m_inert = 1` identically, and the rest-frame gravitational
   free-fall acceleration `fccInvInertMass r4 m i * fccGravForce r4 m Phi x0 = -gPhi` is strictly
   independent of `m` (contrasting directly with `DwellFlip_8D`'s finite-`mu` `sin mu < mu < tan mu`).
3. **Derived `E_{12}` `64D` gauge-spacetime commutativity (Read BP Section 3B.10):** In `E_{12}`'s
   native `64D` space `Fin 2 x Fin 16 x Fin 2`, `permBMat` unitarily factors `gaugeOp64`,
   `T64 9..12`, `Z32_64`, `J_su2_64`, `K_boost_64`, `gamma_p_64`, `H_FCC_E12_64` (built directly
   from `T64 9..11, Z32_64`, Hermitian with exact Klein-Gordon square), and `H_FCC_W4_64`; both
   3D `FCC` Dirac Hamiltonians commute with EVERY `E_8` `copy1` SM gauge generator (`L_su3`,
   `T_su2`, `Y_diag16`, `Q_EM`), `PF16_64`, and `T64 0..7`, while preserving the
   `su(3) + su(2) + u(1)` algebra in `64D`; yields identical `n`-step `64D` spinor trajectories
   under `H_FCC_E12_64` / `H_FCC_W4_64` across all `16` SM fermion species for any shared finite
   mass `m`, and separately yields identical rest-frame `-gPhi` free-fall acceleration
   (`fccInvInertMass * fccGravForce = -gPhi`) across all `16` species even for arbitrary distinct
   finite species masses `m_spec : Fin 16 -> R` (`m_spec s > 0`). -/
theorem EquivalencePrinciple_RiemannNormalFallingRoom_FCC3DMassUniversality_And_E12Commutator :
    ((∀ (N B : ℝ → ℝ) (x0 N' B' : ℝ),
        0 < N x0 → 0 < B x0 → HasDerivAt N N' x0 → HasDerivAt B B' x0 →
        (∀ T X : ℝ,
          HasDerivAt (fun s => tRNC (N x0) (B x0) N' s X) (J_RNC (N x0) (B x0) N' B' T X 0 0) T ∧
          HasDerivAt (fun s => tRNC (N x0) (B x0) N' T s) (J_RNC (N x0) (B x0) N' B' T X 0 1) X ∧
          HasDerivAt (fun s => xRNC x0 (N x0) (B x0) N' B' s X) (J_RNC (N x0) (B x0) N' B' T X 1 0) T ∧
          HasDerivAt (fun s => xRNC x0 (N x0) (B x0) N' B' T s) (J_RNC (N x0) (B x0) N' B' T X 1 1) X) ∧
        gBarRNC N B x0 (N x0) (B x0) N' B' 0 0 = eta2 ∧
        gBarRNC N B x0 (N x0) (B x0) N' B' 0 0 * eta2 = 1 ∧
        (∀ a b : Fin 2,
          HasDerivAt (fun T => gBarRNC N B x0 (N x0) (B x0) N' B' T 0 a b) 0 0 ∧
          HasDerivAt (fun X => gBarRNC N B x0 (N x0) (B x0) N' B' 0 X a b) 0 0) ∧
        (∀ c a b : Fin 2, d_gBarRNC N B x0 (N x0) (B x0) N' B' c a b = 0) ∧
        (∀ a b c : Fin 2, GammaBarRNC N B x0 (N x0) (B x0) N' B' a b c = 0)) ∧
      (∀ (N B N' B' T T' T'' X X' X'' : ℝ → ℝ) (x0 : ℝ),
        0 < N x0 → 0 < B x0 → T 0 = 0 → X 0 = 0 →
        (∀ τ, HasDerivAt T (T' τ) τ ∧ HasDerivAt X (X' τ) τ) →
        HasDerivAt T' (T'' 0) 0 → HasDerivAt X' (X'' 0) 0 →
        let t : ℝ → ℝ := fun τ => tRNC (N x0) (B x0) (N' x0) (T τ) (X τ)
        let x : ℝ → ℝ := fun τ => xRNC x0 (N x0) (B x0) (N' x0) (B' x0) (T τ) (X τ)
        let t' : ℝ → ℝ := fun τ =>
          (1 / N x0) * T' τ - (N' x0 / (N x0 ^ 2 * B x0)) * (T' τ * X τ + T τ * X' τ)
        let x' : ℝ → ℝ := fun τ =>
          (1 / B x0) * X' τ - (N' x0 / (N x0 * B x0 ^ 2)) * (T τ * T' τ) -
            (B' x0 / B x0 ^ 3) * (X τ * X' τ)
        let t''0 : ℝ := (1 / N x0) * T'' 0 - 2 * (N' x0 / (N x0 ^ 2 * B x0)) * (T' 0 * X' 0)
        let x''0 : ℝ := (1 / B x0) * X'' 0 - (N' x0 / (N x0 * B x0 ^ 2)) * T' 0 ^ 2 -
          (B' x0 / B x0 ^ 3) * X' 0 ^ 2
        t 0 = 0 ∧ x 0 = x0 ∧
        (∀ τ, HasDerivAt t (t' τ) τ ∧ HasDerivAt x (x' τ) τ) ∧
        HasDerivAt t' t''0 0 ∧ HasDerivAt x' x''0 0 ∧
        metricNorm2 N B x t' x' 0 = -(T' 0 ^ 2) + X' 0 ^ 2 ∧
        (t''0 + 2 * Gamma0_01 N N' (x 0) * t' 0 * x' 0 = 0 ↔ T'' 0 = 0) ∧
        (x''0 + Gamma1_00 N N' B (x 0) * t' 0 ^ 2 + Gamma1_11 B B' (x 0) * x' 0 ^ 2 = 0 ↔ X'' 0 = 0)) ∧
      (∀ (G M r0 : ℝ), 0 < G → 0 < M → 2 * G * M < r0 →
        let r_s := 2 * G * M
        let N := lapseSchw r_s; let N' := lapseSchw' r_s
        let B := B_schw r_s; let B' := B_schw' r_s
        gBarRNC N B r0 (N r0) (B r0) (N' r0) (B' r0) 0 0 = eta2 ∧
        (∀ c a b : Fin 2, d_gBarRNC N B r0 (N r0) (B r0) (N' r0) (B' r0) c a b = 0) ∧
        (∀ a b c : Fin 2, GammaBarRNC N B r0 (N r0) (B r0) (N' r0) (B' r0) a b c = 0) ∧
        Gamma1_00 N N' B r0 = (1 - r_s / r0) * (G * M / r0 ^ 2) ∧
        0 < Gamma1_00 N N' B r0 ∧
        HasDerivAt (fun r => Gamma1_00 N N' B r) (-r_s / r0 ^ 3 + 3 * r_s ^ 2 / (2 * r0 ^ 4)) r0 ∧
        ((-r_s / r0 ^ 3 + 3 * r_s ^ 2 / (2 * r0 ^ 4)) +
            Gamma1_11 B B' r0 * Gamma1_00 N N' B r0 -
            Gamma1_00 N N' B r0 * Gamma0_01 N N' r0) / (N r0 ^ 2) = -(2 * G * M / r0 ^ 3) ∧
        -(2 * G * M / r0 ^ 3) < 0 ∧
        HasDerivAt (fun r => -(G * M / r ^ 2)) (2 * G * M / r0 ^ 3) r0 ∧
        0 < 2 * G * M / r0 ^ 3)) ∧
    ((∀ (r4 m₁ m₂ x0 gPhi : ℝ) (Phi : ℝ → ℝ) (i j : Fin 3),
        0 < m₁ → 0 < m₂ → Phi x0 = 0 → HasDerivAt Phi gPhi x0 →
        FCCDiracWalk3D.fccEnergyW4 r4 m₁ 0 = m₁ ∧
        HasDerivAt (fun s => deriv (fun t => FCCDiracWalk3D.fccEnergyW4 r4 m₁ (Function.update 0 i t)) s) (1 / m₁) 0 ∧
        fccInvInertMass r4 m₁ i = 1 / m₁ ∧
        fccInertMass r4 m₁ i = m₁ ∧
        FCCDiracWalk3D.fccEnergyW4 r4 m₁ 0 / fccInertMass r4 m₁ i = 1 ∧
        HasDerivAt (fun x => FCCDiracWalk3D.fccEnergyW4 r4 (m₁ * Real.sqrt (1 + 2 * Phi x)) 0) (m₁ * gPhi) x0 ∧
        fccGravForce r4 m₁ Phi x0 = -(m₁ * gPhi) ∧
        fccInvInertMass r4 m₁ i * fccGravForce r4 m₁ Phi x0 = -gPhi ∧
        fccInvInertMass r4 m₁ i * fccGravForce r4 m₁ Phi x0 =
          fccInvInertMass r4 m₂ j * fccGravForce r4 m₂ Phi x0) ∧
      (∀ (r4 μ x0 gPhi : ℝ) (Phi : ℝ → ℝ) (i : Fin 3),
        0 < μ → μ < Real.pi / 2 → Phi x0 = 0 → HasDerivAt Phi gPhi x0 →
        (Real.sin μ < μ ∧ μ < Real.tan μ ∧
          SpecialRelativity.E_lat μ 0 / Real.tan μ < 1 ∧ 1 < μ / Real.sin μ) ∧
        (FCCDiracWalk3D.fccEnergyW4 r4 μ 0 / fccInertMass r4 μ i = 1 ∧
          fccInvInertMass r4 μ i * fccGravForce r4 μ Phi x0 = -gPhi))) ∧
    ((permBMatᴴ = permBMatᵀ ∧ permBMat * permBMatᵀ = 1 ∧ permBMatᵀ * permBMat = 1 ∧
        (∀ A : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ,
          permBMat * A * permBMatᵀ = Matrix.reindex permB permB A) ∧
        (∀ G16 : Matrix (Fin 16) (Fin 16) ℂ, permBMat * gaugeOp64 G16 * permBMatᵀ =
          G16 ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ∧
        permBMat * T64 9 * permBMatᵀ = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ t10_4 ∧
        permBMat * T64 10 * permBMatᵀ = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ t11_4 ∧
        permBMat * T64 11 * permBMatᵀ = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ t12_4 ∧
        permBMat * T64 12 * permBMatᵀ = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ t13_4 ∧
        permBMat * Z32_64 * permBMatᵀ = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ z32_4 ∧
        (∀ a : Fin 3,
          permBMat * J_su2_64 a * permBMatᵀ = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ J_su2 a ∧
          permBMat * K_boost_64 a * permBMatᵀ = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ K_boost a) ∧
        (∀ μ : Fin 4,
          permBMat * gamma_p_64 μ * permBMatᵀ = (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ gamma_p μ)) ∧
      ((∀ a : Fin 3, (gaugeOp64 (T_su2 a))ᴴ = gaugeOp64 (T_su2 a)) ∧
        (∀ b : Fin 8, (gaugeOp64 (L_su3 b))ᴴ = gaugeOp64 (L_su3 b)) ∧
        gaugeOp64 (T_su2 0) * gaugeOp64 (T_su2 1) - gaugeOp64 (T_su2 1) * gaugeOp64 (T_su2 0) =
          Complex.I • gaugeOp64 (T_su2 2) ∧
        (∀ a b : Fin 8,
          gaugeOp64 (L_su3 a) * gaugeOp64 (L_su3 b) - gaugeOp64 (L_su3 b) * gaugeOp64 (L_su3 a) =
            Complex.I • ∑ c : Fin 8, (f_su3 a b c : ℂ) • gaugeOp64 (L_su3 c)) ∧
        (∀ (b : Fin 8) (a : Fin 3),
          gaugeOp64 (L_su3 b) * gaugeOp64 (T_su2 a) = gaugeOp64 (T_su2 a) * gaugeOp64 (L_su3 b))) ∧
      (∀ (r4 m : ℝ) (k : Fin 3 → ℝ),
        permBMat * H_FCC_E12_64 r4 m k * permBMatᵀ =
          (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ H_FCC_E12_4 r4 m k ∧
        permBMat * H_FCC_W4_64 r4 m k * permBMatᵀ =
          (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ FCCDiracWalk3D.H_FCC_W4 r4 m k ∧
        (H_FCC_E12_64 r4 m k)ᴴ = H_FCC_E12_64 r4 m k ∧
        H_FCC_E12_64 r4 m k ^ 2 =
          ((∑ i : Fin 3, FCCDiracWalk3D.fccSinVec k i ^ 2 +
            (m + FCCDiracWalk3D.fccWilson4 r4 k) ^ 2 : ℝ) : ℂ) • 1 ∧
        (∀ b : Fin 8,
          gaugeOp64 (L_su3 b) * H_FCC_E12_64 r4 m k = H_FCC_E12_64 r4 m k * gaugeOp64 (L_su3 b) ∧
          gaugeOp64 (L_su3 b) * H_FCC_W4_64 r4 m k = H_FCC_W4_64 r4 m k * gaugeOp64 (L_su3 b)) ∧
        (∀ a : Fin 3,
          gaugeOp64 (T_su2 a) * H_FCC_E12_64 r4 m k = H_FCC_E12_64 r4 m k * gaugeOp64 (T_su2 a) ∧
          gaugeOp64 (T_su2 a) * H_FCC_W4_64 r4 m k = H_FCC_W4_64 r4 m k * gaugeOp64 (T_su2 a)) ∧
        (gaugeOp64 Y_diag16 * H_FCC_E12_64 r4 m k = H_FCC_E12_64 r4 m k * gaugeOp64 Y_diag16 ∧
          gaugeOp64 Y_diag16 * H_FCC_W4_64 r4 m k = H_FCC_W4_64 r4 m k * gaugeOp64 Y_diag16) ∧
        (gaugeOp64 (T_su2 2 + Y_diag16) * H_FCC_E12_64 r4 m k =
            H_FCC_E12_64 r4 m k * gaugeOp64 (T_su2 2 + Y_diag16) ∧
          gaugeOp64 (T_su2 2 + Y_diag16) * H_FCC_W4_64 r4 m k =
            H_FCC_W4_64 r4 m k * gaugeOp64 (T_su2 2 + Y_diag16)) ∧
        (PF16_64 * H_FCC_E12_64 r4 m k = H_FCC_E12_64 r4 m k * PF16_64 ∧
          PF16_64 * H_FCC_W4_64 r4 m k = H_FCC_W4_64 r4 m k * PF16_64) ∧
        (∀ j : Fin 8,
          T64 ⟨j.val, by omega⟩ * H_FCC_E12_64 r4 m k = H_FCC_E12_64 r4 m k * T64 ⟨j.val, by omega⟩ ∧
          T64 ⟨j.val, by omega⟩ * H_FCC_W4_64 r4 m k = H_FCC_W4_64 r4 m k * T64 ⟨j.val, by omega⟩)) ∧
      (∀ (r4 m : ℝ) (k : Fin 3 → ℝ) (ψ4 : Fin 2 × Fin 2 → ℂ) (n : ℕ) (s₁ s₂ : Fin 16) (α : Fin 2 × Fin 2),
        (H_FCC_E12_64 r4 m k ^ n *ᵥ speciesState64 s₁ ψ4) =
          speciesState64 s₁ (H_FCC_E12_4 r4 m k ^ n *ᵥ ψ4) ∧
        (H_FCC_W4_64 r4 m k ^ n *ᵥ speciesState64 s₁ ψ4) =
          speciesState64 s₁ (FCCDiracWalk3D.H_FCC_W4 r4 m k ^ n *ᵥ ψ4) ∧
        (H_FCC_E12_64 r4 m k ^ n *ᵥ speciesState64 s₁ ψ4) (permB.symm (s₁, α)) =
          (H_FCC_E12_64 r4 m k ^ n *ᵥ speciesState64 s₂ ψ4) (permB.symm (s₂, α)) ∧
        (H_FCC_W4_64 r4 m k ^ n *ᵥ speciesState64 s₁ ψ4) (permB.symm (s₁, α)) =
          (H_FCC_W4_64 r4 m k ^ n *ᵥ speciesState64 s₂ ψ4) (permB.symm (s₂, α))) ∧
      (∀ (r4 x0 gPhi : ℝ) (Phi : ℝ → ℝ) (m_spec : Fin 16 → ℝ) (s₁ s₂ : Fin 16) (i : Fin 3),
        (∀ s : Fin 16, 0 < m_spec s) → Phi x0 = 0 → HasDerivAt Phi gPhi x0 →
        fccInvInertMass r4 (m_spec s₁) i * fccGravForce r4 (m_spec s₁) Phi x0 = -gPhi ∧
        fccInvInertMass r4 (m_spec s₁) i * fccGravForce r4 (m_spec s₁) Phi x0 =
          fccInvInertMass r4 (m_spec s₂) i * fccGravForce r4 (m_spec s₂) Phi x0)) := by
  obtain ⟨hP_dag, hP_PPt, hP_PtP, hP_conj, _⟩ := permBMat_props
  obtain ⟨_, _, ⟨h07, _, h9, h10, h11, h12, hz, hpf⟩, _⟩ :=
    E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac
  obtain ⟨hJ_re, hK_re, hgam_re, _, hHE_re, hHW_re⟩ := reindex_permB_spin13_and_dirac
  obtain ⟨_, hT_herm, hT_comm, _, _, _, hL_herm, hL_comm, hLT, _, _⟩ :=
    E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro N B x0 N' B' hN0 hB0 hN hB
    have hg0 := gBarRNC_at_zero (N' := N') (B' := B') hN0.ne' hB0.ne'
    obtain ⟨hT, hX⟩ := gBarRNC_derivs_zero hN0.ne' hB0.ne' hN hB
    obtain ⟨hd0, hGam0⟩ := GammaBarRNC_eq_zero hN0.ne' hB0.ne' hN hB
    exact ⟨fun T X => J_RNC_hasDerivAt x0 (N x0) (B x0) N' B' T X,
      hg0, by rw [hg0, eta2_mul_self], fun a b => ⟨hT a b, hX a b⟩, hd0, hGam0⟩
  · intro N B N' B' T T' T'' X X' X'' x0 hN0 hB0 hT0 hX0 hTX hT'0 hX'0
    obtain ⟨ht0, hx0, h1st, ht'd, hx'd, hnorm, _, _, hgt_iff, hgx_iff⟩ :=
      rnc_geodesic_zero_accel hN0.ne' hB0.ne' hT0 hX0 hTX ⟨hT'0, hX'0⟩
    exact ⟨ht0, hx0, h1st, ht'd, hx'd, hnorm, hgt_iff, hgx_iff⟩
  · intro G M r0 hG hM hrr
    obtain ⟨_, _, _, _, hg0, hd0, hGam0, hG100, hG100_pos, hG100_der, hR, hR_neg, hdev, hdev_pos⟩ :=
      schw_rnc_and_tidal_contrast hG hM hrr
    exact ⟨hg0, hd0, hGam0, hG100, hG100_pos, hG100_der, hR, hR_neg, hdev, hdev_pos⟩
  · intro r4 m₁ m₂ x0 gPhi Phi i j hm₁ hm₂ hPhi0 hPhi
    obtain ⟨hE0, h2nd, hinv, hmi, hratio, hder_E, hF, hacc1⟩ :=
      fcc3D_finite_mass_universality (r4 := r4) hm₁ hPhi0 hPhi i
    obtain ⟨_, _, _, _, _, _, _, hacc2⟩ :=
      fcc3D_finite_mass_universality (r4 := r4) hm₂ hPhi0 hPhi j
    exact ⟨hE0, h2nd, hinv, hmi, hratio, hder_E, hF, hacc1, hacc1.trans hacc2.symm⟩
  · intro r4 μ x0 gPhi Phi i hμ0 hμπ hPhi0 hPhi
    have hDF := EquivalencePrinciple_E12SpeciesUniversality_DwellFlipContinuum_And_LocalMinkowski.2.1.2.1 μ hμ0 hμπ
    obtain ⟨_, _, _, _, hratio, _, _, hacc⟩ :=
      fcc3D_finite_mass_universality (r4 := r4) hμ0 hPhi0 hPhi i
    exact ⟨⟨hDF.1, hDF.2.1, hDF.2.2.1, hDF.2.2.2.1⟩, ⟨hratio, hacc⟩⟩
  · refine ⟨hP_dag, hP_PPt, hP_PtP, hP_conj, fun G16 => ?_, ?_, ?_, ?_, ?_, ?_, fun a => ?_, fun μ => ?_⟩
    · rw [hP_conj, reindex_permB_gaugeOp64]; rfl
    · rw [hP_conj, h9]
    · rw [hP_conj, h10]
    · rw [hP_conj, h11]
    · rw [hP_conj, h12]
    · rw [hP_conj, hz]
    · exact ⟨by rw [hP_conj, hJ_re a], by rw [hP_conj, hK_re a]⟩
    · rw [hP_conj, hgam_re μ]
  · refine ⟨fun a => by rw [gaugeOp64_conjTranspose, hT_herm a],
      fun b => by rw [gaugeOp64_conjTranspose, hL_herm b], ?_, ?_, fun b a => ?_⟩
    · rw [← gaugeOp64_mul, ← gaugeOp64_mul, ← gaugeOp64_sub, hT_comm.1, gaugeOp64_smul]
    · intro a b
      rw [← gaugeOp64_mul, ← gaugeOp64_mul, ← gaugeOp64_sub, hL_comm a b,
        gaugeOp64_smul, gaugeOp64_sum]
      congr 1; exact Finset.sum_congr rfl fun c _ => gaugeOp64_smul _ _
    · rw [← gaugeOp64_mul, ← gaugeOp64_mul, hLT b a]
  · intro r4 m k
    obtain ⟨hH64_herm, hH64_sq⟩ := H_FCC_E12_64_herm_and_sq r4 m k
    have hcomm_both : ∀ G16 : Matrix (Fin 16) (Fin 16) ℂ,
        gaugeOp64 G16 * H_FCC_E12_64 r4 m k = H_FCC_E12_64 r4 m k * gaugeOp64 G16 ∧
        gaugeOp64 G16 * H_FCC_W4_64 r4 m k = H_FCC_W4_64 r4 m k * gaugeOp64 G16 := fun G16 =>
      ⟨comm_of_permB_left_right (gaugeOp64 G16) (H_FCC_E12_64 r4 m k) G16 (H_FCC_E12_4 r4 m k)
          (reindex_permB_gaugeOp64 G16) (hHE_re r4 m k),
        comm_of_permB_left_right (gaugeOp64 G16) (H_FCC_W4_64 r4 m k) G16 (FCCDiracWalk3D.H_FCC_W4 r4 m k)
          (reindex_permB_gaugeOp64 G16) (hHW_re r4 m k)⟩
    exact ⟨by rw [hP_conj, hHE_re r4 m k], by rw [hP_conj, hHW_re r4 m k],
      hH64_herm, hH64_sq,
      fun b => hcomm_both (L_su3 b), fun a => hcomm_both (T_su2 a),
      hcomm_both Y_diag16, hcomm_both (T_su2 2 + Y_diag16),
      ⟨comm_of_permB_left_right PF16_64 (H_FCC_E12_64 r4 m k) _ _ hpf (hHE_re r4 m k),
        comm_of_permB_left_right PF16_64 (H_FCC_W4_64 r4 m k) _ _ hpf (hHW_re r4 m k)⟩,
      fun j =>
        ⟨comm_of_permB_left_right (T64 ⟨j.val, by omega⟩) (H_FCC_E12_64 r4 m k) _ _
            (h07 j) (hHE_re r4 m k),
          comm_of_permB_left_right (T64 ⟨j.val, by omega⟩) (H_FCC_W4_64 r4 m k) _ _
            (h07 j) (hHW_re r4 m k)⟩⟩
  · intro r4 m k ψ4 n s₁ s₂ α
    have hE1 := mulVec_pow_speciesState64_of_permB (H_FCC_E12_64 r4 m k) (H_FCC_E12_4 r4 m k)
      (hHE_re r4 m k) n s₁ ψ4
    have hE2 := mulVec_pow_speciesState64_of_permB (H_FCC_E12_64 r4 m k) (H_FCC_E12_4 r4 m k)
      (hHE_re r4 m k) n s₂ ψ4
    have hW1 := mulVec_pow_speciesState64_of_permB (H_FCC_W4_64 r4 m k) (FCCDiracWalk3D.H_FCC_W4 r4 m k)
      (hHW_re r4 m k) n s₁ ψ4
    have hW2 := mulVec_pow_speciesState64_of_permB (H_FCC_W4_64 r4 m k) (FCCDiracWalk3D.H_FCC_W4 r4 m k)
      (hHW_re r4 m k) n s₂ ψ4
    refine ⟨hE1, hW1, ?_, ?_⟩
    · rw [hE1, hE2]; simp [speciesState64, kronState16x4, Pi.single_eq_same]
    · rw [hW1, hW2]; simp [speciesState64, kronState16x4, Pi.single_eq_same]
  · intro r4 x0 gPhi Phi m_spec s₁ s₂ i hm_spec hPhi0 hPhi
    obtain ⟨_, _, _, _, _, _, _, hacc1⟩ :=
      fcc3D_finite_mass_universality (r4 := r4) (hm_spec s₁) hPhi0 hPhi i
    obtain ⟨_, _, _, _, _, _, _, hacc2⟩ :=
      fcc3D_finite_mass_universality (r4 := r4) (hm_spec s₂) hPhi0 hPhi i
    exact ⟨hacc1, hacc1.trans hacc2.symm⟩

#print axioms EquivalencePrinciple_RiemannNormalFallingRoom_FCC3DMassUniversality_And_E12Commutator

end Reached.EquivalencePrinciple
