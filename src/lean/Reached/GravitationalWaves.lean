import Mathlib
import Reached.DiscreteMaxwellFCC
import Reached.QuantumMotionAndTunnelling
import Reached.Photon
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.SpaceTime.E12ParityAndS1WaveBridge

/-!
# Gravitational Waves (`CRY-077` / `EIN-130`): Linearized Einstein `TT` Modes, Spin-`2` Helicity, Isaacson Flux, and `FCC12` `(S1)` Wave Propagation

**Records:** CRY-074, CRY-077, CRY-442
**Shows:**
- Proves the main results (fin4_cases, vec4_0, vec4_1, vec4_2, vec4_3, traceEta_eta4, traceRev_invol, traceEta_gaugeShift) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/ClassicGRKerrRNBirkhoffAndPlanckLocking, Reached/GravitationalWaves] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/GravitationalWaves] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the.
**Rests on:** none (mathematics only)
-/

namespace Reached.GravitationalWaves

open Matrix BigOperators Filter Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Reached.DiscreteMaxwellFCC
open Reached.QuantumMotionAndTunnelling
open Reached.Photon

/-! ## §2a Linearized Einstein Plane Waves, Gauge Invariance, Speed `1`, and `TT` `2`-Mode Count (`CRY-077`) -/

/-- `(3, 0, 1)` Minkowski metric `diag(-1, 1, 1, 1)`. -/
def eta4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Minkowski inner product `u · v = ∑ a, η_{aa} u_a v_a`. -/
def minkDot (u v : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, eta4 a a * u a * v a

/-- Minkowski trace `Tr_η M = ∑ a, η_{aa} M_{aa}`. -/
def traceEta (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ a : Fin 4, eta4 a a * M a a

/-- `D = 4` Minkowski trace-reversal `Mbar = M - (1/2) (Tr_η M) η`. -/
noncomputable def traceRev (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  M - (1 / 2 : ℝ) • (traceEta M • eta4)

/-- Linearized diffeomorphism gauge shift `δh_{μν} = k_μ ξ_ν + k_ν ξ_μ`. -/
def gaugeShift (k ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => k μ * ξ ν + k ν * ξ μ

/-- Trace-reversed gauge shift `δhbar_{μν} = k_μ ξ_ν + k_ν ξ_μ - (k · ξ) η_{μν}`. -/
noncomputable def hbarShift (k ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  traceRev (gaugeShift k ξ)

/-- Linearized plane-wave Ricci tensor `R_{μν}(k, h)`. -/
noncomputable def ricciPW (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    (1 / 2 : ℝ) *
      (k μ * (∑ a : Fin 4, eta4 a a * k a * h a ν) +
       k ν * (∑ a : Fin 4, eta4 a a * k a * h a μ) -
       minkDot k k * h μ ν -
       k μ * k ν * traceEta h)

/-- Linearized plane-wave Einstein tensor `G_{μν}(k, h) = traceRev (ricciPW k h)`. -/
noncomputable def einsteinPW (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  traceRev (ricciPW k h)

/-- Lorenz / harmonic gauge condition `k^a hbar_{aν} = 0` for all `ν : Fin 4`. -/
def harmonicGauge (k : Fin 4 → ℝ) (hbar : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ ν : Fin 4, ∑ a : Fin 4, eta4 a a * k a * hbar a ν = 0

/-- `4 x 4` `TT` `+` polarization tensor embedded from `Photon.ttPol5 0 = ePlus5`. -/
def epsPlus4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0,  0, 0;
     0, 1,  0, 0;
     0, 0, -1, 0;
     0, 0,  0, 0]

/-- `4 x 4` `TT` `×` polarization tensor embedded from `Photon.ttPol5 1 = eCross5`. -/
def epsCross4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, 1, 0;
     0, 1, 0, 0;
     0, 0, 0, 0]

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma vec4_0 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 0 = a := rfl
private lemma vec4_1 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 1 = b := rfl
private lemma vec4_2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl
private lemma vec4_3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

private lemma traceEta_eta4 : traceEta eta4 = 4 := by
  simp [traceEta, eta4, Fin.sum_univ_four]
  norm_num

private lemma traceRev_invol (M : Matrix (Fin 4) (Fin 4) ℝ) :
    traceRev (traceRev M) = M ∧ traceEta (traceRev M) = -traceEta M := by
  have htr : traceEta (traceRev M) = -traceEta M := by
    unfold traceRev
    simp [traceEta, eta4, Fin.sum_univ_four]
    ring
  have hinv : traceRev (traceRev M) = M := by
    have h1 : traceRev (traceRev M) = traceRev M - (1 / 2 : ℝ) • (traceEta (traceRev M) • eta4) := rfl
    rw [h1, htr]
    ext μ ν
    simp only [traceRev, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  exact ⟨hinv, htr⟩

private lemma traceEta_gaugeShift (k ξ : Fin 4 → ℝ) :
    traceEta (gaugeShift k ξ) = 2 * minkDot k ξ := by
  unfold traceEta gaugeShift minkDot
  simp only [Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma hbarShift_formula (k ξ : Fin 4 → ℝ) :
    hbarShift k ξ = gaugeShift k ξ - minkDot k ξ • eta4 := by
  unfold hbarShift traceRev
  rw [traceEta_gaugeShift]
  ext μ ν
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma ricciPW_gauge_inv (k ξ : Fin 4 → ℝ) {h : Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : hᵀ = h) :
    ricciPW k (h + gaugeShift k ξ) = ricciPW k h ∧
    einsteinPW k (h + gaugeShift k ξ) = einsteinPW k h := by
  have hlin : ricciPW k (h + gaugeShift k ξ) = ricciPW k h + ricciPW k (gaugeShift k ξ) := by
    ext μ ν
    unfold ricciPW traceEta
    simp only [Matrix.add_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
    ring
  have h0 : ricciPW k (gaugeShift k ξ) = 0 := by
    have htr : traceEta (gaugeShift k ξ) = 2 * minkDot k ξ := traceEta_gaugeShift k ξ
    have hc : ∀ ν : Fin 4, ∑ a : Fin 4, eta4 a a * k a * gaugeShift k ξ a ν =
        minkDot k k * ξ ν + k ν * minkDot k ξ := by
      intro ν
      unfold gaugeShift minkDot
      simp only [Matrix.of_apply]
      have hsplit : ∀ a : Fin 4, eta4 a a * k a * (k a * ξ ν + k ν * ξ a) =
          (eta4 a a * k a * k a) * ξ ν + k ν * (eta4 a a * k a * ξ a) := fun a => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ext μ ν
    unfold ricciPW
    simp only [Matrix.of_apply, Matrix.zero_apply, hc, htr]
    unfold gaugeShift
    simp only [Matrix.of_apply]
    ring
  have hr : ricciPW k (h + gaugeShift k ξ) = ricciPW k h := by
    rw [hlin, h0, add_zero]
  have hg : einsteinPW k (h + gaugeShift k ξ) = einsteinPW k h := by
    unfold einsteinPW; rw [hr]
  exact ⟨hr, hg⟩

private lemma einsteinPW_harmonic (k : Fin 4 → ℝ) {h : Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : hᵀ = h) (hharm : harmonicGauge k (traceRev h)) :
    einsteinPW k h = (-(1 / 2 : ℝ) * minkDot k k) • traceRev h := by
  have htr_rev : traceEta (traceRev h) = -traceEta h := (traceRev_invol h).2
  have hkh : ∀ ν : Fin 4, ∑ a : Fin 4, eta4 a a * k a * h a ν = (1 / 2 : ℝ) * traceEta h * k ν := by
    intro ν
    have h0 := hharm ν
    have hsplit : ∀ a : Fin 4, eta4 a a * k a * traceRev h a ν =
        eta4 a a * k a * h a ν - (1 / 2 : ℝ) * traceEta h * (eta4 a a * (eta4 a ν * k a)) := fun a => by
      unfold traceRev; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
    have heta_sum : ∑ a : Fin 4, eta4 a a * (eta4 a ν * k a) = k ν := by
      fin_cases ν <;> simp [eta4, Fin.sum_univ_four]
    rw [heta_sum] at h0
    linarith
  have hricci : ricciPW k h = (-(1 / 2 : ℝ) * minkDot k k) • h := by
    ext μ ν
    unfold ricciPW
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hkh]
    ring
  unfold einsteinPW traceRev
  rw [hricci]
  have htr_sm : traceEta ((-(1 / 2 : ℝ) * minkDot k k) • h) =
      (-(1 / 2 : ℝ) * minkDot k k) * traceEta h := by
    unfold traceEta
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [htr_sm]
  ext μ ν
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma tt_decomp_along_z (ω : ℝ) (hω : ω ≠ 0) :
    let k : Fin 4 → ℝ := ![ω, 0, 0, ω]
    (∀ ξ : Fin 4 → ℝ, harmonicGauge k (hbarShift k ξ)) ∧
    (∀ hbar : Matrix (Fin 4) (Fin 4) ℝ, hbarᵀ = hbar → harmonicGauge k hbar →
      let hP := (hbar 1 1 - hbar 2 2) / 2
      let hC := hbar 1 2
      let ξ : Fin 4 → ℝ :=
        ![(hbar 0 0 + (hbar 1 1 + hbar 2 2) / 2) / (2 * ω),
          hbar 0 1 / ω,
          hbar 0 2 / ω,
          (hbar 0 0 - (hbar 1 1 + hbar 2 2) / 2) / (2 * ω)]
      hbar = hP • epsPlus4 + hC • epsCross4 + hbarShift k ξ) ∧
    (∀ (hP hC : ℝ) (ξ : Fin 4 → ℝ),
      hP • epsPlus4 + hC • epsCross4 = hbarShift k ξ → hP = 0 ∧ hC = 0 ∧ ξ = 0) := by
  intro k
  have hk2 : minkDot k k = 0 := by
    unfold minkDot; simp [k, eta4, Fin.sum_univ_four]
  have hharm_shift : ∀ ξ : Fin 4 → ℝ, harmonicGauge k (hbarShift k ξ) := by
    intro ξ ν
    rw [hbarShift_formula]
    have hsplit : ∀ a : Fin 4,
        eta4 a a * k a * (gaugeShift k ξ - minkDot k ξ • eta4) a ν =
          (eta4 a a * k a * k a) * ξ ν + k ν * (eta4 a a * k a * ξ a) -
          minkDot k ξ * (eta4 a a * (eta4 a ν * k a)) := fun a => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gaugeShift, Matrix.of_apply]
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    have hk2' : ∑ a : Fin 4, eta4 a a * k a * k a = minkDot k k := rfl
    have hkd : ∑ a : Fin 4, eta4 a a * k a * ξ a = minkDot k ξ := rfl
    have heta_k : ∑ a : Fin 4, eta4 a a * (eta4 a ν * k a) = k ν := by
      fin_cases ν <;> simp [eta4, Fin.sum_univ_four]
    rw [hk2', hkd, heta_k, hk2, zero_mul, zero_add, mul_comm (k ν), sub_self]
  have hdec : ∀ hbar : Matrix (Fin 4) (Fin 4) ℝ, hbarᵀ = hbar → harmonicGauge k hbar →
      let hP := (hbar 1 1 - hbar 2 2) / 2
      let hC := hbar 1 2
      let ξ : Fin 4 → ℝ :=
        ![(hbar 0 0 + (hbar 1 1 + hbar 2 2) / 2) / (2 * ω),
          hbar 0 1 / ω,
          hbar 0 2 / ω,
          (hbar 0 0 - (hbar 1 1 + hbar 2 2) / 2) / (2 * ω)]
      hbar = hP • epsPlus4 + hC • epsCross4 + hbarShift k ξ := by
    intro hbar hsym hhg hP hC ξ
    have hs10 : hbar 1 0 = hbar 0 1 := congrFun (congrFun hsym 0) 1
    have hs20 : hbar 2 0 = hbar 0 2 := congrFun (congrFun hsym 0) 2
    have hs30 : hbar 3 0 = hbar 0 3 := congrFun (congrFun hsym 0) 3
    have hs21 : hbar 2 1 = hbar 1 2 := congrFun (congrFun hsym 1) 2
    have hs31 : hbar 3 1 = hbar 1 3 := congrFun (congrFun hsym 1) 3
    have hs32 : hbar 3 2 = hbar 2 3 := congrFun (congrFun hsym 2) 3
    have hh0 : hbar 3 0 = hbar 0 0 := by
      have h := hhg 0
      simp only [k, eta4, Fin.sum_univ_four, Matrix.diagonal_apply] at h
      have h' : -ω * hbar 0 0 + ω * hbar 3 0 = 0 := by simpa using h
      exact mul_left_cancel₀ hω (by linarith)
    have hh1 : hbar 3 1 = hbar 0 1 := by
      have h := hhg 1
      simp only [k, eta4, Fin.sum_univ_four, Matrix.diagonal_apply] at h
      have h' : -ω * hbar 0 1 + ω * hbar 3 1 = 0 := by simpa using h
      exact mul_left_cancel₀ hω (by linarith)
    have hh2 : hbar 3 2 = hbar 0 2 := by
      have h := hhg 2
      simp only [k, eta4, Fin.sum_univ_four, Matrix.diagonal_apply] at h
      have h' : -ω * hbar 0 2 + ω * hbar 3 2 = 0 := by simpa using h
      exact mul_left_cancel₀ hω (by linarith)
    have hh3 : hbar 3 3 = hbar 0 3 := by
      have h := hhg 3
      simp only [k, eta4, Fin.sum_univ_four, Matrix.diagonal_apply] at h
      have h' : -ω * hbar 0 3 + ω * hbar 3 3 = 0 := by simpa using h
      exact mul_left_cancel₀ hω (by linarith)
    have h03 : hbar 0 3 = hbar 0 0 := hs30.symm.trans hh0
    have h13 : hbar 1 3 = hbar 0 1 := hs31.symm.trans hh1
    have h23 : hbar 2 3 = hbar 0 2 := hs32.symm.trans hh2
    have h33 : hbar 3 3 = hbar 0 0 := hh3.trans h03
    have hkξ : minkDot k ξ = -ω * ξ 0 + ω * ξ 3 := by
      unfold minkDot; simp [k, eta4, Fin.sum_univ_four]
    rw [hbarShift_formula]
    ext i j
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        gaugeShift, Matrix.of_apply, hkξ, hP, hC]
      simp [epsPlus4, epsCross4, k, eta4, ξ, vec4_0, vec4_1, vec4_2, vec4_3]
      try rw [hs10]
      try rw [hs20]
      try rw [hh0]
      try rw [hs21]
      try rw [hh1]
      try rw [hh2]
      try rw [h03]
      try rw [h13]
      try rw [h23]
      try rw [h33]
      try field_simp [hω]
      try ring
  have huniq : ∀ (hP hC : ℝ) (ξ : Fin 4 → ℝ),
      hP • epsPlus4 + hC • epsCross4 = hbarShift k ξ → hP = 0 ∧ hC = 0 ∧ ξ = 0 := by
    intro hP hC ξ heq
    rw [hbarShift_formula] at heq
    have hkξ : minkDot k ξ = -ω * ξ 0 + ω * ξ 3 := by
      unfold minkDot; simp [k, eta4, Fin.sum_univ_four]
    have e00 := congrFun (congrFun heq 0) 0
    have e01 := congrFun (congrFun heq 0) 1
    have e02 := congrFun (congrFun heq 0) 2
    have e11 := congrFun (congrFun heq 1) 1
    have e12 := congrFun (congrFun heq 1) 2
    have e22 := congrFun (congrFun heq 2) 2
    simp [-zero_eq_mul, -mul_eq_zero, epsPlus4, epsCross4, eta4, gaugeShift, hkξ, k,
      vec4_0, vec4_1, vec4_2] at e00 e01 e02 e11 e12 e22
    have hhP : hP = 0 := by linarith
    have hhC : hC = 0 := by linarith
    have hx1 : ξ 1 = 0 := mul_left_cancel₀ hω (by linarith)
    have hx2 : ξ 2 = 0 := mul_left_cancel₀ hω (by linarith)
    have hx03_a : ω * (ξ 0 + ξ 3) = 0 := by linarith
    have hx03_b : ω * (ξ 0 - ξ 3) = 0 := by linarith
    have hp03 : ξ 0 + ξ 3 = 0 := mul_left_cancel₀ hω (by linarith)
    have hm03 : ξ 0 - ξ 3 = 0 := mul_left_cancel₀ hω (by linarith)
    have hx0 : ξ 0 = 0 := by linarith
    have hx3 : ξ 3 = 0 := by linarith
    refine ⟨hhP, hhC, ?_⟩
    ext i; fin_cases i <;> assumption
  exact ⟨hharm_shift, hdec, huniq⟩

/-- **Theorem 1 (`LinearizedEinstein_PlaneWave_GaugeInvariance_SpeedOne_And_TT2Count`, `CRY-077`):**
1. Links `D = 4` unique trace-reversal (`rSplit 4 = 2`, `Dim_TraceReversal_Unique_D4_RSplit2`)
   and `Photon.ttPol5` (`ePlus5, eCross5`) in `Sym_0(ℚ^3)` directly to `epsPlus4, epsCross4`.
2. Exact linearized diffeomorphism gauge invariance of BOTH `ricciPW` and `einsteinPW`.
3. Under Lorenz/harmonic gauge `harmonicGauge k (traceRev h)`, `einsteinPW k h = -(1/2) (k · k) (traceRev h)`,
   so any nonzero vacuum wave (`einsteinPW k h = 0`, `traceRev h ≠ 0`) MUST propagate at **speed `c = 1`**
   (`minkDot k k = 0`, `k 0 ^ 2 = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2`).
4. Exact `10 - 4 - 4 = 2` `TT` polarization count along `k = (ω, 0, 0, ω)` (`ω ≠ 0`): every symmetric
   harmonic-gauge wave decomposes uniquely into `h_+ • epsPlus4 + h_× • epsCross4 + hbarShift k ξ`,
   where `epsPlus4, epsCross4` are transverse, traceless, linearly independent, and gauge-invariant. -/
theorem LinearizedEinstein_PlaneWave_GaugeInvariance_SpeedOne_And_TT2Count :
    ((∀ D : ℚ, D ≠ 2 → D ≠ 3 → (rSplit D = 2 ↔ D = 4)) ∧
      traceEta eta4 = 4 ∧
      (∀ M : Matrix (Fin 4) (Fin 4) ℝ, traceRev (traceRev M) = M ∧ traceEta (traceRev M) = -traceEta M) ∧
      (∀ i j : Fin 3,
        epsPlus4 i.succ j.succ = ((sym0Of (ttPol5 0) i j : ℚ) : ℝ) ∧
        epsCross4 i.succ j.succ = ((sym0Of (ttPol5 1) i j : ℚ) : ℝ))) ∧
    (∀ (k ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ), hᵀ = h →
      ricciPW k (h + gaugeShift k ξ) = ricciPW k h ∧
      einsteinPW k (h + gaugeShift k ξ) = einsteinPW k h) ∧
    (∀ (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
      hᵀ = h → harmonicGauge k (traceRev h) →
      einsteinPW k h = (-(1 / 2 : ℝ) * minkDot k k) • traceRev h ∧
      (einsteinPW k h = 0 → traceRev h ≠ 0 →
        minkDot k k = 0 ∧ k 0 ^ 2 = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2)) ∧
    (∀ ω : ℝ, ω ≠ 0 →
      let k : Fin 4 → ℝ := ![ω, 0, 0, ω]
      (harmonicGauge k epsPlus4 ∧ traceEta epsPlus4 = 0 ∧ traceRev epsPlus4 = epsPlus4) ∧
      (harmonicGauge k epsCross4 ∧ traceEta epsCross4 = 0 ∧ traceRev epsCross4 = epsCross4) ∧
      (∀ ξ : Fin 4 → ℝ, harmonicGauge k (hbarShift k ξ)) ∧
      (∀ (hbar : Matrix (Fin 4) (Fin 4) ℝ) (η : Fin 4 → ℝ),
        (hbar + hbarShift k η) 1 1 - (hbar + hbarShift k η) 2 2 = hbar 1 1 - hbar 2 2 ∧
        (hbar + hbarShift k η) 1 2 = hbar 1 2) ∧
      (∀ hbar : Matrix (Fin 4) (Fin 4) ℝ, hbarᵀ = hbar → harmonicGauge k hbar →
        ∃ (hP hC : ℝ) (ξ : Fin 4 → ℝ),
          hP = (hbar 1 1 - hbar 2 2) / 2 ∧ hC = hbar 1 2 ∧
          hbar = hP • epsPlus4 + hC • epsCross4 + hbarShift k ξ) ∧
      (∀ (hP hC : ℝ) (ξ : Fin 4 → ℝ),
        hP • epsPlus4 + hC • epsCross4 = hbarShift k ξ → hP = 0 ∧ hC = 0 ∧ ξ = 0)) := by
  have hD4 : ∀ D : ℚ, D ≠ 2 → D ≠ 3 → (rSplit D = 2 ↔ D = 4) :=
    fun D h2 h3 => (Dim_TraceReversal_Unique_D4_RSplit2.2.1 D h2 h3).2.2.2
  have hsym0 : ∀ i j : Fin 3,
      epsPlus4 i.succ j.succ = ((sym0Of (ttPol5 0) i j : ℚ) : ℝ) ∧
      epsCross4 i.succ j.succ = ((sym0Of (ttPol5 1) i j : ℚ) : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [epsPlus4, epsCross4, sym0Of, ttPol5, ePlus5, eCross5]
  refine ⟨⟨hD4, traceEta_eta4, traceRev_invol, hsym0⟩,
    fun k ξ h hsym => ricciPW_gauge_inv k ξ hsym,
    fun k h hsym hharm => ?_,
    fun ω hω => ?_⟩
  · have hG := einsteinPW_harmonic k hsym hharm
    refine ⟨hG, fun hG0 hnz => ?_⟩
    rw [hG0] at hG
    have hsm := smul_eq_zero.mp hG.symm
    rcases hsm with hc0 | h0
    · have hk2 : minkDot k k = 0 := by linarith
      have hk_eq : k 0 ^ 2 = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
        unfold minkDot at hk2
        simp [eta4, Fin.sum_univ_four] at hk2
        linarith
      exact ⟨hk2, hk_eq⟩
    · exact absurd h0 hnz
  · intro k
    obtain ⟨hh_sh, hdec, huniq⟩ := tt_decomp_along_z ω hω
    have hp_ok : harmonicGauge k epsPlus4 ∧ traceEta epsPlus4 = 0 ∧ traceRev epsPlus4 = epsPlus4 := by
      have hh : harmonicGauge k epsPlus4 := fun ν => by
        fin_cases ν <;> simp [k, epsPlus4, eta4, Fin.sum_univ_four]
      have htr : traceEta epsPlus4 = 0 := by
        simp [traceEta, epsPlus4, eta4, Fin.sum_univ_four]
      have hrev : traceRev epsPlus4 = epsPlus4 := by
        unfold traceRev; rw [htr, zero_smul, smul_zero, sub_zero]
      exact ⟨hh, htr, hrev⟩
    have hc_ok : harmonicGauge k epsCross4 ∧ traceEta epsCross4 = 0 ∧ traceRev epsCross4 = epsCross4 := by
      have hh : harmonicGauge k epsCross4 := fun ν => by
        fin_cases ν <;> simp [k, epsCross4, eta4, Fin.sum_univ_four]
      have htr : traceEta epsCross4 = 0 := by
        simp [traceEta, epsCross4, eta4, Fin.sum_univ_four]
      have hrev : traceRev epsCross4 = epsCross4 := by
        unfold traceRev; rw [htr, zero_smul, smul_zero, sub_zero]
      exact ⟨hh, htr, hrev⟩
    have hinv_amp : ∀ (hbar : Matrix (Fin 4) (Fin 4) ℝ) (η : Fin 4 → ℝ),
        (hbar + hbarShift k η) 1 1 - (hbar + hbarShift k η) 2 2 = hbar 1 1 - hbar 2 2 ∧
        (hbar + hbarShift k η) 1 2 = hbar 1 2 := by
      intro hbar η
      rw [hbarShift_formula]
      simp [k, gaugeShift, eta4, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine ⟨hp_ok, hc_ok, hh_sh, hinv_amp, fun hbar hsym hhg => ?_, huniq⟩
    exact ⟨(hbar 1 1 - hbar 2 2) / 2, hbar 1 2,
      ![(hbar 0 0 + (hbar 1 1 + hbar 2 2) / 2) / (2 * ω), hbar 0 1 / ω, hbar 0 2 / ω,
        (hbar 0 0 - (hbar 1 1 + hbar 2 2) / 2) / (2 * ω)], rfl, rfl, hdec hbar hsym hhg⟩


/-! ## §2b Spin-`2` Helicity, Geodesic-Deviation Tidal Shear, and Isaacson Flux (`CRY-077`) -/

/-- Transverse `(x, y)` plane spatial rotation `R_z(θ)` in `SO(2) ⊂ SO^+(1, 3)`. -/
noncomputable def rotZ4 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0,           0,          0;
     0, Real.cos θ, -Real.sin θ, 0;
     0, Real.sin θ,  Real.cos θ, 0;
     0, 0,           0,          1]

/-- Oscillating `TT` gravitational plane wave `h_+(t) ε_+ + h_×(t) ε_×`. -/
noncomputable def hTT (hP hC ω t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (hP * Real.cos (ω * t)) • epsPlus4 + (hC * Real.cos (ω * t)) • epsCross4

/-- First time derivative `∂_t hTT`. -/
noncomputable def hTT_d (hP hC ω t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (-ω * hP * Real.sin (ω * t)) • epsPlus4 + (-ω * hC * Real.sin (ω * t)) • epsCross4

/-- Second time derivative `∂_t^2 hTT = -ω^2 hTT`. -/
noncomputable def hTT_dd (hP hC ω t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (-(ω ^ 2) * hP * Real.cos (ω * t)) • epsPlus4 + (-(ω ^ 2) * hC * Real.cos (ω * t)) • epsCross4

/-- Geodesic-deviation tidal acceleration `a_tidal(ξ) = (1/2) (∂_t^2 hTT) ξ`. -/
noncomputable def aTidal (hP hC ω t : ℝ) (ξ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (1 / 2 : ℝ) • (hTT_dd hP hC ω t *ᵥ ξ)

/-- Isaacson gravitational-wave energy flux `(1 / (32 π G)) (h_+'^2 + h_×'^2)`. -/
noncomputable def fluxGW (G hPdot hCdot : ℝ) : ℝ :=
  (1 / (32 * Real.pi * G)) * (hPdot ^ 2 + hCdot ^ 2)

/-- **Theorem 2 (`GravitationalWave_Helicity2_TidalRingShear_And_IsaacsonFlux`, `CRY-077`):**
1. Exact spin-`2` helicity under `rotZ4 θ`: `ε_+` and `ε_×` mix by angle `2θ` (`-1` at `θ = π/2`, `+1` at `θ = π`).
2. Exact `HasDerivAt` second-derivative tidal acceleration `aTidal = (1/2) (∂_t^2 hTT) ξ`:
   pure `+` stretches `x` and compresses `y` oppositely with `a_0 = a_3 = 0` and zero area divergence;
   pure `×` shears along the `45`-degree axes `(0, 1, ±1, 0)`.
3. Exact Isaacson energy flux `fluxGW G hPdot hCdot ≥ 0` (strictly positive for nonzero `TT` oscillations),
   with time-averaged flux over `[0, 2π/ω]` equal to `ω^2 (h_+^2 + h_×^2) / (64 π G) > 0`. -/
theorem GravitationalWave_Helicity2_TidalRingShear_And_IsaacsonFlux :
    ((∀ θ : ℝ,
        rotZ4 θ * epsPlus4 * (rotZ4 θ)ᵀ = Real.cos (2 * θ) • epsPlus4 + Real.sin (2 * θ) • epsCross4 ∧
        rotZ4 θ * epsCross4 * (rotZ4 θ)ᵀ = -Real.sin (2 * θ) • epsPlus4 + Real.cos (2 * θ) • epsCross4) ∧
      (rotZ4 (Real.pi / 2) * epsPlus4 * (rotZ4 (Real.pi / 2))ᵀ = -epsPlus4 ∧
       rotZ4 (Real.pi / 2) * epsCross4 * (rotZ4 (Real.pi / 2))ᵀ = -epsCross4 ∧
       rotZ4 Real.pi * epsPlus4 * (rotZ4 Real.pi)ᵀ = epsPlus4 ∧
       rotZ4 Real.pi * epsCross4 * (rotZ4 Real.pi)ᵀ = epsCross4)) ∧
    ((∀ (hP hC ω t : ℝ) (i j : Fin 4),
        HasDerivAt (fun s => hTT hP hC ω s i j) (hTT_d hP hC ω t i j) t ∧
        HasDerivAt (fun s => hTT_d hP hC ω s i j) (hTT_dd hP hC ω t i j) t) ∧
      (∀ (hP ω t : ℝ) (ξ : Fin 4 → ℝ),
        aTidal hP 0 ω t ξ 0 = 0 ∧
        aTidal hP 0 ω t ξ 1 = -(1 / 2 : ℝ) * ω ^ 2 * hP * Real.cos (ω * t) * ξ 1 ∧
        aTidal hP 0 ω t ξ 2 = (1 / 2 : ℝ) * ω ^ 2 * hP * Real.cos (ω * t) * ξ 2 ∧
        aTidal hP 0 ω t ξ 3 = 0) ∧
      (∀ (hC ω t : ℝ),
        aTidal 0 hC ω t ![0, 1, 1, 0] =
          (-(1 / 2 : ℝ) * ω ^ 2 * hC * Real.cos (ω * t)) • ![0, 1, 1, 0] ∧
        aTidal 0 hC ω t ![0, 1, -1, 0] =
          ((1 / 2 : ℝ) * ω ^ 2 * hC * Real.cos (ω * t)) • ![0, 1, -1, 0]) ∧
      (∀ hP hC ω t : ℝ,
        aTidal hP hC ω t ![0, 1, 0, 0] 1 + aTidal hP hC ω t ![0, 0, 1, 0] 2 +
          aTidal hP hC ω t ![0, 0, 0, 1] 3 = 0)) ∧
    ((∀ G hPdot hCdot : ℝ, 0 < G →
        0 ≤ fluxGW G hPdot hCdot ∧
        ((hPdot ≠ 0 ∨ hCdot ≠ 0) → 0 < fluxGW G hPdot hCdot)) ∧
      (∀ G hP hC ω : ℝ, 0 < G → 0 < ω →
        (ω / (2 * Real.pi)) *
          ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
            fluxGW G (-ω * hP * Real.sin (ω * t)) (-ω * hC * Real.sin (ω * t)) =
          ω ^ 2 * (hP ^ 2 + hC ^ 2) / (64 * Real.pi * G) ∧
        ((hP ≠ 0 ∨ hC ≠ 0) → 0 < ω ^ 2 * (hP ^ 2 + hC ^ 2) / (64 * Real.pi * G)))) := by
  have hrot : ∀ θ : ℝ,
      rotZ4 θ * epsPlus4 * (rotZ4 θ)ᵀ = Real.cos (2 * θ) • epsPlus4 + Real.sin (2 * θ) • epsCross4 ∧
      rotZ4 θ * epsCross4 * (rotZ4 θ)ᵀ = -Real.sin (2 * θ) • epsPlus4 + Real.cos (2 * θ) • epsCross4 := by
    intro θ
    have hc2 := Real.cos_two_mul' θ
    have hs2 := Real.sin_two_mul θ
    constructor <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotZ4, epsPlus4, epsCross4, Matrix.mul_apply, Fin.sum_univ_four, hc2, hs2] <;> ring
  have hspec : rotZ4 (Real.pi / 2) * epsPlus4 * (rotZ4 (Real.pi / 2))ᵀ = -epsPlus4 ∧
      rotZ4 (Real.pi / 2) * epsCross4 * (rotZ4 (Real.pi / 2))ᵀ = -epsCross4 ∧
      rotZ4 Real.pi * epsPlus4 * (rotZ4 Real.pi)ᵀ = epsPlus4 ∧
      rotZ4 Real.pi * epsCross4 * (rotZ4 Real.pi)ᵀ = epsCross4 := by
    have h90 := hrot (Real.pi / 2)
    have h180 := hrot Real.pi
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi] at h90
    rw [Real.cos_two_pi, Real.sin_two_pi] at h180
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp [h90.1, h90.2, h180.1, h180.2]
  have hder : ∀ (hP hC ω t : ℝ) (i j : Fin 4),
      HasDerivAt (fun s => hTT hP hC ω s i j) (hTT_d hP hC ω t i j) t ∧
      HasDerivAt (fun s => hTT_d hP hC ω s i j) (hTT_dd hP hC ω t i j) t := by
    intro hP hC ω t i j
    have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
      simpa using ((hasDerivAt_id t).const_mul ω).cos
    have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
      simpa using ((hasDerivAt_id t).const_mul ω).sin
    have h1 : HasDerivAt (fun s => hTT hP hC ω s i j) (hTT_d hP hC ω t i j) t := by
      have ha := (hcos.const_mul hP).mul_const (epsPlus4 i j)
      have hc := (hcos.const_mul hC).mul_const (epsCross4 i j)
      have hsum := ha.fun_add hc
      convert hsum using 1
      · ext s; simp [hTT]
      · simp [hTT_d]; ring
    have h2 : HasDerivAt (fun s => hTT_d hP hC ω s i j) (hTT_dd hP hC ω t i j) t := by
      have ha := (hsin.const_mul (-ω * hP)).mul_const (epsPlus4 i j)
      have hc := (hsin.const_mul (-ω * hC)).mul_const (epsCross4 i j)
      have hsum := ha.fun_add hc
      convert hsum using 1
      · ext s; simp [hTT_d, mul_assoc]
      · simp [hTT_dd]; ring
    exact ⟨h1, h2⟩
  have hplus : ∀ (hP ω t : ℝ) (ξ : Fin 4 → ℝ),
      aTidal hP 0 ω t ξ 0 = 0 ∧
      aTidal hP 0 ω t ξ 1 = -(1 / 2 : ℝ) * ω ^ 2 * hP * Real.cos (ω * t) * ξ 1 ∧
      aTidal hP 0 ω t ξ 2 = (1 / 2 : ℝ) * ω ^ 2 * hP * Real.cos (ω * t) * ξ 2 ∧
      aTidal hP 0 ω t ξ 3 = 0 := by
    intro hP ω t ξ
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [aTidal, hTT_dd, epsPlus4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring
  have hcross : ∀ (hC ω t : ℝ),
      aTidal 0 hC ω t ![0, 1, 1, 0] =
        (-(1 / 2 : ℝ) * ω ^ 2 * hC * Real.cos (ω * t)) • ![0, 1, 1, 0] ∧
      aTidal 0 hC ω t ![0, 1, -1, 0] =
        ((1 / 2 : ℝ) * ω ^ 2 * hC * Real.cos (ω * t)) • ![0, 1, -1, 0] := by
    intro hC ω t
    constructor <;>
    · ext i; fin_cases i <;>
        simp [aTidal, hTT_dd, epsCross4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have hdiv0 : ∀ hP hC ω t : ℝ,
      aTidal hP hC ω t ![0, 1, 0, 0] 1 + aTidal hP hC ω t ![0, 0, 1, 0] 2 +
        aTidal hP hC ω t ![0, 0, 0, 1] 3 = 0 := by
    intro hP hC ω t
    simp [aTidal, hTT_dd, epsPlus4, epsCross4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hflux_pos : ∀ G hPdot hCdot : ℝ, 0 < G →
      0 ≤ fluxGW G hPdot hCdot ∧
      ((hPdot ≠ 0 ∨ hCdot ≠ 0) → 0 < fluxGW G hPdot hCdot) := by
    intro G hPdot hCdot hG
    have hpi := Real.pi_pos
    refine ⟨by unfold fluxGW; positivity, fun hnz => ?_⟩
    have hsum_pos : 0 < hPdot ^ 2 + hCdot ^ 2 := by
      rcases hnz with h | h
      · linarith [sq_pos_iff.mpr h, sq_nonneg hCdot]
      · linarith [sq_pos_iff.mpr h, sq_nonneg hPdot]
    unfold fluxGW; positivity
  have hflux_avg : ∀ G hP hC ω : ℝ, 0 < G → 0 < ω →
      (ω / (2 * Real.pi)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
          fluxGW G (-ω * hP * Real.sin (ω * t)) (-ω * hC * Real.sin (ω * t)) =
        ω ^ 2 * (hP ^ 2 + hC ^ 2) / (64 * Real.pi * G) ∧
      ((hP ≠ 0 ∨ hC ≠ 0) → 0 < ω ^ 2 * (hP ^ 2 + hC ^ 2) / (64 * Real.pi * G)) := by
    intro G hP hC ω hG hω
    have hpi := Real.pi_pos
    have hfn : (fun t : ℝ => fluxGW G (-ω * hP * Real.sin (ω * t)) (-ω * hC * Real.sin (ω * t))) =
        fun t : ℝ => (ω ^ 2 * (hP ^ 2 + hC ^ 2) / (32 * Real.pi * G)) * Real.sin (ω * t) ^ 2 := by
      ext t; unfold fluxGW; ring
    have hint : ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.sin (ω * t) ^ 2 = Real.pi / ω := by
      let F : ℝ → ℝ := fun t => t / 2 - Real.sin (2 * ω * t) / (4 * ω)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / ω),
          HasDerivAt F (Real.sin (ω * t) ^ 2) t := by
        intro t _
        have hlin : HasDerivAt (fun s => 2 * ω * s) (2 * ω * 1) t :=
          (hasDerivAt_id t).const_mul (2 * ω)
        have hF : HasDerivAt F (1 / 2 - (Real.cos (2 * ω * t) * (2 * ω * 1)) / (4 * ω)) t :=
          ((hasDerivAt_id t).div_const 2).sub ((hlin.sin).div_const (4 * ω))
        convert hF using 1
        have hcos : Real.cos (2 * ω * t) = 1 - 2 * Real.sin (ω * t) ^ 2 := by
          rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul, Real.sin_sq]
          ring
        rw [hcos]
        field_simp [hω.ne']
        try ring
      have hcont : Continuous fun t : ℝ => Real.sin (ω * t) ^ 2 :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      simp only [F, zero_div, mul_zero, Real.sin_zero, sub_zero]
      rw [show 2 * ω * (2 * Real.pi / ω) = 2 * (2 * Real.pi) by field_simp [hω.ne'],
        Real.sin_two_mul, Real.sin_two_pi, mul_zero, zero_mul, zero_div, sub_zero]
      ring
    have havg : (ω / (2 * Real.pi)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
          fluxGW G (-ω * hP * Real.sin (ω * t)) (-ω * hC * Real.sin (ω * t)) =
        ω ^ 2 * (hP ^ 2 + hC ^ 2) / (64 * Real.pi * G) := by
      rw [hfn, intervalIntegral.integral_const_mul, hint]
      field_simp [hG.ne', hω.ne', hpi.ne']; ring
    refine ⟨havg, fun hnz => ?_⟩
    have hsum_pos : 0 < hP ^ 2 + hC ^ 2 := by
      rcases hnz with h | h
      · linarith [sq_pos_iff.mpr h, sq_nonneg hC]
      · linarith [sq_pos_iff.mpr h, sq_nonneg hP]
    positivity
  exact ⟨⟨hrot, hspec⟩, ⟨hder, hplus, hcross, hdiv0⟩, ⟨hflux_pos, hflux_avg⟩⟩


/-! ## §2c `FCC12` `(S1)` Householder Propagation of Both `Sym_0` `TT` Modes (`CRY-077`) -/

/-- `Sym_0(ℚ^3)` `TT` tensor field on `FCC12` carrying both `+` and `×` amplitudes. -/
def tensorTTField (hp hc : FCC12 → ℚ) (x : FCC12) (i : Fin 5) : ℚ :=
  hp x * ttPol5 0 i + hc x * ttPol5 1 i

/-- **Theorem 3 (`FCC12_S1_TwoTT_Spin2_WavePropagation`, `CRY-077`):**
Directly instantiates `S1_Householder_To_TwoStep_Wave_Equivalence` on `FCC12` (`864` sites) for
BOTH `Sym_0` `TT` polarization amplitudes `(h_+, h_×)` (`ttPol5` = `{ePlus5, eCross5}`):
exact 2-step wave equivalence `ufWeightedS1 = waveWeightedU`, simultaneous cleared quadratic energy
conservation, exact trace-free `Sym_0` tensor embedding with zero longitudinal (`eLong5`) cross-talk,
and shared leading dispersion speed `√(3 * fccLead2) = |k|` with `Photon.lean`. -/
theorem FCC12_S1_TwoTT_Spin2_WavePropagation :
    (∀ (k : ℚ) (δ src : Fin 2 → ℕ → FCC12 → ℚ),
      (∀ p t x, k * δ p t x = src p t x) →
      (∀ p t x, ufWeightedS1 (fccWeights k) k (δ p) t x = waveWeightedU (fccWeights k) k (src p) t x) ∧
      (∀ (b : Fin 2 → FCC12 × FCC12 → ℚ) (h : Fin 2 → FCC12 → ℚ),
        ∑ p : Fin 2, energyWeightedS1 (fccWeights k) k
            (stepWeightedS1 (fccWeights k) k 0 (b p, h p)).1
            (stepWeightedS1 (fccWeights k) k 0 (b p, h p)).2 =
          ∑ p : Fin 2, energyWeightedS1 (fccWeights k) k (b p) (h p))) ∧
    (∀ (hp hc : FCC12 → ℚ) (x : FCC12) (q : ℚ),
      (sym0Of (tensorTTField hp hc x)).trace = 0 ∧
      (sym0Of (tensorTTField hp hc x))ᵀ = sym0Of (tensorTTField hp hc x) ∧
      tensorTTField hp hc x 4 = 0 ∧
      curlA3Mat 0 0 q *ᵥ eLong5 = 0 ∧
      (curlA3Mat 0 0 q ^ 2) *ᵥ ttPol5 0 = (-(q ^ 2)) • ttPol5 0 ∧
      (curlA3Mat 0 0 q ^ 2) *ᵥ ttPol5 1 = (-(q ^ 2)) • ttPol5 1) ∧
    (∀ kx ky kz : ℝ, Real.sqrt (3 * fccLead2 kx ky kz) = Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2)) := by
  have hS1 := S1_Householder_To_TwoStep_Wave_Equivalence
  have hMax := CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.2.2
  have hPhot := FCC12_TTPhoton_Fock_Quantization
  refine ⟨fun k δ src hsrc => ?_, fun hp hc x q => ?_, fun kx ky kz => (hPhot.2.1 kx ky kz).2.2⟩
  · have hfcc := hS1.2.1 k
    refine ⟨fun p t x => (hfcc (δ p) (src p) (hsrc p)).2.2.2.2 t x, fun b h => ?_⟩
    refine Finset.sum_congr rfl fun p _ => ?_
    have hws := (hfcc (δ 0) (src 0) (hsrc 0)).2
    exact (hS1.1 (fccWeights k) hws.1 k hws.2.1 (δ p) (src p) (hsrc p)).2.2 (b p) (h p)
  · have hm := hMax q
    have htr : (sym0Of (tensorTTField hp hc x)).trace = 0 := by
      simp [Matrix.trace, sym0Of, tensorTTField, ttPol5, ePlus5, eCross5, Fin.sum_univ_three]
    have hsym : (sym0Of (tensorTTField hp hc x))ᵀ = sym0Of (tensorTTField hp hc x) := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [sym0Of, tensorTTField, ttPol5, ePlus5, eCross5]
    have h4 : tensorTTField hp hc x 4 = 0 := by
      simp [tensorTTField, ttPol5, ePlus5, eCross5]
    exact ⟨htr, hsym, h4, hm.2.2.2.2.1, hm.2.2.1.2.2.1, hm.2.2.1.2.2.2⟩


/-! ## §2d Headline Theorem (`GravitationalWaves_LinearizedEinsteinTT2Modes_Helicity2_TidalShear_IsaacsonFlux_And_FCC12S1`) -/

/-- **Combined Headline Theorem (`CRY-077` / `EIN-130`, `shape, not a result`):**
Proves linearized Einstein plane-wave gauge invariance, harmonic-gauge speed `c = 1` (`k^2 = 0`),
unique `10 - 4 - 4 = 2` `TT` polarization count (`epsPlus4, epsCross4`), spin-`2` `SO(2)` helicity,
geodesic-deviation tidal ring shear, Isaacson flux positivity & time average, and simultaneous
`FCC12` `(S1)` Householder propagation of both `TT` polarizations with shared `c = 1` dispersion. -/
theorem GravitationalWaves_LinearizedEinsteinTT2Modes_Helicity2_TidalShear_IsaacsonFlux_And_FCC12S1 :
    ((∀ (k ξ : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ), hᵀ = h →
        einsteinPW k (h + gaugeShift k ξ) = einsteinPW k h) ∧
      (∀ (k : Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ),
        hᵀ = h → harmonicGauge k (traceRev h) →
        einsteinPW k h = (-(1 / 2 : ℝ) * minkDot k k) • traceRev h ∧
        (einsteinPW k h = 0 → traceRev h ≠ 0 → k 0 ^ 2 = k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2)) ∧
      (∀ ω : ℝ, ω ≠ 0 →
        (∀ hbar : Matrix (Fin 4) (Fin 4) ℝ, hbarᵀ = hbar → harmonicGauge ![ω, 0, 0, ω] hbar →
          ∃ (hP hC : ℝ) (ξ : Fin 4 → ℝ),
            hbar = hP • epsPlus4 + hC • epsCross4 + hbarShift ![ω, 0, 0, ω] ξ) ∧
        (∀ (hP hC : ℝ) (ξ : Fin 4 → ℝ),
          hP • epsPlus4 + hC • epsCross4 = hbarShift ![ω, 0, 0, ω] ξ → hP = 0 ∧ hC = 0 ∧ ξ = 0))) ∧
    ((∀ θ : ℝ,
        rotZ4 θ * epsPlus4 * (rotZ4 θ)ᵀ = Real.cos (2 * θ) • epsPlus4 + Real.sin (2 * θ) • epsCross4 ∧
        rotZ4 θ * epsCross4 * (rotZ4 θ)ᵀ = -Real.sin (2 * θ) • epsPlus4 + Real.cos (2 * θ) • epsCross4) ∧
      (∀ (hP ω t : ℝ) (ξ : Fin 4 → ℝ),
        aTidal hP 0 ω t ξ 1 = -(1 / 2 : ℝ) * ω ^ 2 * hP * Real.cos (ω * t) * ξ 1 ∧
        aTidal hP 0 ω t ξ 2 = (1 / 2 : ℝ) * ω ^ 2 * hP * Real.cos (ω * t) * ξ 2) ∧
      (∀ G hP hC ω : ℝ, 0 < G → 0 < ω →
        (ω / (2 * Real.pi)) *
          ∫ t in (0 : ℝ)..(2 * Real.pi / ω),
            fluxGW G (-ω * hP * Real.sin (ω * t)) (-ω * hC * Real.sin (ω * t)) =
          ω ^ 2 * (hP ^ 2 + hC ^ 2) / (64 * Real.pi * G))) ∧
    ((∀ (k : ℚ) (δ src : Fin 2 → ℕ → FCC12 → ℚ),
        (∀ p t x, k * δ p t x = src p t x) →
        ∀ p t x, ufWeightedS1 (fccWeights k) k (δ p) t x = waveWeightedU (fccWeights k) k (src p) t x) ∧
      (∀ kx ky kz : ℝ, Real.sqrt (3 * fccLead2 kx ky kz) = Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2))) := by
  have h1 := LinearizedEinstein_PlaneWave_GaugeInvariance_SpeedOne_And_TT2Count
  have h2 := GravitationalWave_Helicity2_TidalRingShear_And_IsaacsonFlux
  have h3 := FCC12_S1_TwoTT_Spin2_WavePropagation
  refine ⟨⟨fun k ξ h hs => (h1.2.1 k ξ h hs).2, fun k h hsym hharm => ⟨(h1.2.2.1 k h hsym hharm).1, fun h0 hnz =>
      ((h1.2.2.1 k h hsym hharm).2 h0 hnz).2⟩, fun ω hω =>
      ⟨fun hbar hsym hhg => let ⟨hP, hC, ξ, _, _, heq⟩ := (h1.2.2.2 ω hω).2.2.2.2.1 hbar hsym hhg; ⟨hP, hC, ξ, heq⟩,
       (h1.2.2.2 ω hω).2.2.2.2.2⟩⟩,
    ⟨h2.1.1, fun hP ω t ξ => ⟨(h2.2.1.2.1 hP ω t ξ).2.1, (h2.2.1.2.1 hP ω t ξ).2.2.1⟩,
      fun G hP hC ω hG hω => (h2.2.2.2 G hP hC ω hG hω).1⟩,
    ⟨fun k δ src hsrc => (h3.1 k δ src hsrc).1, h3.2.2⟩⟩

#print axioms LinearizedEinstein_PlaneWave_GaugeInvariance_SpeedOne_And_TT2Count
#print axioms GravitationalWave_Helicity2_TidalRingShear_And_IsaacsonFlux
#print axioms FCC12_S1_TwoTT_Spin2_WavePropagation
#print axioms GravitationalWaves_LinearizedEinsteinTT2Modes_Helicity2_TidalShear_IsaacsonFlux_And_FCC12S1

end Reached.GravitationalWaves
