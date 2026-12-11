import Mathlib
import Physics.SpaceTime.Core
import Physics.SpaceTime.PauliAndOscillator
import Reached.PlancksLaw

/-!
# Degeneracy Pressure (`CRY-166` / `QUA-110`): Pauli Fermi Sea Gap, `FCC12` Mode Filling, Fermi-Dirac Limits, and Polytropic `n^(5/3)` & `n^(4/3)` Equations of State

**Records:** CRY-166, CRY-442
**Shows:**
- Proves the main results (popcount5_le_five, E_box_Fermi_closed, Pauli_FermiSea_ZeroTemperature_EnergyGap_And_1DBoxPressure, FermiDirac_Occupation_PauliBound_And_ZeroTempStepLimit, kF_of_n_pow, FermiGas3D_Polytropic_NR53_And_UR43_EquationsOfState, DegeneracyPressure_PauliFermiSea_FCC12Filling_FermiDirac_And_PolytropicEOS) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/DegeneracyPressure] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the.
**Rests on:** none (mathematics only)
-/

namespace Reached.DegeneracyPressure

open Matrix BigOperators Filter Topology MeasureTheory Set intervalIntegral
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Physics.SpaceTime.Core
open Physics.SpaceTime.PauliAndOscillator
open Physics.Particles.StandardModelBase
open Physics.Particles.WeinbergAngle
open Reached.HiggsAndPhoton
open Reached.Photon
open Reached.PlancksLaw

/-! ## §2a Pauli Fermi Sea Gap, `1D` Box Pressure (`~ N^3 / L^3`), `Cl(10)` Saturation, and `FCCBrillouin864` Filling (`CRY-166`) -/

/-- Single-particle energy spectrum `(pi^2 / (2 m L^2)) (k + 1)^2` of a `1D` box (`k : ℕ`, `hbar = 1`). -/
noncomputable def eps_box (m L : ℝ) (k : ℕ) : ℝ :=
  (Real.pi ^ 2 / (2 * m * L ^ 2)) * ((k : ℝ) + 1) ^ 2

/-- Zero-temperature `N`-fermion `1D` box Fermi sea energy `∑_{k=0}^{N-1} eps_box m L k`. -/
noncomputable def E_box_Fermi (m L : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, eps_box m L k

/-- Exact `1D` box Fermi degeneracy pressure `-∂E_box_Fermi/∂L = (pi^2 / (6 m L^3)) N (N+1) (2N+1)`. -/
noncomputable def P_box_Fermi (m L : ℝ) (N : ℕ) : ℝ :=
  (Real.pi ^ 2 / (6 * m * L ^ 3)) * (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1)

private lemma popcount5_le_five : ∀ a : Fin 32, popcount5 a ≤ 5 := by decide

private lemma E_box_Fermi_closed (m L : ℝ) (N : ℕ) :
    E_box_Fermi m L N =
      (Real.pi ^ 2 / (12 * m * L ^ 2)) * (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
  induction N with
  | zero => simp [E_box_Fermi]
  | succ k ih =>
      unfold E_box_Fermi
      rw [Finset.sum_range_succ]
      change E_box_Fermi m L k + eps_box m L k = _
      rw [ih]
      unfold eps_box
      push_cast
      ring

/-- **Theorem 1 (`Pauli_FermiSea_ZeroTemperature_EnergyGap_And_1DBoxPressure`, `CRY-166`):**
1. Any strictly increasing spectrum `eps : ℕ → ℝ` forces every `N`-fermion Pauli subset `S` (`N >= 2`)
   strictly above the `N`-boson condensed energy `N * eps 0`.
2. On a `1D` box, `E_box_Fermi m L N = (pi^2 / (12 m L^2)) N (N + 1) (2 N + 1)`, giving exact
   `HasDerivAt` degeneracy pressure `P_box_Fermi = (2 / L) E_box_Fermi > 0` (`~ N^3 / L^3`) and
   strictly higher energy upon compression (`L1 < L2 -> E(L2) < E(L1)`).
3. On `FCCBrillouin864` (`PlancksLaw`), `863` modes are strictly positive and `(0,0,0)` is the sole
   zero mode, so any Pauli-excluded `N >= 2` fermionic configuration has strictly positive kinetic
   energy at `T = 0` (unlike condensed bosons at `(0,0,0)` with energy `0`), paired with `Cl(10)`
   `H_ferm32` `5`-mode fermionic Pauli saturation (`(modeDag32 v)^2 = 0`, `popcount5 <= 5`). -/
theorem Pauli_FermiSea_ZeroTemperature_EnergyGap_And_1DBoxPressure :
    (∀ (eps : ℕ → ℝ), StrictMono eps →
      (∀ (S : Finset ℕ), 2 ≤ S.card → (S.card : ℝ) * eps 0 < ∑ k ∈ S, eps k) ∧
      (∀ N : ℕ, 2 ≤ N → (N : ℝ) * eps 0 < ∑ k ∈ Finset.range N, eps k)) ∧
    (∀ (m L L1 L2 : ℝ) (N : ℕ),
      E_box_Fermi m L N =
        (Real.pi ^ 2 / (12 * m * L ^ 2)) * (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) ∧
      (0 < m → 0 < L → 1 ≤ N →
        0 < E_box_Fermi m L N ∧
        0 < P_box_Fermi m L N ∧
        HasDerivAt (fun x => E_box_Fermi m x N) (-P_box_Fermi m L N) L ∧
        P_box_Fermi m L N * L = 2 * E_box_Fermi m L N) ∧
      (0 < m → 0 < L1 → L1 < L2 → 1 ≤ N →
        E_box_Fermi m L2 N < E_box_Fermi m L1 N)) ∧
    ((∀ (S : Finset FCCBrillouin864), 2 ≤ S.card → 0 < ∑ k ∈ S, omegaFCC_grid k) ∧
      0 < ∑ k : FCCBrillouin864, omegaFCC_grid k ∧
      (∀ N : ℕ, (N : ℝ) * omegaFCC_grid (0, 0, 0) = 0) ∧
      (∀ (v : Fin 5 → ℂ) (k : Fin 5) (ψ : Fin 32 → ℂ) (a : Fin 32) (ω : ℝ) (i : Fin 16),
        modeDag32 v * modeDag32 v = 0 ∧
        0 ≤ expVal (numOp32 k) ψ ∧ expVal (numOp32 k) ψ ≤ cNormSq ψ ∧
        popcount5 a ≤ 5 ∧
        H_ferm32 ω *ᵥ (Pi.single (copy1EvenEquiv i).1 (1 : ℂ) : Fin 32 → ℂ) =
          ((ω * ((popcount5 (copy1EvenEquiv i).1 : ℝ) - 5 / 2) : ℝ) : ℂ) •
            (Pi.single (copy1EvenEquiv i).1 (1 : ℂ) : Fin 32 → ℂ))) := by
  refine ⟨fun eps hmono => ?_, fun m L L1 L2 N => ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · have hS : ∀ (S : Finset ℕ), 2 ≤ S.card → (S.card : ℝ) * eps 0 < ∑ k ∈ S, eps k := by
      intro S hcard
      have her : (S.erase 0).Nonempty := by
        rw [← Finset.card_pos]
        by_cases h0 : (0 : ℕ) ∈ S
        · rw [Finset.card_erase_of_mem h0]; omega
        · rw [Finset.erase_eq_of_notMem h0]; omega
      rcases her with ⟨k0, hk0⟩
      rw [Finset.mem_erase] at hk0
      have hconst : (S.card : ℝ) * eps 0 = ∑ _k ∈ S, eps 0 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      exact Finset.sum_lt_sum (fun k _ => hmono.monotone (Nat.zero_le k))
        ⟨k0, hk0.2, hmono (Nat.pos_of_ne_zero hk0.1)⟩
    exact ⟨hS, fun N hN => by simpa [Finset.card_range] using hS (Finset.range N) (by simpa)⟩
  · refine ⟨E_box_Fermi_closed m L N, fun hm hL hN => ?_, fun hm hL1 h12 hN => ?_⟩
    · have hN1 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
      have hE_pos : 0 < E_box_Fermi m L N := by
        rw [E_box_Fermi_closed]
        have hpi := Real.pi_pos
        positivity
      have hP_pos : 0 < P_box_Fermi m L N := by
        unfold P_box_Fermi
        have hpi := Real.pi_pos
        positivity
      have hderiv : HasDerivAt (fun x => E_box_Fermi m x N) (-P_box_Fermi m L N) L := by
        let C : ℝ := (Real.pi ^ 2 / (12 * m)) * (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1)
        have hfun : (fun x => E_box_Fermi m x N) = fun x => C * (1 / x ^ 2) := by
          funext x
          rw [E_box_Fermi_closed]
          dsimp only [C]
          ring
        rw [hfun]
        have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℝ) * L) L := by
          simpa using hasDerivAt_pow 2 L
        have hinv : HasDerivAt (fun x : ℝ => 1 / x ^ 2) (-(2 * L) / (L ^ 2) ^ 2) L := by
          have hd := (hasDerivAt_const L (1 : ℝ)).fun_div hx2 (pow_ne_zero 2 hL.ne')
          exact hd.congr_deriv (by ring)
        refine (hinv.const_mul C).congr_deriv ?_
        dsimp only [C]
        unfold P_box_Fermi
        field_simp [hm.ne', hL.ne']; ring
      have hvir : P_box_Fermi m L N * L = 2 * E_box_Fermi m L N := by
        rw [E_box_Fermi_closed]
        unfold P_box_Fermi
        field_simp [hm.ne', hL.ne']; ring
      exact ⟨hE_pos, hP_pos, hderiv, hvir⟩
    · rw [E_box_Fermi_closed, E_box_Fermi_closed]
      have hN1 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
      have hpi := Real.pi_pos
      have hnum : 0 < Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) := by positivity
      have hsq : L1 ^ 2 < L2 ^ 2 := sq_lt_sq' (by linarith) h12
      have hden1 : 0 < 12 * m * L1 ^ 2 := by positivity
      have hden2 : 12 * m * L1 ^ 2 < 12 * m * L2 ^ 2 := by nlinarith
      have hdiv : Real.pi ^ 2 / (12 * m * L2 ^ 2) < Real.pi ^ 2 / (12 * m * L1 ^ 2) :=
        div_lt_div_of_pos_left (sq_pos_of_pos hpi) hden1 hden2
      have hfac : 0 < (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) := by positivity
      nlinarith
  · intro S hcard
    have hBB := FCC12_Discrete_Blackbody_Sum
    have hnonneg : ∀ k : FCCBrillouin864, 0 ≤ omegaFCC_grid k := by
      intro k
      by_cases hk : k = (0, 0, 0)
      · rw [hk, hBB.2.1]
      · exact (hBB.2.2.1 k hk).le
    have her : (S.erase (0, 0, 0)).Nonempty := by
      rw [← Finset.card_pos]
      by_cases h0 : (0, 0, 0) ∈ S
      · rw [Finset.card_erase_of_mem h0]; omega
      · rw [Finset.erase_eq_of_notMem h0]; omega
    rcases her with ⟨k0, hk0⟩
    rw [Finset.mem_erase] at hk0
    exact Finset.sum_pos' (fun k _ => hnonneg k) ⟨k0, hk0.2, hBB.2.2.1 k0 hk0.1⟩
  · have hBB := FCC12_Discrete_Blackbody_Sum
    have hnonneg : ∀ k : FCCBrillouin864, 0 ≤ omegaFCC_grid k := by
      intro k
      by_cases hk : k = (0, 0, 0)
      · rw [hk, hBB.2.1]
      · exact (hBB.2.2.1 k hk).le
    exact Finset.sum_pos' (fun k _ => hnonneg k) ⟨(1, 0, 0), Finset.mem_univ _, hBB.2.2.1 (1, 0, 0) (by decide)⟩
  · intro N
    rw [FCC12_Discrete_Blackbody_Sum.2.1, mul_zero]
  · intro v k ψ a ω i
    have hP := CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor
    have hH := CleanCrystal_HarmonicOscillator_BosonicFockLadder_And_Cl10FermionicOscillator.2.2
    exact ⟨hP.2.1.2.1 v, (hP.2.1.2.2.2.2.2 k ψ).1, (hP.2.1.2.2.2.2.2 k ψ).2,
      popcount5_le_five a, (hH ω).2.2.2.2.1 i⟩


/-! ## §2b Fermi-Dirac Distribution `n_FD`: Pauli Cap (`< 1`), Bose Contrast, and `T -> 0+` Step Limit (`CRY-166`) -/

/-- Fermi-Dirac thermal occupation number `n_FD(beta, mu, eps) = 1 / (exp(beta * (eps - mu)) + 1)`. -/
noncomputable def nFD (β μ ε : ℝ) : ℝ :=
  1 / (Real.exp (β * (ε - μ)) + 1)

/-- **Theorem 2 (`FermiDirac_Occupation_PauliBound_And_ZeroTempStepLimit`, `CRY-166`):**
1. Strict Pauli occupation cap `0 < nFD β μ ε < 1` for all `β, μ, ε` (`< nBose β (ε - μ)` for
   `ε > μ`, whereas `nBose β ω` from `PlancksLaw` grows past any finite bound `M` as `ω -> 0+`).
2. Exact particle-hole symmetry `nFD β μ (μ + δ) + nFD β μ (μ - δ) = 1`, `nFD β μ μ = 1 / 2`,
   strict monotonic decrease in energy `ε`, and derivative `∂nFD/∂ε = -β nFD (1 - nFD)`.
3. Exact `T -> 0+` (`β -> atTop`) Fermi-Dirac step convergence to `1` (`ε < μ`), `1 / 2` (`ε = μ`),
   and `0` (`μ < ε`). -/
theorem FermiDirac_Occupation_PauliBound_And_ZeroTempStepLimit :
    (∀ (β μ ε : ℝ),
      0 < nFD β μ ε ∧ nFD β μ ε < 1 ∧
      nFD β μ μ = 1 / 2 ∧
      (∀ δ : ℝ, nFD β μ (μ + δ) + nFD β μ (μ - δ) = 1) ∧
      HasDerivAt (fun x => nFD β μ x) (-β * nFD β μ ε * (1 - nFD β μ ε)) ε) ∧
    (∀ (β μ ε1 ε2 : ℝ), 0 < β → ε1 < ε2 → nFD β μ ε2 < nFD β μ ε1) ∧
    (∀ (β μ ω : ℝ), 0 < β → 0 < ω →
      nFD β μ (μ + ω) < nBose β ω ∧
      (∀ M : ℝ, ∃ ω' : ℝ, 0 < ω' ∧ M < nBose β ω')) ∧
    (∀ (μ ε : ℝ),
      (ε < μ → Tendsto (fun β => nFD β μ ε) atTop (𝓝 1)) ∧
      Tendsto (fun β => nFD β μ μ) atTop (𝓝 (1 / 2 : ℝ)) ∧
      (μ < ε → Tendsto (fun β => nFD β μ ε) atTop (𝓝 0))) := by
  refine ⟨fun β μ ε => ?_, fun β μ ε1 ε2 hβ h12 => ?_, fun β μ ω hβ hω => ?_, fun μ ε => ⟨?_, ?_, ?_⟩⟩
  · have hexp_pos : 0 < Real.exp (β * (ε - μ)) := Real.exp_pos _
    have hden_gt1 : 1 < Real.exp (β * (ε - μ)) + 1 := by linarith
    have hpos : 0 < nFD β μ ε := by unfold nFD; positivity
    have hlt1 : nFD β μ ε < 1 := by
      unfold nFD
      exact (div_lt_one (by linarith)).mpr hden_gt1
    have hmid : nFD β μ μ = 1 / 2 := by
      unfold nFD; simp; norm_num
    have hph : ∀ δ : ℝ, nFD β μ (μ + δ) + nFD β μ (μ - δ) = 1 := by
      intro δ
      unfold nFD
      have hneg : Real.exp (β * (μ - δ - μ)) = (Real.exp (β * (μ + δ - μ)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have he_pos : 0 < Real.exp (β * (μ + δ - μ)) := Real.exp_pos _
      rw [hneg]
      field_simp [he_pos.ne', (by positivity : Real.exp (β * (μ + δ - μ)) + 1 ≠ 0),
        (by positivity : (Real.exp (β * (μ + δ - μ)))⁻¹ + 1 ≠ 0)]
      ring
    have hderiv : HasDerivAt (fun x => nFD β μ x) (-β * nFD β μ ε * (1 - nFD β μ ε)) ε := by
      unfold nFD
      have harg : HasDerivAt (fun x : ℝ => β * (x - μ)) β ε := by
        have hs : HasDerivAt (fun x : ℝ => x - μ) 1 ε := (hasDerivAt_id ε).sub_const μ
        simpa using hs.const_mul β
      have hden : HasDerivAt (fun x : ℝ => Real.exp (β * (x - μ)) + 1) (β * Real.exp (β * (ε - μ))) ε :=
        (harg.exp.congr_deriv (by ring)).add_const 1
      have hdiv := (hasDerivAt_const ε (1 : ℝ)).fun_div hden (by linarith)
      refine hdiv.congr_deriv ?_
      have hd_ne : Real.exp (β * (ε - μ)) + 1 ≠ 0 := by linarith
      field_simp [hd_ne]; ring
    exact ⟨hpos, hlt1, hmid, hph, hderiv⟩
  · unfold nFD
    have hden1 : 0 < Real.exp (β * (ε1 - μ)) + 1 := by positivity
    have hlt_exp : Real.exp (β * (ε1 - μ)) < Real.exp (β * (ε2 - μ)) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right h12 μ) hβ)
    exact div_lt_div_of_pos_left one_pos hden1 (by linarith)
  · have hnB := (BoseEinstein_SingleMode_And_TwoPol_Partition β ω hβ hω).2.2.2.1
    have hcmp : nFD β μ (μ + ω) < nBose β ω := by
      unfold nFD
      rw [hnB, show β * (μ + ω - μ) = β * ω by ring]
      have hexp_gt1 : 1 < Real.exp (β * ω) := Real.one_lt_exp_iff.mpr (mul_pos hβ hω)
      exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
    have hunb : ∀ M : ℝ, ∃ ω' : ℝ, 0 < ω' ∧ M < nBose β ω' := by
      intro M
      set K : ℝ := max M 1 + 1
      have hK1 : 1 < K := by dsimp only [K]; linarith [le_max_right M 1]
      have hMK : M < K := by dsimp only [K]; linarith [le_max_left M 1]
      have harg_gt1 : 1 < 1 + 1 / K := lt_add_of_pos_right 1 (by positivity)
      have hlog_pos : 0 < Real.log (1 + 1 / K) := Real.log_pos harg_gt1
      refine ⟨Real.log (1 + 1 / K) / (2 * β), by positivity, ?_⟩
      set ω' := Real.log (1 + 1 / K) / (2 * β)
      have hω'_pos : 0 < ω' := by dsimp only [ω']; positivity
      have hbw_lt : β * ω' < Real.log (1 + 1 / K) := by
        dsimp only [ω']
        rw [show β * (Real.log (1 + 1 / K) / (2 * β)) = Real.log (1 + 1 / K) / 2 by field_simp [hβ.ne']]
        exact half_lt_self hlog_pos
      have hexp_lt : Real.exp (β * ω') < 1 + 1 / K := by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 + 1 / K)]
        exact Real.exp_lt_exp.mpr hbw_lt
      have hexp_gt1' : 1 < Real.exp (β * ω') := Real.one_lt_exp_iff.mpr (mul_pos hβ hω'_pos)
      have hnB' := (BoseEinstein_SingleMode_And_TwoPol_Partition β ω' hβ hω'_pos).2.2.2.1
      rw [hnB']
      have hK_ne : K ≠ 0 := by linarith
      have hdiv : K < 1 / (Real.exp (β * ω') - 1) := by
        rw [show K = 1 / (1 / K) by field_simp [hK_ne]]
        exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
      linarith
    exact ⟨hcmp, hunb⟩
  · intro hlt
    have hmul : Tendsto (fun β : ℝ => (μ - ε) * β) atTop atTop :=
      tendsto_id.const_mul_atTop (sub_pos.mpr hlt)
    have hexp0 : Tendsto (fun β : ℝ => Real.exp (β * (ε - μ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun β : ℝ => Real.exp (-((μ - ε) * β))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
      refine h0.congr fun β => ?_
      rw [show -((μ - ε) * β) = β * (ε - μ) by ring]
    have hden : Tendsto (fun β : ℝ => Real.exp (β * (ε - μ)) + 1) atTop (𝓝 (0 + 1)) :=
      hexp0.add tendsto_const_nhds
    have hquot : Tendsto (fun β : ℝ => 1 / (Real.exp (β * (ε - μ)) + 1)) atTop (𝓝 (1 / (0 + 1 : ℝ))) :=
      tendsto_const_nhds.div hden (by norm_num)
    simpa [nFD] using hquot
  · have hconst : (fun β : ℝ => nFD β μ μ) = fun _ => (1 / 2 : ℝ) := by
      funext β; unfold nFD; simp; norm_num
    rw [hconst]
    exact tendsto_const_nhds
  · intro hgt
    have hmul : Tendsto (fun β : ℝ => (ε - μ) * β) atTop atTop :=
      tendsto_id.const_mul_atTop (sub_pos.mpr hgt)
    have hexp0 : Tendsto (fun β : ℝ => Real.exp (-((ε - μ) * β))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    refine squeeze_zero ?_ ?_ hexp0
    · intro β; unfold nFD; positivity
    · intro β
      unfold nFD
      have hexp_pos : 0 < Real.exp (β * (ε - μ)) := Real.exp_pos _
      rw [show -((ε - μ) * β) = -(β * (ε - μ)) by ring, Real.exp_neg, ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one hexp_pos (by linarith)


/-! ## §2c Continuum `3D` Fermi Gas Polytropic Equations of State (`P_NR ~ n^(5/3)`, `P_UR ~ n^(4/3)`) (`QUA-110`) -/

/-- `3D` Fermi gas number density `n = (g_s / (2 pi^2)) ∫_0^{kF} k^2 dk` (`hbar = 1`). -/
noncomputable def n_density_kF (g_s kF : ℝ) : ℝ :=
  (g_s / (2 * Real.pi ^ 2)) * ∫ k in (0 : ℝ)..kF, k ^ 2

/-- Inverted Fermi wavevector `kF(n) = (6 pi^2 n / g_s)^(1/3)`. -/
noncomputable def kF_of_n (g_s n : ℝ) : ℝ :=
  ((6 * Real.pi ^ 2 / g_s) * n) ^ (1 / 3 : ℝ)

/-- Non-relativistic kinetic energy density `(g_s / (2 pi^2)) ∫_0^{kF} (k^2 / (2 m)) k^2 dk`. -/
noncomputable def u_NR_kF (g_s m kF : ℝ) : ℝ :=
  (g_s / (2 * Real.pi ^ 2)) * ∫ k in (0 : ℝ)..kF, (k ^ 2 / (2 * m)) * k ^ 2

/-- Non-relativistic Fermi polytropic constant `K_NR = (g_s / (20 pi^2 m)) (6 pi^2 / g_s)^(5/3)`. -/
noncomputable def K_NR_coeff (g_s m : ℝ) : ℝ :=
  (g_s / (20 * Real.pi ^ 2 * m)) * (6 * Real.pi ^ 2 / g_s) ^ (5 / 3 : ℝ)

/-- Non-relativistic ground-state energy density `u_NR(n) = K_NR n^(5/3)`. -/
noncomputable def u_NR_of_n (g_s m n : ℝ) : ℝ :=
  K_NR_coeff g_s m * n ^ (5 / 3 : ℝ)

/-- Total non-relativistic Fermi gas energy `E_NR(N, V) = V * u_NR(N / V)`. -/
noncomputable def E_NR_gas (g_s m N V : ℝ) : ℝ :=
  V * u_NR_of_n g_s m (N / V)

/-- Non-relativistic degeneracy pressure `P_NR = (2/3) u_NR(N / V)`. -/
noncomputable def P_NR_gas (g_s m N V : ℝ) : ℝ :=
  (2 / 3 : ℝ) * u_NR_of_n g_s m (N / V)

/-- Ultra-relativistic kinetic energy density `(g_s / (2 pi^2)) ∫_0^{kF} (c k) k^2 dk`. -/
noncomputable def u_UR_kF (g_s c kF : ℝ) : ℝ :=
  (g_s / (2 * Real.pi ^ 2)) * ∫ k in (0 : ℝ)..kF, (c * k) * k ^ 2

/-- Ultra-relativistic Fermi polytropic constant `K_UR = (g_s c / (8 pi^2)) (6 pi^2 / g_s)^(4/3)`. -/
noncomputable def K_UR_coeff (g_s c : ℝ) : ℝ :=
  (g_s * c / (8 * Real.pi ^ 2)) * (6 * Real.pi ^ 2 / g_s) ^ (4 / 3 : ℝ)

/-- Ultra-relativistic ground-state energy density `u_UR(n) = K_UR n^(4/3)`. -/
noncomputable def u_UR_of_n (g_s c n : ℝ) : ℝ :=
  K_UR_coeff g_s c * n ^ (4 / 3 : ℝ)

/-- Total ultra-relativistic Fermi gas energy `E_UR(N, V) = V * u_UR(N / V)`. -/
noncomputable def E_UR_gas (g_s c N V : ℝ) : ℝ :=
  V * u_UR_of_n g_s c (N / V)

/-- Ultra-relativistic degeneracy pressure `P_UR = (1/3) u_UR(N / V)`. -/
noncomputable def P_UR_gas (g_s c N V : ℝ) : ℝ :=
  (1 / 3 : ℝ) * u_UR_of_n g_s c (N / V)

private lemma kF_of_n_pow {g_s n : ℝ} (hg : 0 < g_s) (hn : 0 ≤ n) (p : ℕ) :
    (kF_of_n g_s n) ^ p = ((6 * Real.pi ^ 2 / g_s) * n) ^ ((p : ℝ) / 3) := by
  unfold kF_of_n
  have hc_nn : 0 ≤ (6 * Real.pi ^ 2 / g_s) * n := by positivity
  rw [← Real.rpow_natCast (((6 * Real.pi ^ 2 / g_s) * n) ^ (1 / 3 : ℝ)) p, ← Real.rpow_mul hc_nn]
  congr 1; ring

/-- **Theorem 3 (`FermiGas3D_Polytropic_NR53_And_UR43_EquationsOfState`, `CRY-166` / `QUA-110`):**
Evaluates the exact `3D` Fermi momentum-sphere `intervalIntegral`s (`0..kF`), proving:
1. Exact `kF(n) = (6 pi^2 n / g_s)^(1/3)` inversion (`g_s = 2` for `E_{12}` spin-`1/2` doublet `Fin 2`).
2. Non-relativistic Fermi gas: `u_NR = K_NR n^(5/3)`, `HasDerivAt (E_NR_gas g_s m N) (-P_NR_gas) V`,
   exact `P_NR = (2/3) u_NR ~ (N/V)^(5/3) > 0`, and `P_NR * V = (2/3) E_NR`.
3. Ultra-relativistic Fermi gas: `u_UR = K_UR n^(4/3)`, `HasDerivAt (E_UR_gas g_s c N) (-P_UR_gas) V`,
   exact `P_UR = (1/3) u_UR ~ (N/V)^(4/3) > 0`, and softening from polytropic index `5/3` to `4/3`. -/
theorem FermiGas3D_Polytropic_NR53_And_UR43_EquationsOfState :
    (Fintype.card (Fin 2) = 2) ∧
    (∀ (g_s m c kF : ℝ),
      n_density_kF g_s kF = (g_s / (6 * Real.pi ^ 2)) * kF ^ 3 ∧
      u_NR_kF g_s m kF = (g_s / (20 * Real.pi ^ 2 * m)) * kF ^ 5 ∧
      u_UR_kF g_s c kF = (g_s * c / (8 * Real.pi ^ 2)) * kF ^ 4) ∧
    (∀ (g_s m c n : ℝ), 0 < g_s → 0 ≤ n →
      n_density_kF g_s (kF_of_n g_s n) = n ∧
      u_NR_kF g_s m (kF_of_n g_s n) = u_NR_of_n g_s m n ∧
      u_UR_kF g_s c (kF_of_n g_s n) = u_UR_of_n g_s c n) ∧
    (∀ (g_s m c N V s : ℝ), 0 < g_s → 0 < m → 0 < c → 0 < N → 0 < V → 0 < s →
      0 < K_NR_coeff g_s m ∧ 0 < K_UR_coeff g_s c ∧
      0 < P_NR_gas g_s m N V ∧ 0 < P_UR_gas g_s c N V ∧
      HasDerivAt (fun v => E_NR_gas g_s m N v) (-P_NR_gas g_s m N V) V ∧
      HasDerivAt (fun v => E_UR_gas g_s c N v) (-P_UR_gas g_s c N V) V ∧
      P_NR_gas g_s m N V * V = (2 / 3 : ℝ) * E_NR_gas g_s m N V ∧
      P_UR_gas g_s c N V * V = (1 / 3 : ℝ) * E_UR_gas g_s c N V ∧
      P_NR_gas g_s m N (s * V) = s ^ (-(5 / 3 : ℝ)) * P_NR_gas g_s m N V ∧
      P_UR_gas g_s c N (s * V) = s ^ (-(4 / 3 : ℝ)) * P_UR_gas g_s c N V) := by
  refine ⟨Fintype.card_fin 2, fun g_s m c kF => ?_, fun g_s m c n hg hn => ?_,
    fun g_s m c N V s hg hm hc hN hV hs => ?_⟩
  · have hn : n_density_kF g_s kF = (g_s / (6 * Real.pi ^ 2)) * kF ^ 3 := by
      unfold n_density_kF
      rw [integral_pow, zero_pow (by norm_num), sub_zero]
      ring
    have huNR : u_NR_kF g_s m kF = (g_s / (20 * Real.pi ^ 2 * m)) * kF ^ 5 := by
      unfold u_NR_kF
      have hfn : (fun k : ℝ => (k ^ 2 / (2 * m)) * k ^ 2) = fun k => (1 / (2 * m)) * k ^ 4 := by
        funext k; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero]
      ring
    have huUR : u_UR_kF g_s c kF = (g_s * c / (8 * Real.pi ^ 2)) * kF ^ 4 := by
      unfold u_UR_kF
      have hfn : (fun k : ℝ => (c * k) * k ^ 2) = fun k => c * k ^ 3 := by
        funext k; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero]
      ring
    exact ⟨hn, huNR, huUR⟩
  · have hpi := Real.pi_pos
    have hcoeff_nn : 0 ≤ (6 * Real.pi ^ 2 / g_s) := by positivity
    have hn_eq : n_density_kF g_s (kF_of_n g_s n) = n := by
      unfold n_density_kF
      rw [integral_pow, zero_pow (by norm_num), sub_zero, show (2 : ℕ) + 1 = 3 from rfl,
        kF_of_n_pow hg hn 3]
      norm_num
      field_simp [hg.ne', hpi.ne']; ring
    have huNR_eq : u_NR_kF g_s m (kF_of_n g_s n) = u_NR_of_n g_s m n := by
      unfold u_NR_kF u_NR_of_n K_NR_coeff
      have hfn : (fun k : ℝ => (k ^ 2 / (2 * m)) * k ^ 2) = fun k => (1 / (2 * m)) * k ^ 4 := by
        funext k; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero,
        show (4 : ℕ) + 1 = 5 from rfl, kF_of_n_pow hg hn 5,
        show ((5 : ℕ) : ℝ) / 3 = 5 / 3 by norm_num, Real.mul_rpow hcoeff_nn hn]
      ring
    have huUR_eq : u_UR_kF g_s c (kF_of_n g_s n) = u_UR_of_n g_s c n := by
      unfold u_UR_kF u_UR_of_n K_UR_coeff
      have hfn : (fun k : ℝ => (c * k) * k ^ 2) = fun k => c * k ^ 3 := by
        funext k; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero,
        show (3 : ℕ) + 1 = 4 from rfl, kF_of_n_pow hg hn 4,
        show ((4 : ℕ) : ℝ) / 3 = 4 / 3 by norm_num, Real.mul_rpow hcoeff_nn hn]
      ring
    exact ⟨hn_eq, huNR_eq, huUR_eq⟩
  · have hpi := Real.pi_pos
    have hKNR : 0 < K_NR_coeff g_s m := by
      unfold K_NR_coeff
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    have hKUR : 0 < K_UR_coeff g_s c := by
      unfold K_UR_coeff
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    have hNV : 0 < N / V := div_pos hN hV
    have hPNR : 0 < P_NR_gas g_s m N V := by
      unfold P_NR_gas u_NR_of_n
      exact mul_pos (by norm_num) (mul_pos hKNR (Real.rpow_pos_of_pos hNV _))
    have hPUR : 0 < P_UR_gas g_s c N V := by
      unfold P_UR_gas u_UR_of_n
      exact mul_pos (by norm_num) (mul_pos hKUR (Real.rpow_pos_of_pos hNV _))
    have hid : HasDerivAt (fun v : ℝ => v) 1 V := hasDerivAt_id V
    have hdiv : HasDerivAt (fun v : ℝ => N / v) (-N / V ^ 2) V := by
      have hd := (hasDerivAt_const V N).fun_div hid hV.ne'
      exact hd.congr_deriv (by ring)
    have hdNR : HasDerivAt (fun v => E_NR_gas g_s m N v) (-P_NR_gas g_s m N V) V := by
      have hrp : HasDerivAt (fun v : ℝ => (N / v) ^ (5 / 3 : ℝ))
          ((-N / V ^ 2) * (5 / 3 : ℝ) * (N / V) ^ ((5 / 3 : ℝ) - 1)) V :=
        hdiv.rpow_const (Or.inl hNV.ne')
      have hm_d := hid.mul (hrp.const_mul (K_NR_coeff g_s m))
      have hsub1 : (N / V) ^ ((5 / 3 : ℝ) - 1) = (N / V) ^ (5 / 3 : ℝ) / (N / V) :=
        Real.rpow_sub_one hNV.ne' (5 / 3 : ℝ)
      unfold E_NR_gas P_NR_gas u_NR_of_n
      refine hm_d.congr_deriv ?_
      rw [hsub1]
      field_simp [hN.ne', hV.ne']; ring
    have hdUR : HasDerivAt (fun v => E_UR_gas g_s c N v) (-P_UR_gas g_s c N V) V := by
      have hrp : HasDerivAt (fun v : ℝ => (N / v) ^ (4 / 3 : ℝ))
          ((-N / V ^ 2) * (4 / 3 : ℝ) * (N / V) ^ ((4 / 3 : ℝ) - 1)) V :=
        hdiv.rpow_const (Or.inl hNV.ne')
      have hm_d := hid.mul (hrp.const_mul (K_UR_coeff g_s c))
      have hsub1 : (N / V) ^ ((4 / 3 : ℝ) - 1) = (N / V) ^ (4 / 3 : ℝ) / (N / V) :=
        Real.rpow_sub_one hNV.ne' (4 / 3 : ℝ)
      unfold E_UR_gas P_UR_gas u_UR_of_n
      refine hm_d.congr_deriv ?_
      rw [hsub1]
      field_simp [hN.ne', hV.ne']; ring
    have heosNR : P_NR_gas g_s m N V * V = (2 / 3 : ℝ) * E_NR_gas g_s m N V := by
      unfold P_NR_gas E_NR_gas; ring
    have heosUR : P_UR_gas g_s c N V * V = (1 / 3 : ℝ) * E_UR_gas g_s c N V := by
      unfold P_UR_gas E_UR_gas; ring
    have hsNR : P_NR_gas g_s m N (s * V) = s ^ (-(5 / 3 : ℝ)) * P_NR_gas g_s m N V := by
      unfold P_NR_gas u_NR_of_n
      rw [show N / (s * V) = s⁻¹ * (N / V) by field_simp [hs.ne', hV.ne'],
        Real.mul_rpow (inv_pos.mpr hs).le hNV.le, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
      ring
    have hsUR : P_UR_gas g_s c N (s * V) = s ^ (-(4 / 3 : ℝ)) * P_UR_gas g_s c N V := by
      unfold P_UR_gas u_UR_of_n
      rw [show N / (s * V) = s⁻¹ * (N / V) by field_simp [hs.ne', hV.ne'],
        Real.mul_rpow (inv_pos.mpr hs).le hNV.le, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
      ring
    exact ⟨hKNR, hKUR, hPNR, hPUR, hdNR, hdUR, heosNR, heosUR, hsNR, hsUR⟩

/-- **Headline Wave 8A Degeneracy Pressure Theorem (`CRY-166` / `QUA-110`, `shape, not a result`):**
Combines the Pauli Fermi-sea zero-temperature energy gap, exact `1D` box `HasDerivAt` pressure,
`FCCBrillouin864` & `Cl(10)` `H_ferm32` fermionic filling, Fermi-Dirac Pauli cap `< 1` and
`T -> 0+` Fermi-step limits (vs unbounded `nBose`), and the `3D` Fermi gas polytropic
`P_NR = (2/3) u_NR ~ n^(5/3)` and ultra-relativistic `P_UR = (1/3) u_UR ~ n^(4/3)` equations of state. -/
theorem DegeneracyPressure_PauliFermiSea_FCC12Filling_FermiDirac_And_PolytropicEOS :
    (∀ (eps : ℕ → ℝ), StrictMono eps →
      ∀ (S : Finset ℕ), 2 ≤ S.card → (S.card : ℝ) * eps 0 < ∑ k ∈ S, eps k) ∧
    (∀ (m L : ℝ) (N : ℕ), 0 < m → 0 < L → 1 ≤ N →
      E_box_Fermi m L N =
        (Real.pi ^ 2 / (12 * m * L ^ 2)) * (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) ∧
      0 < P_box_Fermi m L N ∧
      HasDerivAt (fun x => E_box_Fermi m x N) (-P_box_Fermi m L N) L ∧
      P_box_Fermi m L N * L = 2 * E_box_Fermi m L N) ∧
    ((∀ (S : Finset FCCBrillouin864), 2 ≤ S.card → 0 < ∑ k ∈ S, omegaFCC_grid k) ∧
      (∀ (v : Fin 5 → ℂ) (a : Fin 32), modeDag32 v * modeDag32 v = 0 ∧ popcount5 a ≤ 5)) ∧
    (∀ (β μ ε : ℝ), 0 < β →
      0 < nFD β μ ε ∧ nFD β μ ε < 1 ∧
      (ε < μ → Tendsto (fun b => nFD b μ ε) atTop (𝓝 1)) ∧
      (μ < ε → Tendsto (fun b => nFD b μ ε) atTop (𝓝 0)) ∧
      (∀ ω : ℝ, 0 < ω → nFD β μ (μ + ω) < nBose β ω)) ∧
    (∀ (g_s m c N V : ℝ), 0 < g_s → 0 < m → 0 < c → 0 < N → 0 < V →
      n_density_kF g_s (kF_of_n g_s (N / V)) = N / V ∧
      0 < P_NR_gas g_s m N V ∧ 0 < P_UR_gas g_s c N V ∧
      HasDerivAt (fun v => E_NR_gas g_s m N v) (-P_NR_gas g_s m N V) V ∧
      HasDerivAt (fun v => E_UR_gas g_s c N v) (-P_UR_gas g_s c N V) V ∧
      P_NR_gas g_s m N V * V = (2 / 3 : ℝ) * E_NR_gas g_s m N V ∧
      P_UR_gas g_s c N V * V = (1 / 3 : ℝ) * E_UR_gas g_s c N V) := by
  have h1 := Pauli_FermiSea_ZeroTemperature_EnergyGap_And_1DBoxPressure
  have h2 := FermiDirac_Occupation_PauliBound_And_ZeroTempStepLimit
  have h3 := FermiGas3D_Polytropic_NR53_And_UR43_EquationsOfState
  refine ⟨fun eps hm S hS => (h1.1 eps hm).1 S hS,
    fun m L N hm hL hN => ?_, ⟨h1.2.2.1, fun v a => ?_⟩, fun β μ ε hβ => ?_,
    fun g_s m c N V hg hm hc hN hV => ?_⟩
  · have hb := h1.2.1 m L L L N
    have hpos := hb.2.1 hm hL hN
    exact ⟨hb.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2⟩
  · have hc := h1.2.2.2.2.2 v 0 (fun _ => 0) a 1 0
    exact ⟨hc.1, hc.2.2.2.1⟩
  · have hf := h2.1 β μ ε
    have hl := h2.2.2.2 μ ε
    exact ⟨hf.1, hf.2.1, hl.1, hl.2.2, fun ω hω => (h2.2.2.1 β μ ω hβ hω).1⟩
  · have hi := h3.2.2.1 g_s m c (N / V) hg (div_pos hN hV).le
    have hg5 := h3.2.2.2 g_s m c N V 1 hg hm hc hN hV one_pos
    exact ⟨hi.1, hg5.2.2.1, hg5.2.2.2.1, hg5.2.2.2.2.1, hg5.2.2.2.2.2.1,
      hg5.2.2.2.2.2.2.1, hg5.2.2.2.2.2.2.2.1⟩

end Reached.DegeneracyPressure

#print axioms Reached.DegeneracyPressure.DegeneracyPressure_PauliFermiSea_FCC12Filling_FermiDirac_And_PolytropicEOS
