import Mathlib
import Reached.SpecialRelativity
import Reached.Photon
import Physics.SpaceTime.Core
import Physics.SpaceTime.WebBoostAndDwell
import Reached.UncertaintyAndEhrenfest
import Physics.SpaceTime.PauliAndOscillator
import Physics.SpaceTime.BellAndSpeedLimit
import Reached.Z2GaugeLoops

/-!
# Pair Creation

**Records:** CRY-153, CRY-445, CRY-448
**Shows:**
- **`PairCreation_VacuumNoGo_Threshold_ChargeConservation_And_FockRabi` (§1, preserved intact):**
- Single-photon vacuum pair-creation impossibility (`minkQuad (p1 + p2) <= -4 m^2 < 0`).
- Two-photon head-on threshold `E_gamma >= m` (`c = 1`, `M_inv = 2 E_gamma`), exact momentum realization via `SpecialRelativity.E_rel`, `SO^+(1, 3)` invariance, and collinear Breit-Wheeler relation `omega_1 * omega_2 >= m^2`.
- Exact `E_8` `16 / -16` charge and `B - L` neutrality (`qEM`, `qT3L`, `qY`, `qBL`) on `EdgeAxes.copy1`, neutral photon `Q_ew` / `Q_E8`, and `C8_u` orthogonal `+E / -E` Dirac antimatter eigenpairs on `Hsin_8d 0 mu 0 0`.
- Abstract `Cl(10)` CAR `PairFockState` coupled to `Photon.aTT` closing onto `U_JC_block`.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/PairCreation] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the bottom-up.
**Rests on:** none (mathematics only)
-/

namespace Reached.PairCreation

open Matrix BigOperators
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.SpaceTime.Core
open Physics.SpaceTime.WebBoostAndDwell
open Reached.UncertaintyAndEhrenfest
open Physics.SpaceTime.PauliAndOscillator
open Physics.SpaceTime.BellAndSpeedLimit
open Physics.Particles.StandardModelBase
open Physics.Particles.WeinbergAngle
open Reached.HiggsAndPhoton
open Reached.Photon
open Reached.SpecialRelativity

/-! ## §1 Pair Creation (`CRY-153`): Vacuum No-Go, Two-Photon Threshold, `E_8` / `C8_u` Conservation, and `Cl(10)` Fock Rabi -/

/-- Joint two-photon plus `Cl(10)` fermionic Fock Hilbert space `N -> N -> Fin 32 -> C`. -/
abbrev PairFockState := ℕ → ℕ → Fin 32 → ℂ

/-- Basis ket `|n_1, n_2; a_F>` with `(n_1, n_2)` photons in modes `1, 2` and `Cl(10)` fermion state `a`. -/
def ketPairFock (n1 n2 : ℕ) (a : Fin 32) : PairFockState :=
  fun m1 m2 => if m1 = n1 ∧ m2 = n2 then (Pi.single a (1 : ℂ) : Fin 32 → ℂ) else 0

/-- Annihilation operator `a_1` for counter-propagating photon mode 1 on `PairFockState`. -/
noncomputable def a1PF (ψ : PairFockState) (n1 n2 : ℕ) : Fin 32 → ℂ :=
  fun a => aTT 0 (fun m1 m2 => ψ m1 m2 a) n1 n2

/-- Creation operator `a_1^dagger` for photon mode 1 on `PairFockState`. -/
noncomputable def a1DagPF (ψ : PairFockState) (n1 n2 : ℕ) : Fin 32 → ℂ :=
  fun a => aDagTT 0 (fun m1 m2 => ψ m1 m2 a) n1 n2

/-- Annihilation operator `a_2` for counter-propagating photon mode 2 on `PairFockState`. -/
noncomputable def a2PF (ψ : PairFockState) (n1 n2 : ℕ) : Fin 32 → ℂ :=
  fun a => aTT 1 (fun m1 m2 => ψ m1 m2 a) n1 n2

/-- Creation operator `a_2^dagger` for photon mode 2 on `PairFockState`. -/
noncomputable def a2DagPF (ψ : PairFockState) (n1 n2 : ℕ) : Fin 32 → ℂ :=
  fun a => aDagTT 1 (fun m1 m2 => ψ m1 m2 a) n1 n2

/-- Net fermionic pair charge `Q_pair = N_b - N_d = numOp32 0 - numOp32 1`. -/
def Q_pair (ψ : PairFockState) (n1 n2 : ℕ) : Fin 32 → ℂ :=
  (numOp32 0 - numOp32 1) *ᵥ ψ n1 n2

/-- Total excitation number `N_exc_pair = N_gamma_1 + N_b` on `PairFockState`. -/
def N_exc_pair (ψ : PairFockState) (n1 n2 : ℕ) : Fin 32 → ℂ :=
  (n1 : ℂ) • ψ n1 n2 + numOp32 0 *ᵥ ψ n1 n2

/-- Resonant two-photon to fermion-pair Hamiltonian
`H_pair = omega_1 N_1 + omega_2 N_2 + E_e N_b + E_p N_d + g_c (b^dag d^dag a_1 a_2 + d b a_1^dag a_2^dag)`. -/
noncomputable def H_pair (ω1 ω2 Ee Ep g_c : ℝ) (ψ : PairFockState) (n1 n2 : ℕ) : Fin 32 → ℂ :=
  ((ω1 * (n1 : ℝ) + ω2 * (n2 : ℝ) : ℝ) : ℂ) • ψ n1 n2 +
  ((Ee : ℂ) • (numOp32 0 *ᵥ ψ n1 n2) + (Ep : ℂ) • (numOp32 1 *ᵥ ψ n1 n2)) +
  (g_c : ℂ) •
    ((cDag32 0 * cDag32 1) *ᵥ a1PF (a2PF ψ) n1 n2 +
     (cAnn32 1 * cAnn32 0) *ᵥ a1DagPF (a2DagPF ψ) n1 n2)

/-- Isometric embedding of `C^2` into the two-state resonant manifold `span{|1, 1; 0_F>, |0, 0; 3_F>}`. -/
def pairEmbed (c : Fin 2 → ℂ) : PairFockState :=
  c 0 • ketPairFock 1 1 0 + c 1 • ketPairFock 0 0 3

/-- Exact resonant time-evolved state `U_JC_block 0 (2 * E_gamma) g_c t *v ![1, 0]` embedded in `PairFockState`. -/
noncomputable def pairTimeState (E_γ g_c t : ℝ) : PairFockState :=
  pairEmbed (U_JC_block 0 (2 * E_γ) g_c t *ᵥ ![1, 0])

private lemma minkQuad_eq' (v : Fin 4 → ℝ) :
    minkQuad v = -(v 0 ^ 2) + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp only [minkQuad, dotProduct, Matrix.mulVec, eta4, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp; ring

private lemma mink_massive_pair_upper_bound (m : ℝ) (p1 p2 : Fin 4 → ℝ)
    (hm : 0 < m) (hp10 : 0 < p1 0) (hp20 : 0 < p2 0)
    (hq1 : minkQuad p1 = -(m ^ 2)) (hq2 : minkQuad p2 = -(m ^ 2)) :
    minkQuad (p1 + p2) ≤ -4 * m ^ 2 ∧ minkQuad (p1 + p2) < 0 := by
  rw [minkQuad_eq'] at hq1 hq2
  set E1 := p1 0
  set E2 := p2 0
  set sq1 := p1 1 ^ 2 + p1 2 ^ 2 + p1 3 ^ 2
  set sq2 := p2 1 ^ 2 + p2 2 ^ 2 + p2 3 ^ 2
  set d12 := p1 1 * p2 1 + p1 2 * p2 2 + p1 3 * p2 3
  have hsq1 : sq1 = E1 ^ 2 - m ^ 2 := by linarith
  have hsq2 : sq2 = E2 ^ 2 - m ^ 2 := by linarith
  have hm2_1 : m ^ 2 ≤ E1 ^ 2 := by
    have : 0 ≤ sq1 := by dsimp only [sq1]; positivity
    linarith
  have hm2_2 : m ^ 2 ≤ E2 ^ 2 := by
    have : 0 ≤ sq2 := by dsimp only [sq2]; positivity
    linarith
  have hm_E1 : m ≤ E1 := by nlinarith
  have hm_E2 : m ≤ E2 := by nlinarith
  have hEE_nn : 0 ≤ E1 * E2 - m ^ 2 := by nlinarith
  have hcs : d12 ^ 2 ≤ sq1 * sq2 := by
    have hid : sq1 * sq2 - d12 ^ 2 =
        (p1 1 * p2 2 - p1 2 * p2 1) ^ 2 + (p1 1 * p2 3 - p1 3 * p2 1) ^ 2 +
          (p1 2 * p2 3 - p1 3 * p2 2) ^ 2 := by
      dsimp only [sq1, sq2, d12]; ring
    nlinarith [sq_nonneg (p1 1 * p2 2 - p1 2 * p2 1),
               sq_nonneg (p1 1 * p2 3 - p1 3 * p2 1),
               sq_nonneg (p1 2 * p2 3 - p1 3 * p2 2)]
  have hdiff : (E1 * E2 - m ^ 2) ^ 2 - sq1 * sq2 = m ^ 2 * (E1 - E2) ^ 2 := by
    rw [hsq1, hsq2]; ring
  have hd_sq : d12 ^ 2 ≤ (E1 * E2 - m ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg (E1 - E2))]
  have hd_le : d12 ≤ E1 * E2 - m ^ 2 := by nlinarith
  have hquad_sum : minkQuad (p1 + p2) = -2 * m ^ 2 - 2 * (E1 * E2 - d12) := by
    rw [minkQuad_eq']
    simp only [Pi.add_apply]
    have : -(E1 + E2) ^ 2 + (p1 1 + p2 1) ^ 2 + (p1 2 + p2 2) ^ 2 + (p1 3 + p2 3) ^ 2 =
        (-(E1 ^ 2) + sq1) + (-(E2 ^ 2) + sq2) - 2 * (E1 * E2 - d12) := by
      dsimp only [E1, E2, sq1, sq2, d12]; ring
    linarith
  have hle : minkQuad (p1 + p2) ≤ -4 * m ^ 2 := by linarith
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm
  exact ⟨hle, by linarith⟩

private lemma two_photon_threshold_and_realization (E_γ m : ℝ) (hEg : 0 < E_γ) (hm : 0 < m) :
    let k1 : Fin 4 → ℝ := ![E_γ, E_γ, 0, 0]
    let k2 : Fin 4 → ℝ := ![E_γ, -E_γ, 0, 0]
    minkQuad k1 = 0 ∧ minkQuad k2 = 0 ∧
    minkQuad (k1 + k2) = -((2 * E_γ) ^ 2) ∧
    Real.sqrt (-minkQuad (k1 + k2)) = 2 * E_γ ∧
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ * eta4 * M = eta4 →
      minkQuad (M *ᵥ (k1 + k2)) = -((2 * E_γ) ^ 2)) ∧
    (∀ p1 p2 : Fin 4 → ℝ, 0 < p1 0 → 0 < p2 0 →
      minkQuad p1 = -(m ^ 2) → minkQuad p2 = -(m ^ 2) →
      p1 + p2 = k1 + k2 → m ≤ E_γ) ∧
    (m ≤ E_γ →
      let p := Real.sqrt (E_γ ^ 2 - m ^ 2)
      let E := E_rel m 1 ![p, 0, 0]
      let p1 : Fin 4 → ℝ := ![E, p, 0, 0]
      let p2 : Fin 4 → ℝ := ![E, -p, 0, 0]
      E = E_γ ∧ minkQuad p1 = -(m ^ 2) ∧ minkQuad p2 = -(m ^ 2) ∧
      p1 + p2 = k1 + k2 ∧ (E_γ = m → p = 0) ∧ (m < E_γ → 0 < p)) := by
  intro k1 k2
  have hSR := MassEnergyEquivalence_Emc2_ContinuumWalkLimit_And_KineticExpansion.2.2 E_γ hEg
  have hLor := Lorentz31D_SO13_Group_SharedLightCone_And_VelocityAddition.2.2.1.1
  have hrt : Real.sqrt (-minkQuad (k1 + k2)) = 2 * E_γ := by
    have h0 : k1 0 + k2 0 = 2 * E_γ := by dsimp only [k1, k2]; simp; ring
    rw [← h0]; exact hSR.2.2.2
  refine ⟨hSR.1, hSR.2.1, hSR.2.2.1, hrt, fun M hM => ?_, fun p1 p2 hp1 hp2 hq1 hq2 hsum => ?_, fun hmEg => ?_⟩
  · rw [hLor M hM, hSR.2.2.1]
  · have hbd := (mink_massive_pair_upper_bound m p1 p2 hm hp1 hp2 hq1 hq2).1
    rw [hsum, hSR.2.2.1] at hbd
    have hsq : m ^ 2 ≤ E_γ ^ 2 := by linarith [show (2 * E_γ) ^ 2 = 4 * E_γ ^ 2 by ring]
    nlinarith
  · intro p E p1 p2
    have hdiff_nn : 0 ≤ E_γ ^ 2 - m ^ 2 := by nlinarith
    have hp2 : p ^ 2 = E_γ ^ 2 - m ^ 2 := Real.sq_sqrt hdiff_nn
    have hE_eq : E = E_γ := by
      dsimp only [E]
      unfold E_rel
      have harg : m ^ 2 * (1 : ℝ) ^ 4 + ((![p, 0, 0] : Fin 3 → ℝ) 0 ^ 2 +
          (![p, 0, 0] : Fin 3 → ℝ) 1 ^ 2 + (![p, 0, 0] : Fin 3 → ℝ) 2 ^ 2) * (1 : ℝ) ^ 2 =
          E_γ ^ 2 := by
        simp
        rw [hp2]
        ring
      rw [harg, Real.sqrt_sq hEg.le]
    have hqp1 : minkQuad p1 = -(m ^ 2) := by
      dsimp only [p1]; rw [minkQuad_eq']; simp [hE_eq, hp2]; ring
    have hqp2 : minkQuad p2 = -(m ^ 2) := by
      dsimp only [p2]; rw [minkQuad_eq']; simp [hE_eq, hp2]; ring
    have hsum_eq : p1 + p2 = k1 + k2 := by
      ext i; fin_cases i <;> simp [p1, p2, k1, k2, hE_eq] <;> ring
    refine ⟨hE_eq, hqp1, hqp2, hsum_eq, fun heq => ?_, fun hlt => ?_⟩
    · dsimp only [p]; rw [heq, sub_self, Real.sqrt_zero]
    · dsimp only [p]; exact Real.sqrt_pos.mpr (by nlinarith)

private lemma pairQ_neg_right (h : Fin 8 → ℚ) (r : Fin 8 → ℤ) :
    pairQ h (intToRat8 (-r)) = -pairQ h (intToRat8 r) := by
  simp only [pairQ, intToRat8, dotProduct, Matrix.mulVec, Fin.sum_univ_eight,
    Pi.neg_apply, Int.cast_neg]
  ring

private lemma copy1_mem_e8 : ∀ r ∈ EdgeAxes.copy1, r ∈ e8Roots := by decide +kernel

private lemma copy1_r5_eq_one : ∀ r ∈ EdgeAxes.copy1, r 5 = 1 := by decide +kernel

private lemma copy1_antimatter_neutrality :
    EdgeAxes.copy1.length = 16 ∧
    (∀ r ∈ EdgeAxes.copy1,
      r ∈ e8Roots ∧ -r ∈ e8Roots ∧ -r ∉ EdgeAxes.copy1 ∧
      qEM r + qEM (-r) = 0 ∧ qT3L r + qT3L (-r) = 0 ∧
      qY r + qY (-r) = 0 ∧ qBL r + qBL (-r) = 0) := by
  have hE8_diag : ∀ i : Fin 8, E8 i i = 2 := by decide
  refine ⟨EdgeAxes.copy_sizes_16.1, fun r hr => ?_⟩
  have hr_e8 : r ∈ e8Roots := copy1_mem_e8 r hr
  have hr_neg_e8 : -r ∈ e8Roots :=
    (mem_e8Roots_iff_isRoot (-r)).mpr (((mem_e8Roots_iff_isRoot r).mp hr_e8).neg hE8_diag)
  have hr_neg_not : -r ∉ EdgeAxes.copy1 := by
    intro hmem
    have h1 := copy1_r5_eq_one (-r) hmem
    have h2 := copy1_r5_eq_one r hr
    simp only [Pi.neg_apply] at h1
    omega
  have ht3 : qT3L (-r) = -qT3L r := pairQ_neg_right hT3L r
  have hy : qY (-r) = -qY r := pairQ_neg_right hY r
  have hbl : qBL (-r) = -qBL r := by
    unfold qBL; rw [pairQ_neg_right]; ring
  have hem : qEM (-r) = -qEM r := by
    unfold qEM; rw [ht3, hy]; ring
  refine ⟨hr_e8, hr_neg_e8, hr_neg_not, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma dirac8d_antimatter_pair (μ : ℝ) (hμ0 : 0 < μ) (hμπ : μ < Real.pi / 2) :
    let E := Real.sin μ
    let H := Hsin_8d 0 μ 0 0
    0 < E ∧
    ∃ v_plus : Fin 8 → ℂ,
      v_plus ≠ 0 ∧ C8_u *ᵥ v_plus ≠ 0 ∧
      H *ᵥ v_plus = (E : ℂ) • v_plus ∧
      H *ᵥ (C8_u *ᵥ v_plus) = ((-E : ℝ) : ℂ) • (C8_u *ᵥ v_plus) ∧
      cInner v_plus (C8_u *ᵥ v_plus) = 0 ∧
      cNormSq (C8_u *ᵥ v_plus) = cNormSq v_plus ∧
      0 < expVal H v_plus ∧ expVal H (C8_u *ᵥ v_plus) = -expVal H v_plus ∧
      expVal H v_plus - expVal H (C8_u *ᵥ v_plus) = 2 * E * cNormSq v_plus := by
  intro E H
  have hE_pos : 0 < E := Real.sin_pos_of_pos_of_lt_pi hμ0 (by linarith [Real.pi_pos])
  have hD8 := DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 0 μ 0 0
  have hH2 : H ^ 2 = ((E ^ 2 : ℝ) : ℂ) • 1 := by
    have hsq := hD8.2.2.2.2.1
    simpa [H, E] using hsq
  have hCuh : C8_uᴴ = C8_u := hD8.2.2.2.2.2.1
  have hCu2 : C8_u ^ 2 = 1 := hD8.2.2.2.2.2.2.1
  have hCuH : C8_u * H * C8_u = -H := hD8.2.2.2.2.2.2.2.1
  have hflip := hD8.2.2.2.2.2.2.2.2.2.1
  have hHh : Hᴴ = H := by
    dsimp only [H]
    unfold Hsin_8d
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hsc : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
      rw [Complex.star_def, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I]
      ring
    rw [hsc, neg_smul, ← smul_neg, neg_sub]
  have hex : ∃ i : Fin 8, H *ᵥ (Pi.single i (1 : ℂ) : Fin 8 → ℂ) + (E : ℂ) • (Pi.single i (1 : ℂ) : Fin 8 → ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hH_eq : H = -(E : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
      ext j i
      have hcomp := congrFun (hall i) j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct] at hcomp
      have hsum : (∑ x : Fin 8, H j x * (Pi.single i (1 : ℂ) : Fin 8 → ℂ) x) = H j i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum] at hcomp
      by_cases hji : j = i
      · subst hji; simp only [Pi.single_eq_same, mul_one] at hcomp
        simp [eq_neg_of_add_eq_zero_left hcomp]
      · simp only [Pi.single_eq_of_ne hji, mul_zero, add_zero] at hcomp
        simp [Matrix.one_apply_ne hji, hcomp]
    have hcu_eq : C8_u * H * C8_u = -(E : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
      rw [hH_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← sq, hCu2]
    rw [hcu_eq, hH_eq, neg_smul, neg_neg] at hCuH
    have h00 := congrFun (congrFun hCuH 0) 0
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have hE0 : (E : ℂ) = 0 := by
      have : (2 : ℂ) * (E : ℂ) = 0 := by linear_combination -h00
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hER : E = 0 := Complex.ofReal_injective hE0
    linarith
  rcases hex with ⟨i0, hi0⟩
  set v_plus : Fin 8 → ℂ := H *ᵥ (Pi.single i0 (1 : ℂ) : Fin 8 → ℂ) + (E : ℂ) • (Pi.single i0 (1 : ℂ) : Fin 8 → ℂ)
  have hv_p : H *ᵥ v_plus = (E : ℂ) • v_plus := by
    dsimp only [v_plus]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← sq, hH2, Matrix.mulVec_smul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hv_m : H *ᵥ (C8_u *ᵥ v_plus) = ((-E : ℝ) : ℂ) • (C8_u *ᵥ v_plus) := hflip E v_plus hv_p
  have hcu_ne : C8_u *ᵥ v_plus ≠ 0 := by
    intro h0
    have h1 : C8_u *ᵥ (C8_u *ᵥ v_plus) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← sq, hCu2, Matrix.one_mulVec] at h1
    exact hi0 h1
  have hadj : ∀ (A : Matrix (Fin 8) (Fin 8) ℂ) (u w : Fin 8 → ℂ),
      cInner (A *ᵥ u) w = cInner u (Aᴴ *ᵥ w) := by
    intro A u w
    simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have horth : cInner v_plus (C8_u *ᵥ v_plus) = 0 := by
    have hsm_l : cInner ((E : ℂ) • v_plus) (C8_u *ᵥ v_plus) = (E : ℂ) * cInner v_plus (C8_u *ᵥ v_plus) := by
      simp only [cInner, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hsm_r : cInner v_plus (((-E : ℝ) : ℂ) • (C8_u *ᵥ v_plus)) =
        -(E : ℂ) * cInner v_plus (C8_u *ᵥ v_plus) := by
      simp only [cInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
    have heq1 : (E : ℂ) * cInner v_plus (C8_u *ᵥ v_plus) = -(E : ℂ) * cInner v_plus (C8_u *ᵥ v_plus) := by
      rw [← hsm_l, ← hv_p, hadj, hHh, hv_m, hsm_r]
    have heq2 : (2 * (E : ℂ)) * cInner v_plus (C8_u *ᵥ v_plus) = 0 := by
      linear_combination heq1
    have h2E_ne : (2 * (E : ℂ)) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hE_pos.ne')
    exact (mul_eq_zero.mp heq2).resolve_left h2E_ne
  have hnorm_eq : cNormSq (C8_u *ᵥ v_plus) = cNormSq v_plus := by
    apply Complex.ofReal_injective
    rw [← cInner_self_cast, ← cInner_self_cast, hadj, Matrix.mulVec_mulVec, hCuh, ← sq, hCu2,
      Matrix.one_mulVec]
  have hexp_eq : expVal H v_plus = E * cNormSq v_plus := by
    unfold expVal
    rw [hv_p]
    have hsm_r : cInner v_plus ((E : ℂ) • v_plus) = (E : ℂ) * cInner v_plus v_plus := by
      simp only [cInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsm_r, cInner_self_cast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnorm_pos : 0 < cNormSq v_plus := by
    rcases (Finset.sum_nonneg fun j _ => sq_nonneg ‖v_plus j‖ : 0 ≤ cNormSq v_plus).eq_or_lt with h0 | hpos
    · exfalso; exact hi0 ((fin_cNormSq_eq_zero_iff v_plus).mp h0.symm)
    · exact hpos
  have hexp_pos : 0 < expVal H v_plus := by rw [hexp_eq]; exact mul_pos hE_pos hnorm_pos
  have hm_eq := (CleanCrystal_Heisenberg_Robertson_And_Ehrenfest_8D.2.2.2.2.2.2 0 μ 0 0 v_plus).2
  exact ⟨hE_pos, v_plus, hi0, hcu_ne, hv_p, hv_m, horth, hnorm_eq, hexp_pos, hm_eq,
    by rw [hm_eq, hexp_eq]; ring⟩

private lemma copy1EvenEquiv_zero_val : (copy1EvenEquiv 0).1 = 0 := by decide +kernel
private lemma copy1EvenEquiv_twelve_val : (copy1EvenEquiv 12).1 = 3 := by decide +kernel
private lemma popcount5_zero_val : popcount5 0 = 0 := by decide
private lemma popcount5_three_val : popcount5 3 = 2 := by decide

private lemma cDag32Z_col0_1 : ∀ a : Fin 32, cDag32Z 1 a 0 = if a = 2 then 1 else 0 := by decide
private lemma cDag32Z_col2_0 : ∀ a : Fin 32, cDag32Z 0 a 2 = if a = 3 then 1 else 0 := by decide
private lemma cDag32Z_col3_1 : ∀ a : Fin 32, cDag32Z 1 a 3 = 0 := by decide
private lemma cAnn32Z_col3_0 : ∀ a : Fin 32, cAnn32Z 0 a 3 = if a = 2 then 1 else 0 := by decide
private lemma cAnn32Z_col2_1 : ∀ a : Fin 32, cAnn32Z 1 a 2 = if a = 0 then 1 else 0 := by decide
private lemma cAnn32Z_col0_0 : ∀ a : Fin 32, cAnn32Z 0 a 0 = 0 := by decide
private lemma cAnn32Z_col0_1 : ∀ a : Fin 32, cAnn32Z 1 a 0 = 0 := by decide
private lemma cAnn32Z_col3_1 : ∀ a : Fin 32, cAnn32Z 1 a 3 = if a = 1 then -1 else 0 := by decide
private lemma cDag32Z_col1_1 : ∀ a : Fin 32, cDag32Z 1 a 1 = if a = 3 then -1 else 0 := by decide

private lemma mat_mulVec_single_of_col {A : Matrix (Fin 32) (Fin 32) ℤ} {b : Fin 32} {v : Fin 32 → ℂ}
    (hcol : ∀ a : Fin 32, (A a b : ℂ) = v a) :
    A.map (Int.cast : ℤ → ℂ) *ᵥ (Pi.single b (1 : ℂ) : Fin 32 → ℂ) = v := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hcol a

private lemma cl10_pair_basis_actions :
    (cDag32 0 * cDag32 1) *ᵥ (Pi.single 0 (1 : ℂ) : Fin 32 → ℂ) = Pi.single 3 (1 : ℂ) ∧
    (cDag32 0 * cDag32 1) *ᵥ (Pi.single 3 (1 : ℂ) : Fin 32 → ℂ) = 0 ∧
    (cAnn32 1 * cAnn32 0) *ᵥ (Pi.single 3 (1 : ℂ) : Fin 32 → ℂ) = Pi.single 0 (1 : ℂ) ∧
    (cAnn32 1 * cAnn32 0) *ᵥ (Pi.single 0 (1 : ℂ) : Fin 32 → ℂ) = 0 ∧
    numOp32 0 *ᵥ (Pi.single 0 (1 : ℂ) : Fin 32 → ℂ) = 0 ∧
    numOp32 1 *ᵥ (Pi.single 0 (1 : ℂ) : Fin 32 → ℂ) = 0 ∧
    numOp32 0 *ᵥ (Pi.single 3 (1 : ℂ) : Fin 32 → ℂ) = Pi.single 3 (1 : ℂ) ∧
    numOp32 1 *ᵥ (Pi.single 3 (1 : ℂ) : Fin 32 → ℂ) = Pi.single 3 (1 : ℂ) := by
  have hd1_0 : cDag32 1 *ᵥ (Pi.single 0 (1 : ℂ) : Fin 32 → ℂ) = Pi.single 2 (1 : ℂ) :=
    mat_mulVec_single_of_col fun a => by
      rw [cDag32Z_col0_1 a]; by_cases ha : a = 2 <;> simp [ha]
  have hd0_2 : cDag32 0 *ᵥ (Pi.single 2 (1 : ℂ) : Fin 32 → ℂ) = Pi.single 3 (1 : ℂ) :=
    mat_mulVec_single_of_col fun a => by
      rw [cDag32Z_col2_0 a]; by_cases ha : a = 3 <;> simp [ha]
  have hd1_3 : cDag32 1 *ᵥ (Pi.single 3 (1 : ℂ) : Fin 32 → ℂ) = 0 :=
    mat_mulVec_single_of_col fun a => by
      rw [cDag32Z_col3_1 a]; simp
  have ha0_3 : cAnn32 0 *ᵥ (Pi.single 3 (1 : ℂ) : Fin 32 → ℂ) = Pi.single 2 (1 : ℂ) :=
    mat_mulVec_single_of_col fun a => by
      rw [cAnn32Z_col3_0 a]; by_cases ha : a = 2 <;> simp [ha]
  have ha1_2 : cAnn32 1 *ᵥ (Pi.single 2 (1 : ℂ) : Fin 32 → ℂ) = Pi.single 0 (1 : ℂ) :=
    mat_mulVec_single_of_col fun a => by
      rw [cAnn32Z_col2_1 a]; by_cases ha : a = 0 <;> simp [ha]
  have ha0_0 : cAnn32 0 *ᵥ (Pi.single 0 (1 : ℂ) : Fin 32 → ℂ) = 0 :=
    mat_mulVec_single_of_col fun a => by
      rw [cAnn32Z_col0_0 a]; simp
  have ha1_0 : cAnn32 1 *ᵥ (Pi.single 0 (1 : ℂ) : Fin 32 → ℂ) = 0 :=
    mat_mulVec_single_of_col fun a => by
      rw [cAnn32Z_col0_1 a]; simp
  have ha1_3 : cAnn32 1 *ᵥ (Pi.single 3 (1 : ℂ) : Fin 32 → ℂ) = -(Pi.single 1 (1 : ℂ) : Fin 32 → ℂ) :=
    mat_mulVec_single_of_col fun a => by
      rw [cAnn32Z_col3_1 a]; by_cases ha : a = 1 <;> simp [ha]
  have hd1_1 : cDag32 1 *ᵥ (Pi.single 1 (1 : ℂ) : Fin 32 → ℂ) = -(Pi.single 3 (1 : ℂ) : Fin 32 → ℂ) :=
    mat_mulVec_single_of_col fun a => by
      rw [cDag32Z_col1_1 a]; by_cases ha : a = 3 <;> simp [ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, hd1_0, hd0_2]
  · rw [← Matrix.mulVec_mulVec, hd1_3, Matrix.mulVec_zero]
  · rw [← Matrix.mulVec_mulVec, ha0_3, ha1_2]
  · rw [← Matrix.mulVec_mulVec, ha0_0, Matrix.mulVec_zero]
  · unfold numOp32; rw [← Matrix.mulVec_mulVec, ha0_0, Matrix.mulVec_zero]
  · unfold numOp32; rw [← Matrix.mulVec_mulVec, ha1_0, Matrix.mulVec_zero]
  · unfold numOp32; rw [← Matrix.mulVec_mulVec, ha0_3, hd0_2]
  · unfold numOp32; rw [← Matrix.mulVec_mulVec, ha1_3, Matrix.mulVec_neg, hd1_1, neg_neg]

private lemma cl10_num_cDag_comm :
    numOp32 0 * cDag32 0 - cDag32 0 * numOp32 0 = cDag32 0 ∧
    numOp32 0 * cDag32 1 = cDag32 1 * numOp32 0 ∧
    numOp32 1 * cDag32 0 = cDag32 0 * numOp32 1 ∧
    numOp32 1 * cDag32 1 - cDag32 1 * numOp32 1 = cDag32 1 ∧
    (numOp32 0 - numOp32 1) * (cDag32 0 * cDag32 1) = (cDag32 0 * cDag32 1) * (numOp32 0 - numOp32 1) ∧
    (numOp32 0 - numOp32 1) * (cAnn32 1 * cAnn32 0) = (cAnn32 1 * cAnn32 0) * (numOp32 0 - numOp32 1) ∧
    numOp32 0 * (cDag32 0 * cDag32 1) = (cDag32 0 * cDag32 1) * (numOp32 0 + 1) ∧
    numOp32 0 * (cAnn32 1 * cAnn32 0) = (cAnn32 1 * cAnn32 0) * (numOp32 0 - 1) := by
  have hP := CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor
  have hAdj := hP.1.1
  have hCAR1 := hP.1.2.1
  have hCAR2 := hP.1.2.2.1
  have hNh : ∀ k : Fin 5, (numOp32 k)ᴴ = numOp32 k := fun k => (hP.2.1.2.2.1 k).1
  have hstep : ∀ j k : Fin 5, numOp32 j * cDag32 k - cDag32 k * numOp32 j = if j = k then cDag32 k else 0 := by
    intro j k
    unfold numOp32
    have h1 : cAnn32 j * cDag32 k = (if j = k then 1 else 0) - cDag32 k * cAnn32 j :=
      eq_sub_of_add_eq (hCAR1 j k)
    have h2 : cDag32 j * cDag32 k = -(cDag32 k * cDag32 j) :=
      eq_neg_of_add_eq_zero_left (hCAR2 j k)
    rw [Matrix.mul_assoc, h1, Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.neg_mul]
    by_cases hjk : j = k
    · subst hjk; simp [Matrix.mul_assoc]
    · simp [hjk, Matrix.mul_assoc]
  have h00 : numOp32 0 * cDag32 0 - cDag32 0 * numOp32 0 = cDag32 0 := by
    simpa using hstep 0 0
  have h01 : numOp32 0 * cDag32 1 = cDag32 1 * numOp32 0 :=
    sub_eq_zero.mp (by simpa using hstep 0 1)
  have h10 : numOp32 1 * cDag32 0 = cDag32 0 * numOp32 1 :=
    sub_eq_zero.mp (by simpa using hstep 1 0)
  have h11 : numOp32 1 * cDag32 1 - cDag32 1 * numOp32 1 = cDag32 1 := by
    simpa using hstep 1 1
  have hN0_dd : numOp32 0 * (cDag32 0 * cDag32 1) = (cDag32 0 * cDag32 1) * (numOp32 0 + 1) := by
    have h00' : numOp32 0 * cDag32 0 = cDag32 0 + cDag32 0 * numOp32 0 := eq_add_of_sub_eq h00
    calc numOp32 0 * (cDag32 0 * cDag32 1)
        = (numOp32 0 * cDag32 0) * cDag32 1 := (Matrix.mul_assoc _ _ _).symm
      _ = (cDag32 0 + cDag32 0 * numOp32 0) * cDag32 1 := by rw [h00']
      _ = cDag32 0 * cDag32 1 + cDag32 0 * (numOp32 0 * cDag32 1) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = cDag32 0 * cDag32 1 + cDag32 0 * (cDag32 1 * numOp32 0) := by rw [h01]
      _ = (cDag32 0 * cDag32 1) * (numOp32 0 + 1) := by
          rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]; abel
  have hN1_dd : numOp32 1 * (cDag32 0 * cDag32 1) = (cDag32 0 * cDag32 1) * (numOp32 1 + 1) := by
    have h11' : numOp32 1 * cDag32 1 = cDag32 1 + cDag32 1 * numOp32 1 := eq_add_of_sub_eq h11
    calc numOp32 1 * (cDag32 0 * cDag32 1)
        = (numOp32 1 * cDag32 0) * cDag32 1 := (Matrix.mul_assoc _ _ _).symm
      _ = (cDag32 0 * numOp32 1) * cDag32 1 := by rw [h10]
      _ = cDag32 0 * (numOp32 1 * cDag32 1) := Matrix.mul_assoc _ _ _
      _ = cDag32 0 * (cDag32 1 + cDag32 1 * numOp32 1) := by rw [h11']
      _ = cDag32 0 * cDag32 1 + cDag32 0 * (cDag32 1 * numOp32 1) := by rw [Matrix.mul_add]
      _ = (cDag32 0 * cDag32 1) * (numOp32 1 + 1) := by
          rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]; abel
  have hQ_dd : (numOp32 0 - numOp32 1) * (cDag32 0 * cDag32 1) =
      (cDag32 0 * cDag32 1) * (numOp32 0 - numOp32 1) := by
    rw [Matrix.sub_mul, hN0_dd, hN1_dd, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_sub]
    abel
  have hQ_aa : (numOp32 0 - numOp32 1) * (cAnn32 1 * cAnn32 0) =
      (cAnn32 1 * cAnn32 0) * (numOp32 0 - numOp32 1) := by
    have hd := congrArg Matrix.conjTranspose hQ_dd
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hNh, hAdj] at hd
    exact hd.symm
  have hN0_aa : numOp32 0 * (cAnn32 1 * cAnn32 0) = (cAnn32 1 * cAnn32 0) * (numOp32 0 - 1) := by
    have hd := congrArg Matrix.conjTranspose hN0_dd
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hNh, hAdj] at hd
    have heq : (cAnn32 1 * cAnn32 0) * numOp32 0 = (numOp32 0 + 1) * (cAnn32 1 * cAnn32 0) := hd
    calc numOp32 0 * (cAnn32 1 * cAnn32 0)
        = (numOp32 0 + 1) * (cAnn32 1 * cAnn32 0) - cAnn32 1 * cAnn32 0 := by
          rw [Matrix.add_mul, Matrix.one_mul]; abel
      _ = (cAnn32 1 * cAnn32 0) * numOp32 0 - cAnn32 1 * cAnn32 0 := by rw [heq]
      _ = (cAnn32 1 * cAnn32 0) * (numOp32 0 - 1) := by rw [Matrix.mul_sub, Matrix.mul_one]
  exact ⟨h00, h01, h10, h11, hQ_dd, hQ_aa, hN0_dd, hN0_aa⟩

private lemma a1PF_mulVec (M : Matrix (Fin 32) (Fin 32) ℂ) (ψ : PairFockState) (n1 n2 : ℕ) :
    a1PF (fun m1 m2 => M *ᵥ ψ m1 m2) n1 n2 = M *ᵥ a1PF ψ n1 n2 := by
  ext a
  simp only [a1PF, aTT, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

private lemma a2PF_mulVec (M : Matrix (Fin 32) (Fin 32) ℂ) (ψ : PairFockState) (n1 n2 : ℕ) :
    a2PF (fun m1 m2 => M *ᵥ ψ m1 m2) n1 n2 = M *ᵥ a2PF ψ n1 n2 := by
  ext a
  simp only [a2PF, aTT, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

private lemma a1DagPF_mulVec (M : Matrix (Fin 32) (Fin 32) ℂ) (ψ : PairFockState) (n1 n2 : ℕ) :
    a1DagPF (fun m1 m2 => M *ᵥ ψ m1 m2) n1 n2 = M *ᵥ a1DagPF ψ n1 n2 := by
  ext a
  cases n1 with
  | zero => simp [a1DagPF, aDagTT, Matrix.mulVec, dotProduct]
  | succ k1 =>
    simp only [a1DagPF, aDagTT, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

private lemma a2DagPF_mulVec (M : Matrix (Fin 32) (Fin 32) ℂ) (ψ : PairFockState) (n1 n2 : ℕ) :
    a2DagPF (fun m1 m2 => M *ᵥ ψ m1 m2) n1 n2 = M *ᵥ a2DagPF ψ n1 n2 := by
  ext a
  cases n2 with
  | zero => simp [a2DagPF, aDagTT, Matrix.mulVec, dotProduct]
  | succ k2 =>
    simp only [a2DagPF, aDagTT, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

private lemma H_pair_comm_Q_pair (ω1 ω2 Ee Ep g_c : ℝ) (ψ : PairFockState) :
    H_pair ω1 ω2 Ee Ep g_c (Q_pair ψ) = Q_pair (H_pair ω1 ω2 Ee Ep g_c ψ) := by
  have hP := CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor
  have hNcomm : numOp32 0 * numOp32 1 = numOp32 1 * numOp32 0 := hP.2.1.2.2.2.1 0 1
  have hQ0 : (numOp32 0 - numOp32 1) * numOp32 0 = numOp32 0 * (numOp32 0 - numOp32 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, hNcomm]
  have hQ1 : (numOp32 0 - numOp32 1) * numOp32 1 = numOp32 1 * (numOp32 0 - numOp32 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, hNcomm]
  have hC := cl10_num_cDag_comm
  have ha2_mv : a2PF (fun m1 m2 : ℕ => (numOp32 0 - numOp32 1) *ᵥ ψ m1 m2) =
      fun m1 m2 => (numOp32 0 - numOp32 1) *ᵥ a2PF ψ m1 m2 := by
    funext m1 m2; exact a2PF_mulVec _ _ _ _
  have ha2D_mv : a2DagPF (fun m1 m2 : ℕ => (numOp32 0 - numOp32 1) *ᵥ ψ m1 m2) =
      fun m1 m2 => (numOp32 0 - numOp32 1) *ᵥ a2DagPF ψ m1 m2 := by
    funext m1 m2; exact a2DagPF_mulVec _ _ _ _
  funext n1 n2
  unfold H_pair Q_pair
  simp only [ha2_mv, a1PF_mulVec, ha2D_mv, a1DagPF_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Matrix.mulVec_mulVec, hQ0, hQ1, hC.2.2.2.2.1, hC.2.2.2.2.2.1]

private lemma H_pair_comm_N_exc_pair (ω1 ω2 Ee Ep g_c : ℝ) (ψ : PairFockState) :
    H_pair ω1 ω2 Ee Ep g_c (N_exc_pair ψ) = N_exc_pair (H_pair ω1 ω2 Ee Ep g_c ψ) := by
  have hP := CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor
  have hNcomm : numOp32 0 * numOp32 1 = numOp32 1 * numOp32 0 := hP.2.1.2.2.2.1 0 1
  have hC := cl10_num_cDag_comm
  have ha1_smul : ∀ (c : ℕ → ℂ) (φ : PairFockState) (m1 m2 : ℕ),
      a1PF (fun k1 k2 : ℕ => c k1 • φ k1 k2) m1 m2 = c (m1 + 1) • a1PF φ m1 m2 := by
    intro c φ m1 m2; ext a; simp only [a1PF, aTT, Pi.smul_apply, smul_eq_mul]; ring
  have ha2_smul_fn : ∀ (c : ℕ → ℂ) (φ : PairFockState),
      a2PF (fun k1 k2 : ℕ => c k1 • φ k1 k2) = fun m1 m2 => c m1 • a2PF φ m1 m2 := by
    intro c φ; funext m1 m2; ext a; simp only [a2PF, aTT, Pi.smul_apply, smul_eq_mul]; ring
  have ha1_add : ∀ (φ1 φ2 : PairFockState) (m1 m2 : ℕ),
      a1PF (φ1 + φ2) m1 m2 = a1PF φ1 m1 m2 + a1PF φ2 m1 m2 := by
    intro φ1 φ2 m1 m2; ext a; simp only [a1PF, aTT, Pi.add_apply]; ring
  have ha2_add_fn : ∀ (φ1 φ2 : PairFockState),
      a2PF (φ1 + φ2) = a2PF φ1 + a2PF φ2 := by
    intro φ1 φ2; funext m1 m2; ext a; simp only [a2PF, aTT, Pi.add_apply]; ring
  have ha1D_add : ∀ (φ1 φ2 : PairFockState) (m1 m2 : ℕ),
      a1DagPF (φ1 + φ2) m1 m2 = a1DagPF φ1 m1 m2 + a1DagPF φ2 m1 m2 := by
    intro φ1 φ2 m1 m2; ext a
    cases m1 with | zero => simp [a1DagPF, aDagTT] | succ k1 => simp [a1DagPF, aDagTT]; ring
  have ha2D_add_fn : ∀ (φ1 φ2 : PairFockState),
      a2DagPF (φ1 + φ2) = a2DagPF φ1 + a2DagPF φ2 := by
    intro φ1 φ2; funext m1 m2; ext a
    cases m2 with | zero => simp [a2DagPF, aDagTT] | succ k2 => simp [a2DagPF, aDagTT]; ring
  have ha2D_smul_fn : ∀ (c : ℕ → ℂ) (φ : PairFockState),
      a2DagPF (fun k1 k2 : ℕ => c k1 • φ k1 k2) = fun m1 m2 => c m1 • a2DagPF φ m1 m2 := by
    intro c φ; funext m1 m2; ext a
    cases m2 with | zero => simp [a2DagPF, aDagTT] | succ k2 => simp [a2DagPF, aDagTT]; ring
  have ha1D_shift : ∀ (φ : PairFockState) (m1 m2 : ℕ),
      a1DagPF (fun k1 k2 : ℕ => (k1 : ℂ) • φ k1 k2) m1 m2 =
        ((m1 : ℂ) - 1) • a1DagPF φ m1 m2 := by
    intro φ m1 m2; ext a
    cases m1 with
    | zero => simp [a1DagPF, aDagTT]
    | succ k1 => simp [a1DagPF, aDagTT]; push_cast; ring
  have ha2_mulVec_fn : ∀ (M : Matrix (Fin 32) (Fin 32) ℂ) (φ : PairFockState),
      a2PF (fun m1 m2 : ℕ => M *ᵥ φ m1 m2) = fun m1 m2 => M *ᵥ a2PF φ m1 m2 := by
    intro M φ; funext m1 m2; exact a2PF_mulVec M φ m1 m2
  have ha2D_mulVec_fn : ∀ (M : Matrix (Fin 32) (Fin 32) ℂ) (φ : PairFockState),
      a2DagPF (fun m1 m2 : ℕ => M *ᵥ φ m1 m2) = fun m1 m2 => M *ᵥ a2DagPF φ m1 m2 := by
    intro M φ; funext m1 m2; exact a2DagPF_mulVec M φ m1 m2
  funext n1 n2
  have h1 : a1PF (a2PF (N_exc_pair ψ)) n1 n2 =
      ((n1 + 1 : ℕ) : ℂ) • a1PF (a2PF ψ) n1 n2 + numOp32 0 *ᵥ a1PF (a2PF ψ) n1 n2 := by
    have hfun : N_exc_pair ψ =
        (fun k1 k2 : ℕ => (k1 : ℂ) • ψ k1 k2) + (fun k1 k2 : ℕ => numOp32 0 *ᵥ ψ k1 k2) := by
      funext k1 k2; rfl
    rw [hfun, ha2_add_fn, ha1_add, ha2_smul_fn (fun k1 : ℕ => (k1 : ℂ)), ha1_smul,
      ha2_mulVec_fn, a1PF_mulVec]
  have h2 : a1DagPF (a2DagPF (N_exc_pair ψ)) n1 n2 =
      ((n1 : ℂ) - 1) • a1DagPF (a2DagPF ψ) n1 n2 + numOp32 0 *ᵥ a1DagPF (a2DagPF ψ) n1 n2 := by
    have hfun : N_exc_pair ψ =
        (fun k1 k2 : ℕ => (k1 : ℂ) • ψ k1 k2) + (fun k1 k2 : ℕ => numOp32 0 *ᵥ ψ k1 k2) := by
      funext k1 k2; rfl
    rw [hfun, ha2D_add_fn, ha1D_add, ha2D_smul_fn (fun k1 : ℕ => (k1 : ℂ)), ha1D_shift,
      ha2D_mulVec_fn, a1DagPF_mulVec]
  have hN0_dd_vec : ∀ v : Fin 32 → ℂ,
      numOp32 0 *ᵥ ((cDag32 0 * cDag32 1) *ᵥ v) =
        (cDag32 0 * cDag32 1) *ᵥ (numOp32 0 *ᵥ v) + (cDag32 0 * cDag32 1) *ᵥ v := by
    intro v
    rw [Matrix.mulVec_mulVec, hC.2.2.2.2.2.2.1, Matrix.mul_add, Matrix.mul_one, Matrix.add_mulVec,
      Matrix.mulVec_mulVec]
  have hN0_aa_vec : ∀ v : Fin 32 → ℂ,
      numOp32 0 *ᵥ ((cAnn32 1 * cAnn32 0) *ᵥ v) =
        (cAnn32 1 * cAnn32 0) *ᵥ (numOp32 0 *ᵥ v) - (cAnn32 1 * cAnn32 0) *ᵥ v := by
    intro v
    rw [Matrix.mulVec_mulVec, hC.2.2.2.2.2.2.2, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mulVec,
      Matrix.mulVec_mulVec]
  have hN01_vec : ∀ v : Fin 32 → ℂ,
      numOp32 0 *ᵥ (numOp32 1 *ᵥ v) = numOp32 1 *ᵥ (numOp32 0 *ᵥ v) := by
    intro v
    rw [Matrix.mulVec_mulVec, hNcomm, ← Matrix.mulVec_mulVec]
  unfold H_pair
  rw [h1, h2]
  unfold N_exc_pair
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hN0_dd_vec, hN0_aa_vec, hN01_vec]
  ext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma H_pair_basis_actions (ω1 ω2 Ee Ep g_c : ℝ) :
    H_pair ω1 ω2 Ee Ep g_c (ketPairFock 1 1 0) =
      ((ω1 + ω2 : ℝ) : ℂ) • ketPairFock 1 1 0 + (g_c : ℂ) • ketPairFock 0 0 3 ∧
    H_pair ω1 ω2 Ee Ep g_c (ketPairFock 0 0 3) =
      (g_c : ℂ) • ketPairFock 1 1 0 + ((Ee + Ep : ℝ) : ℂ) • ketPairFock 0 0 3 := by
  have hB := cl10_pair_basis_actions
  have ha12_2g : ∀ m1 m2 : ℕ,
      a1PF (a2PF (ketPairFock 1 1 0)) m1 m2 =
        if m1 = 0 ∧ m2 = 0 then (Pi.single 0 (1 : ℂ) : Fin 32 → ℂ) else 0 := by
    intro m1 m2; ext a
    simp only [a1PF, a2PF, aTT, ketPairFock]
    by_cases hm : m1 = 0 ∧ m2 = 0
    · rcases hm with ⟨rfl, rfl⟩; simp
    · simp [hm]
  have ha12_ep : ∀ m1 m2 : ℕ,
      a1PF (a2PF (ketPairFock 0 0 3)) m1 m2 = 0 := by
    intro m1 m2; ext a
    simp only [a1PF, a2PF, aTT, ketPairFock]
    simp
  have hd12_2g : ∀ m1 m2 : ℕ,
      (cAnn32 1 * cAnn32 0) *ᵥ a1DagPF (a2DagPF (ketPairFock 1 1 0)) m1 m2 = 0 := by
    intro m1 m2
    cases m1 with
    | zero =>
      have h0 : a1DagPF (a2DagPF (ketPairFock 1 1 0)) 0 m2 = 0 := by
        ext a; simp [a1DagPF, aDagTT]
      rw [h0, Matrix.mulVec_zero]
    | succ k1 =>
      cases m2 with
      | zero =>
        have h0 : a1DagPF (a2DagPF (ketPairFock 1 1 0)) (k1 + 1) 0 = 0 := by
          ext a; simp [a1DagPF, a2DagPF, aDagTT]
        rw [h0, Matrix.mulVec_zero]
      | succ k2 =>
        have hvec : a1DagPF (a2DagPF (ketPairFock 1 1 0)) (k1 + 1) (k2 + 1) =
            (Real.sqrt ((k1 + 1 : ℕ) : ℝ) : ℂ) •
              ((Real.sqrt ((k2 + 1 : ℕ) : ℝ) : ℂ) •
                if k1 = 1 ∧ k2 = 1 then (Pi.single 0 (1 : ℂ) : Fin 32 → ℂ) else 0) := by
          ext a
          simp only [a1DagPF, a2DagPF, aDagTT, ketPairFock, Pi.smul_apply, smul_eq_mul]
        rw [hvec, Matrix.mulVec_smul, Matrix.mulVec_smul]
        split_ifs
        · rw [hB.2.2.2.1, smul_zero, smul_zero]
        · rw [Matrix.mulVec_zero, smul_zero, smul_zero]
  have hd12_ep : ∀ m1 m2 : ℕ,
      a1DagPF (a2DagPF (ketPairFock 0 0 3)) m1 m2 =
        if m1 = 1 ∧ m2 = 1 then (Pi.single 3 (1 : ℂ) : Fin 32 → ℂ) else 0 := by
    intro m1 m2; ext a
    cases m1 with
    | zero =>
      simp [a1DagPF, aDagTT]
    | succ k1 =>
      cases m2 with
      | zero =>
        simp [a1DagPF, a2DagPF, aDagTT]
      | succ k2 =>
        simp only [a1DagPF, a2DagPF, aDagTT, ketPairFock]
        by_cases hk0 : k1 = 0 ∧ k2 = 0
        · rcases hk0 with ⟨rfl, rfl⟩; simp
        · simp [hk0]
  refine ⟨?_, ?_⟩
  · funext m1 m2 a
    unfold H_pair
    rw [ha12_2g m1 m2, hd12_2g m1 m2, add_zero]
    by_cases hm : m1 = 1 ∧ m2 = 1
    · rcases hm with ⟨rfl, rfl⟩
      simp [ketPairFock, hB.2.2.2.2.1, hB.2.2.2.2.2.1]
    · by_cases hm0 : m1 = 0 ∧ m2 = 0
      · rcases hm0 with ⟨rfl, rfl⟩
        simp [ketPairFock, hB.1]
      · simp [ketPairFock, hm, hm0]
  · funext m1 m2 a
    unfold H_pair
    rw [ha12_ep m1 m2, hd12_ep m1 m2, Matrix.mulVec_zero, zero_add]
    by_cases hm : m1 = 0 ∧ m2 = 0
    · rcases hm with ⟨rfl, rfl⟩
      simp [ketPairFock, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2]
      ring
    · by_cases hm1 : m1 = 1 ∧ m2 = 1
      · rcases hm1 with ⟨rfl, rfl⟩
        simp [ketPairFock, hB.2.2.1]
      · simp [ketPairFock, hm, hm1]

private lemma H_pair_linear (ω1 ω2 Ee Ep g_c : ℝ) :
    (∀ (a : ℂ) (ψ : PairFockState),
      H_pair ω1 ω2 Ee Ep g_c (a • ψ) = a • H_pair ω1 ω2 Ee Ep g_c ψ) ∧
    (∀ (ψ1 ψ2 : PairFockState),
      H_pair ω1 ω2 Ee Ep g_c (ψ1 + ψ2) =
        H_pair ω1 ω2 Ee Ep g_c ψ1 + H_pair ω1 ω2 Ee Ep g_c ψ2) := by
  have ha1_sm : ∀ (a : ℂ) (φ : PairFockState) (n1 n2 : ℕ),
      a1PF (a • φ) n1 n2 = a • a1PF φ n1 n2 := fun a φ n1 n2 => by
    ext k; simp [a1PF, aTT]; ring
  have ha2_sm_fn : ∀ (a : ℂ) (φ : PairFockState),
      a2PF (a • φ) = a • a2PF φ := fun a φ => by
    funext n1 n2; ext k; simp [a2PF, aTT]; ring
  have ha1D_sm : ∀ (a : ℂ) (φ : PairFockState) (n1 n2 : ℕ),
      a1DagPF (a • φ) n1 n2 = a • a1DagPF φ n1 n2 := fun a φ n1 n2 => by
    ext k; cases n1 with | zero => simp [a1DagPF, aDagTT] | succ _ => simp [a1DagPF, aDagTT]; ring
  have ha2D_sm_fn : ∀ (a : ℂ) (φ : PairFockState),
      a2DagPF (a • φ) = a • a2DagPF φ := fun a φ => by
    funext n1 n2; ext k; cases n2 with | zero => simp [a2DagPF, aDagTT] | succ _ => simp [a2DagPF, aDagTT]; ring
  have ha1_ad : ∀ (φ1 φ2 : PairFockState) (n1 n2 : ℕ),
      a1PF (φ1 + φ2) n1 n2 = a1PF φ1 n1 n2 + a1PF φ2 n1 n2 := fun φ1 φ2 n1 n2 => by
    ext k; simp [a1PF, aTT]; ring
  have ha2_ad_fn : ∀ (φ1 φ2 : PairFockState),
      a2PF (φ1 + φ2) = a2PF φ1 + a2PF φ2 := fun φ1 φ2 => by
    funext n1 n2; ext k; simp [a2PF, aTT]; ring
  have ha1D_ad : ∀ (φ1 φ2 : PairFockState) (n1 n2 : ℕ),
      a1DagPF (φ1 + φ2) n1 n2 = a1DagPF φ1 n1 n2 + a1DagPF φ2 n1 n2 := fun φ1 φ2 n1 n2 => by
    ext k; cases n1 with | zero => simp [a1DagPF, aDagTT] | succ _ => simp [a1DagPF, aDagTT]; ring
  have ha2D_ad_fn : ∀ (φ1 φ2 : PairFockState),
      a2DagPF (φ1 + φ2) = a2DagPF φ1 + a2DagPF φ2 := fun φ1 φ2 => by
    funext n1 n2; ext k; cases n2 with | zero => simp [a2DagPF, aDagTT] | succ _ => simp [a2DagPF, aDagTT]; ring
  refine ⟨fun a ψ => ?_, fun ψ1 ψ2 => ?_⟩
  · funext n1 n2
    unfold H_pair
    simp only [Pi.smul_apply, ha2_sm_fn, ha1_sm, ha2D_sm_fn, ha1D_sm,
      Matrix.mulVec_smul, smul_add, smul_smul]
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · funext n1 n2
    unfold H_pair
    simp only [Pi.add_apply, ha2_ad_fn, ha1_ad, ha2D_ad_fn, ha1D_ad,
      Matrix.mulVec_add, smul_add]
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma H_pair_pairEmbed (E_γ g_c : ℝ) (c : Fin 2 → ℂ) :
    H_pair E_γ E_γ E_γ E_γ g_c (pairEmbed c) =
      pairEmbed (H_JC_block 0 (2 * E_γ) g_c *ᵥ c) := by
  obtain ⟨hsm, had⟩ := H_pair_linear E_γ E_γ E_γ E_γ g_c
  obtain ⟨hb0, hb1⟩ := H_pair_basis_actions E_γ E_γ E_γ E_γ g_c
  have h2E : ((E_γ + E_γ : ℝ) : ℂ) = ((2 * E_γ * ((0 + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  have hg : (g_c : ℂ) = ((g_c * Real.sqrt ((0 + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp
  unfold pairEmbed
  rw [had, hsm, hsm, hb0, hb1, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  funext n1 n2 a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, H_JC_block, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2E, hg]
  ring

private lemma pairTimeState_ode_and_Q (m g_c t : ℝ) :
    (∀ n1 n2 : ℕ, ∀ a : Fin 32,
      HasDerivAt (fun s => pairTimeState m g_c s n1 n2 a)
        ((-Complex.I) * H_pair m m m m g_c (pairTimeState m g_c t) n1 n2 a) t) ∧
    Q_pair (pairTimeState m g_c t) = 0 := by
  have hJC := SinglePhoton_Absorption_Emission_JaynesCummings.2.2.1 0 (2 * m) g_c t 0 0
  have hd_mat := hJC.2.2.2.2.2.1
  have hB := cl10_pair_basis_actions
  refine ⟨fun n1 n2 a => ?_, ?_⟩
  · have hd0 : HasDerivAt (fun s => U_JC_block 0 (2 * m) g_c s 0 0)
        (((-Complex.I) • (H_JC_block 0 (2 * m) g_c * U_JC_block 0 (2 * m) g_c t)) 0 0) t :=
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hd_mat 0) 0
    have hd1 : HasDerivAt (fun s => U_JC_block 0 (2 * m) g_c s 1 0)
        (((-Complex.I) • (H_JC_block 0 (2 * m) g_c * U_JC_block 0 (2 * m) g_c t)) 1 0) t :=
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hd_mat 1) 0
    have hfun : (fun s => pairTimeState m g_c s n1 n2 a) =
        fun s => U_JC_block 0 (2 * m) g_c s 0 0 * ketPairFock 1 1 0 n1 n2 a +
          U_JC_block 0 (2 * m) g_c s 1 0 * ketPairFock 0 0 3 n1 n2 a := by
      funext s
      simp only [pairTimeState, pairEmbed, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero]
    rw [hfun]
    have hsum := (hd0.mul_const (ketPairFock 1 1 0 n1 n2 a)).add
      (hd1.mul_const (ketPairFock 0 0 3 n1 n2 a))
    refine hsum.congr_deriv ?_
    have hemp : H_pair m m m m g_c (pairTimeState m g_c t) =
        pairEmbed (H_JC_block 0 (2 * m) g_c *ᵥ (U_JC_block 0 (2 * m) g_c t *ᵥ ![1, 0])) :=
      H_pair_pairEmbed m g_c _
    rw [hemp]
    simp only [pairEmbed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    ring
  · funext n1 n2
    unfold Q_pair pairTimeState pairEmbed
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.sub_mulVec, ketPairFock]
    by_cases h11 : n1 = 1 ∧ n2 = 1
    · rcases h11 with ⟨rfl, rfl⟩
      simp [hB.2.2.2.2.1, hB.2.2.2.2.2.1]
    · by_cases h00 : n1 = 0 ∧ n2 = 0
      · rcases h00 with ⟨rfl, rfl⟩
        simp [hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2]
      · simp [h11, h00]

/-- **Headline Theorem (`PairCreation_VacuumNoGo_Threshold_ChargeConservation_And_FockRabi`, `CRY-153` / `MAT-082`, `shape, not a result`):**
1. **Single-Photon Vacuum No-Go:** Any two on-shell massive particles (`m > 0`) satisfy
   `minkQuad (p1 + p2) <= -4 * m ^ 2 < 0`, so `p1 + p2 != k` for any massless photon `k`.
2. **Two-Photon Threshold (`E_gamma >= m`, `c = 1`):** Head-on photons `k1, k2` have invariant mass
   `2 * E_gamma`, requiring `m <= E_gamma` for any momentum-conserving outgoing pair, with exact
   realization via `SpecialRelativity.E_rel` (`p = 0` at threshold `E_gamma = m`, `p = sqrt(E_gamma^2 - m^2) > 0`
   above threshold), `SO^+(1, 3)` invariance, and collinear Breit-Wheeler threshold `omega_1 * omega_2 >= m ^ 2`.
3. **Exact `E_8` Charge / `B - L` Neutrality & `C8_u` Dirac Antimatter Pairing:** For every `r` in
   `EdgeAxes.copy1` (`16` states), `-r in e8Roots`, `-r notin copy1`, and `qEM`, `qT3L`, `qY`, `qBL`
   sum identically to `0` (matching neutral photon `Q_ew` / `Q_E8`), paired with orthogonal `+E / -E`
   Dirac eigenstates under `C8_u` on `Hsin_8d 0 mu 0 0`.
4. **Unitary Resonant `2`-Photon <-> Pair Creation (`Cl(10)` CAR + `Photon.U_JC_block`):** Couples
   two `Photon.aTT` photon modes to `Cl(10)` CAR (`0_F` and `3_F`, both in `Even32 = copy1`) via
   `H_pair`, proving `[H_pair, Q_pair] = 0`, `[H_pair, N_exc_pair] = 0`, closure onto
   `H_JC_block 0 (2 * m) g_c`, and full `U_JC_block 0 (2 * m) g_c t` unitarity, Schrodinger ODE,
   and `100%` pair-creation probability `P = 1` at `t = pi / (2 * g_c)` conserving total energy `2 * m`. -/
theorem PairCreation_VacuumNoGo_Threshold_ChargeConservation_And_FockRabi :
    ((∀ (m : ℝ) (p1 p2 : Fin 4 → ℝ), 0 < m → 0 < p1 0 → 0 < p2 0 →
        minkQuad p1 = -(m ^ 2) → minkQuad p2 = -(m ^ 2) →
        minkQuad (p1 + p2) ≤ -4 * m ^ 2 ∧ minkQuad (p1 + p2) < 0) ∧
      (∀ (m : ℝ) (k p1 p2 : Fin 4 → ℝ), 0 < m → 0 < p1 0 → 0 < p2 0 →
        minkQuad k = 0 → minkQuad p1 = -(m ^ 2) → minkQuad p2 = -(m ^ 2) → p1 + p2 ≠ k)) ∧
    ((∀ E_γ m : ℝ, 0 < E_γ → 0 < m →
        let k1 : Fin 4 → ℝ := ![E_γ, E_γ, 0, 0]
        let k2 : Fin 4 → ℝ := ![E_γ, -E_γ, 0, 0]
        minkQuad k1 = 0 ∧ minkQuad k2 = 0 ∧
        minkQuad (k1 + k2) = -((2 * E_γ) ^ 2) ∧
        Real.sqrt (-minkQuad (k1 + k2)) = 2 * E_γ ∧
        (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ * eta4 * M = eta4 →
          minkQuad (M *ᵥ (k1 + k2)) = -((2 * E_γ) ^ 2)) ∧
        (∀ p1 p2 : Fin 4 → ℝ, 0 < p1 0 → 0 < p2 0 →
          minkQuad p1 = -(m ^ 2) → minkQuad p2 = -(m ^ 2) →
          p1 + p2 = k1 + k2 → m ≤ E_γ) ∧
        (m ≤ E_γ →
          let p := Real.sqrt (E_γ ^ 2 - m ^ 2)
          let E := E_rel m 1 ![p, 0, 0]
          let p1 : Fin 4 → ℝ := ![E, p, 0, 0]
          let p2 : Fin 4 → ℝ := ![E, -p, 0, 0]
          E = E_γ ∧ minkQuad p1 = -(m ^ 2) ∧ minkQuad p2 = -(m ^ 2) ∧
          p1 + p2 = k1 + k2 ∧ (E_γ = m → p = 0) ∧ (m < E_γ → 0 < p))) ∧
      (∀ ω1 ω2 m : ℝ, 0 < ω1 → 0 < ω2 → 0 < m →
        let k1 : Fin 4 → ℝ := ![ω1, ω1, 0, 0]
        let k2 : Fin 4 → ℝ := ![ω2, -ω2, 0, 0]
        minkQuad k1 = 0 ∧ minkQuad k2 = 0 ∧ minkQuad (k1 + k2) = -4 * ω1 * ω2 ∧
        (∀ p1 p2 : Fin 4 → ℝ, 0 < p1 0 → 0 < p2 0 →
          minkQuad p1 = -(m ^ 2) → minkQuad p2 = -(m ^ 2) →
          p1 + p2 = k1 + k2 → m ^ 2 ≤ ω1 * ω2))) ∧
    ((EdgeAxes.copy1.length = 16 ∧
        (∀ r ∈ EdgeAxes.copy1,
          r ∈ e8Roots ∧ -r ∈ e8Roots ∧ -r ∉ EdgeAxes.copy1 ∧
          qEM r + qEM (-r) = 0 ∧ qT3L r + qT3L (-r) = 0 ∧
          qY r + qY (-r) = 0 ∧ qBL r + qBL (-r) = 0) ∧
        (∀ v : ℝ, Q_ew *ᵥ vH v = 0) ∧
        (∀ r_up ∈ higgs24Pos6, ∀ v : ℝ, Q_E8 r_up *ᵥ vH v = 0)) ∧
      (∀ μ : ℝ, 0 < μ → μ < Real.pi / 2 →
        let E := Real.sin μ
        let H := Hsin_8d 0 μ 0 0
        0 < E ∧
        ∃ v_plus : Fin 8 → ℂ,
          v_plus ≠ 0 ∧ C8_u *ᵥ v_plus ≠ 0 ∧
          H *ᵥ v_plus = (E : ℂ) • v_plus ∧
          H *ᵥ (C8_u *ᵥ v_plus) = ((-E : ℝ) : ℂ) • (C8_u *ᵥ v_plus) ∧
          cInner v_plus (C8_u *ᵥ v_plus) = 0 ∧
          cNormSq (C8_u *ᵥ v_plus) = cNormSq v_plus ∧
          0 < expVal H v_plus ∧ expVal H (C8_u *ᵥ v_plus) = -expVal H v_plus ∧
          expVal H v_plus - expVal H (C8_u *ᵥ v_plus) = 2 * E * cNormSq v_plus)) ∧
    (((copy1EvenEquiv 0).1 = 0 ∧ (copy1EvenEquiv 12).1 = 3 ∧
        popcount5 0 = 0 ∧ popcount5 3 = 2) ∧
      (∀ (ω1 ω2 Ee Ep g_c : ℝ) (ψ : PairFockState),
        H_pair ω1 ω2 Ee Ep g_c (Q_pair ψ) = Q_pair (H_pair ω1 ω2 Ee Ep g_c ψ) ∧
        H_pair ω1 ω2 Ee Ep g_c (N_exc_pair ψ) = N_exc_pair (H_pair ω1 ω2 Ee Ep g_c ψ)) ∧
      (∀ (E_γ g_c : ℝ) (c : Fin 2 → ℂ),
        H_pair E_γ E_γ E_γ E_γ g_c (pairEmbed c) = pairEmbed (H_JC_block 0 (2 * E_γ) g_c *ᵥ c)) ∧
      (∀ (m g_c t t1 t2 : ℝ),
        (H_JC_block 0 (2 * m) g_c)ᴴ = H_JC_block 0 (2 * m) g_c ∧
        (U_JC_block 0 (2 * m) g_c t)ᴴ * U_JC_block 0 (2 * m) g_c t = 1 ∧
        U_JC_block 0 (2 * m) g_c t * (U_JC_block 0 (2 * m) g_c t)ᴴ = 1 ∧
        U_JC_block 0 (2 * m) g_c 0 = 1 ∧
        U_JC_block 0 (2 * m) g_c (t1 + t2) = U_JC_block 0 (2 * m) g_c t1 * U_JC_block 0 (2 * m) g_c t2 ∧
        HasDerivAt (fun s => U_JC_block 0 (2 * m) g_c s)
          ((-Complex.I) • (H_JC_block 0 (2 * m) g_c * U_JC_block 0 (2 * m) g_c t)) t ∧
        (∀ n1 n2 : ℕ, ∀ a : Fin 32,
          HasDerivAt (fun s => pairTimeState m g_c s n1 n2 a)
            ((-Complex.I) * H_pair m m m m g_c (pairTimeState m g_c t) n1 n2 a) t) ∧
        Q_pair (pairTimeState m g_c t) = 0 ∧
        (∀ ψ : Fin 2 → ℂ,
          expVal (H_JC_block 0 (2 * m) g_c) (U_JC_block 0 (2 * m) g_c t *ᵥ ψ) =
            expVal (H_JC_block 0 (2 * m) g_c) ψ) ∧
        ‖(U_JC_block 0 (2 * m) g_c t *ᵥ ![1, 0]) 1‖ ^ 2 = Real.sin (g_c * t) ^ 2 ∧
        (0 < g_c →
          let t_pair := Real.pi / (2 * g_c)
          ‖(U_JC_block 0 (2 * m) g_c t_pair *ᵥ ![1, 0]) 1‖ ^ 2 = 1 ∧
          ‖(U_JC_block 0 (2 * m) g_c t_pair *ᵥ ![1, 0]) 0‖ ^ 2 = 0 ∧
          ‖(U_JC_block 0 (2 * m) g_c t_pair *ᵥ ![0, 1]) 0‖ ^ 2 = 1 ∧
          expVal !![((2 * m : ℝ) : ℂ), 0; 0, 0] ![1, 0] = 2 * m ∧
          expVal (H_spin_E12 (2 * m)) ![1, 0] = 0 ∧
          expVal !![((2 * m : ℝ) : ℂ), 0; 0, 0] (U_JC_block 0 (2 * m) g_c t_pair *ᵥ ![1, 0]) = 0 ∧
          expVal (H_spin_E12 (2 * m)) (U_JC_block 0 (2 * m) g_c t_pair *ᵥ ![1, 0]) = 2 * m))) := by
  refine ⟨⟨mink_massive_pair_upper_bound, fun m k p1 p2 hm hp1 hp2 hk hq1 hq2 hsum => ?_⟩,
    ⟨two_photon_threshold_and_realization, fun ω1 ω2 m _ _ hm => ?_⟩,
    ⟨⟨copy1_antimatter_neutrality.1, copy1_antimatter_neutrality.2,
        fun v => (Q_ew_kills_vH v).2, fun r_up hr v => (E8_Chevalley_Adjoint_EWSB_On_Higgs24Pos6 r_up hr).2.2.2.2.2.2.1 v |>.1⟩,
      dirac8d_antimatter_pair⟩,
    ⟨⟨copy1EvenEquiv_zero_val, copy1EvenEquiv_twelve_val, popcount5_zero_val, popcount5_three_val⟩,
      fun ω1 ω2 Ee Ep g_c ψ => ⟨H_pair_comm_Q_pair ω1 ω2 Ee Ep g_c ψ, H_pair_comm_N_exc_pair ω1 ω2 Ee Ep g_c ψ⟩,
      H_pair_pairEmbed, fun m g_c t t1 t2 => ?_⟩⟩
  · have hlt := (mink_massive_pair_upper_bound m p1 p2 hm hp1 hp2 hq1 hq2).2
    rw [hsum, hk] at hlt
    exact absurd hlt (lt_irrefl 0)
  · intro k1 k2
    have h1 : minkQuad k1 = 0 := by dsimp only [k1]; rw [minkQuad_eq']; simp
    have h2 : minkQuad k2 = 0 := by dsimp only [k2]; rw [minkQuad_eq']; simp
    have h12 : minkQuad (k1 + k2) = -4 * ω1 * ω2 := by
      dsimp only [k1, k2]
      rw [minkQuad_eq']
      simp; ring
    refine ⟨h1, h2, h12, fun p1 p2 hp1 hp2 hq1 hq2 hsum => ?_⟩
    have hbd := (mink_massive_pair_upper_bound m p1 p2 hm hp1 hp2 hq1 hq2).1
    rw [hsum, h12] at hbd
    linarith
  · have hJC1 := SinglePhoton_Absorption_Emission_JaynesCummings.2.2.1 0 (2 * m) g_c t t1 t2
    have hJC2 := SinglePhoton_Absorption_Emission_JaynesCummings.2.2.2 0 (2 * m) g_c t
    have hode := pairTimeState_ode_and_Q m g_c t
    have hsin_eq : Real.sin (g_c * Real.sqrt ((0 + 1 : ℕ) : ℝ) * t) ^ 2 = Real.sin (g_c * t) ^ 2 := by
      simp only [zero_add, Nat.cast_one, Real.sqrt_one, mul_one]
    refine ⟨hJC1.1, hJC1.2.1, hJC1.2.2.1, hJC1.2.2.2.1, hJC1.2.2.2.2.1, hJC1.2.2.2.2.2.1,
      hode.1, hode.2, hJC1.2.2.2.2.2.2, ?_, fun hg => ?_⟩
    · rw [← hsin_eq]; exact hJC2.1
    · have hpair := hJC2.2.2.2 hg
      have habs := hJC2.2.2.1 hg
      have harg_eq : Real.pi / (2 * (g_c * Real.sqrt ((0 + 1 : ℕ) : ℝ))) = Real.pi / (2 * g_c) := by
        simp only [zero_add, Nat.cast_one, Real.sqrt_one, mul_one]
      rw [harg_eq] at habs
      exact ⟨habs.1, habs.2, hpair.1, hpair.2.1, hpair.2.2.1, hpair.2.2.2.1, hpair.2.2.2.2⟩

#print axioms PairCreation_VacuumNoGo_Threshold_ChargeConservation_And_FockRabi

/-! ## §3 Upgraded Pair Creation (`CRY-153` / `MAT-082`): Genuine `E_8` `r + (-r)` CAR Fock Algebra, `FCC12` Spatial Vertex, and Breit-Wheeler `2 -> 2` Kinematics -/

section UpgradedPairCreation

open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Particles.Copy1GaugeAlgebra
open Reached.QuantumMotionAndTunnelling
open Reached.Z2GaugeLoops

/-! ### §3.1 Pillar 1: Genuine `E_8` `r + (-r)` Particle-Antiparticle CAR Fock Algebra (closes BO §3B.9) -/

/-- Exact `4`-dimensional `E_8` particle-antiparticle Fock space `span{|0, 0>, |r>, |-r>, |r, -r>}`
for any `E_8` fermion species `r = copy1Root idx ∈ EdgeAxes.copy1` paired with `-r ∈ -EdgeAxes.copy1`. -/
abbrev E8PairFock := Fin 4 → ℂ

/-- Vacuum basis state `|0, 0>` in `E8PairFock`. -/
def e8Vac : E8PairFock := (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ)

/-- Single `E_8` particle state `|r>` (`r = copy1Root idx ∈ EdgeAxes.copy1`) in `E8PairFock`. -/
def e8Part : E8PairFock := (Pi.single 1 (1 : ℂ) : Fin 4 → ℂ)

/-- Single `E_8` antiparticle state `|-r>` (`-r ∈ -EdgeAxes.copy1`) in `E8PairFock`. -/
def e8Anti : E8PairFock := (Pi.single 2 (1 : ℂ) : Fin 4 → ℂ)

/-- `E_8` particle-antiparticle pair state `|r, -r>` in `E8PairFock`. -/
def e8Pair : E8PairFock := (Pi.single 3 (1 : ℂ) : Fin 4 → ℂ)

/-- Jordan-Wigner fermionic particle creation matrix `c_r^†` on `E8PairFock`. -/
def cPartDag : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 1, 0]

/-- Jordan-Wigner fermionic particle annihilation matrix `c_r = (c_r^†)^†` on `E8PairFock`. -/
def cPartAnn : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

/-- Jordan-Wigner fermionic antiparticle creation matrix `d_{-r}^†` on `E8PairFock`. -/
def cAntiDag : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,  0, 0, 0;
     0,  0, 0, 0;
     1,  0, 0, 0;
     0, -1, 0, 0]

/-- Jordan-Wigner fermionic antiparticle annihilation matrix `d_{-r} = (d_{-r}^†)^†` on `E8PairFock`. -/
def cAntiAnn : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,  0, 1,  0;
     0,  0, 0, -1;
     0,  0, 0,  0;
     0,  0, 0,  0]

/-- Particle number operator `n_part = c_r^† c_r` on `E8PairFock`. -/
def nPart4 : Matrix (Fin 4) (Fin 4) ℂ := cPartDag * cPartAnn

/-- Antiparticle number operator `n_anti = d_{-r}^† d_{-r}` on `E8PairFock`. -/
def nAnti4 : Matrix (Fin 4) (Fin 4) ℂ := cAntiDag * cAntiAnn

/-- Total fermion number operator `N_pair4 = n_part + n_anti` on `E8PairFock` (eigenvalues `0, 1, 1, 2`). -/
def N_pair4 : Matrix (Fin 4) (Fin 4) ℂ := nPart4 + nAnti4

/-- Fermionic pair creation/annihilation operator `V_pair4 = c_r^† d_{-r}^† + d_{-r} c_r` on `E8PairFock`. -/
def V_pair4 : Matrix (Fin 4) (Fin 4) ℂ := cPartDag * cAntiDag + cAntiAnn * cPartAnn

/-- Exact `E_8` charge-conjugation involution `C_pair4` swapping `|r> <-> |-r>` on `E8PairFock`. -/
def C_pair4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 0, 1, 0;
     0, 1, 0, 0;
     0, 0, 0, 1]

/-- Exact `E_8` SM Cartan charge operator on `E8PairFock` built directly from `q(copy1Root idx)`
on `|r>`, `q(-(copy1Root idx))` on `|-r>`, and their sum `q(r) + q(-r)` on `|r, -r>`. -/
noncomputable def Q_E8_Fock (q : (Fin 8 → ℤ) → ℚ) (idx : Fin 16) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal
    ![0, (q (copy1Root idx) : ℂ), (q (-(copy1Root idx)) : ℂ),
      (q (copy1Root idx) : ℂ) + (q (-(copy1Root idx)) : ℂ)]

/-- Explicit left-handed electron index `idx = 14` in `EdgeAxes.copy1` (`qEM = -1`, `qBL = -1`). -/
def idx_e_copy1 : Fin 16 := 14

private lemma mulVec_single4 (M : Matrix (Fin 4) (Fin 4) ℂ) (b : Fin 4) :
    M *ᵥ (Pi.single b (1 : ℂ) : Fin 4 → ℂ) = fun i => M i b := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma star_ratCast_C (x : ℚ) : star (x : ℂ) = (x : ℂ) := by
  have hx : (x : ℂ) = ((x.num : ℤ) : ℂ) / ((x.den : ℕ) : ℂ) := by
    exact_mod_cast (Rat.num_div_den x).symm
  rw [hx, Complex.star_def, map_div₀]
  simp

private lemma cPartDag_mul_cAntiDag_eq :
    cPartDag * cAntiDag = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cPartDag, cAntiDag, Matrix.mul_apply, Fin.sum_univ_four]

private lemma cAntiAnn_mul_cPartAnn_eq :
    cAntiAnn * cPartAnn = !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cAntiAnn, cPartAnn, Matrix.mul_apply, Fin.sum_univ_four]

private lemma nPart4_eq : nPart4 = Matrix.diagonal ![0, 1, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nPart4, cPartDag, cPartAnn, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]

private lemma nAnti4_eq : nAnti4 = Matrix.diagonal ![0, 0, 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nAnti4, cAntiDag, cAntiAnn, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]

private lemma N_pair4_eq : N_pair4 = Matrix.diagonal ![0, 1, 1, 2] := by
  rw [N_pair4, nPart4_eq, nAnti4_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_apply] <;> norm_num

private lemma V_pair4_eq :
    V_pair4 = !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0] := by
  rw [V_pair4, cPartDag_mul_cAntiDag_eq, cAntiAnn_mul_cPartAnn_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma e8Pair_car_algebra :
    cPartDagᴴ = cPartAnn ∧
    cAntiDagᴴ = cAntiAnn ∧
    cPartAnn * cPartDag + cPartDag * cPartAnn = 1 ∧
    cAntiAnn * cAntiDag + cAntiDag * cAntiAnn = 1 ∧
    cPartDag * cAntiDag + cAntiDag * cPartDag = 0 ∧
    cPartAnn * cAntiDag + cAntiDag * cPartAnn = 0 ∧
    cPartDag ^ 2 = 0 ∧
    cAntiDag ^ 2 = 0 ∧
    (cPartDag * cAntiDag) *ᵥ e8Vac = e8Pair ∧
    (cAntiAnn * cPartAnn) *ᵥ e8Pair = e8Vac ∧
    (cPartDag * cAntiDag) *ᵥ e8Pair = 0 ∧
    (cAntiAnn * cPartAnn) *ᵥ e8Vac = 0 ∧
    N_pair4 *ᵥ e8Vac = 0 ∧
    N_pair4 *ᵥ e8Pair = (2 : ℂ) • e8Pair ∧
    V_pair4ᴴ = V_pair4 ∧
    N_pair4 * V_pair4 - V_pair4 * N_pair4 ≠ 0 ∧
    C_pair4 ^ 2 = 1 ∧
    C_pair4ᴴ = C_pair4 ∧
    C_pair4 *ᵥ e8Part = e8Anti ∧
    C_pair4 *ᵥ e8Anti = e8Part := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [cPartDag, cPartAnn, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [cAntiDag, cAntiAnn, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [cPartAnn, cPartDag, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [cAntiAnn, cAntiDag, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [cPartDag, cAntiDag, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [cPartAnn, cAntiDag, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, cPartDag, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, cAntiDag, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [cPartDag_mul_cAntiDag_eq, e8Vac, mulVec_single4]
    ext i; fin_cases i <;> simp [e8Pair, Pi.single_eq_same, Pi.single_eq_of_ne]
  · rw [cAntiAnn_mul_cPartAnn_eq, e8Pair, mulVec_single4]
    ext i; fin_cases i <;> simp [e8Vac, Pi.single_eq_same, Pi.single_eq_of_ne]
  · rw [cPartDag_mul_cAntiDag_eq, e8Pair, mulVec_single4]
    ext i; fin_cases i <;> simp
  · rw [cAntiAnn_mul_cPartAnn_eq, e8Vac, mulVec_single4]
    ext i; fin_cases i <;> simp
  · rw [N_pair4_eq, e8Vac, mulVec_single4]
    ext i; fin_cases i <;> simp [Matrix.diagonal_apply]
  · rw [N_pair4_eq, e8Pair, mulVec_single4]
    ext i; fin_cases i <;> simp [e8Pair, Matrix.diagonal_apply, Pi.single_eq_same, Pi.single_eq_of_ne]
  · rw [V_pair4_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · intro h0
    have h30 := congrFun (congrFun h0 3) 0
    rw [N_pair4_eq, V_pair4_eq] at h30
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.zero_apply,
      Fin.sum_univ_four] at h30
    have h20 : (2 : ℂ) = 0 := by simpa using h30
    norm_num at h20
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, C_pair4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [C_pair4, Matrix.conjTranspose_apply]
  · rw [e8Part, mulVec_single4]
    ext i; fin_cases i <;> simp [C_pair4, e8Anti, Pi.single_eq_same, Pi.single_eq_of_ne]
  · rw [e8Anti, mulVec_single4]
    ext i; fin_cases i <;> simp [C_pair4, e8Part, Pi.single_eq_same, Pi.single_eq_of_ne]

private lemma qT3L_neg (r : Fin 8 → ℤ) : qT3L (-r) = -qT3L r := pairQ_neg_right hT3L r
private lemma qY_neg (r : Fin 8 → ℤ) : qY (-r) = -qY r := pairQ_neg_right hY r
private lemma qBL_neg (r : Fin 8 → ℤ) : qBL (-r) = -qBL r := by
  unfold qBL; rw [pairQ_neg_right]; ring
private lemma qEM_neg (r : Fin 8 → ℤ) : qEM (-r) = -qEM r := by
  unfold qEM; rw [qT3L_neg, qY_neg]; ring

private lemma copy1Root_mem_copy1 (idx : Fin 16) : copy1Root idx ∈ EdgeAxes.copy1 :=
  List.getElem_mem _

private lemma Q_E8_Fock_eq_diag (q : (Fin 8 → ℤ) → ℚ) (hq : ∀ r, q (-r) = -q r) (idx : Fin 16) :
    Q_E8_Fock q idx = Matrix.diagonal ![0, (q (copy1Root idx) : ℂ), -(q (copy1Root idx) : ℂ), 0] := by
  unfold Q_E8_Fock
  congr 1
  ext i
  fin_cases i <;> simp [hq, Rat.cast_neg]

private lemma Q_E8_Fock_properties (q : (Fin 8 → ℤ) → ℚ) (hq : ∀ r, q (-r) = -q r) (idx : Fin 16) :
    (Q_E8_Fock q idx)ᴴ = Q_E8_Fock q idx ∧
    Q_E8_Fock q idx *ᵥ e8Vac = 0 ∧
    Q_E8_Fock q idx *ᵥ e8Pair = 0 ∧
    Q_E8_Fock q idx *ᵥ e8Part = (q (copy1Root idx) : ℂ) • e8Part ∧
    Q_E8_Fock q idx *ᵥ e8Anti = (-(q (copy1Root idx) : ℂ)) • e8Anti ∧
    C_pair4 * Q_E8_Fock q idx * C_pair4 = -Q_E8_Fock q idx ∧
    V_pair4 * Q_E8_Fock q idx - Q_E8_Fock q idx * V_pair4 = 0 ∧
    Q_E8_Fock q idx * nPart4 = nPart4 * Q_E8_Fock q idx ∧
    Q_E8_Fock q idx * nAnti4 = nAnti4 * Q_E8_Fock q idx ∧
    Q_E8_Fock q idx * (cPartDag * cAntiDag) = (cPartDag * cAntiDag) * Q_E8_Fock q idx ∧
    Q_E8_Fock q idx * (cAntiAnn * cPartAnn) = (cAntiAnn * cPartAnn) * Q_E8_Fock q idx := by
  rw [Q_E8_Fock_eq_diag q hq idx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_ratCast_C]
  · rw [e8Vac, mulVec_single4]; ext i; fin_cases i <;> simp [Matrix.diagonal_apply]
  · rw [e8Pair, mulVec_single4]; ext i; fin_cases i <;> simp [Matrix.diagonal_apply]
  · rw [e8Part, mulVec_single4]
    ext i; fin_cases i <;> simp [e8Part, Matrix.diagonal_apply, Pi.single_eq_same, Pi.single_eq_of_ne]
  · rw [e8Anti, mulVec_single4]
    ext i; fin_cases i <;> simp [e8Anti, Matrix.diagonal_apply, Pi.single_eq_same, Pi.single_eq_of_ne]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [C_pair4]
  · rw [V_pair4_eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.zero_apply,
      Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp
  · rw [nPart4_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
  · rw [nAnti4_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
  · rw [cPartDag_mul_cAntiDag_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
  · rw [cAntiAnn_mul_cPartAnn_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]

private lemma copy1Root_14_ints :
    EdgeAxes.twoT3 (copy1Root 14) = -1 ∧
    EdgeAxes.sixY (copy1Root 14) = -3 ∧
    EdgeAxes.hml3 (copy1Root 14) = -3 := by
  decide +kernel

private lemma copy1Root_0_ints :
    EdgeAxes.twoT3 (copy1Root 0) = 0 ∧
    EdgeAxes.sixY (copy1Root 0) = 0 := by
  decide +kernel

private lemma electron_copy1_witness :
    qT3L (copy1Root idx_e_copy1) = -1 / 2 ∧
    qY (copy1Root idx_e_copy1) = -1 / 2 ∧
    qEM (copy1Root idx_e_copy1) = -1 ∧
    qEM (-(copy1Root idx_e_copy1)) = 1 ∧
    qBL (copy1Root idx_e_copy1) = -1 ∧
    qBL (-(copy1Root idx_e_copy1)) = 1 ∧
    Q_E8_Fock qEM idx_e_copy1 = Matrix.diagonal ![0, (-1 : ℂ), 1, 0] ∧
    Q_E8_Fock qBL idx_e_copy1 = Matrix.diagonal ![0, (-1 : ℂ), 1, 0] := by
  have ht3 : qT3L (copy1Root idx_e_copy1) = -1 / 2 := by
    rw [qT3L_eq_EdgeAxes, idx_e_copy1, copy1Root_14_ints.1]; norm_num
  have hy : qY (copy1Root idx_e_copy1) = -1 / 2 := by
    rw [qY_eq_EdgeAxes, idx_e_copy1, copy1Root_14_ints.2.1]; norm_num
  have hem : qEM (copy1Root idx_e_copy1) = -1 := by
    unfold qEM; rw [ht3, hy]; norm_num
  have hem_neg : qEM (-(copy1Root idx_e_copy1)) = 1 := by
    rw [qEM_neg, hem]; norm_num
  have hbl : qBL (copy1Root idx_e_copy1) = -1 := by
    unfold qBL; rw [(pairQ_charges_eq _).2.2.1, idx_e_copy1, copy1Root_14_ints.2.2]; norm_num
  have hbl_neg : qBL (-(copy1Root idx_e_copy1)) = 1 := by
    rw [qBL_neg, hbl]; norm_num
  have hQem : Q_E8_Fock qEM idx_e_copy1 = Matrix.diagonal ![0, (-1 : ℂ), 1, 0] := by
    rw [Q_E8_Fock_eq_diag qEM qEM_neg idx_e_copy1, hem]
    congr 1; ext i; fin_cases i <;> simp
  have hQbl : Q_E8_Fock qBL idx_e_copy1 = Matrix.diagonal ![0, (-1 : ℂ), 1, 0] := by
    rw [Q_E8_Fock_eq_diag qBL qBL_neg idx_e_copy1, hbl]
    congr 1; ext i; fin_cases i <;> simp
  exact ⟨ht3, hy, hem, hem_neg, hbl, hbl_neg, hQem, hQbl⟩

private lemma nuRc_copy1_qEM_zero : qEM (copy1Root 0) = 0 := by
  unfold qEM
  rw [qT3L_eq_EdgeAxes, qY_eq_EdgeAxes, copy1Root_0_ints.1, copy1Root_0_ints.2]
  norm_num

/-! ### §3.2 Pillar 2: Spatial `FCC12` Pair-of-`χ` Momentum-Conserving Vertex (closes BO §3B.10 & `MAT-082`) -/

/-- Spatial `FCC12` Bloch plane-wave character `e^{i 2π (k · x) / 12}` reusing
`QuantumMotionAndTunnelling.blochFCC` / `phase12`. -/
noncomputable abbrev fccPlaneWave (k : Grid12) (x : FCC12) : ℂ :=
  blochFCC k x

/-- Local spatial `FCC12` two-photon-to-pair vertex amplitude summed over all `864` lattice sites:
`∑ x : FCC12, fccPlaneWave k1 x * fccPlaneWave k2 x * star (fccPlaneWave p1 x) * star (fccPlaneWave p2 x)`. -/
noncomputable def fccVertexAmp (k1 k2 p1 p2 : Grid12) : ℂ :=
  ∑ x : FCC12, fccPlaneWave k1 x * fccPlaneWave k2 x * star (fccPlaneWave p1 x) * star (fccPlaneWave p2 x)

/-- Normalized spatial `FCC12` vertex coupling `fccVertexAmp k1 k2 p1 p2 / |FCC12|` (`∈ {0, 1}`). -/
noncomputable def fccVertexNorm (k1 k2 p1 p2 : Grid12) : ℂ :=
  fccVertexAmp k1 k2 p1 p2 / (Fintype.card FCC12 : ℂ)

/-- `BCC*` reciprocal-lattice condition on `Grid12`: `d = (0, 0, 0)` or `d = (6, 6, 6)` mod 12. -/
def isRecipFCC12 (d : Grid12) : Prop :=
  d = 0 ∨ d = ![6, 6, 6]

/-- Positive `x`-axis `FCC12` wavevector `k_+ = (1, 0, 0) mod 12`. -/
def kPlusX : Grid12 := ![1, 0, 0]

/-- Counter-propagating negative `x`-axis `FCC12` wavevector `k_- = (-1, 0, 0) mod 12`. -/
def kMinusX : Grid12 := ![-1, 0, 0]

private lemma phase12_zero' : phase12 0 = 1 := by
  simp [phase12]

private lemma phase12_add' (a b : ZMod 12) : phase12 (a + b) = phase12 a * phase12 b := by
  unfold phase12
  have hmod : (a + b).val + 12 * ((a.val + b.val) / 12) = a.val + b.val := by
    rw [ZMod.val_add, Nat.mod_add_div]
  have hq : Complex.exp ((((a.val + b.val) / 12 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_nat_mul_two_pi_mul_I ((a.val + b.val) / 12)
  rw [← Complex.exp_add]
  calc Complex.exp (((2 * Real.pi * ((a + b).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((2 * Real.pi * ((a + b).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((a.val + b.val) / 12 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
          rw [hq, mul_one]
    _ = Complex.exp ((((2 * Real.pi * ((a + b).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) +
          ((((a.val + b.val) / 12 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) :=
          (Complex.exp_add _ _).symm
    _ = Complex.exp ((((2 * Real.pi * (a.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) +
          (((2 * Real.pi * (b.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I)) := by
          congr 1
          have hc : ((a + b).val : ℂ) + 12 * (((a.val + b.val) / 12 : ℕ) : ℂ) =
              (a.val : ℂ) + (b.val : ℂ) := by
            exact_mod_cast hmod
          push_cast
          linear_combination ((2 * (Real.pi : ℂ) * Complex.I) / 12) * hc

private lemma phase12_neg' (a : ZMod 12) : phase12 (-a) = star (phase12 a) := by
  have h1 : phase12 (-a) * phase12 a = 1 := by
    rw [← phase12_add', neg_add_cancel, phase12_zero']
  have hnorm : ‖phase12 a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h2 : star (phase12 a) * phase12 a = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      hnorm, one_pow, Complex.ofReal_one]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

private lemma phase12_eq_one_iff' (m : ZMod 12) : phase12 m = 1 ↔ m = 0 := by
  constructor
  · intro hm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hm
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, zero_add, sub_zero, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    have him' : 2 * Real.pi * (m.val : ℝ) / 12 = (n : ℝ) * (2 * Real.pi) := by linarith
    have hdiv : (m.val : ℝ) / 12 = (n : ℝ) := by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      apply mul_right_cancel₀ hpi
      linarith
    have hmz : (m.val : ℤ) = 12 * n := by
      have hm' : (m.val : ℝ) = (12 : ℝ) * (n : ℝ) := by linarith
      exact_mod_cast hm'
    have hm0 : m.val = 0 := by
      have hlt : m.val < 12 := m.isLt
      omega
    exact Fin.ext hm0
  · intro hm; subst hm; exact phase12_zero'

private lemma blochFCC_zero (x : FCC12) : blochFCC 0 x = 1 := by
  simp [blochFCC, phase12_zero']

private lemma blochFCC_add_left (k1 k2 : Grid12) (x : FCC12) :
    blochFCC (k1 + k2) x = blochFCC k1 x * blochFCC k2 x := by
  unfold blochFCC
  rw [← phase12_add']
  congr 1
  simp only [Pi.add_apply]
  ring

private lemma blochFCC_neg_left (k : Grid12) (x : FCC12) :
    blochFCC (-k) x = star (blochFCC k x) := by
  unfold blochFCC
  rw [← phase12_neg']
  congr 1
  simp only [Pi.neg_apply]
  ring

private lemma blochFCC_add_right (k : Grid12) (x s : FCC12) :
    blochFCC k (x + s) = blochFCC k x * blochFCC k s := by
  unfold blochFCC
  rw [← phase12_add']
  congr 1
  have h0 : (x + s).1 0 = x.1 0 + s.1 0 := rfl
  have h1 : (x + s).1 1 = x.1 1 + s.1 1 := rfl
  have h2 : (x + s).1 2 = x.1 2 + s.1 2 := rfl
  rw [h0, h1, h2]
  ring

private lemma zmod12_six_mul_of_half_zero :
    ∀ a : ZMod 12, halfMod12 a = 0 → (6 : ZMod 12) * a = 0 := by decide

private lemma blochFCC_six (x : FCC12) : blochFCC ![6, 6, 6] x = 1 := by
  have hx : halfMod12 (x.1 0 + x.1 1 + x.1 2) = 0 := x.2
  unfold blochFCC
  have hdot : (![6, 6, 6] : Grid12) 0 * x.1 0 + (![6, 6, 6] : Grid12) 1 * x.1 1 +
      (![6, 6, 6] : Grid12) 2 * x.1 2 = (6 : ZMod 12) * (x.1 0 + x.1 1 + x.1 2) := by
    simp; ring
  rw [hdot, zmod12_six_mul_of_half_zero _ hx, phase12_zero']

private lemma fccShiftVec_0_val :
    (fccShiftVec 0).1 0 = 1 ∧ (fccShiftVec 0).1 1 = 1 ∧ (fccShiftVec 0).1 2 = 0 := by decide

private lemma fccShiftVec_2_val :
    (fccShiftVec 2).1 0 = 1 ∧ (fccShiftVec 2).1 1 = 0 ∧ (fccShiftVec 2).1 2 = 1 := by decide

private lemma fccShiftVec_4_val :
    (fccShiftVec 4).1 0 = 0 ∧ (fccShiftVec 4).1 1 = 1 ∧ (fccShiftVec 4).1 2 = 1 := by decide

private lemma zmod12_two_mul_eq_zero :
    ∀ a : ZMod 12, 2 * a = 0 → a = 0 ∨ a = 6 := by decide

private lemma zmod12_six_add_six : (6 : ZMod 12) + 6 = 0 := by decide

private lemma fccVertexAmp_eq_sum_diff (k1 k2 p1 p2 : Grid12) :
    fccVertexAmp k1 k2 p1 p2 = ∑ x : FCC12, blochFCC (k1 + k2 - p1 - p2) x := by
  unfold fccVertexAmp fccPlaneWave
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← blochFCC_neg_left p1 x, ← blochFCC_neg_left p2 x,
    ← blochFCC_add_left k1 k2 x, ← blochFCC_add_left (k1 + k2) (-p1) x,
    ← blochFCC_add_left (k1 + k2 + -p1) (-p2) x]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

private lemma fccVertexAmp_shift (k1 k2 p1 p2 : Grid12) (s : FCC12) :
    fccPlaneWave (k1 + k2 - p1 - p2) s * fccVertexAmp k1 k2 p1 p2 = fccVertexAmp k1 k2 p1 p2 := by
  rw [fccVertexAmp_eq_sum_diff, Finset.mul_sum]
  have hstep : ∀ x : FCC12,
      blochFCC (k1 + k2 - p1 - p2) s * blochFCC (k1 + k2 - p1 - p2) x =
        blochFCC (k1 + k2 - p1 - p2) (x + s) := fun x => by
    rw [blochFCC_add_right, mul_comm]
  simp_rw [hstep]
  let e : FCC12 ≃ FCC12 :=
    { toFun := fun x => x + s
      invFun := fun x => x - s
      left_inv := fun x => add_sub_cancel_right x s
      right_inv := fun x => sub_add_cancel x s }
  exact Fintype.sum_equiv e (fun x => blochFCC (k1 + k2 - p1 - p2) (x + s))
    (fun y => blochFCC (k1 + k2 - p1 - p2) y) (fun _ => rfl)

private lemma fccVertexAmp_eq_zero_of_exists_shift (k1 k2 p1 p2 : Grid12)
    (hs : ∃ s : FCC12, fccPlaneWave (k1 + k2 - p1 - p2) s ≠ 1) :
    fccVertexAmp k1 k2 p1 p2 = 0 := by
  rcases hs with ⟨s, hs⟩
  have hmul := fccVertexAmp_shift k1 k2 p1 p2 s
  have hfac : (fccPlaneWave (k1 + k2 - p1 - p2) s - 1) * fccVertexAmp k1 k2 p1 p2 = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hs)

private lemma fcc_exists_shift_of_not_recip (d : Grid12) (hd : ¬ isRecipFCC12 d) :
    ∃ s : FCC12, fccPlaneWave d s ≠ 1 := by
  by_contra hall
  push Not at hall
  have h0 : d 0 + d 1 = 0 := by
    have h := (phase12_eq_one_iff' _).mp (hall (fccShiftVec 0))
    rw [fccShiftVec_0_val.1, fccShiftVec_0_val.2.1, fccShiftVec_0_val.2.2] at h
    linear_combination h
  have h2 : d 0 + d 2 = 0 := by
    have h := (phase12_eq_one_iff' _).mp (hall (fccShiftVec 2))
    rw [fccShiftVec_2_val.1, fccShiftVec_2_val.2.1, fccShiftVec_2_val.2.2] at h
    linear_combination h
  have h4 : d 1 + d 2 = 0 := by
    have h := (phase12_eq_one_iff' _).mp (hall (fccShiftVec 4))
    rw [fccShiftVec_4_val.1, fccShiftVec_4_val.2.1, fccShiftVec_4_val.2.2] at h
    linear_combination h
  have h2d0 : 2 * d 0 = 0 := by linear_combination h0 + h2 - h4
  rcases zmod12_two_mul_eq_zero (d 0) h2d0 with hd0 | hd0
  · have hd1 : d 1 = 0 := by linear_combination h0 - hd0
    have hd2 : d 2 = 0 := by linear_combination h2 - hd0
    exact hd (Or.inl (by ext i; fin_cases i <;> simp [hd0, hd1, hd2]))
  · have hd1 : d 1 = 6 := by linear_combination h0 - hd0 - zmod12_six_add_six
    have hd2 : d 2 = 6 := by linear_combination h2 - hd0 - zmod12_six_add_six
    exact hd (Or.inr (by ext i; fin_cases i <;> simp [hd0, hd1, hd2]))

private lemma fccVertexAmp_closed_form (k1 k2 p1 p2 : Grid12) :
    (isRecipFCC12 (k1 + k2 - p1 - p2) →
      fccVertexAmp k1 k2 p1 p2 = 864 ∧ fccVertexNorm k1 k2 p1 p2 = 1) ∧
    (¬ isRecipFCC12 (k1 + k2 - p1 - p2) →
      fccVertexAmp k1 k2 p1 p2 = 0 ∧ fccVertexNorm k1 k2 p1 p2 = 0) ∧
    star (fccVertexNorm k1 k2 p1 p2) = fccVertexNorm k1 k2 p1 p2 := by
  have hcard : Fintype.card FCC12 = 864 :=
    CleanCrystal_Z2Gauge_LoopSigns_On_E8Tree_FCC12_And_BCC12.2.2.1.2.1.1
  have hrec : isRecipFCC12 (k1 + k2 - p1 - p2) →
      fccVertexAmp k1 k2 p1 p2 = 864 ∧ fccVertexNorm k1 k2 p1 p2 = 1 := by
    intro h
    have hamp : fccVertexAmp k1 k2 p1 p2 = 864 := by
      rw [fccVertexAmp_eq_sum_diff]
      have hterm : ∀ x : FCC12, blochFCC (k1 + k2 - p1 - p2) x = 1 := fun x => by
        rcases h with h0 | h6
        · rw [h0]; exact blochFCC_zero x
        · rw [h6]; exact blochFCC_six x
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
      norm_num
    refine ⟨hamp, ?_⟩
    unfold fccVertexNorm
    rw [hamp, hcard]
    norm_num
  have hnrec : ¬ isRecipFCC12 (k1 + k2 - p1 - p2) →
      fccVertexAmp k1 k2 p1 p2 = 0 ∧ fccVertexNorm k1 k2 p1 p2 = 0 := by
    intro h
    have hamp : fccVertexAmp k1 k2 p1 p2 = 0 :=
      fccVertexAmp_eq_zero_of_exists_shift k1 k2 p1 p2 (fcc_exists_shift_of_not_recip _ h)
    refine ⟨hamp, ?_⟩
    unfold fccVertexNorm
    rw [hamp, zero_div]
  have hstar : star (fccVertexNorm k1 k2 p1 p2) = fccVertexNorm k1 k2 p1 p2 := by
    by_cases h : isRecipFCC12 (k1 + k2 - p1 - p2)
    · rw [(hrec h).2, star_one]
    · rw [(hnrec h).2, star_zero]
  exact ⟨hrec, hnrec, hstar⟩

private lemma fccVertexAmp_eq_864_of_eq {k1 k2 p1 p2 : Grid12} (h : k1 + k2 = p1 + p2) :
    fccVertexAmp k1 k2 p1 p2 = 864 ∧ fccVertexNorm k1 k2 p1 p2 = 1 := by
  have hd : isRecipFCC12 (k1 + k2 - p1 - p2) := Or.inl (by
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linear_combination hi)
  exact (fccVertexAmp_closed_form k1 k2 p1 p2).1 hd

private lemma fcc_counterprop_and_single_nogo :
    kPlusX ≠ kMinusX ∧
    kPlusX + kMinusX = 0 ∧
    fccVertexAmp kPlusX kMinusX 0 0 = 864 ∧
    fccVertexNorm kPlusX kMinusX 0 0 = 1 ∧
    fccVertexAmp kPlusX kMinusX kPlusX kMinusX = 864 ∧
    fccPlaneWave kPlusX (fccShiftVec 0) ≠ 1 ∧
    fccVertexAmp kPlusX 0 0 0 = 0 ∧
    fccVertexNorm kPlusX 0 0 0 = 0 := by
  have hne : kPlusX ≠ kMinusX := fun h => absurd (congrFun h 0) (by decide)
  have hsum0 : kPlusX + kMinusX = 0 := by ext i; fin_cases i <;> decide
  have hthr := fccVertexAmp_eq_864_of_eq (k1 := kPlusX) (k2 := kMinusX) (p1 := 0) (p2 := 0)
    (by simp [hsum0])
  have habv := fccVertexAmp_eq_864_of_eq (k1 := kPlusX) (k2 := kMinusX) (p1 := kPlusX) (p2 := kMinusX) rfl
  have hs0 : fccPlaneWave kPlusX (fccShiftVec 0) ≠ 1 := by
    unfold fccPlaneWave blochFCC
    rw [fccShiftVec_0_val.1, fccShiftVec_0_val.2.1, fccShiftVec_0_val.2.2]
    have hdot : kPlusX 0 * 1 + kPlusX 1 * 1 + kPlusX 2 * 0 = (1 : ZMod 12) := by decide
    rw [hdot]
    exact (phase12_eq_one_iff' 1).not.mpr (by decide)
  have hnrec1 : ¬ isRecipFCC12 (kPlusX + 0 - 0 - 0) := by
    simp only [add_zero, sub_zero]
    rintro (h | h)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 0) (by decide)
  have h1ph := (fccVertexAmp_closed_form kPlusX 0 0 0).2.1 hnrec1
  exact ⟨hne, hsum0, hthr.1, hthr.2, habv.1, hs0, h1ph.1, h1ph.2⟩

/-! ### §3.3 Pillar 3: Coupled `2 -> 2` Distinct-Mode `E_8` Pair Hamiltonian & Breit-Wheeler Mandelstam Kinematics -/

/-- Joint two-spatial-mode photon Fock space coupled to `E8PairFock` (`|n_{k1}, n_{k2}; f>`). -/
abbrev SpatialE8PairState := ℕ → ℕ → E8PairFock

/-- Basis ket `|n1_{k1}, n2_{k2}; a>` in `SpatialE8PairState` (`0: vac, 1: |r>, 2: |-r>, 3: |r, -r>`). -/
def ketSpatialPair (n1 n2 : ℕ) (a : Fin 4) : SpatialE8PairState :=
  fun m1 m2 => if m1 = n1 ∧ m2 = n2 then (Pi.single a (1 : ℂ) : Fin 4 → ℂ) else 0

/-- Bosonic annihilation operator `a_{k1}` for distinct spatial photon mode `k1` on `SpatialE8PairState`. -/
noncomputable def aMode1 (ψ : SpatialE8PairState) (n1 n2 : ℕ) : E8PairFock :=
  (Real.sqrt ((n1 + 1 : ℕ) : ℝ) : ℂ) • ψ (n1 + 1) n2

/-- Bosonic creation operator `a_{k1}^†` for distinct spatial photon mode `k1` on `SpatialE8PairState`. -/
noncomputable def aMode1Dag (ψ : SpatialE8PairState) (n1 n2 : ℕ) : E8PairFock :=
  match n1 with
  | 0 => 0
  | k + 1 => (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • ψ k n2

/-- Bosonic annihilation operator `a_{k2}` for distinct spatial photon mode `k2` on `SpatialE8PairState`. -/
noncomputable def aMode2 (ψ : SpatialE8PairState) (n1 n2 : ℕ) : E8PairFock :=
  (Real.sqrt ((n2 + 1 : ℕ) : ℝ) : ℂ) • ψ n1 (n2 + 1)

/-- Bosonic creation operator `a_{k2}^†` for distinct spatial photon mode `k2` on `SpatialE8PairState`. -/
noncomputable def aMode2Dag (ψ : SpatialE8PairState) (n1 n2 : ℕ) : E8PairFock :=
  match n2 with
  | 0 => 0
  | k + 1 => (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • ψ n1 k

/-- Lifted `E_8` SM Cartan charge operator `Q_E8(q, idx)` on `SpatialE8PairState` (photons are neutral). -/
noncomputable def Q_E8_Spatial (q : (Fin 8 → ℤ) → ℚ) (idx : Fin 16)
    (ψ : SpatialE8PairState) (n1 n2 : ℕ) : E8PairFock :=
  Q_E8_Fock q idx *ᵥ ψ n1 n2

/-- Total matter-plus-antimatter fermion number `N_ferm = n_part + n_anti` on `SpatialE8PairState`. -/
def N_ferm_Spatial (ψ : SpatialE8PairState) (n1 n2 : ℕ) : E8PairFock :=
  N_pair4 *ᵥ ψ n1 n2

/-- Total spatial photon number `N_photon = n_{k1} + n_{k2}` on `SpatialE8PairState`. -/
def N_photon_Spatial (ψ : SpatialE8PairState) (n1 n2 : ℕ) : E8PairFock :=
  ((n1 + n2 : ℕ) : ℂ) • ψ n1 n2

/-- Conserved total body-plus-photon count `N_tot = N_photon + N_ferm` (`2 gamma <-> r + (-r)`). -/
def N_tot_Spatial (ψ : SpatialE8PairState) (n1 n2 : ℕ) : E8PairFock :=
  N_photon_Spatial ψ n1 n2 + N_ferm_Spatial ψ n1 n2

/-- Tree-level two-photon electromagnetic coupling weight `Q_EM(copy1Root idx)^2` for `E_8` species `idx`. -/
noncomputable def emPairWeight (idx : Fin 16) : ℝ :=
  (qEM (copy1Root idx) : ℝ) ^ 2

/-- Coupled `2 -> 2` distinct-spatial-mode `E_8` pair-creation Hamiltonian weighted by the
`E_8` electromagnetic weight `emPairWeight idx = Q_EM(r)^2` and normalized `FCC12` vertex
`fccVertexNorm k1 k2 p1 p2`. -/
noncomputable def H_E8_Pair (idx : Fin 16) (k1 k2 p1 p2 : Grid12)
    (ω1 ω2 Ep Ea g_c : ℝ) (ψ : SpatialE8PairState) (n1 n2 : ℕ) : E8PairFock :=
  ((ω1 * (n1 : ℝ) + ω2 * (n2 : ℝ) : ℝ) : ℂ) • ψ n1 n2 +
  ((Ep : ℂ) • (nPart4 *ᵥ ψ n1 n2) + (Ea : ℂ) • (nAnti4 *ᵥ ψ n1 n2)) +
  ((g_c * emPairWeight idx : ℝ) : ℂ) •
    (fccVertexNorm k1 k2 p1 p2 • ((cPartDag * cAntiDag) *ᵥ aMode1 (aMode2 ψ) n1 n2) +
     star (fccVertexNorm k1 k2 p1 p2) • ((cAntiAnn * cPartAnn) *ᵥ aMode1Dag (aMode2Dag ψ) n1 n2))

/-- Isometric embedding of `ℂ^2` into `span{|1_{k1}, 1_{k2}; vac>, |0_{k1}, 0_{k2}; r, -r>}`. -/
def spatialPairEmbed (c : Fin 2 → ℂ) : SpatialE8PairState :=
  c 0 • ketSpatialPair 1 1 0 + c 1 • ketSpatialPair 0 0 3

/-- Exact resonant unitary time-evolved state in `SpatialE8PairState` for `E_8` species `idx`. -/
noncomputable def spatialPairTimeState (idx : Fin 16) (E_tot g_c t : ℝ) : SpatialE8PairState :=
  spatialPairEmbed (U_JC_block 0 E_tot (g_c * emPairWeight idx) t *ᵥ ![1, 0])

/-- Relativistic Mandelstam `s`-channel invariant `s = -(k1 + k2)^2 = -minkQuad (k1 + k2)` (`(-,+,+,+)`). -/
def mandelstamS (k1 k2 : Fin 4 → ℝ) : ℝ := -minkQuad (k1 + k2)

/-- Relativistic Mandelstam `t`-channel invariant `t = -(k1 - p1)^2 = -minkQuad (k1 - p1)` (`(-,+,+,+)`). -/
def mandelstamT (k1 p1 : Fin 4 → ℝ) : ℝ := -minkQuad (k1 - p1)

/-- Relativistic Mandelstam `u`-channel invariant `u = -(k1 - p2)^2 = -minkQuad (k1 - p2)` (`(-,+,+,+)`). -/
def mandelstamU (k1 p2 : Fin 4 → ℝ) : ℝ := -minkQuad (k1 - p2)

/-- CMS outgoing massive pair speed `β_pair = √(1 - m^2 / ω^2)` (`c = 1`). -/
noncomputable def betaPair (ω m : ℝ) : ℝ := Real.sqrt (1 - m ^ 2 / ω ^ 2)

/-- CMS incoming photon 1 4-momentum `k1 = (ω, ω, 0, 0)`. -/
def bwK1 (ω : ℝ) : Fin 4 → ℝ := ![ω, ω, 0, 0]

/-- CMS incoming photon 2 4-momentum `k2 = (ω, -ω, 0, 0)`. -/
def bwK2 (ω : ℝ) : Fin 4 → ℝ := ![ω, -ω, 0, 0]

/-- CMS outgoing massive particle 4-momentum `p1 = (ω, p cos θ, p sin θ, 0)`. -/
noncomputable def bwP1 (ω m θ : ℝ) : Fin 4 → ℝ :=
  ![ω, Real.sqrt (ω ^ 2 - m ^ 2) * Real.cos θ, Real.sqrt (ω ^ 2 - m ^ 2) * Real.sin θ, 0]

/-- CMS outgoing massive antiparticle 4-momentum `p2 = (ω, -p cos θ, -p sin θ, 0)`. -/
noncomputable def bwP2 (ω m θ : ℝ) : Fin 4 → ℝ :=
  ![ω, -(Real.sqrt (ω ^ 2 - m ^ 2) * Real.cos θ), -(Real.sqrt (ω ^ 2 - m ^ 2) * Real.sin θ), 0]

private lemma sqrt_nat_mul_self_C' (m : ℕ) :
    (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt (m : ℝ) : ℂ) = (m : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]

private lemma spatial_modes_ccr (ψ : SpatialE8PairState) :
    aMode1 (aMode1Dag ψ) - aMode1Dag (aMode1 ψ) = ψ ∧
    aMode2 (aMode2Dag ψ) - aMode2Dag (aMode2 ψ) = ψ ∧
    aMode1 (aMode2Dag ψ) - aMode2Dag (aMode1 ψ) = 0 ∧
    aMode2 (aMode1Dag ψ) - aMode1Dag (aMode2 ψ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext n1 n2 a
    cases n1 with
    | zero =>
      simp only [Pi.sub_apply, aMode1, aMode1Dag, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_add, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul, sub_zero]
    | succ k =>
      simp only [Pi.sub_apply, aMode1, aMode1Dag, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, sqrt_nat_mul_self_C' (k + 2), sqrt_nat_mul_self_C' (k + 1)]
      push_cast; ring
  · funext n1 n2 a
    cases n2 with
    | zero =>
      simp only [Pi.sub_apply, aMode2, aMode2Dag, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        zero_add, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul, sub_zero]
    | succ k =>
      simp only [Pi.sub_apply, aMode2, aMode2Dag, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, sqrt_nat_mul_self_C' (k + 2), sqrt_nat_mul_self_C' (k + 1)]
      push_cast; ring
  · funext n1 n2 a
    cases n2 with
    | zero => simp [aMode1, aMode2Dag]
    | succ k => simp [aMode1, aMode2Dag]; ring
  · funext n1 n2 a
    cases n1 with
    | zero => simp [aMode2, aMode1Dag]
    | succ k => simp [aMode2, aMode1Dag]; ring

private lemma aMode1_mulVec (M : Matrix (Fin 4) (Fin 4) ℂ) (ψ : SpatialE8PairState) (n1 n2 : ℕ) :
    aMode1 (fun m1 m2 => M *ᵥ ψ m1 m2) n1 n2 = M *ᵥ aMode1 ψ n1 n2 := by
  unfold aMode1; rw [Matrix.mulVec_smul]

private lemma aMode2_mulVec (M : Matrix (Fin 4) (Fin 4) ℂ) (ψ : SpatialE8PairState) (n1 n2 : ℕ) :
    aMode2 (fun m1 m2 => M *ᵥ ψ m1 m2) n1 n2 = M *ᵥ aMode2 ψ n1 n2 := by
  unfold aMode2; rw [Matrix.mulVec_smul]

private lemma aMode1Dag_mulVec (M : Matrix (Fin 4) (Fin 4) ℂ) (ψ : SpatialE8PairState) (n1 n2 : ℕ) :
    aMode1Dag (fun m1 m2 => M *ᵥ ψ m1 m2) n1 n2 = M *ᵥ aMode1Dag ψ n1 n2 := by
  cases n1 with
  | zero => simp [aMode1Dag, Matrix.mulVec_zero]
  | succ k => simp [aMode1Dag, Matrix.mulVec_smul]

private lemma aMode2Dag_mulVec (M : Matrix (Fin 4) (Fin 4) ℂ) (ψ : SpatialE8PairState) (n1 n2 : ℕ) :
    aMode2Dag (fun m1 m2 => M *ᵥ ψ m1 m2) n1 n2 = M *ᵥ aMode2Dag ψ n1 n2 := by
  cases n2 with
  | zero => simp [aMode2Dag, Matrix.mulVec_zero]
  | succ k => simp [aMode2Dag, Matrix.mulVec_smul]

private lemma H_E8_Pair_comm_Q (q : (Fin 8 → ℤ) → ℚ) (hq : ∀ r, q (-r) = -q r)
    (idx : Fin 16) (k1 k2 p1 p2 : Grid12) (ω1 ω2 Ep Ea g_c : ℝ) (ψ : SpatialE8PairState) :
    H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (Q_E8_Spatial q idx ψ) =
      Q_E8_Spatial q idx (H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ) := by
  have hQ := Q_E8_Fock_properties q hq idx
  have hQp := hQ.2.2.2.2.2.2.2.1
  have hQa := hQ.2.2.2.2.2.2.2.2.1
  have hQcd := hQ.2.2.2.2.2.2.2.2.2.1
  have hQca := hQ.2.2.2.2.2.2.2.2.2.2
  have ha2 : aMode2 (Q_E8_Spatial q idx ψ) = fun m1 m2 => Q_E8_Fock q idx *ᵥ aMode2 ψ m1 m2 := by
    funext m1 m2; exact aMode2_mulVec _ _ _ _
  have ha2D : aMode2Dag (Q_E8_Spatial q idx ψ) = fun m1 m2 => Q_E8_Fock q idx *ᵥ aMode2Dag ψ m1 m2 := by
    funext m1 m2; exact aMode2Dag_mulVec _ _ _ _
  funext n1 n2
  unfold H_E8_Pair Q_E8_Spatial
  change ((ω1 * (n1 : ℝ) + ω2 * (n2 : ℝ) : ℝ) : ℂ) • (Q_E8_Fock q idx *ᵥ ψ n1 n2) +
    ((Ep : ℂ) • (nPart4 *ᵥ (Q_E8_Fock q idx *ᵥ ψ n1 n2)) +
     (Ea : ℂ) • (nAnti4 *ᵥ (Q_E8_Fock q idx *ᵥ ψ n1 n2))) +
    ((g_c * emPairWeight idx : ℝ) : ℂ) •
      (fccVertexNorm k1 k2 p1 p2 • ((cPartDag * cAntiDag) *ᵥ aMode1 (aMode2 (Q_E8_Spatial q idx ψ)) n1 n2) +
       star (fccVertexNorm k1 k2 p1 p2) • ((cAntiAnn * cPartAnn) *ᵥ aMode1Dag (aMode2Dag (Q_E8_Spatial q idx ψ)) n1 n2)) =
    Q_E8_Fock q idx *ᵥ
      (((ω1 * (n1 : ℝ) + ω2 * (n2 : ℝ) : ℝ) : ℂ) • ψ n1 n2 +
       ((Ep : ℂ) • (nPart4 *ᵥ ψ n1 n2) + (Ea : ℂ) • (nAnti4 *ᵥ ψ n1 n2)) +
       ((g_c * emPairWeight idx : ℝ) : ℂ) •
         (fccVertexNorm k1 k2 p1 p2 • ((cPartDag * cAntiDag) *ᵥ aMode1 (aMode2 ψ) n1 n2) +
          star (fccVertexNorm k1 k2 p1 p2) • ((cAntiAnn * cPartAnn) *ᵥ aMode1Dag (aMode2Dag ψ) n1 n2)))
  rw [ha2, aMode1_mulVec, ha2D, aMode1Dag_mulVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQp, hQa, hQcd, hQca]

private lemma N_pair4_shift_ops :
    N_pair4 * nPart4 = nPart4 * N_pair4 ∧
    N_pair4 * nAnti4 = nAnti4 * N_pair4 ∧
    N_pair4 * (cPartDag * cAntiDag) = (cPartDag * cAntiDag) * (N_pair4 + (2 : ℂ) • 1) ∧
    N_pair4 * (cAntiAnn * cPartAnn) = (cAntiAnn * cPartAnn) * (N_pair4 - (2 : ℂ) • 1) := by
  rw [N_pair4_eq, nPart4_eq, nAnti4_eq, cPartDag_mul_cAntiDag_eq, cAntiAnn_mul_cPartAnn_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_four]

private lemma H_E8_Pair_comm_N_tot (idx : Fin 16) (k1 k2 p1 p2 : Grid12)
    (ω1 ω2 Ep Ea g_c : ℝ) (ψ : SpatialE8PairState) :
    H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (N_tot_Spatial ψ) =
      N_tot_Spatial (H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ) := by
  obtain ⟨hNp, hNa, hNcd, hNca⟩ := N_pair4_shift_ops
  have h1 : ∀ n1 n2, aMode1 (aMode2 (N_tot_Spatial ψ)) n1 n2 =
      ((n1 + n2 + 2 : ℕ) : ℂ) • aMode1 (aMode2 ψ) n1 n2 + N_pair4 *ᵥ aMode1 (aMode2 ψ) n1 n2 := by
    intro n1 n2
    unfold aMode1 aMode2 N_tot_Spatial N_photon_Spatial N_ferm_Spatial
    rw [smul_add, smul_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have h2 : ∀ n1 n2, aMode1Dag (aMode2Dag (N_tot_Spatial ψ)) n1 n2 =
      (((n1 + n2 : ℕ) : ℂ) - 2) • aMode1Dag (aMode2Dag ψ) n1 n2 +
        N_pair4 *ᵥ aMode1Dag (aMode2Dag ψ) n1 n2 := by
    intro n1 n2
    cases n1 with
    | zero => simp [aMode1Dag, Matrix.mulVec_zero]
    | succ j1 =>
      cases n2 with
      | zero => simp [aMode1Dag, aMode2Dag, Matrix.mulVec_zero]
      | succ j2 =>
        unfold aMode1Dag aMode2Dag N_tot_Spatial N_photon_Spatial N_ferm_Spatial
        simp only [smul_add, Matrix.mulVec_smul]
        ext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast; ring
  have hcd_v : ∀ v : E8PairFock,
      N_pair4 *ᵥ ((cPartDag * cAntiDag) *ᵥ v) =
        (cPartDag * cAntiDag) *ᵥ (N_pair4 *ᵥ v) + (2 : ℂ) • ((cPartDag * cAntiDag) *ᵥ v) := fun v => by
    rw [Matrix.mulVec_mulVec, hNcd, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  have hca_v : ∀ v : E8PairFock,
      N_pair4 *ᵥ ((cAntiAnn * cPartAnn) *ᵥ v) =
        (cAntiAnn * cPartAnn) *ᵥ (N_pair4 *ᵥ v) - (2 : ℂ) • ((cAntiAnn * cPartAnn) *ᵥ v) := fun v => by
    rw [Matrix.mulVec_mulVec, hNca, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  funext n1 n2
  unfold H_E8_Pair
  rw [h1 n1 n2, h2 n1 n2]
  unfold N_tot_Spatial N_photon_Spatial N_ferm_Spatial
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hcd_v, hca_v]
  have hp_v : nPart4 *ᵥ (N_pair4 *ᵥ ψ n1 n2) = N_pair4 *ᵥ (nPart4 *ᵥ ψ n1 n2) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hNp]
  have ha_v : nAnti4 *ᵥ (N_pair4 *ᵥ ψ n1 n2) = N_pair4 *ᵥ (nAnti4 *ᵥ ψ n1 n2) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hNa]
  rw [hp_v, ha_v]
  ext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma H_E8_Pair_linear (idx : Fin 16) (k1 k2 p1 p2 : Grid12) (ω1 ω2 Ep Ea g_c : ℝ) :
    (∀ (c : ℂ) (ψ : SpatialE8PairState),
      H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (c • ψ) =
        c • H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ) ∧
    (∀ (ψ1 ψ2 : SpatialE8PairState),
      H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (ψ1 + ψ2) =
        H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ1 +
          H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ2) := by
  have ha12_sm : ∀ (c : ℂ) (φ : SpatialE8PairState) (n1 n2 : ℕ),
      aMode1 (aMode2 (c • φ)) n1 n2 = c • aMode1 (aMode2 φ) n1 n2 := fun c φ n1 n2 => by
    ext a; simp [aMode1, aMode2]; ring
  have ha12D_sm : ∀ (c : ℂ) (φ : SpatialE8PairState) (n1 n2 : ℕ),
      aMode1Dag (aMode2Dag (c • φ)) n1 n2 = c • aMode1Dag (aMode2Dag φ) n1 n2 := fun c φ n1 n2 => by
    cases n1 with
    | zero => simp [aMode1Dag]
    | succ _ =>
      cases n2 with
      | zero => simp [aMode1Dag, aMode2Dag]
      | succ _ => ext a; simp [aMode1Dag, aMode2Dag]; ring
  have ha12_ad : ∀ (φ1 φ2 : SpatialE8PairState) (n1 n2 : ℕ),
      aMode1 (aMode2 (φ1 + φ2)) n1 n2 = aMode1 (aMode2 φ1) n1 n2 + aMode1 (aMode2 φ2) n1 n2 :=
    fun φ1 φ2 n1 n2 => by ext a; simp [aMode1, aMode2]; ring
  have ha12D_ad : ∀ (φ1 φ2 : SpatialE8PairState) (n1 n2 : ℕ),
      aMode1Dag (aMode2Dag (φ1 + φ2)) n1 n2 =
        aMode1Dag (aMode2Dag φ1) n1 n2 + aMode1Dag (aMode2Dag φ2) n1 n2 := fun φ1 φ2 n1 n2 => by
    cases n1 with
    | zero => simp [aMode1Dag]
    | succ _ =>
      cases n2 with
      | zero => simp [aMode1Dag, aMode2Dag]
      | succ _ => ext a; simp [aMode1Dag, aMode2Dag]; ring
  refine ⟨fun c ψ => ?_, fun ψ1 ψ2 => ?_⟩
  · funext n1 n2
    unfold H_E8_Pair
    simp only [Pi.smul_apply, ha12_sm, ha12D_sm, Matrix.mulVec_smul, smul_add, smul_smul]
    ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · funext n1 n2
    unfold H_E8_Pair
    simp only [Pi.add_apply, ha12_ad, ha12D_ad, Matrix.mulVec_add, smul_add]
    ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma nPart4_nAnti4_basis :
    nPart4 *ᵥ e8Vac = 0 ∧ nAnti4 *ᵥ e8Vac = 0 ∧
    nPart4 *ᵥ e8Pair = e8Pair ∧ nAnti4 *ᵥ e8Pair = e8Pair := by
  rw [nPart4_eq, nAnti4_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e8Vac, mulVec_single4]; ext i; fin_cases i <;> simp [Matrix.diagonal_apply]
  · rw [e8Vac, mulVec_single4]; ext i; fin_cases i <;> simp [Matrix.diagonal_apply]
  · rw [e8Pair, mulVec_single4]
    ext i; fin_cases i <;> simp [e8Pair, Matrix.diagonal_apply, Pi.single_eq_same, Pi.single_eq_of_ne]
  · rw [e8Pair, mulVec_single4]
    ext i; fin_cases i <;> simp [e8Pair, Matrix.diagonal_apply, Pi.single_eq_same, Pi.single_eq_of_ne]

private lemma H_E8_Pair_basis_actions (idx : Fin 16) (k1 k2 p1 p2 : Grid12)
    (ω1 ω2 Ep Ea g_c : ℝ) :
    H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (ketSpatialPair 1 1 0) =
      ((ω1 + ω2 : ℝ) : ℂ) • ketSpatialPair 1 1 0 +
        (((g_c * emPairWeight idx : ℝ) : ℂ) * fccVertexNorm k1 k2 p1 p2) • ketSpatialPair 0 0 3 ∧
    H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (ketSpatialPair 0 0 3) =
      (((g_c * emPairWeight idx : ℝ) : ℂ) * star (fccVertexNorm k1 k2 p1 p2)) • ketSpatialPair 1 1 0 +
        ((Ep + Ea : ℝ) : ℂ) • ketSpatialPair 0 0 3 := by
  have hC := e8Pair_car_algebra
  have hcd0 : (cPartDag * cAntiDag) *ᵥ (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) =
      (Pi.single 3 (1 : ℂ) : Fin 4 → ℂ) := hC.2.2.2.2.2.2.2.2.1
  have hca3 : (cAntiAnn * cPartAnn) *ᵥ (Pi.single 3 (1 : ℂ) : Fin 4 → ℂ) =
      (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) := hC.2.2.2.2.2.2.2.2.2.1
  have hca0 : (cAntiAnn * cPartAnn) *ᵥ (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) = 0 :=
    hC.2.2.2.2.2.2.2.2.2.2.2.1
  have hN := nPart4_nAnti4_basis
  have hnp0 : nPart4 *ᵥ (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) = 0 := hN.1
  have hna0 : nAnti4 *ᵥ (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) = 0 := hN.2.1
  have hnp3 : nPart4 *ᵥ (Pi.single 3 (1 : ℂ) : Fin 4 → ℂ) = (Pi.single 3 (1 : ℂ) : Fin 4 → ℂ) := hN.2.2.1
  have hna3 : nAnti4 *ᵥ (Pi.single 3 (1 : ℂ) : Fin 4 → ℂ) = (Pi.single 3 (1 : ℂ) : Fin 4 → ℂ) := hN.2.2.2
  have ha12_2g : ∀ m1 m2 : ℕ,
      aMode1 (aMode2 (ketSpatialPair 1 1 0)) m1 m2 =
        if m1 = 0 ∧ m2 = 0 then (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) else 0 := fun m1 m2 => by
    unfold aMode1 aMode2 ketSpatialPair
    by_cases hm : m1 = 0 ∧ m2 = 0
    · rcases hm with ⟨rfl, rfl⟩; simp
    · have hne : ¬ (m1 + 1 = 1 ∧ m2 + 1 = 1) := by omega
      simp [hm, hne]
  have hd12_2g : ∀ m1 m2 : ℕ,
      (cAntiAnn * cPartAnn) *ᵥ aMode1Dag (aMode2Dag (ketSpatialPair 1 1 0)) m1 m2 = 0 := fun m1 m2 => by
    cases m1 with
    | zero => simp [aMode1Dag, Matrix.mulVec_zero]
    | succ j1 =>
      cases m2 with
      | zero => simp [aMode1Dag, aMode2Dag, Matrix.mulVec_zero]
      | succ j2 =>
        simp only [aMode1Dag, aMode2Dag, ketSpatialPair, Matrix.mulVec_smul]
        split_ifs
        · rw [hca0, smul_zero, smul_zero]
        · rw [Matrix.mulVec_zero, smul_zero, smul_zero]
  have ha12_ep : ∀ m1 m2 : ℕ,
      aMode1 (aMode2 (ketSpatialPair 0 0 3)) m1 m2 = 0 := fun m1 m2 => by
    simp [aMode1, aMode2, ketSpatialPair]
  have hd12_ep : ∀ m1 m2 : ℕ,
      aMode1Dag (aMode2Dag (ketSpatialPair 0 0 3)) m1 m2 =
        if m1 = 1 ∧ m2 = 1 then (Pi.single 3 (1 : ℂ) : Fin 4 → ℂ) else 0 := fun m1 m2 => by
    cases m1 with
    | zero => simp [aMode1Dag]
    | succ j1 =>
      cases m2 with
      | zero => simp [aMode1Dag, aMode2Dag]
      | succ j2 =>
        unfold aMode1Dag aMode2Dag ketSpatialPair
        by_cases hj : j1 = 0 ∧ j2 = 0
        · rcases hj with ⟨rfl, rfl⟩; simp
        · have hne : ¬ (j1 + 1 = 1 ∧ j2 + 1 = 1) := by omega
          simp [hj, hne]
  refine ⟨?_, ?_⟩
  · funext m1 m2 a
    unfold H_E8_Pair
    rw [ha12_2g m1 m2, hd12_2g m1 m2, smul_zero, add_zero]
    by_cases hm11 : m1 = 1 ∧ m2 = 1
    · rcases hm11 with ⟨rfl, rfl⟩
      simp [ketSpatialPair, hnp0, hna0]
    · by_cases hm00 : m1 = 0 ∧ m2 = 0
      · rcases hm00 with ⟨rfl, rfl⟩
        simp [ketSpatialPair, hcd0, mul_assoc]
      · simp [ketSpatialPair, hm11, hm00]
  · funext m1 m2 a
    unfold H_E8_Pair
    rw [ha12_ep m1 m2, hd12_ep m1 m2, Matrix.mulVec_zero, smul_zero, zero_add]
    by_cases hm00 : m1 = 0 ∧ m2 = 0
    · rcases hm00 with ⟨rfl, rfl⟩
      simp [ketSpatialPair, hnp3, hna3]
      ring
    · by_cases hm11 : m1 = 1 ∧ m2 = 1
      · rcases hm11 with ⟨rfl, rfl⟩
        simp [ketSpatialPair, hca3, mul_assoc]
      · simp [ketSpatialPair, hm00, hm11]

private lemma H_E8_Pair_offshell_vanishes (idx : Fin 16) (k1 k2 p1 p2 : Grid12)
    (ω1 ω2 Ep Ea g_c : ℝ) (hoff : ¬ isRecipFCC12 (k1 + k2 - p1 - p2)) :
    (∀ ψ : SpatialE8PairState,
      H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ =
        H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea 0 ψ) ∧
    H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (ketSpatialPair 1 1 0) =
      ((ω1 + ω2 : ℝ) : ℂ) • ketSpatialPair 1 1 0 ∧
    H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (ketSpatialPair 0 0 3) =
      ((Ep + Ea : ℝ) : ℂ) • ketSpatialPair 0 0 3 := by
  have hvn : fccVertexNorm k1 k2 p1 p2 = 0 :=
    ((fccVertexAmp_closed_form k1 k2 p1 p2).2.1 hoff).2
  have hb := H_E8_Pair_basis_actions idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c
  refine ⟨fun ψ => ?_, ?_, ?_⟩
  · funext n1 n2
    unfold H_E8_Pair
    simp [hvn]
  · rw [hb.1, hvn, mul_zero, zero_smul, add_zero]
  · rw [hb.2, hvn, star_zero, mul_zero, zero_smul, zero_add]

private lemma H_E8_Pair_spatialPairEmbed (idx : Fin 16) (k1 k2 p1 p2 : Grid12)
    (ω1 ω2 Ep Ea g_c : ℝ) (hmom : k1 + k2 = p1 + p2) (hres : ω1 + ω2 = Ep + Ea)
    (c : Fin 2 → ℂ) :
    H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (spatialPairEmbed c) =
      spatialPairEmbed (H_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) *ᵥ c) := by
  obtain ⟨hsm, had⟩ := H_E8_Pair_linear idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c
  obtain ⟨hb0, hb1⟩ := H_E8_Pair_basis_actions idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c
  have hvn : fccVertexNorm k1 k2 p1 p2 = 1 := (fccVertexAmp_eq_864_of_eq hmom).2
  have hE : ((ω1 + ω2 : ℝ) : ℂ) = (((ω1 + ω2) * ((0 + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  have hEp : ((Ep + Ea : ℝ) : ℂ) = (((ω1 + ω2) * ((0 + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [← hres]; push_cast; ring
  have hg : ((g_c * emPairWeight idx : ℝ) : ℂ) =
      (((g_c * emPairWeight idx) * Real.sqrt ((0 + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp
  unfold spatialPairEmbed
  rw [had, hsm, hsm, hb0, hb1, hvn, star_one, mul_one]
  funext n1 n2 a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, H_JC_block, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hE, hEp, hg]
  ring

private lemma spatialPairEmbed_charges_and_counts (idx : Fin 16) (c : Fin 2 → ℂ) :
    (∀ q : (Fin 8 → ℤ) → ℚ, (∀ r, q (-r) = -q r) →
      Q_E8_Spatial q idx (spatialPairEmbed c) = 0) ∧
    N_tot_Spatial (spatialPairEmbed c) = (2 : ℂ) • spatialPairEmbed c ∧
    N_ferm_Spatial (ketSpatialPair 1 1 0) = 0 ∧
    N_photon_Spatial (ketSpatialPair 1 1 0) = (2 : ℂ) • ketSpatialPair 1 1 0 ∧
    N_ferm_Spatial (ketSpatialPair 0 0 3) = (2 : ℂ) • ketSpatialPair 0 0 3 ∧
    N_photon_Spatial (ketSpatialPair 0 0 3) = 0 := by
  have hC := e8Pair_car_algebra
  have hN0 : N_pair4 *ᵥ (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) = 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hN3 : N_pair4 *ᵥ (Pi.single 3 (1 : ℂ) : Fin 4 → ℂ) =
      (2 : ℂ) • (Pi.single 3 (1 : ℂ) : Fin 4 → ℂ) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf11 : N_ferm_Spatial (ketSpatialPair 1 1 0) = 0 := by
    funext n1 n2; unfold N_ferm_Spatial ketSpatialPair
    split_ifs
    · exact hN0
    · exact Matrix.mulVec_zero _
  have hp11 : N_photon_Spatial (ketSpatialPair 1 1 0) = (2 : ℂ) • ketSpatialPair 1 1 0 := by
    funext n1 n2 a; unfold N_photon_Spatial ketSpatialPair
    by_cases h : n1 = 1 ∧ n2 = 1
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  have hf00 : N_ferm_Spatial (ketSpatialPair 0 0 3) = (2 : ℂ) • ketSpatialPair 0 0 3 := by
    funext n1 n2; unfold N_ferm_Spatial ketSpatialPair
    simp only [Pi.smul_apply]
    split_ifs
    · exact hN3
    · simp [Matrix.mulVec_zero]
  have hp00 : N_photon_Spatial (ketSpatialPair 0 0 3) = 0 := by
    funext n1 n2; unfold N_photon_Spatial ketSpatialPair
    by_cases h : n1 = 0 ∧ n2 = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  have hNtot_smul : ∀ (a : ℂ) (φ : SpatialE8PairState), N_tot_Spatial (a • φ) = a • N_tot_Spatial φ := by
    intro a φ; funext n1 n2
    unfold N_tot_Spatial N_photon_Spatial N_ferm_Spatial
    simp only [Pi.smul_apply, Matrix.mulVec_smul, smul_add]
    rw [smul_comm ((n1 + n2 : ℕ) : ℂ) a]
  have hNtot_add : ∀ (φ1 φ2 : SpatialE8PairState),
      N_tot_Spatial (φ1 + φ2) = N_tot_Spatial φ1 + N_tot_Spatial φ2 := by
    intro φ1 φ2; funext n1 n2
    unfold N_tot_Spatial N_photon_Spatial N_ferm_Spatial
    simp only [Pi.add_apply, Matrix.mulVec_add, smul_add]
    abel
  have hNtot_11 : N_tot_Spatial (ketSpatialPair 1 1 0) = (2 : ℂ) • ketSpatialPair 1 1 0 := by
    funext n1 n2
    change N_photon_Spatial (ketSpatialPair 1 1 0) n1 n2 + N_ferm_Spatial (ketSpatialPair 1 1 0) n1 n2 = _
    rw [hp11, hf11]; simp
  have hNtot_00 : N_tot_Spatial (ketSpatialPair 0 0 3) = (2 : ℂ) • ketSpatialPair 0 0 3 := by
    funext n1 n2
    change N_photon_Spatial (ketSpatialPair 0 0 3) n1 n2 + N_ferm_Spatial (ketSpatialPair 0 0 3) n1 n2 = _
    rw [hp00, hf00]; simp
  refine ⟨fun q hq => ?_, ?_, hf11, hp11, hf00, hp00⟩
  · have hQ := Q_E8_Fock_properties q hq idx
    have hQ0 : Q_E8_Fock q idx *ᵥ (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ) = 0 := hQ.2.1
    have hQ3 : Q_E8_Fock q idx *ᵥ (Pi.single 3 (1 : ℂ) : Fin 4 → ℂ) = 0 := hQ.2.2.1
    funext n1 n2
    unfold Q_E8_Spatial spatialPairEmbed ketSpatialPair
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul]
    by_cases h11 : n1 = 1 ∧ n2 = 1
    · rcases h11 with ⟨rfl, rfl⟩
      simp [hQ0]
    · by_cases h00 : n1 = 0 ∧ n2 = 0
      · rcases h00 with ⟨rfl, rfl⟩
        simp [hQ3]
      · simp [h11, h00]
  · unfold spatialPairEmbed
    rw [hNtot_add, hNtot_smul, hNtot_smul, hNtot_11, hNtot_00]
    funext n1 n2 a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma spatialPairTimeState_ode_and_rabi (idx : Fin 16) (k1 k2 p1 p2 : Grid12)
    (ω1 ω2 Ep Ea g_c t : ℝ) (hmom : k1 + k2 = p1 + p2) (hres : ω1 + ω2 = Ep + Ea) :
    (∀ n1 n2 : ℕ, ∀ a : Fin 4,
      HasDerivAt (fun s => spatialPairTimeState idx (ω1 + ω2) g_c s n1 n2 a)
        ((-Complex.I) * H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c
          (spatialPairTimeState idx (ω1 + ω2) g_c t) n1 n2 a) t) ∧
    spatialPairTimeState idx (ω1 + ω2) g_c 0 = ketSpatialPair 1 1 0 ∧
    Q_E8_Spatial qEM idx (spatialPairTimeState idx (ω1 + ω2) g_c t) = 0 ∧
    Q_E8_Spatial qT3L idx (spatialPairTimeState idx (ω1 + ω2) g_c t) = 0 ∧
    Q_E8_Spatial qY idx (spatialPairTimeState idx (ω1 + ω2) g_c t) = 0 ∧
    Q_E8_Spatial qBL idx (spatialPairTimeState idx (ω1 + ω2) g_c t) = 0 ∧
    N_tot_Spatial (spatialPairTimeState idx (ω1 + ω2) g_c t) =
      (2 : ℂ) • spatialPairTimeState idx (ω1 + ω2) g_c t := by
  have hJC := SinglePhoton_Absorption_Emission_JaynesCummings.2.2.1 0 (ω1 + ω2) (g_c * emPairWeight idx) t 0 0
  have hd_mat := hJC.2.2.2.2.2.1
  have hU0 := hJC.2.2.2.1
  have hCC := spatialPairEmbed_charges_and_counts idx (U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) t *ᵥ ![1, 0])
  refine ⟨fun n1 n2 a => ?_, ?_, hCC.1 qEM qEM_neg, hCC.1 qT3L qT3L_neg,
    hCC.1 qY qY_neg, hCC.1 qBL qBL_neg, hCC.2.1⟩
  · have hd0 : HasDerivAt (fun s => U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) s 0 0)
        (((-Complex.I) • (H_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) *
          U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) t)) 0 0) t :=
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hd_mat 0) 0
    have hd1 : HasDerivAt (fun s => U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) s 1 0)
        (((-Complex.I) • (H_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) *
          U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) t)) 1 0) t :=
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hd_mat 1) 0
    have hfun : (fun s => spatialPairTimeState idx (ω1 + ω2) g_c s n1 n2 a) =
        fun s => U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) s 0 0 * ketSpatialPair 1 1 0 n1 n2 a +
          U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) s 1 0 * ketSpatialPair 0 0 3 n1 n2 a := by
      funext s
      simp only [spatialPairTimeState, spatialPairEmbed, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero]
    rw [hfun]
    have hsum := (hd0.mul_const (ketSpatialPair 1 1 0 n1 n2 a)).add
      (hd1.mul_const (ketSpatialPair 0 0 3 n1 n2 a))
    refine hsum.congr_deriv ?_
    have hemp := H_E8_Pair_spatialPairEmbed idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c hmom hres
      (U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) t *ᵥ ![1, 0])
    rw [show spatialPairTimeState idx (ω1 + ω2) g_c t =
      spatialPairEmbed (U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) t *ᵥ ![1, 0]) from rfl, hemp]
    simp only [spatialPairEmbed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    ring
  · unfold spatialPairTimeState spatialPairEmbed
    rw [hU0, Matrix.one_mulVec]
    simp

private lemma emPairWeight_electron_and_nu :
    emPairWeight idx_e_copy1 = 1 ∧ emPairWeight 0 = 0 := by
  refine ⟨?_, ?_⟩
  · unfold emPairWeight
    rw [electron_copy1_witness.2.2.1]
    norm_num
  · unfold emPairWeight
    rw [nuRc_copy1_qEM_zero]
    norm_num

private lemma electron_pair_conversion_100pct (ω1 ω2 g_c : ℝ) (hg : 0 < g_c) :
    let t_pair := Real.pi / (2 * g_c)
    let ψ_pair := spatialPairTimeState idx_e_copy1 (ω1 + ω2) g_c t_pair
    ‖(U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx_e_copy1) t_pair *ᵥ ![1, 0]) 1‖ ^ 2 = 1 ∧
    ‖(U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx_e_copy1) t_pair *ᵥ ![1, 0]) 0‖ ^ 2 = 0 ∧
    N_ferm_Spatial ψ_pair = (2 : ℂ) • ψ_pair ∧
    N_photon_Spatial ψ_pair = 0 ∧
    Q_E8_Spatial qEM idx_e_copy1 ψ_pair = 0 ∧
    Q_E8_Spatial qBL idx_e_copy1 ψ_pair = 0 ∧
    (∀ t : ℝ, ‖(U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight 0) t *ᵥ ![1, 0]) 1‖ ^ 2 = 0) := by
  intro t_pair ψ_pair
  have hw := emPairWeight_electron_and_nu
  have hge : g_c * emPairWeight idx_e_copy1 = g_c := by rw [hw.1, mul_one]
  have hJC := SinglePhoton_Absorption_Emission_JaynesCummings.2.2.2 0 (ω1 + ω2) g_c t_pair
  have habs := hJC.2.2.1 hg
  have harg : Real.pi / (2 * (g_c * Real.sqrt ((0 + 1 : ℕ) : ℝ))) = t_pair := by
    dsimp only [t_pair]; simp
  rw [harg] at habs
  have h1 : ‖(U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx_e_copy1) t_pair *ᵥ ![1, 0]) 1‖ ^ 2 = 1 := by
    rw [hge]; exact habs.1
  have h0 : ‖(U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx_e_copy1) t_pair *ᵥ ![1, 0]) 0‖ ^ 2 = 0 := by
    rw [hge]; exact habs.2
  set v : Fin 2 → ℂ := U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx_e_copy1) t_pair *ᵥ ![1, 0]
  have hv0 : v 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hpsi_eq : ψ_pair = v 1 • ketSpatialPair 0 0 3 := by
    dsimp only [ψ_pair]
    unfold spatialPairTimeState spatialPairEmbed
    change v 0 • ketSpatialPair 1 1 0 + v 1 • ketSpatialPair 0 0 3 = v 1 • ketSpatialPair 0 0 3
    rw [hv0, zero_smul, zero_add]
  have hCC := spatialPairEmbed_charges_and_counts idx_e_copy1 v
  have hNf : N_ferm_Spatial ψ_pair = (2 : ℂ) • ψ_pair := by
    rw [hpsi_eq]
    funext n1 n2
    unfold N_ferm_Spatial
    simp only [Pi.smul_apply]
    rw [Matrix.mulVec_smul]
    have h3 := congrFun (congrFun hCC.2.2.2.2.1 n1) n2
    unfold N_ferm_Spatial at h3
    simp only [Pi.smul_apply] at h3
    rw [h3]
    simp only [smul_smul]
    rw [mul_comm]
  have hNp : N_photon_Spatial ψ_pair = 0 := by
    rw [hpsi_eq]
    funext n1 n2
    unfold N_photon_Spatial
    have h3 := congrFun (congrFun hCC.2.2.2.2.2 n1) n2
    unfold N_photon_Spatial at h3
    simp only [Pi.smul_apply, Pi.zero_apply] at h3 ⊢
    rw [smul_comm, h3, smul_zero]
  have hnu : ∀ t : ℝ, ‖(U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight 0) t *ᵥ ![1, 0]) 1‖ ^ 2 = 0 := by
    intro t
    have hgn : g_c * emPairWeight 0 = 0 := by rw [hw.2, mul_zero]
    rw [hgn]
    have hJC0 := (SinglePhoton_Absorption_Emission_JaynesCummings.2.2.2 0 (ω1 + ω2) 0 t).1
    rw [hJC0]
    simp
  exact ⟨h1, h0, hNf, hNp, hCC.1 qEM qEM_neg, hCC.1 qBL qBL_neg, hnu⟩

private lemma mandelstam_sum_general (k1 k2 p1 p2 : Fin 4 → ℝ) (hcons : k1 + k2 = p1 + p2) :
    mandelstamS k1 k2 + mandelstamT k1 p1 + mandelstamU k1 p2 =
      -minkQuad k1 - minkQuad k2 - minkQuad p1 - minkQuad p2 := by
  have hc : ∀ i : Fin 4, p2 i = k1 i + k2 i - p1 i := fun i => by
    have h := congrFun hcons i
    simp only [Pi.add_apply] at h
    linarith
  unfold mandelstamS mandelstamT mandelstamU
  simp only [minkQuad_eq', Pi.add_apply, Pi.sub_apply, hc 0, hc 1, hc 2, hc 3]
  ring

private lemma breit_wheeler_mandelstam_kinematics :
    (∀ (m : ℝ) (k1 k2 p1 p2 : Fin 4 → ℝ),
      k1 + k2 = p1 + p2 →
      minkQuad k1 = 0 → minkQuad k2 = 0 →
      minkQuad p1 = -(m ^ 2) → minkQuad p2 = -(m ^ 2) →
      mandelstamS k1 k2 + mandelstamT k1 p1 + mandelstamU k1 p2 = 2 * m ^ 2 ∧
      ∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ * eta4 * M = eta4 →
        mandelstamS (M *ᵥ k1) (M *ᵥ k2) = mandelstamS k1 k2 ∧
        mandelstamT (M *ᵥ k1) (M *ᵥ p1) = mandelstamT k1 p1 ∧
        mandelstamU (M *ᵥ k1) (M *ᵥ p2) = mandelstamU k1 p2) ∧
    (∀ (m ω θ : ℝ), 0 < m → m ≤ ω →
      let s := mandelstamS (bwK1 ω) (bwK2 ω)
      let t := mandelstamT (bwK1 ω) (bwP1 ω m θ)
      let u := mandelstamU (bwK1 ω) (bwP2 ω m θ)
      let β := betaPair ω m
      minkQuad (bwK1 ω) = 0 ∧ minkQuad (bwK2 ω) = 0 ∧
      minkQuad (bwP1 ω m θ) = -(m ^ 2) ∧ minkQuad (bwP2 ω m θ) = -(m ^ 2) ∧
      bwK1 ω + bwK2 ω = bwP1 ω m θ + bwP2 ω m θ ∧
      s = 4 * ω ^ 2 ∧ 4 * m ^ 2 ≤ s ∧
      0 ≤ β ∧ β < 1 ∧ Real.sqrt (ω ^ 2 - m ^ 2) = ω * β ∧
      t = -(s / 2) * (1 - β * Real.cos θ) + m ^ 2 ∧
      u = -(s / 2) * (1 + β * Real.cos θ) + m ^ 2 ∧
      s + t + u = 2 * m ^ 2 ∧
      -(s / 2) * (1 + β) + m ^ 2 ≤ t ∧
      t ≤ -(s / 2) * (1 - β) + m ^ 2 ∧
      -(s / 2) * (1 - β) + m ^ 2 < 0) := by
  have hLor := Lorentz31D_SO13_Group_SharedLightCone_And_VelocityAddition.2.2.1.1
  refine ⟨fun m k1 k2 p1 p2 hcons hk1 hk2 hp1 hp2 => ⟨?_, fun M hM => ⟨?_, ?_, ?_⟩⟩,
    fun m ω θ hm hmω => ?_⟩
  · rw [mandelstam_sum_general k1 k2 p1 p2 hcons, hk1, hk2, hp1, hp2]; ring
  · unfold mandelstamS; rw [← Matrix.mulVec_add, hLor M hM]
  · unfold mandelstamT; rw [← Matrix.mulVec_sub, hLor M hM]
  · unfold mandelstamU; rw [← Matrix.mulVec_sub, hLor M hM]
  · intro s t u β
    have hω : 0 < ω := lt_of_lt_of_le hm hmω
    have hdiff_nn : 0 ≤ ω ^ 2 - m ^ 2 := by nlinarith
    have hp2 : Real.sqrt (ω ^ 2 - m ^ 2) ^ 2 = ω ^ 2 - m ^ 2 := Real.sq_sqrt hdiff_nn
    have hfrac_le : m ^ 2 / ω ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hω)).mpr (by nlinarith)
    have hfrac_pos : 0 < m ^ 2 / ω ^ 2 := div_pos (sq_pos_of_pos hm) (sq_pos_of_pos hω)
    have h1sub_nn : 0 ≤ 1 - m ^ 2 / ω ^ 2 := by linarith
    have h1sub_lt : 1 - m ^ 2 / ω ^ 2 < 1 := by linarith
    have hβ_nn : 0 ≤ β := Real.sqrt_nonneg _
    have hβ_lt : β < 1 := by
      have hlt : Real.sqrt (1 - m ^ 2 / ω ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1sub_nn h1sub_lt
      rwa [Real.sqrt_one] at hlt
    have hβ_sq : β ^ 2 = 1 - m ^ 2 / ω ^ 2 := Real.sq_sqrt h1sub_nn
    have hp_eq : Real.sqrt (ω ^ 2 - m ^ 2) = ω * β := by
      have hfac : ω ^ 2 - m ^ 2 = ω ^ 2 * (1 - m ^ 2 / ω ^ 2) := by
        field_simp [hω.ne']
      rw [hfac, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω.le]
      rfl
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hk1 : minkQuad (bwK1 ω) = 0 := by rw [minkQuad_eq']; simp [bwK1]
    have hk2 : minkQuad (bwK2 ω) = 0 := by rw [minkQuad_eq']; simp [bwK2]
    have hqp1 : minkQuad (bwP1 ω m θ) = -(m ^ 2) := by
      rw [minkQuad_eq']; simp only [bwP1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      have hid : -(ω ^ 2) + (Real.sqrt (ω ^ 2 - m ^ 2) * Real.cos θ) ^ 2 +
          (Real.sqrt (ω ^ 2 - m ^ 2) * Real.sin θ) ^ 2 + 0 ^ 2 =
          -(ω ^ 2) + Real.sqrt (ω ^ 2 - m ^ 2) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      rw [hid, hp2, hcs]; ring
    have hqp2 : minkQuad (bwP2 ω m θ) = -(m ^ 2) := by
      rw [minkQuad_eq']; simp only [bwP2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      have hid : -(ω ^ 2) + (-(Real.sqrt (ω ^ 2 - m ^ 2) * Real.cos θ)) ^ 2 +
          (-(Real.sqrt (ω ^ 2 - m ^ 2) * Real.sin θ)) ^ 2 + 0 ^ 2 =
          -(ω ^ 2) + Real.sqrt (ω ^ 2 - m ^ 2) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      rw [hid, hp2, hcs]; ring
    have hcons : bwK1 ω + bwK2 ω = bwP1 ω m θ + bwP2 ω m θ := by
      ext i; fin_cases i <;> simp [bwK1, bwK2, bwP1, bwP2] <;> ring
    have hs_eq : s = 4 * ω ^ 2 := by
      dsimp only [s, mandelstamS]; rw [minkQuad_eq']; simp [bwK1, bwK2]; ring
    have hs_ge : 4 * m ^ 2 ≤ s := by rw [hs_eq]; nlinarith
    have ht_eq : t = -(s / 2) * (1 - β * Real.cos θ) + m ^ 2 := by
      dsimp only [t, mandelstamT]; rw [minkQuad_eq', hs_eq]
      simp only [Pi.sub_apply, bwK1, bwP1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      have hid : -(-(ω - ω) ^ 2 + (ω - Real.sqrt (ω ^ 2 - m ^ 2) * Real.cos θ) ^ 2 +
          (0 - Real.sqrt (ω ^ 2 - m ^ 2) * Real.sin θ) ^ 2 + (0 - 0) ^ 2) =
          -(ω ^ 2 - 2 * ω * Real.sqrt (ω ^ 2 - m ^ 2) * Real.cos θ +
            Real.sqrt (ω ^ 2 - m ^ 2) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
      rw [hid, hp2, hp_eq, hcs]; ring
    have hu_eq : u = -(s / 2) * (1 + β * Real.cos θ) + m ^ 2 := by
      dsimp only [u, mandelstamU]; rw [minkQuad_eq', hs_eq]
      simp only [Pi.sub_apply, bwK1, bwP2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      have hid : -(-(ω - ω) ^ 2 + (ω - -(Real.sqrt (ω ^ 2 - m ^ 2) * Real.cos θ)) ^ 2 +
          (0 - -(Real.sqrt (ω ^ 2 - m ^ 2) * Real.sin θ)) ^ 2 + (0 - 0) ^ 2) =
          -(ω ^ 2 + 2 * ω * Real.sqrt (ω ^ 2 - m ^ 2) * Real.cos θ +
            Real.sqrt (ω ^ 2 - m ^ 2) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
      rw [hid, hp2, hp_eq, hcs]; ring
    have hstu : s + t + u = 2 * m ^ 2 := by rw [ht_eq, hu_eq]; ring
    have hcos := abs_le.mp (Real.abs_cos_le_one θ)
    have hβcos_le : β * Real.cos θ ≤ β := by
      simpa using mul_le_mul_of_nonneg_left hcos.2 hβ_nn
    have hβcos_ge : -β ≤ β * Real.cos θ := by
      simpa using mul_le_mul_of_nonneg_left hcos.1 hβ_nn
    have h2ω2_nn : 0 ≤ 2 * ω ^ 2 := by positivity
    have ht_lo : -(s / 2) * (1 + β) + m ^ 2 ≤ t := by
      rw [ht_eq, hs_eq]
      have hmul : 2 * ω ^ 2 * (-β) ≤ 2 * ω ^ 2 * (β * Real.cos θ) :=
        mul_le_mul_of_nonneg_left hβcos_ge h2ω2_nn
      have h1 : -(4 * ω ^ 2 / 2) * (1 + β) + m ^ 2 = -2 * ω ^ 2 + 2 * ω ^ 2 * (-β) + m ^ 2 := by ring
      have h2 : -(4 * ω ^ 2 / 2) * (1 - β * Real.cos θ) + m ^ 2 =
          -2 * ω ^ 2 + 2 * ω ^ 2 * (β * Real.cos θ) + m ^ 2 := by ring
      linarith
    have ht_hi : t ≤ -(s / 2) * (1 - β) + m ^ 2 := by
      rw [ht_eq, hs_eq]
      have hmul : 2 * ω ^ 2 * (β * Real.cos θ) ≤ 2 * ω ^ 2 * β :=
        mul_le_mul_of_nonneg_left hβcos_le h2ω2_nn
      have h1 : -(4 * ω ^ 2 / 2) * (1 - β * Real.cos θ) + m ^ 2 =
          -2 * ω ^ 2 + 2 * ω ^ 2 * (β * Real.cos θ) + m ^ 2 := by ring
      have h2 : -(4 * ω ^ 2 / 2) * (1 - β) + m ^ 2 = -2 * ω ^ 2 + 2 * ω ^ 2 * β + m ^ 2 := by ring
      linarith
    have ht_neg : -(s / 2) * (1 - β) + m ^ 2 < 0 := by
      rw [hs_eq]
      have hsq_b : (2 * ω ^ 2 * β) ^ 2 = 4 * ω ^ 4 - 4 * ω ^ 2 * m ^ 2 := by
        calc (2 * ω ^ 2 * β) ^ 2 = 4 * ω ^ 4 * β ^ 2 := by ring
          _ = 4 * ω ^ 4 * (1 - m ^ 2 / ω ^ 2) := by rw [hβ_sq]
          _ = 4 * ω ^ 4 - 4 * ω ^ 2 * m ^ 2 := by field_simp [hω.ne']
      have hdiff4 : (2 * ω ^ 2 - m ^ 2) ^ 2 - (2 * ω ^ 2 * β) ^ 2 = m ^ 4 := by
        rw [hsq_b]; ring
      have hm4 : 0 < m ^ 4 := by positivity
      have hpos1 : 0 < 2 * ω ^ 2 - m ^ 2 := by nlinarith
      have hnn2 : 0 ≤ 2 * ω ^ 2 * β := by positivity
      have hlt2 : 2 * ω ^ 2 * β < 2 * ω ^ 2 - m ^ 2 := by nlinarith
      have hexp : -(4 * ω ^ 2 / 2) * (1 - β) + m ^ 2 = 2 * ω ^ 2 * β - (2 * ω ^ 2 - m ^ 2) := by ring
      linarith
    exact ⟨hk1, hk2, hqp1, hqp2, hcons, hs_eq, hs_ge, hβ_nn, hβ_lt, hp_eq,
      ht_eq, hu_eq, hstu, ht_lo, ht_hi, ht_neg⟩

/-- **Upgraded Headline Theorem (`PairCreation_E8AntiparticleFock_FCC12SpatialVertex_And_BreitWheelerKinematics`, `CRY-153` / `MAT-082`, `shape, not a result`):**
Closes BOTH Audit BQ blockers (`BO §3B.9` and `BO §3B.10`) on the clean crystal:
1. **Pillar 1 (`E_8` `r + (-r)` particle-antiparticle CAR Fock algebra):** For EVERY `idx : Fin 16`
   in `EdgeAxes.copy1` paired with `-copy1Root idx ∈ -copy1`, `E8PairFock` carries exact `2`-mode
   fermionic CAR with Pauli exclusion (`cPartDag^2 = cAntiDag^2 = 0`), exact `E_8` SM Cartan
   charge operators `Q_E8_Fock q idx` (`q ∈ {qEM, qT3L, qY, qBL}`) annihilating `|vac>` and `|r, -r>`,
   charge conjugation `C_pair4 * Q * C_pair4 = -Q`, exact `[V_pair4, Q_E8_Fock q idx] = 0` while
   `[N_pair4, V_pair4] ≠ 0`, and the explicit `E_8` electron-positron `e^- e^+` witness
   `idx_e_copy1 = 14` (`Q_EM = diag(0, -1, +1, 0)`, `B - L = diag(0, -1, +1, 0)`).
2. **Pillar 2 (Spatial `FCC12` pair-of-`χ` momentum-conserving vertex):** `fccVertexAmp` summed
   over all `864` `FCC12` sites is proved in `O(1)` via translation invariance to equal `864` iff
   `k1 + k2 - p1 - p2 ∈ {(0, 0, 0), (6, 6, 6)}` (`BCC*`) and `0` otherwise, with counter-propagating
   modes `kPlusX ≠ kMinusX` (`amp = 864`) and strict spatial `1 -> 2` vacuum no-go
   (`fccVertexAmp kPlusX 0 0 0 = 0`).
3. **Pillar 3 (Coupled `2 -> 2` distinct-spatial-mode `E_8` Hamiltonian & Breit-Wheeler Mandelstam kinematics):**
   Distinct spatial photon modes (`aMode1, aMode2` with exact CCR) coupled to `E8PairFock` weighted
   by `emPairWeight idx = Q_EM(r)^2` and `fccVertexNorm` conserve all `4` `E_8` SM charges and
   `N_tot = N_photon + N_ferm`, vanish identically off-shell, and drive unitary resonant `100%`
   `2 gamma <-> e^- e^+` conversion (`N_ferm : 0 -> 2`, `N_photon : 2 -> 0`, zero tree-level
   coupling for neutral `ν_R^c`), paired with exact `2 -> 2` relativistic Breit-Wheeler Mandelstam
   kinematics (`s + t + u = 2 m^2`, `SO^+(1, 3)` invariance, `s = 4 ω^2 >= 4 m^2`, `0 <= β_pair < 1`,
   exact physical `t`-channel range, and strict spacelike negativity `t < 0`). -/
theorem PairCreation_E8AntiparticleFock_FCC12SpatialVertex_And_BreitWheelerKinematics :
    ((cPartDagᴴ = cPartAnn ∧ cAntiDagᴴ = cAntiAnn ∧
        cPartAnn * cPartDag + cPartDag * cPartAnn = 1 ∧
        cAntiAnn * cAntiDag + cAntiDag * cAntiAnn = 1 ∧
        cPartDag * cAntiDag + cAntiDag * cPartDag = 0 ∧
        cPartAnn * cAntiDag + cAntiDag * cPartAnn = 0 ∧
        cPartDag ^ 2 = 0 ∧ cAntiDag ^ 2 = 0 ∧
        (cPartDag * cAntiDag) *ᵥ e8Vac = e8Pair ∧
        (cAntiAnn * cPartAnn) *ᵥ e8Pair = e8Vac ∧
        N_pair4 *ᵥ e8Vac = 0 ∧ N_pair4 *ᵥ e8Pair = (2 : ℂ) • e8Pair ∧
        V_pair4ᴴ = V_pair4 ∧ N_pair4 * V_pair4 - V_pair4 * N_pair4 ≠ 0 ∧
        C_pair4 ^ 2 = 1 ∧ C_pair4ᴴ = C_pair4 ∧
        C_pair4 *ᵥ e8Part = e8Anti ∧ C_pair4 *ᵥ e8Anti = e8Part) ∧
      (∀ idx : Fin 16,
        copy1Root idx ∈ EdgeAxes.copy1 ∧ copy1Root idx ∈ e8Roots ∧
        -(copy1Root idx) ∈ e8Roots ∧ -(copy1Root idx) ∉ EdgeAxes.copy1 ∧
        (∀ q ∈ ([qEM, qT3L, qY, qBL] : List ((Fin 8 → ℤ) → ℚ)),
          (Q_E8_Fock q idx)ᴴ = Q_E8_Fock q idx ∧
          Q_E8_Fock q idx *ᵥ e8Vac = 0 ∧
          Q_E8_Fock q idx *ᵥ e8Pair = 0 ∧
          C_pair4 * Q_E8_Fock q idx * C_pair4 = -Q_E8_Fock q idx ∧
          V_pair4 * Q_E8_Fock q idx - Q_E8_Fock q idx * V_pair4 = 0)) ∧
      (qT3L (copy1Root idx_e_copy1) = -1 / 2 ∧
        qY (copy1Root idx_e_copy1) = -1 / 2 ∧
        qEM (copy1Root idx_e_copy1) = -1 ∧ qEM (-(copy1Root idx_e_copy1)) = 1 ∧
        qBL (copy1Root idx_e_copy1) = -1 ∧ qBL (-(copy1Root idx_e_copy1)) = 1 ∧
        Q_E8_Fock qEM idx_e_copy1 = Matrix.diagonal ![0, (-1 : ℂ), 1, 0] ∧
        Q_E8_Fock qBL idx_e_copy1 = Matrix.diagonal ![0, (-1 : ℂ), 1, 0])) ∧
    ((Fintype.card FCC12 = 864) ∧
      (∀ k1 k2 p1 p2 : Grid12,
        (∀ s : FCC12, fccPlaneWave (k1 + k2 - p1 - p2) s * fccVertexAmp k1 k2 p1 p2 =
          fccVertexAmp k1 k2 p1 p2) ∧
        (k1 + k2 = p1 + p2 → fccVertexAmp k1 k2 p1 p2 = 864 ∧ fccVertexNorm k1 k2 p1 p2 = 1) ∧
        (isRecipFCC12 (k1 + k2 - p1 - p2) →
          fccVertexAmp k1 k2 p1 p2 = 864 ∧ fccVertexNorm k1 k2 p1 p2 = 1) ∧
        (¬ isRecipFCC12 (k1 + k2 - p1 - p2) →
          fccVertexAmp k1 k2 p1 p2 = 0 ∧ fccVertexNorm k1 k2 p1 p2 = 0) ∧
        ((∃ s : FCC12, fccPlaneWave (k1 + k2 - p1 - p2) s ≠ 1) →
          fccVertexAmp k1 k2 p1 p2 = 0)) ∧
      (kPlusX ≠ kMinusX ∧ kPlusX + kMinusX = 0 ∧
        fccVertexAmp kPlusX kMinusX 0 0 = 864 ∧
        fccVertexAmp kPlusX kMinusX kPlusX kMinusX = 864 ∧
        fccPlaneWave kPlusX (fccShiftVec 0) ≠ 1 ∧
        fccVertexAmp kPlusX 0 0 0 = 0)) ∧
    ((∀ ψ : SpatialE8PairState,
        aMode1 (aMode1Dag ψ) - aMode1Dag (aMode1 ψ) = ψ ∧
        aMode2 (aMode2Dag ψ) - aMode2Dag (aMode2 ψ) = ψ ∧
        aMode1 (aMode2Dag ψ) - aMode2Dag (aMode1 ψ) = 0 ∧
        aMode2 (aMode1Dag ψ) - aMode1Dag (aMode2 ψ) = 0) ∧
      (∀ (idx : Fin 16) (k1 k2 p1 p2 : Grid12) (ω1 ω2 Ep Ea g_c : ℝ) (ψ : SpatialE8PairState),
        H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (Q_E8_Spatial qEM idx ψ) =
          Q_E8_Spatial qEM idx (H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ) ∧
        H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (Q_E8_Spatial qT3L idx ψ) =
          Q_E8_Spatial qT3L idx (H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ) ∧
        H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (Q_E8_Spatial qY idx ψ) =
          Q_E8_Spatial qY idx (H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ) ∧
        H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (Q_E8_Spatial qBL idx ψ) =
          Q_E8_Spatial qBL idx (H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ) ∧
        H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (N_tot_Spatial ψ) =
          N_tot_Spatial (H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ)) ∧
      (∀ (idx : Fin 16) (k1 k2 p1 p2 : Grid12) (ω1 ω2 Ep Ea g_c : ℝ),
        ¬ isRecipFCC12 (k1 + k2 - p1 - p2) →
        (∀ ψ : SpatialE8PairState,
          H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ =
            H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea 0 ψ) ∧
        H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (ketSpatialPair 1 1 0) =
          ((ω1 + ω2 : ℝ) : ℂ) • ketSpatialPair 1 1 0) ∧
      (∀ (idx : Fin 16) (k1 k2 p1 p2 : Grid12) (ω1 ω2 Ep Ea g_c t : ℝ),
        k1 + k2 = p1 + p2 → ω1 + ω2 = Ep + Ea →
        (∀ c : Fin 2 → ℂ,
          H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c (spatialPairEmbed c) =
            spatialPairEmbed (H_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx) *ᵥ c)) ∧
        (∀ n1 n2 : ℕ, ∀ a : Fin 4,
          HasDerivAt (fun s => spatialPairTimeState idx (ω1 + ω2) g_c s n1 n2 a)
            ((-Complex.I) * H_E8_Pair idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c
              (spatialPairTimeState idx (ω1 + ω2) g_c t) n1 n2 a) t) ∧
        spatialPairTimeState idx (ω1 + ω2) g_c 0 = ketSpatialPair 1 1 0 ∧
        Q_E8_Spatial qEM idx (spatialPairTimeState idx (ω1 + ω2) g_c t) = 0 ∧
        Q_E8_Spatial qT3L idx (spatialPairTimeState idx (ω1 + ω2) g_c t) = 0 ∧
        Q_E8_Spatial qY idx (spatialPairTimeState idx (ω1 + ω2) g_c t) = 0 ∧
        Q_E8_Spatial qBL idx (spatialPairTimeState idx (ω1 + ω2) g_c t) = 0 ∧
        N_tot_Spatial (spatialPairTimeState idx (ω1 + ω2) g_c t) =
          (2 : ℂ) • spatialPairTimeState idx (ω1 + ω2) g_c t) ∧
      (∀ (ω1 ω2 g_c : ℝ), 0 < g_c →
        let t_pair := Real.pi / (2 * g_c)
        let ψ_pair := spatialPairTimeState idx_e_copy1 (ω1 + ω2) g_c t_pair
        ‖(U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx_e_copy1) t_pair *ᵥ ![1, 0]) 1‖ ^ 2 = 1 ∧
        ‖(U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight idx_e_copy1) t_pair *ᵥ ![1, 0]) 0‖ ^ 2 = 0 ∧
        N_ferm_Spatial ψ_pair = (2 : ℂ) • ψ_pair ∧
        N_photon_Spatial ψ_pair = 0 ∧
        Q_E8_Spatial qEM idx_e_copy1 ψ_pair = 0 ∧
        Q_E8_Spatial qBL idx_e_copy1 ψ_pair = 0 ∧
        (∀ t : ℝ, ‖(U_JC_block 0 (ω1 + ω2) (g_c * emPairWeight 0) t *ᵥ ![1, 0]) 1‖ ^ 2 = 0))) ∧
    ((∀ (m : ℝ) (k1 k2 p1 p2 : Fin 4 → ℝ),
        k1 + k2 = p1 + p2 →
        minkQuad k1 = 0 → minkQuad k2 = 0 →
        minkQuad p1 = -(m ^ 2) → minkQuad p2 = -(m ^ 2) →
        mandelstamS k1 k2 + mandelstamT k1 p1 + mandelstamU k1 p2 = 2 * m ^ 2 ∧
        ∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ * eta4 * M = eta4 →
          mandelstamS (M *ᵥ k1) (M *ᵥ k2) = mandelstamS k1 k2 ∧
          mandelstamT (M *ᵥ k1) (M *ᵥ p1) = mandelstamT k1 p1 ∧
          mandelstamU (M *ᵥ k1) (M *ᵥ p2) = mandelstamU k1 p2) ∧
      (∀ (m ω θ : ℝ), 0 < m → m ≤ ω →
        let s := mandelstamS (bwK1 ω) (bwK2 ω)
        let t := mandelstamT (bwK1 ω) (bwP1 ω m θ)
        let u := mandelstamU (bwK1 ω) (bwP2 ω m θ)
        let β := betaPair ω m
        minkQuad (bwK1 ω) = 0 ∧ minkQuad (bwK2 ω) = 0 ∧
        minkQuad (bwP1 ω m θ) = -(m ^ 2) ∧ minkQuad (bwP2 ω m θ) = -(m ^ 2) ∧
        bwK1 ω + bwK2 ω = bwP1 ω m θ + bwP2 ω m θ ∧
        s = 4 * ω ^ 2 ∧ 4 * m ^ 2 ≤ s ∧
        0 ≤ β ∧ β < 1 ∧ Real.sqrt (ω ^ 2 - m ^ 2) = ω * β ∧
        t = -(s / 2) * (1 - β * Real.cos θ) + m ^ 2 ∧
        u = -(s / 2) * (1 + β * Real.cos θ) + m ^ 2 ∧
        s + t + u = 2 * m ^ 2 ∧
        -(s / 2) * (1 + β) + m ^ 2 ≤ t ∧
        t ≤ -(s / 2) * (1 - β) + m ^ 2 ∧
        -(s / 2) * (1 - β) + m ^ 2 < 0)) := by
  have hCAR := e8Pair_car_algebra
  have hCP := fcc_counterprop_and_single_nogo
  refine ⟨⟨⟨hCAR.1, hCAR.2.1, hCAR.2.2.1, hCAR.2.2.2.1, hCAR.2.2.2.2.1, hCAR.2.2.2.2.2.1,
      hCAR.2.2.2.2.2.2.1, hCAR.2.2.2.2.2.2.2.1, hCAR.2.2.2.2.2.2.2.2.1, hCAR.2.2.2.2.2.2.2.2.2.1,
      hCAR.2.2.2.2.2.2.2.2.2.2.2.2.1, hCAR.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hCAR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCAR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hCAR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCAR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hCAR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCAR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
      fun idx => ?_, electron_copy1_witness⟩,
    ⟨CleanCrystal_Z2Gauge_LoopSigns_On_E8Tree_FCC12_And_BCC12.2.2.1.2.1.1,
      fun k1 k2 p1 p2 =>
        ⟨fccVertexAmp_shift k1 k2 p1 p2, fccVertexAmp_eq_864_of_eq,
          (fccVertexAmp_closed_form k1 k2 p1 p2).1, (fccVertexAmp_closed_form k1 k2 p1 p2).2.1,
          fccVertexAmp_eq_zero_of_exists_shift k1 k2 p1 p2⟩,
      ⟨hCP.1, hCP.2.1, hCP.2.2.1, hCP.2.2.2.2.1, hCP.2.2.2.2.2.1, hCP.2.2.2.2.2.2.1⟩⟩,
    ⟨spatial_modes_ccr,
      fun idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ =>
        ⟨H_E8_Pair_comm_Q qEM qEM_neg idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ,
         H_E8_Pair_comm_Q qT3L qT3L_neg idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ,
         H_E8_Pair_comm_Q qY qY_neg idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ,
         H_E8_Pair_comm_Q qBL qBL_neg idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ,
         H_E8_Pair_comm_N_tot idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c ψ⟩,
      fun idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c hoff =>
        let h := H_E8_Pair_offshell_vanishes idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c hoff
        ⟨h.1, h.2.1⟩,
      fun idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c t hmom hres =>
        let h := spatialPairTimeState_ode_and_rabi idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c t hmom hres
        ⟨H_E8_Pair_spatialPairEmbed idx k1 k2 p1 p2 ω1 ω2 Ep Ea g_c hmom hres,
         h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
      electron_pair_conversion_100pct⟩,
    breit_wheeler_mandelstam_kinematics⟩
  · have hmem : copy1Root idx ∈ EdgeAxes.copy1 := copy1Root_mem_copy1 idx
    have hant := copy1_antimatter_neutrality.2 (copy1Root idx) hmem
    refine ⟨hmem, hant.1, hant.2.1, hant.2.2.1, fun q hq => ?_⟩
    have hq_neg : ∀ r, q (-r) = -q r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact qEM_neg
      · exact qT3L_neg
      · exact qY_neg
      · exact qBL_neg
    have hP := Q_E8_Fock_properties q hq_neg idx
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1⟩

#print axioms PairCreation_E8AntiparticleFock_FCC12SpatialVertex_And_BreitWheelerKinematics

end UpgradedPairCreation

end Reached.PairCreation
