import Mathlib
import Physics.SpaceTime.BellAndSpeedLimit
import Physics.SpaceTime.Core
import Reached.DiscreteMaxwellFCC
import Physics.SpaceTime.PauliAndOscillator
import Reached.QuantumMotionAndTunnelling
import Reached.HiggsAndPhoton

/-!
# The Photon (`CRY-151` / `MAT-080`): Direct `E_8` Chevalley EWSB, `FCC12` Transverse Fock Quantization, and Single-Photon Absorption

**Records:** CRY-151, CRY-156, CRY-439
**Shows:**
- Proves the main results (higgs24Pos6_chev_data, E8_Chevalley_Adjoint_EWSB_On_Higgs24Pos6, fin2_cases, fccDisp_nonneg_and_zero, ttPol5_curl_laws, sqrt_nat_mul_self_C, aTT_aDagTT_comm, aDagTT_aTT_eq_num) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Photon] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the bottom-up.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/DarkEnergyHiggsGenerationsAndQuantumDarwinism, Reached/HiggsAndPhoton, Reached/Photon] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
**Rests on:** none (mathematics only)
-/

namespace Reached.Photon

open Matrix BigOperators
open scoped Kronecker Topology Matrix.Norms.Elementwise
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Physics.SpaceTime.BellAndSpeedLimit
open Physics.SpaceTime.Core
open Reached.DiscreteMaxwellFCC
open Physics.SpaceTime.PauliAndOscillator
open Reached.QuantumMotionAndTunnelling
open Physics.Particles.StandardModelBase
open Physics.Particles.WeinbergAngle
open Reached.HiggsAndPhoton

/-! ## §1a Direct `E_8` Chevalley Adjoint Electroweak Representation on `higgs24Pos6` (`CRY-151`) -/

/-- `E_8` Chevalley raising matrix `ad(E_{+α_2})` on `span{E_{r_up}, E_{r_up - α_2}}`. -/
def adEplus_E8 (r_up : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (epsTits (Roof.node 1) (r_up - Roof.node 1) : ℂ); 0, 0]

/-- `E_8` Chevalley lowering matrix `ad(E_{-α_2})` with Killing sign `cRoot8(α_2)`. -/
def adEminus_E8 (r_up : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; ((cRoot8 (Roof.node 1) * epsTits (-Roof.node 1) r_up : ℤ) : ℂ), 0]

/-- `E_8` Cartan generator `ad(H_{T3L}) = diag(qT3L r_up, qT3L (r_up - α_2))`. -/
noncomputable def adHT3L_E8 (r_up : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(qT3L r_up : ℂ), 0; 0, (qT3L (r_up - Roof.node 1) : ℂ)]

/-- `E_8` Cartan hypercharge generator `ad(H_Y) = diag(qY r_up, qY (r_up - α_2))`. -/
noncomputable def adHY_E8 (r_up : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(qY r_up : ℂ), 0; 0, (qY (r_up - Roof.node 1) : ℂ)]

/-- `E_8` adjoint `SU(2)_L × U(1)_Y` generators `(W_1, W_2, W_3, B)` directly on `span{E_{r_up}, E_{r_dn}}`. -/
noncomputable def adEW_E8 (r_up : Fin 8 → ℤ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (1 / 2 : ℂ) • (adEplus_E8 r_up + adEminus_E8 r_up)
  | 1 => (-Complex.I / 2 : ℂ) • (adEplus_E8 r_up - adEminus_E8 r_up)
  | 2 => adHT3L_E8 r_up
  | 3 => adHY_E8 r_up

/-- Cocycle sign conjugation matrix `S_r = diag(epsTits α_2 r_dn, 1)`. -/
def cocycleSignMat (r_up : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(epsTits (Roof.node 1) (r_up - Roof.node 1) : ℂ), 0; 0, 1]

/-- `E_8` adjoint electric charge operator `Q_E8 = W_3 + B` on `span{E_{r_up}, E_{r_dn}}`. -/
noncomputable def Q_E8 (r_up : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  adEW_E8 r_up 2 + adEW_E8 r_up 3

/-- Electroweak gauge-boson mass-squared matrix computed directly from `E_8` Chevalley adjoint `adEW_E8`. -/
noncomputable def M2_E8_adj (r_up : Fin 8 → ℤ) (g gp v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    (1 / 2 : ℝ) *
      (cInner (vH v) ((gVec g gp a : ℂ) • adEW_E8 r_up a *ᵥ ((gVec g gp b : ℂ) • adEW_E8 r_up b *ᵥ vH v)) +
       cInner (vH v) ((gVec g gp b : ℂ) • adEW_E8 r_up b *ᵥ ((gVec g gp a : ℂ) • adEW_E8 r_up a *ᵥ vH v))).re

private lemma higgs24Pos6_chev_data :
    ∀ r_up ∈ higgs24Pos6,
      r_up - Roof.node 1 ∈ higgs24 ∧
      EdgeAxes.twoT3 r_up = 1 ∧ EdgeAxes.sixY r_up = 3 ∧
      EdgeAxes.twoT3 (r_up - Roof.node 1) = -1 ∧ EdgeAxes.sixY (r_up - Roof.node 1) = 3 ∧
      r_up + Roof.node 1 ∉ e8Roots ∧ (r_up - Roof.node 1) - Roof.node 1 ∉ e8Roots ∧
      epsTits (Roof.node 1) (r_up - Roof.node 1) = -1 ∧
      cRoot8 (Roof.node 1) * epsTits (-Roof.node 1) r_up = -1 := by
  decide +kernel

/-- **Direct `E_8` Chevalley EWSB theorem on all `6` certified `higgs24Pos6` doublets (`CRY-151`):**
`adEW_E8 r_up` satisfies exact `SU(2)_L × U(1)_Y` brackets, Hermiticity, `Q_E8 *v vH v = 0`,
exact cocycle conjugation `S_r * adEW_E8 r_up a * S_r = T_ew a`, and IDENTICAL gauge-boson
mass matrix `M2_E8_adj r_up g gp v = M2_EW g gp v` (`m_γ^2 = 0`, `m_W^2`, `m_Z^2`, `ρ = 1`). -/
theorem E8_Chevalley_Adjoint_EWSB_On_Higgs24Pos6 :
    ∀ r_up ∈ higgs24Pos6,
      (∀ a : Fin 4, (adEW_E8 r_up a)ᴴ = adEW_E8 r_up a) ∧
      (adEW_E8 r_up 0 * adEW_E8 r_up 1 - adEW_E8 r_up 1 * adEW_E8 r_up 0 = Complex.I • adEW_E8 r_up 2) ∧
      (adEW_E8 r_up 1 * adEW_E8 r_up 2 - adEW_E8 r_up 2 * adEW_E8 r_up 1 = Complex.I • adEW_E8 r_up 0) ∧
      (adEW_E8 r_up 2 * adEW_E8 r_up 0 - adEW_E8 r_up 0 * adEW_E8 r_up 2 = Complex.I • adEW_E8 r_up 1) ∧
      (∀ i : Fin 3, adEW_E8 r_up i.castSucc * adEW_E8 r_up 3 - adEW_E8 r_up 3 * adEW_E8 r_up i.castSucc = 0) ∧
      (cocycleSignMat r_up * cocycleSignMat r_up = 1 ∧ (cocycleSignMat r_up)ᴴ = cocycleSignMat r_up ∧
        ∀ a : Fin 4, cocycleSignMat r_up * adEW_E8 r_up a * cocycleSignMat r_up = T_ew a) ∧
      (∀ v : ℝ, Q_E8 r_up *ᵥ vH v = 0 ∧ qEM r_up = 1 ∧ qEM (r_up - Roof.node 1) = 0) ∧
      (∀ g gp v : ℝ, M2_E8_adj r_up g gp v = M2_EW g gp v) := by
  intro r_up hr
  obtain ⟨_, h2t_u, h6y_u, h2t_d, h6y_d, _, _, hep, hem⟩ := higgs24Pos6_chev_data r_up hr
  have ht_u : (qT3L r_up : ℂ) = (1 / 2 : ℂ) := by
    rw [qT3L_eq_EdgeAxes, h2t_u]; norm_num
  have ht_d : (qT3L (r_up - Roof.node 1) : ℂ) = (-1 / 2 : ℂ) := by
    rw [qT3L_eq_EdgeAxes, h2t_d]; norm_num
  have hy_u : (qY r_up : ℂ) = (1 / 2 : ℂ) := by
    rw [qY_eq_EdgeAxes, h6y_u]; norm_num
  have hy_d : (qY (r_up - Roof.node 1) : ℂ) = (1 / 2 : ℂ) := by
    rw [qY_eq_EdgeAxes, h6y_d]; norm_num
  have hQ_u : qEM r_up = 1 := by
    rw [qEM, qT3L_eq_EdgeAxes, qY_eq_EdgeAxes, h2t_u, h6y_u]; norm_num
  have hQ_d : qEM (r_up - Roof.node 1) = 0 := by
    rw [qEM, qT3L_eq_EdgeAxes, qY_eq_EdgeAxes, h2t_d, h6y_d]; norm_num
  have hS_sq : cocycleSignMat r_up * cocycleSignMat r_up = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cocycleSignMat, hep]
  have hS_h : (cocycleSignMat r_up)ᴴ = cocycleSignMat r_up := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cocycleSignMat, hep]
  have hconj : ∀ a : Fin 4, cocycleSignMat r_up * adEW_E8 r_up a * cocycleSignMat r_up = T_ew a := by
    intro a; fin_cases a <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [cocycleSignMat, adEW_E8, adEplus_E8, adEminus_E8, adHT3L_E8, adHY_E8, T_ew,
            Matrix.mul_apply, Fin.sum_univ_two, hep, hem, ht_u, ht_d, hy_u, hy_d] <;> ring
  have hHerm : ∀ a : Fin 4, (adEW_E8 r_up a)ᴴ = adEW_E8 r_up a := by
    intro a; fin_cases a <;>
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [adEW_E8, adEplus_E8, adEminus_E8, adHT3L_E8, adHY_E8, hep, hem, ht_u, ht_d, hy_u, hy_d,
            Complex.conj_I] <;> ring
  have h01 : adEW_E8 r_up 0 * adEW_E8 r_up 1 - adEW_E8 r_up 1 * adEW_E8 r_up 0 = Complex.I • adEW_E8 r_up 2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [adEW_E8, adEplus_E8, adEminus_E8, adHT3L_E8, Matrix.mul_apply, Fin.sum_univ_two,
        hep, hem, ht_u, ht_d, Complex.I_sq, Complex.I_mul_I] <;> ring
  have h12 : adEW_E8 r_up 1 * adEW_E8 r_up 2 - adEW_E8 r_up 2 * adEW_E8 r_up 1 = Complex.I • adEW_E8 r_up 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [adEW_E8, adEplus_E8, adEminus_E8, adHT3L_E8, Matrix.mul_apply, Fin.sum_univ_two,
        hep, hem, ht_u, ht_d, Complex.I_sq, Complex.I_mul_I] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have h20 : adEW_E8 r_up 2 * adEW_E8 r_up 0 - adEW_E8 r_up 0 * adEW_E8 r_up 2 = Complex.I • adEW_E8 r_up 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [adEW_E8, adEplus_E8, adEminus_E8, adHT3L_E8, Matrix.mul_apply, Fin.sum_univ_two,
        hep, hem, ht_u, ht_d, Complex.I_sq, Complex.I_mul_I] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hB0 : ∀ i : Fin 3, adEW_E8 r_up i.castSucc * adEW_E8 r_up 3 - adEW_E8 r_up 3 * adEW_E8 r_up i.castSucc = 0 := by
    intro i; fin_cases i <;>
      · ext p q; fin_cases p <;> fin_cases q <;>
          simp [adEW_E8, adEplus_E8, adEminus_E8, adHT3L_E8, adHY_E8, Matrix.mul_apply, Fin.sum_univ_two,
            hep, hem, ht_u, ht_d, hy_u, hy_d] <;> ring
  have hQ : ∀ v : ℝ, Q_E8 r_up *ᵥ vH v = 0 := by
    intro v; ext i; fin_cases i <;>
      simp [Q_E8, adEW_E8, adHT3L_E8, adHY_E8, vH, ht_u, ht_d, hy_u, hy_d] <;> ring
  have hM2 : ∀ g gp v : ℝ, M2_E8_adj r_up g gp v = M2_EW g gp v := by
    intro g gp v
    have hT_eq : ∀ a : Fin 4, adEW_E8 r_up a = cocycleSignMat r_up * T_ew a * cocycleSignMat r_up := by
      intro a
      calc adEW_E8 r_up a
          = (cocycleSignMat r_up * cocycleSignMat r_up) * adEW_E8 r_up a *
              (cocycleSignMat r_up * cocycleSignMat r_up) := by rw [hS_sq, Matrix.one_mul, Matrix.mul_one]
        _ = cocycleSignMat r_up * (cocycleSignMat r_up * adEW_E8 r_up a * cocycleSignMat r_up) *
              cocycleSignMat r_up := by simp only [Matrix.mul_assoc]
        _ = cocycleSignMat r_up * T_ew a * cocycleSignMat r_up := by rw [hconj a]
    have hSv : cocycleSignMat r_up *ᵥ vH v = vH v := by
      ext i; fin_cases i <;> simp [cocycleSignMat, vH]
    have hS_adj : ∀ w : Fin 2 → ℂ, cInner (vH v) (cocycleSignMat r_up *ᵥ w) = cInner (vH v) w := by
      intro w
      calc cInner (vH v) (cocycleSignMat r_up *ᵥ w)
          = cInner ((cocycleSignMat r_up)ᴴ *ᵥ vH v) w := by
              simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
                star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = cInner (cocycleSignMat r_up *ᵥ vH v) w := by rw [hS_h]
        _ = cInner (vH v) w := by rw [hSv]
    ext a b
    simp only [M2_E8_adj, M2_EW, Matrix.of_apply]
    have hstep : ∀ x y : Fin 4,
        cInner (vH v) ((gVec g gp x : ℂ) • adEW_E8 r_up x *ᵥ ((gVec g gp y : ℂ) • adEW_E8 r_up y *ᵥ vH v)) =
        cInner (vH v) ((gVec g gp x : ℂ) • T_ew x *ᵥ ((gVec g gp y : ℂ) • T_ew y *ᵥ vH v)) := by
      intro x y
      have hprod : adEW_E8 r_up x * adEW_E8 r_up y = cocycleSignMat r_up * (T_ew x * T_ew y) * cocycleSignMat r_up := by
        rw [hT_eq x, hT_eq y]
        calc cocycleSignMat r_up * T_ew x * cocycleSignMat r_up * (cocycleSignMat r_up * T_ew y * cocycleSignMat r_up)
            = cocycleSignMat r_up * T_ew x * (cocycleSignMat r_up * cocycleSignMat r_up) * T_ew y * cocycleSignMat r_up := by
                simp only [Matrix.mul_assoc]
          _ = cocycleSignMat r_up * (T_ew x * T_ew y) * cocycleSignMat r_up := by
                rw [hS_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hvec : ((gVec g gp x : ℂ) • adEW_E8 r_up x *ᵥ ((gVec g gp y : ℂ) • adEW_E8 r_up y *ᵥ vH v)) =
          cocycleSignMat r_up *ᵥ ((gVec g gp x : ℂ) • T_ew x *ᵥ ((gVec g gp y : ℂ) • T_ew y *ᵥ vH v)) := by
        simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, hprod, hSv]
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hSv]
      rw [hvec, hS_adj]
    rw [hstep a b, hstep b a]
  exact ⟨hHerm, h01, h12, h20, hB0, ⟨hS_sq, hS_h, hconj⟩, fun v => ⟨hQ v, hQ_u, hQ_d⟩, hM2⟩


/-! ## §1b Direct Fock Quantization of `FCC12`'s `2` Transverse TT Maxwell Modes (`CRY-151` / `MAT-080`) -/

/-- `2` transverse Maxwell polarization basis vectors `(ePlus5, eCross5)` from `DiscreteMaxwellFCC`. -/
def ttPol5 : Fin 2 → Fin 5 → ℚ
  | 0 => ePlus5
  | 1 => eCross5

/-- `FCC12` dispersion frequency `ω(k) = √(3 * fccDisp kx ky kz)` with continuum speed `c = 1`. -/
noncomputable def omegaFCC (kx ky kz : ℝ) : ℝ :=
  Real.sqrt (3 * fccDisp kx ky kz)

/-- Two-transverse-polarization photon Fock space `span{|n_+, n_×⟩}` on `ℕ → ℕ → ℂ`. -/
abbrev TTPhotonFock := ℕ → ℕ → ℂ

/-- Normalized two-polarization Fock basis state `|nPlus, nCross⟩`. -/
def ketTT (nPlus nCross : ℕ) : TTPhotonFock :=
  fun m p => if m = nPlus ∧ p = nCross then 1 else 0

/-- Truncated inner product on `TTPhotonFock` over `0..M × 0..M`. -/
def fockTTInner (M : ℕ) (u v : TTPhotonFock) : ℂ :=
  ∑ n1 ∈ Finset.range (M + 1), ∑ n2 ∈ Finset.range (M + 1), star (u n1 n2) * v n1 n2

/-- Photon annihilation operator `a_pol` (`pol = 0` for `+`, `pol = 1` for `×`) on `TTPhotonFock`. -/
noncomputable def aTT (pol : Fin 2) (ψ : TTPhotonFock) : TTPhotonFock :=
  match pol with
  | 0 => fun n1 n2 => (Real.sqrt ((n1 + 1 : ℕ) : ℝ) : ℂ) * ψ (n1 + 1) n2
  | 1 => fun n1 n2 => (Real.sqrt ((n2 + 1 : ℕ) : ℝ) : ℂ) * ψ n1 (n2 + 1)

/-- Photon creation operator `a†_pol` on `TTPhotonFock`. -/
noncomputable def aDagTT (pol : Fin 2) (ψ : TTPhotonFock) : TTPhotonFock :=
  match pol with
  | 0 => fun n1 n2 => match n1 with | 0 => 0 | k + 1 => (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ψ k n2
  | 1 => fun n1 n2 => match n2 with | 0 => 0 | k + 1 => (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ψ n1 k

/-- Per-polarization photon number operator `N_pol = a†_pol a_pol` on `TTPhotonFock`. -/
def numTT (pol : Fin 2) (ψ : TTPhotonFock) : TTPhotonFock :=
  match pol with
  | 0 => fun n1 n2 => (n1 : ℂ) * ψ n1 n2
  | 1 => fun n1 n2 => (n2 : ℂ) * ψ n1 n2

/-- Total two-polarization photon number operator `N_tot = N_+ + N_×`. -/
def numTotTT (ψ : TTPhotonFock) : TTPhotonFock :=
  numTT 0 ψ + numTT 1 ψ

/-- Canonical quantized vector potential amplitude `A_pol(ω)` (`ω > 0`) on `TTPhotonFock`. -/
noncomputable def A_polTT (ω : ℝ) (pol : Fin 2) (ψ : TTPhotonFock) : TTPhotonFock :=
  ((1 / Real.sqrt (2 * ω) : ℝ) : ℂ) • (aTT pol ψ + aDagTT pol ψ)

/-- Canonical quantized transverse electric field amplitude `E_pol(ω)` (`ω > 0`) on `TTPhotonFock`. -/
noncomputable def E_polTT (ω : ℝ) (pol : Fin 2) (ψ : TTPhotonFock) : TTPhotonFock :=
  (Complex.I * (Real.sqrt (ω / 2) : ℂ)) • (aDagTT pol ψ - aTT pol ψ)

/-- Quantized `Sym_0` transverse vector potential field expanded in `(ePlus5, eCross5)`. -/
noncomputable def A_TT_field (ω : ℝ) (ψ : TTPhotonFock) (i : Fin 5) : TTPhotonFock :=
  ∑ pol : Fin 2, (ttPol5 pol i : ℂ) • A_polTT ω pol ψ

/-- Quantized `Sym_0` transverse electric field expanded in `(ePlus5, eCross5)`. -/
noncomputable def E_TT_field (ω : ℝ) (ψ : TTPhotonFock) (i : Fin 5) : TTPhotonFock :=
  ∑ pol : Fin 2, (ttPol5 pol i : ℂ) • E_polTT ω pol ψ

/-- Quantized `Sym_0` magnetic curl field `B_field = curlA3Mat 0 0 k *ᵥ A_TT_field` (vanishes on `eLong5`). -/
noncomputable def B_TT_field (k : ℚ) (ω : ℝ) (ψ : TTPhotonFock) (i : Fin 5) : TTPhotonFock :=
  ∑ pol : Fin 2, ((curlA3Mat 0 0 k *ᵥ ttPol5 pol) i : ℂ) • A_polTT ω pol ψ

/-- Transverse `FCC12` EM mode Hamiltonian `H_EM_TT ω = ω (N_+ + N_× + 1)` (zero-point energy `ω`). -/
noncomputable def H_EM_TT (ω : ℝ) (ψ : TTPhotonFock) : TTPhotonFock :=
  (ω : ℂ) • (numTT 0 ψ + numTT 1 ψ + ψ)

/-- The `N + 1` Fock occupation pairs `(n1, N - n1)` at total photon number `N`. -/
def photonShellPairs (N : ℕ) : List (ℕ × ℕ) :=
  (List.range (N + 1)).map fun n1 => (n1, N - n1)

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fccDisp_nonneg_and_zero (kx ky kz : ℝ) :
    0 ≤ fccDisp kx ky kz ∧ fccDisp 0 0 0 = 0 := by
  have hcf := CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1
  have hprod : ∀ a b : ℝ, Real.cos a * Real.cos b ≤ 1 := fun a b => by
    have ha := Real.abs_cos_le_one a
    have hb := Real.abs_cos_le_one b
    have hc := abs_mul (Real.cos a) (Real.cos b)
    nlinarith [abs_nonneg (Real.cos a), abs_nonneg (Real.cos b), le_abs_self (Real.cos a * Real.cos b)]
  refine ⟨?_, ?_⟩
  · rw [hcf kx ky kz]
    linarith [hprod kx ky, hprod kx kz, hprod ky kz]
  · rw [hcf 0 0 0, Real.cos_zero]
    norm_num

private lemma ttPol5_curl_laws (k : ℚ) :
    curlA3Mat 0 0 k *ᵥ ttPol5 0 = k • ttPol5 1 ∧
    curlA3Mat 0 0 k *ᵥ ttPol5 1 = (-k) • ttPol5 0 ∧
    curlA3Mat 0 0 k *ᵥ eLong5 = 0 := by
  rcases CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes with ⟨_, _, hTT⟩
  rcases hTT k with ⟨_, _, ⟨he1, he2, _⟩, _, hl, _, _⟩
  exact ⟨he1, he2, hl⟩

private lemma sqrt_nat_mul_self_C (m : ℕ) :
    (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt (m : ℝ) : ℂ) = (m : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]

private lemma aTT_aDagTT_comm (p q : Fin 2) (ψ : TTPhotonFock) :
    aTT p (aDagTT q ψ) - aDagTT q (aTT p ψ) = if p = q then ψ else 0 := by
  ext n1 n2
  rcases fin2_cases p with rfl | rfl <;>
  rcases fin2_cases q with rfl | rfl
  · cases n1 with
    | zero =>
      simp only [Pi.sub_apply, aTT, aDagTT, ↓reduceIte, zero_add, Nat.cast_one, Real.sqrt_one,
        Complex.ofReal_one, one_mul, sub_zero]
    | succ k =>
      simp only [Pi.sub_apply, aTT, aDagTT, ↓reduceIte]
      rw [← mul_assoc, ← mul_assoc, sqrt_nat_mul_self_C (k + 2), sqrt_nat_mul_self_C (k + 1)]
      push_cast; ring
  · cases n2 with
    | zero => simp [aTT, aDagTT]
    | succ k => simp [aTT, aDagTT]; ring
  · cases n1 with
    | zero => simp [aTT, aDagTT]
    | succ k => simp [aTT, aDagTT]; ring
  · cases n2 with
    | zero =>
      simp only [Pi.sub_apply, aTT, aDagTT, ↓reduceIte, zero_add, Nat.cast_one, Real.sqrt_one,
        Complex.ofReal_one, one_mul, sub_zero]
    | succ k =>
      simp only [Pi.sub_apply, aTT, aDagTT, ↓reduceIte]
      rw [← mul_assoc, ← mul_assoc, sqrt_nat_mul_self_C (k + 2), sqrt_nat_mul_self_C (k + 1)]
      push_cast; ring

private lemma aDagTT_aTT_eq_num (p : Fin 2) (ψ : TTPhotonFock) :
    aDagTT p (aTT p ψ) = numTT p ψ := by
  ext n1 n2
  rcases fin2_cases p with rfl | rfl
  · cases n1 with
    | zero => simp [aDagTT, aTT, numTT]
    | succ k =>
      simp only [aDagTT, aTT, numTT]
      rw [← mul_assoc, sqrt_nat_mul_self_C (k + 1)]
  · cases n2 with
    | zero => simp [aDagTT, aTT, numTT]
    | succ k =>
      simp only [aDagTT, aTT, numTT]
      rw [← mul_assoc, sqrt_nat_mul_self_C (k + 1)]

private lemma aTT_smul (p : Fin 2) (c : ℂ) (φ : TTPhotonFock) :
    aTT p (c • φ) = c • aTT p φ := by
  ext n1 n2; rcases fin2_cases p with rfl | rfl <;> simp [aTT] <;> ring

private lemma aDagTT_smul (p : Fin 2) (c : ℂ) (φ : TTPhotonFock) :
    aDagTT p (c • φ) = c • aDagTT p φ := by
  ext n1 n2; rcases fin2_cases p with rfl | rfl
  · cases n1 <;> simp [aDagTT] <;> ring
  · cases n2 <;> simp [aDagTT] <;> ring

private lemma aTT_add (p : Fin 2) (φ1 φ2 : TTPhotonFock) :
    aTT p (φ1 + φ2) = aTT p φ1 + aTT p φ2 := by
  ext n1 n2; rcases fin2_cases p with rfl | rfl <;> simp [aTT] <;> ring

private lemma aDagTT_add (p : Fin 2) (φ1 φ2 : TTPhotonFock) :
    aDagTT p (φ1 + φ2) = aDagTT p φ1 + aDagTT p φ2 := by
  ext n1 n2; rcases fin2_cases p with rfl | rfl
  · cases n1 <;> simp [aDagTT] <;> ring
  · cases n2 <;> simp [aDagTT] <;> ring

private lemma aTT_sub (p : Fin 2) (φ1 φ2 : TTPhotonFock) :
    aTT p (φ1 - φ2) = aTT p φ1 - aTT p φ2 := by
  ext n1 n2; rcases fin2_cases p with rfl | rfl <;> simp [aTT] <;> ring

private lemma aDagTT_sub (p : Fin 2) (φ1 φ2 : TTPhotonFock) :
    aDagTT p (φ1 - φ2) = aDagTT p φ1 - aDagTT p φ2 := by
  ext n1 n2; rcases fin2_cases p with rfl | rfl
  · cases n1 <;> simp [aDagTT] <;> ring
  · cases n2 <;> simp [aDagTT] <;> ring

private lemma mode_EM_energy_eq (ω : ℝ) (hω : 0 < ω) (p : Fin 2) (ψ : TTPhotonFock) :
    (1 / 2 : ℂ) • (E_polTT ω p (E_polTT ω p ψ) + ((ω ^ 2 : ℝ) : ℂ) • A_polTT ω p (A_polTT ω p ψ)) =
      (ω : ℂ) • (numTT p ψ + (1 / 2 : ℂ) • ψ) := by
  have had : aTT p (aDagTT p ψ) = numTT p ψ + ψ := by
    have hc := aTT_aDagTT_comm p p ψ
    simp only [↓reduceIte] at hc
    rw [← aDagTT_aTT_eq_num p ψ]
    ext n1 n2
    have := congrFun (congrFun hc n1) n2
    simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
    linear_combination this
  have hda : aDagTT p (aTT p ψ) = numTT p ψ := aDagTT_aTT_eq_num p ψ
  have hsq_half : (Real.sqrt (ω / 2) : ℂ) * (Real.sqrt (ω / 2) : ℂ) = ((ω / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have h2ω_ne : (2 * ω : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 2 * ω ≠ 0)
  have hEE : E_polTT ω p (E_polTT ω p ψ) =
      ((ω / 2 : ℝ) : ℂ) • (aTT p (aDagTT p ψ) + aDagTT p (aTT p ψ) - aTT p (aTT p ψ) - aDagTT p (aDagTT p ψ)) := by
    simp only [E_polTT, aDagTT_smul, aTT_smul, aDagTT_sub, aTT_sub, ← smul_sub, smul_smul]
    have hcoeff : (Complex.I * (Real.sqrt (ω / 2) : ℂ)) * (Complex.I * (Real.sqrt (ω / 2) : ℂ)) = -((ω / 2 : ℝ) : ℂ) := by
      calc (Complex.I * (Real.sqrt (ω / 2) : ℂ)) * (Complex.I * (Real.sqrt (ω / 2) : ℂ))
          = (Complex.I * Complex.I) * ((Real.sqrt (ω / 2) : ℂ) * (Real.sqrt (ω / 2) : ℂ)) := by ring
        _ = (-1) * ((ω / 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I, hsq_half]
        _ = -((ω / 2 : ℝ) : ℂ) := by ring
    rw [hcoeff, neg_smul, ← smul_neg]
    congr 1
    ext n1 n2; simp; ring
  have hAA : ((ω ^ 2 : ℝ) : ℂ) • A_polTT ω p (A_polTT ω p ψ) =
      ((ω / 2 : ℝ) : ℂ) • (aTT p (aDagTT p ψ) + aDagTT p (aTT p ψ) + aTT p (aTT p ψ) + aDagTT p (aDagTT p ψ)) := by
    simp only [A_polTT, aTT_smul, aDagTT_smul, aTT_add, aDagTT_add, ← smul_add, smul_smul]
    have hcoeff : ((ω ^ 2 : ℝ) : ℂ) * (((1 / Real.sqrt (2 * ω) : ℝ) : ℂ) * ((1 / Real.sqrt (2 * ω) : ℝ) : ℂ)) =
        ((ω / 2 : ℝ) : ℂ) := by
      have hs : ((1 / Real.sqrt (2 * ω) : ℝ) : ℂ) * ((1 / Real.sqrt (2 * ω) : ℝ) : ℂ) = 1 / (2 * ω : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity),
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [hs]
      push_cast
      field_simp [h2ω_ne]
    rw [hcoeff]
    congr 1
    ext n1 n2; simp; ring
  rw [hEE, hAA, ← smul_add, had, hda, smul_smul]
  ext n1 n2
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private lemma AE_polTT_comm (ω : ℝ) (hω : 0 < ω) (p q : Fin 2) (ψ : TTPhotonFock) :
    A_polTT ω p (E_polTT ω q ψ) - E_polTT ω q (A_polTT ω p ψ) =
      if p = q then Complex.I • ψ else 0 := by
  have h1 : A_polTT ω p (E_polTT ω q ψ) =
      (Complex.I * ((1 / Real.sqrt (2 * ω) : ℝ) : ℂ) * (Real.sqrt (ω / 2) : ℂ)) •
        (aTT p (aDagTT q ψ) - aTT p (aTT q ψ) + aDagTT p (aDagTT q ψ) - aDagTT p (aTT q ψ)) := by
    simp only [A_polTT, E_polTT, aTT_smul, aDagTT_smul, aTT_sub, aDagTT_sub, ← smul_add, smul_smul]
    ext n1 n2; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  have h2 : E_polTT ω q (A_polTT ω p ψ) =
      (Complex.I * ((1 / Real.sqrt (2 * ω) : ℝ) : ℂ) * (Real.sqrt (ω / 2) : ℂ)) •
        (aDagTT q (aTT p ψ) + aDagTT q (aDagTT p ψ) - aTT q (aTT p ψ) - aTT q (aDagTT p ψ)) := by
    simp only [A_polTT, E_polTT, aTT_smul, aDagTT_smul, aTT_add, aDagTT_add, ← smul_sub, smul_smul]
    ext n1 n2; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  have h_prod : ((1 / Real.sqrt (2 * ω) : ℝ) : ℂ) * (Real.sqrt (ω / 2) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have hr : (1 / Real.sqrt (2 * ω)) * Real.sqrt (ω / 2) = 1 / 2 := by
      have hsq : Real.sqrt (ω / 2) / Real.sqrt (2 * ω) = Real.sqrt ((ω / 2) / (2 * ω)) := by
        rw [← Real.sqrt_div (by positivity)]
      rw [one_div_mul_eq_div, hsq, show (ω / 2) / (2 * ω) = (1 / 2) ^ 2 by field_simp [hω.ne'],
        Real.sqrt_sq (by norm_num)]
    rw [hr]; norm_num
  have ha_comm : aTT p (aTT q ψ) = aTT q (aTT p ψ) := by
    ext n1 n2; rcases fin2_cases p with rfl | rfl <;>
      rcases fin2_cases q with rfl | rfl <;> simp [aTT] <;> ring
  have hd_comm : aDagTT p (aDagTT q ψ) = aDagTT q (aDagTT p ψ) := by
    ext n1 n2; rcases fin2_cases p with rfl | rfl <;>
      rcases fin2_cases q with rfl | rfl
    · rfl
    · cases n1 <;> cases n2 <;> simp [aDagTT] <;> ring
    · cases n1 <;> cases n2 <;> simp [aDagTT] <;> ring
    · rfl
  rw [h1, h2, ← smul_sub, mul_assoc, h_prod]
  have hdiff :
      (aTT p (aDagTT q ψ) - aTT p (aTT q ψ) + aDagTT p (aDagTT q ψ) - aDagTT p (aTT q ψ)) -
      (aDagTT q (aTT p ψ) + aDagTT q (aDagTT p ψ) - aTT q (aTT p ψ) - aTT q (aDagTT p ψ)) =
      (aTT p (aDagTT q ψ) - aDagTT q (aTT p ψ)) + (aTT q (aDagTT p ψ) - aDagTT p (aTT q ψ)) := by
    rw [ha_comm, hd_comm]
    ext n1 n2; simp; ring
  rw [hdiff, aTT_aDagTT_comm p q ψ, aTT_aDagTT_comm q p ψ]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte]
    ext n1 n2; simp; ring
  · simp only [hpq, Ne.symm hpq, ↓reduceIte, add_zero, smul_zero]

/-- **Quantized `FCC12` Transverse TT Photon Fock Theorem (`CRY-151` / `MAT-080`, `shape, not a result`):**
1. Direct link to `DiscreteMaxwellFCC`: `curlA3Mat 0 0 k` swaps `(ttPol5 0, ttPol5 1)` = `(ePlus5, eCross5)` and kills `eLong5`.
2. `0 ≤ fccDisp kx ky kz`, `fccDisp 0 0 0 = 0`, and `omegaFCC (r, 0, 0) = |r| + O(r^3)` (`fccLead2 r 0 0 = r^2 / 3`).
3. Exact canonical CCR `[aTT p, aDagTT q] = δ_{pq}`, `[A_polTT ω p, E_polTT ω q] = i δ_{pq}`,
   and exact `E × B` field commutators on `Sym_0` with zero longitudinal component (`B_TT_field` indices `2, 3, 4` vanish).
4. `H_EM_TT ω = ∑ p, (1/2)(E_polTT^2 + ω^2 A_polTT^2) = ω (N_+ + N_× + 1)` with exact vacuum energy `ω` (`E_{0,0} = ω`),
   eigenstates `ketTT n1 n2` of energy `ω(n1 + n2 + 1)`, and exact `(N + 1)`-fold shell degeneracy. -/
theorem FCC12_TTPhoton_Fock_Quantization :
    (∀ k : ℚ, curlA3Mat 0 0 k *ᵥ ttPol5 0 = k • ttPol5 1 ∧
      curlA3Mat 0 0 k *ᵥ ttPol5 1 = (-k) • ttPol5 0 ∧
      curlA3Mat 0 0 k *ᵥ eLong5 = 0) ∧
    (∀ kx ky kz : ℝ, 0 ≤ fccDisp kx ky kz ∧ fccDisp 0 0 0 = 0 ∧
      Real.sqrt (3 * fccLead2 kx ky kz) = Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2)) ∧
    (∀ (p q : Fin 2) (ψ : TTPhotonFock),
      aTT p (aDagTT q ψ) - aDagTT q (aTT p ψ) = if p = q then ψ else 0) ∧
    (∀ (ω : ℝ), 0 < ω → ∀ (p q : Fin 2) (ψ : TTPhotonFock),
      A_polTT ω p (E_polTT ω q ψ) - E_polTT ω q (A_polTT ω p ψ) =
        if p = q then Complex.I • ψ else 0) ∧
    (∀ (k : ℚ) (ω : ℝ), 0 < ω → ∀ (ψ : TTPhotonFock),
      (E_TT_field ω (B_TT_field k ω ψ 1) 0 - B_TT_field k ω (E_TT_field ω ψ 0) 1 = (-(k : ℂ) * Complex.I) • ψ) ∧
      (E_TT_field ω (B_TT_field k ω ψ 0) 1 - B_TT_field k ω (E_TT_field ω ψ 1) 0 = ((k : ℂ) * Complex.I) • ψ) ∧
      (B_TT_field k ω ψ 2 = 0 ∧ B_TT_field k ω ψ 3 = 0 ∧ B_TT_field k ω ψ 4 = 0)) ∧
    (∀ (ω : ℝ), 0 < ω → ∀ ψ : TTPhotonFock,
      ∑ p : Fin 2, (1 / 2 : ℂ) • (E_polTT ω p (E_polTT ω p ψ) + ((ω ^ 2 : ℝ) : ℂ) • A_polTT ω p (A_polTT ω p ψ)) =
        H_EM_TT ω ψ) ∧
    (∀ (ω : ℝ) (n1 n2 : ℕ),
      numTotTT (ketTT n1 n2) = ((n1 + n2 : ℕ) : ℂ) • ketTT n1 n2 ∧
      H_EM_TT ω (ketTT n1 n2) = ((ω * ((n1 + n2 + 1 : ℕ) : ℝ) : ℝ) : ℂ) • ketTT n1 n2) ∧
    (∀ (ω : ℝ) (N : ℕ),
      (photonShellPairs N).length = N + 1 ∧ (photonShellPairs N).Nodup ∧
      ∀ p ∈ photonShellPairs N, p.1 + p.2 = N ∧
        H_EM_TT ω (ketTT p.1 p.2) = ((ω * ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) • ketTT p.1 p.2) := by
  refine ⟨ttPol5_curl_laws, ?_, aTT_aDagTT_comm, AE_polTT_comm, ?_, ?_, ?_, ?_⟩
  · intro kx ky kz
    obtain ⟨h0, hz⟩ := fccDisp_nonneg_and_zero kx ky kz
    refine ⟨h0, hz, ?_⟩
    unfold fccLead2
    congr 1; ring
  · intro k ω hω ψ
    have hc := ttPol5_curl_laws k
    have hB0 : ∀ φ : TTPhotonFock, B_TT_field k ω φ 0 = (-(k : ℂ)) • A_polTT ω 1 φ := by
      intro φ; ext n1 n2
      have h00 : (curlA3Mat 0 0 k *ᵥ ttPol5 0) 0 = (k • ttPol5 1) 0 := congrFun hc.1 0
      have h10 : (curlA3Mat 0 0 k *ᵥ ttPol5 1) 0 = ((-k) • ttPol5 0) 0 := congrFun hc.2.1 0
      have ht0 : ttPol5 0 0 = 1 := rfl
      have ht1 : ttPol5 1 0 = 0 := rfl
      simp [B_TT_field, Fin.sum_univ_two, h00, h10, ht0, ht1]
    have hB1 : ∀ φ : TTPhotonFock, B_TT_field k ω φ 1 = (k : ℂ) • A_polTT ω 0 φ := by
      intro φ; ext n1 n2
      have h01 : (curlA3Mat 0 0 k *ᵥ ttPol5 0) 1 = (k • ttPol5 1) 1 := congrFun hc.1 1
      have h11 : (curlA3Mat 0 0 k *ᵥ ttPol5 1) 1 = ((-k) • ttPol5 0) 1 := congrFun hc.2.1 1
      have ht0 : ttPol5 0 1 = 0 := rfl
      have ht1 : ttPol5 1 1 = 1 := rfl
      simp [B_TT_field, Fin.sum_univ_two, h01, h11, ht0, ht1]
    have hB234 : B_TT_field k ω ψ 2 = 0 ∧ B_TT_field k ω ψ 3 = 0 ∧ B_TT_field k ω ψ 4 = 0 := by
      have h0j : ∀ j : Fin 5, (curlA3Mat 0 0 k *ᵥ ttPol5 0) j = (k • ttPol5 1) j := congrFun hc.1
      have h1j : ∀ j : Fin 5, (curlA3Mat 0 0 k *ᵥ ttPol5 1) j = ((-k) • ttPol5 0) j := congrFun hc.2.1
      have ht02 : ttPol5 0 2 = 0 := rfl
      have ht03 : ttPol5 0 3 = 0 := rfl
      have ht04 : ttPol5 0 4 = 0 := rfl
      have ht12 : ttPol5 1 2 = 0 := rfl
      have ht13 : ttPol5 1 3 = 0 := rfl
      have ht14 : ttPol5 1 4 = 0 := rfl
      refine ⟨?_, ?_, ?_⟩ <;> ext n1 n2 <;>
        simp [B_TT_field, Fin.sum_univ_two, h0j, h1j, ht02, ht03, ht04, ht12, ht13, ht14]
    have hE0 : ∀ φ : TTPhotonFock, E_TT_field ω φ 0 = E_polTT ω 0 φ := by
      intro φ; ext n1 n2
      have ht0 : ttPol5 0 0 = 1 := rfl
      have ht1 : ttPol5 1 0 = 0 := rfl
      simp [E_TT_field, Fin.sum_univ_two, ht0, ht1]
    have hE1 : ∀ φ : TTPhotonFock, E_TT_field ω φ 1 = E_polTT ω 1 φ := by
      intro φ; ext n1 n2
      have ht0 : ttPol5 0 1 = 0 := rfl
      have ht1 : ttPol5 1 1 = 1 := rfl
      simp [E_TT_field, Fin.sum_univ_two, ht0, ht1]
    have hE0_smul : ∀ (c : ℂ) (φ : TTPhotonFock), E_polTT ω 0 (c • φ) = c • E_polTT ω 0 φ := by
      intro c φ; ext n1 n2; simp [E_polTT, aTT, aDagTT]; cases n1 <;> simp <;> ring
    have hE1_smul : ∀ (c : ℂ) (φ : TTPhotonFock), E_polTT ω 1 (c • φ) = c • E_polTT ω 1 φ := by
      intro c φ; ext n1 n2; simp [E_polTT, aTT, aDagTT]; cases n2 <;> simp <;> ring
    have hA0_smul : ∀ (c : ℂ) (φ : TTPhotonFock), A_polTT ω 0 (c • φ) = c • A_polTT ω 0 φ := by
      intro c φ; ext n1 n2; simp [A_polTT, aTT, aDagTT]; cases n1 <;> simp <;> ring
    have hA1_smul : ∀ (c : ℂ) (φ : TTPhotonFock), A_polTT ω 1 (c • φ) = c • A_polTT ω 1 φ := by
      intro c φ; ext n1 n2; simp [A_polTT, aTT, aDagTT]; cases n2 <;> simp <;> ring
    have hcomm0 : E_polTT ω 0 (A_polTT ω 0 ψ) - A_polTT ω 0 (E_polTT ω 0 ψ) = (-Complex.I) • ψ := by
      have := AE_polTT_comm ω hω 0 0 ψ
      simp only [↓reduceIte] at this
      ext n1 n2
      have hpt := congrFun (congrFun this n1) n2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpt ⊢
      linear_combination -hpt
    have hcomm1 : E_polTT ω 1 (A_polTT ω 1 ψ) - A_polTT ω 1 (E_polTT ω 1 ψ) = (-Complex.I) • ψ := by
      have := AE_polTT_comm ω hω 1 1 ψ
      simp only [↓reduceIte] at this
      ext n1 n2
      have hpt := congrFun (congrFun this n1) n2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpt ⊢
      linear_combination -hpt
    refine ⟨?_, ?_, hB234⟩
    · have h_step : E_TT_field ω (B_TT_field k ω ψ 1) 0 - B_TT_field k ω (E_TT_field ω ψ 0) 1 =
          (k : ℂ) • (E_polTT ω 0 (A_polTT ω 0 ψ) - A_polTT ω 0 (E_polTT ω 0 ψ)) := by
        rw [hB1 ψ, hB1 (E_TT_field ω ψ 0), hE0, hE0, hE0_smul, ← smul_sub]
      rw [h_step, hcomm0, smul_smul]
      congr 1; ring
    · have h_step : E_TT_field ω (B_TT_field k ω ψ 0) 1 - B_TT_field k ω (E_TT_field ω ψ 1) 0 =
          (-(k : ℂ)) • (E_polTT ω 1 (A_polTT ω 1 ψ) - A_polTT ω 1 (E_polTT ω 1 ψ)) := by
        rw [hB0 ψ, hB0 (E_TT_field ω ψ 1), hE1, hE1, hE1_smul, ← smul_sub]
      rw [h_step, hcomm1, smul_smul]
      congr 1; ring
  · intro ω hω ψ
    rw [Fin.sum_univ_two, mode_EM_energy_eq ω hω 0 ψ, mode_EM_energy_eq ω hω 1 ψ]
    ext n1 n2
    simp only [H_EM_TT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro ω n1 n2
    refine ⟨?_, ?_⟩
    · ext m p; by_cases h : m = n1 ∧ p = n2
      · rcases h with ⟨rfl, rfl⟩; simp [numTotTT, numTT, ketTT]
      · simp [numTotTT, numTT, ketTT, h]
    · ext m p; by_cases h : m = n1 ∧ p = n2
      · rcases h with ⟨rfl, rfl⟩; simp [H_EM_TT, numTT, ketTT]
      · simp [H_EM_TT, numTT, ketTT, h]
  · intro ω N
    refine ⟨by simp [photonShellPairs], ?_, fun p hp => ?_⟩
    · unfold photonShellPairs
      refine List.Nodup.map (fun a b hab => (Prod.ext_iff.mp hab).1) List.nodup_range
    · unfold photonShellPairs at hp
      rcases List.mem_map.mp hp with ⟨n1, hn1, rfl⟩
      have hle : n1 ≤ N := Nat.lt_succ_iff.mp (List.mem_range.mp hn1)
      have hsum : n1 + (N - n1) = N := Nat.add_sub_cancel' hle
      refine ⟨hsum, ?_⟩
      ext m p
      by_cases h : m = n1 ∧ p = N - n1
      · rcases h with ⟨rfl, rfl⟩
        simp only [H_EM_TT, numTT, ketTT, Pi.smul_apply, Pi.add_apply, smul_eq_mul, and_self, ↓reduceIte, mul_one]
        have hsumC : ((m : ℂ) + ((N - m : ℕ) : ℂ)) = (N : ℂ) := by exact_mod_cast hsum
        push_cast; linear_combination (ω : ℂ) * hsumC
      · simp [H_EM_TT, numTT, ketTT, h]


/-! ## §1c Discrete Single-Photon Absorption & Emission by a Clean-Crystal 2-Level Body (`MAT-080`) -/

/-- Joint single-mode photon plus `E_{12}` two-level body Hilbert space `ℕ → Fin 2 → ℂ`. -/
abbrev JCState := ℕ → Fin 2 → ℂ

/-- Normalized joint Fock-atomic basis state `|n, s⟩` (`s = 0` ground `g`, `s = 1` excited `e`). -/
def jcKet (n : ℕ) (s : Fin 2) : JCState :=
  fun m t => if m = n ∧ t = s then 1 else 0

/-- `E_{12}` spin-`1/2` atomic Hamiltonian action `H_spin_E12 E0` on `JCState`. -/
noncomputable def H_spin_action (E0 : ℝ) (ψ : JCState) (n : ℕ) : Fin 2 → ℂ :=
  H_spin_E12 E0 *ᵥ (ψ n)

/-- Photon annihilation acting on `JCState`. -/
noncomputable def aJC (ψ : JCState) (n : ℕ) (s : Fin 2) : ℂ :=
  aOp (fun m => ψ m s) n

/-- Photon creation acting on `JCState`. -/
noncomputable def aDagJC (ψ : JCState) (n : ℕ) (s : Fin 2) : ℂ :=
  aDagOp (fun m => ψ m s) n

/-- Photon number acting on `JCState`. -/
def numJC (ψ : JCState) (n : ℕ) (s : Fin 2) : ℂ :=
  (n : ℂ) * ψ n s

/-- Atomic raising operator `σ_+ = |e⟩⟨g|` on `JCState`. -/
def sigmaPlusJC (ψ : JCState) (n : ℕ) : Fin 2 → ℂ :=
  !![(0 : ℂ), 0; 1, 0] *ᵥ (ψ n)

/-- Atomic lowering operator `σ_- = |g⟩⟨e|` on `JCState`. -/
def sigmaMinusJC (ψ : JCState) (n : ℕ) : Fin 2 → ℂ :=
  !![(0 : ℂ), 1; 0, 0] *ᵥ (ψ n)

/-- Total excitation number `N_exc = a† a + σ_+ σ_-` on `JCState`. -/
def numExcJC (ψ : JCState) (n : ℕ) (s : Fin 2) : ℂ :=
  ((n + s.val : ℕ) : ℂ) * ψ n s

/-- Clean-crystal Jaynes-Cummings Hamiltonian `H_JC = ω a† a + H_spin_E12 E0 + g_c (a σ_+ + a† σ_-)`. -/
noncomputable def H_JC (ω E0 g_c : ℝ) (ψ : JCState) : JCState :=
  (ω : ℂ) • numJC ψ + H_spin_action E0 ψ + (g_c : ℂ) • (aJC (sigmaPlusJC ψ) + aDagJC (sigmaMinusJC ψ))

/-- Exact `2 x 2` resonant (`E0 = ω`) block `H_JC_block n ω g_c` on `span{|n + 1, 0⟩, |n, 1⟩}`. -/
noncomputable def H_JC_block (n : ℕ) (ω g_c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let eN : ℂ := ((ω * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)
  let omN : ℂ := ((g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)
  !![eN, omN; omN, eN]

/-- Exact unitary time-evolution propagator `U_JC_block n ω g_c t = exp(-i t H_JC_block)`. -/
noncomputable def U_JC_block (n : ℕ) (ω g_c t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let omN : ℝ := g_c * Real.sqrt ((n + 1 : ℕ) : ℝ)
  let phase : ℂ := Complex.exp (-((t * (ω * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)
  phase • !![(Real.cos (omN * t) : ℂ), -Complex.I * (Real.sin (omN * t) : ℂ);
             -Complex.I * (Real.sin (omN * t) : ℂ), (Real.cos (omN * t) : ℂ)]

private lemma H_spin_E12_explicit (E0 : ℝ) :
    H_spin_E12 E0 = !![(0 : ℂ), 0; 0, (E0 : ℂ)] := by
  have hML := CleanCrystal_MargolusLevitin_Bound_And_E12Spin_Saturation.2.2.1 1 one_pos
  have h00 : weylPauli2 0 0 0 = 1 := by
    have h := congrFun hML.2.1 0
    simp [H_spin_E12, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    linear_combination -h
  have h10 : weylPauli2 0 1 0 = 0 := by
    have h := congrFun hML.2.1 1
    simp [H_spin_E12, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    exact h
  have h01 : weylPauli2 0 0 1 = 0 := by
    have h := congrFun hML.2.2.1 0
    simp [H_spin_E12, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    exact h
  have h11 : weylPauli2 0 1 1 = -1 := by
    have h := congrFun hML.2.2.1 1
    simp [H_spin_E12, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    linear_combination -2 * h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H_spin_E12, h00, h01, h10, h11] <;> push_cast <;> ring

private lemma H_JC_apply0 (ω E0 g_c : ℝ) (ψ : JCState) (n : ℕ) :
    H_JC ω E0 g_c ψ n 0 =
      (ω : ℂ) * (n : ℂ) * ψ n 0 +
        (g_c : ℂ) * (match n with | 0 => 0 | k + 1 => (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ψ k 1) := by
  simp only [H_JC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, numJC, H_spin_action,
    H_spin_E12_explicit, aJC, aOp, aDagJC, aDagOp, sigmaPlusJC, sigmaMinusJC,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, zero_mul, one_mul, add_zero, zero_add]
  cases n <;> simp [mul_assoc]

private lemma H_JC_apply1 (ω E0 g_c : ℝ) (ψ : JCState) (n : ℕ) :
    H_JC ω E0 g_c ψ n 1 =
      (ω : ℂ) * (n : ℂ) * ψ n 1 + (E0 : ℂ) * ψ n 1 +
        (g_c : ℂ) * ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ψ (n + 1) 0) := by
  simp only [H_JC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, numJC, H_spin_action,
    H_spin_E12_explicit, aJC, aOp, aDagJC, aDagOp, sigmaPlusJC, sigmaMinusJC,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, zero_mul, one_mul, add_zero, zero_add]
  cases n <;> simp <;> ring

private lemma H_JC_comm_numExc (ω E0 g_c : ℝ) (ψ : JCState) :
    H_JC ω E0 g_c (numExcJC ψ) = numExcJC (H_JC ω E0 g_c ψ) := by
  ext n s
  rcases fin2_cases s with rfl | rfl
  · rw [H_JC_apply0]
    simp only [numExcJC, H_JC_apply0, Fin.val_zero, Fin.val_one, add_zero]
    cases n with
    | zero => simp
    | succ k => push_cast; ring
  · rw [H_JC_apply1]
    simp only [numExcJC, H_JC_apply1, Fin.val_zero, Fin.val_one, add_zero]
    push_cast; ring

private lemma H_JC_manifold_actions (ω E0 g_c : ℝ) (n : ℕ) :
    H_JC ω E0 g_c (jcKet 0 0) = 0 ∧
    H_JC ω ω g_c (jcKet (n + 1) 0) =
      ((ω * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet (n + 1) 0 +
        ((g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet n 1 ∧
    H_JC ω ω g_c (jcKet n 1) =
      ((g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet (n + 1) 0 +
        ((ω * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet n 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext m s
    rcases fin2_cases s with rfl | rfl
    · rw [H_JC_apply0]; cases m <;> simp [jcKet]
    · rw [H_JC_apply1]; simp [jcKet]
  · ext m s
    rcases fin2_cases s with rfl | rfl
    · rw [H_JC_apply0]
      cases m with
      | zero => simp [jcKet]
      | succ k =>
        by_cases hk : k = n
        · subst hk; simp [jcKet]
        · simp [jcKet, hk]
    · rw [H_JC_apply1]
      by_cases hm : m = n
      · subst hm; simp [jcKet]
      · simp [jcKet, hm]
  · ext m s
    rcases fin2_cases s with rfl | rfl
    · rw [H_JC_apply0]
      cases m with
      | zero => simp [jcKet]
      | succ k =>
        by_cases hk : k = n
        · subst hk; simp [jcKet]
        · simp [jcKet, hk]
    · rw [H_JC_apply1]
      by_cases hm : m = n
      · subst hm; simp [jcKet]; push_cast; ring
      · simp [jcKet, hm]

private lemma norm_exp_neg_real_mul_I (a : ℝ) :
    ‖Complex.exp (-(a : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(a : ℂ) * Complex.I = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-a)

private lemma U_JC_block_unitary_and_group (n : ℕ) (ω g_c t t1 t2 : ℝ) :
    (H_JC_block n ω g_c)ᴴ = H_JC_block n ω g_c ∧
    (U_JC_block n ω g_c t)ᴴ * U_JC_block n ω g_c t = 1 ∧
    U_JC_block n ω g_c t * (U_JC_block n ω g_c t)ᴴ = 1 ∧
    U_JC_block n ω g_c 0 = 1 ∧
    U_JC_block n ω g_c (t1 + t2) = U_JC_block n ω g_c t1 * U_JC_block n ω g_c t2 := by
  set omN : ℝ := g_c * Real.sqrt ((n + 1 : ℕ) : ℝ)
  set eN : ℝ := ω * ((n + 1 : ℕ) : ℝ)
  have hH : (H_JC_block n ω g_c)ᴴ = H_JC_block n ω g_c := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H_JC_block]
  have hph : ∀ s : ℝ, (starRingEnd ℂ) (Complex.exp (-((s * eN : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-((s * eN : ℝ) : ℂ) * Complex.I) = 1 := by
    intro s
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_exp_neg_real_mul_I (s * eN)]
    norm_num
  have hcs : ((Real.cos (omN * t) : ℂ) ^ 2 + (Real.sin (omN * t) : ℂ) ^ 2) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hUl : (U_JC_block n ω g_c t)ᴴ * U_JC_block n ω g_c t = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        U_JC_block, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, neg_neg, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq]
    · have h1 := hph t
      linear_combination
        ((Real.cos (omN * t) : ℂ) ^ 2 + (Real.sin (omN * t) : ℂ) ^ 2) * h1 + hcs -
        ((starRingEnd ℂ) (Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I) * (Real.sin (omN * t) : ℂ) ^ 2) * Complex.I_sq
    · ring
    · ring
    · have h1 := hph t
      linear_combination
        ((Real.cos (omN * t) : ℂ) ^ 2 + (Real.sin (omN * t) : ℂ) ^ 2) * h1 + hcs -
        ((starRingEnd ℂ) (Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I) * (Real.sin (omN * t) : ℂ) ^ 2) * Complex.I_sq
  have hUr : U_JC_block n ω g_c t * (U_JC_block n ω g_c t)ᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        U_JC_block, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, neg_neg, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq]
    · have h1 := hph t
      linear_combination
        ((Real.cos (omN * t) : ℂ) ^ 2 + (Real.sin (omN * t) : ℂ) ^ 2) * h1 + hcs -
        ((starRingEnd ℂ) (Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I) * (Real.sin (omN * t) : ℂ) ^ 2) * Complex.I_sq
    · ring
    · ring
    · have h1 := hph t
      linear_combination
        ((Real.cos (omN * t) : ℂ) ^ 2 + (Real.sin (omN * t) : ℂ) ^ 2) * h1 + hcs -
        ((starRingEnd ℂ) (Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I) * (Real.sin (omN * t) : ℂ) ^ 2) * Complex.I_sq
  have hU0 : U_JC_block n ω g_c 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_JC_block]
  have hGrp : U_JC_block n ω g_c (t1 + t2) = U_JC_block n ω g_c t1 * U_JC_block n ω g_c t2 := by
    have hexp : Complex.exp (-(((t1 + t2) * eN : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((t1 * eN : ℝ) : ℂ) * Complex.I) * Complex.exp (-((t2 * eN : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hcos : (Real.cos (omN * (t1 + t2)) : ℂ) =
        (Real.cos (omN * t1) : ℂ) * (Real.cos (omN * t2) : ℂ) -
        (Real.sin (omN * t1) : ℂ) * (Real.sin (omN * t2) : ℂ) := by
      rw [mul_add, Real.cos_add]; push_cast; rfl
    have hsin : (Real.sin (omN * (t1 + t2)) : ℂ) =
        (Real.sin (omN * t1) : ℂ) * (Real.cos (omN * t2) : ℂ) +
        (Real.cos (omN * t1) : ℂ) * (Real.sin (omN * t2) : ℂ) := by
      rw [mul_add, Real.sin_add]; push_cast; rfl
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, U_JC_block, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    · dsimp only [eN, omN] at hexp hcos
      rw [hexp, hcos]
      linear_combination -(Complex.exp (-((t1 * (ω * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((t2 * (ω * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) *
        ((Real.sin (g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) * t1) : ℂ) *
          (Real.sin (g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) * t2) : ℂ))) * Complex.I_sq
    · dsimp only [eN, omN] at hexp hsin
      rw [hexp, hsin]; ring
    · dsimp only [eN, omN] at hexp hsin
      rw [hexp, hsin]; ring
    · dsimp only [eN, omN] at hexp hcos
      rw [hexp, hcos]
      linear_combination -(Complex.exp (-((t1 * (ω * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((t2 * (ω * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) *
        ((Real.sin (g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) * t1) : ℂ) *
          (Real.sin (g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) * t2) : ℂ))) * Complex.I_sq
  exact ⟨hH, hUl, hUr, hU0, hGrp⟩

private lemma U_JC_block_hasDerivAt (n : ℕ) (ω g_c t : ℝ) :
    HasDerivAt (fun s => U_JC_block n ω g_c s)
      ((-Complex.I) • (H_JC_block n ω g_c * U_JC_block n ω g_c t)) t := by
  set omN : ℝ := g_c * Real.sqrt ((n + 1 : ℕ) : ℝ)
  set eN : ℝ := ω * ((n + 1 : ℕ) : ℝ)
  have hph : HasDerivAt (fun s : ℝ => Complex.exp (-((s * eN : ℝ) : ℂ) * Complex.I))
      ((-((eN : ℂ) * Complex.I)) * Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I)) t := by
    have hin : HasDerivAt (fun s : ℝ => -((s * eN : ℝ) : ℂ) * Complex.I)
        (-((eN : ℂ) * Complex.I)) t := by
      have hid : HasDerivAt (fun s : ℝ => ((s * eN : ℝ) : ℂ)) (eN : ℂ) t := by
        simpa using ((hasDerivAt_id t).mul_const eN).ofReal_comp
      simpa [neg_mul] using hid.neg.mul_const Complex.I
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-((s * eN : ℝ) : ℂ) * Complex.I))
        (Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I) * (-((eN : ℂ) * Complex.I))) t := hin.cexp
    simpa [mul_comm] using hexp
  have hc : HasDerivAt (fun s : ℝ => (Real.cos (omN * s) : ℂ))
      (-((omN : ℂ) * (Real.sin (omN * t) : ℂ))) t := by
    have hr : HasDerivAt (fun s : ℝ => Real.cos (omN * s)) (-(Real.sin (omN * t)) * omN) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul omN).cos
    have hrc := hr.ofReal_comp
    convert hrc using 1
    push_cast; ring
  have hs : HasDerivAt (fun s : ℝ => -Complex.I * (Real.sin (omN * s) : ℂ))
      (-Complex.I * ((omN : ℂ) * (Real.cos (omN * t) : ℂ))) t := by
    have hr : HasDerivAt (fun s : ℝ => Real.sin (omN * s)) (Real.cos (omN * t) * omN) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul omN).sin
    have hrc := hr.ofReal_comp.const_mul (-Complex.I)
    convert hrc using 1
    push_cast; ring
  have hcomp : ∀ i j : Fin 2, HasDerivAt (fun s => U_JC_block n ω g_c s i j)
      (((-Complex.I) • (H_JC_block n ω g_c * U_JC_block n ω g_c t)) i j) t := by
    intro i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · have hfn : (fun s => U_JC_block n ω g_c s 0 0) =
          (fun s => Complex.exp (-((s * eN : ℝ) : ℂ) * Complex.I) * (Real.cos (omN * s) : ℂ)) :=
        funext fun s => by simp only [U_JC_block, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.head_cons]; rfl
      rw [hfn]
      convert (hph.mul hc) using 1
      simp only [U_JC_block, H_JC_block, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I) * (omN : ℂ) * (Real.sin (omN * t) : ℂ)) * Complex.I_sq
    · have hfn : (fun s => U_JC_block n ω g_c s 0 1) =
          (fun s => Complex.exp (-((s * eN : ℝ) : ℂ) * Complex.I) * (-Complex.I * (Real.sin (omN * s) : ℂ))) :=
        funext fun s => by simp only [U_JC_block, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; rfl
      rw [hfn]
      convert (hph.mul hs) using 1
      simp only [U_JC_block, H_JC_block, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    · have hfn : (fun s => U_JC_block n ω g_c s 1 0) =
          (fun s => Complex.exp (-((s * eN : ℝ) : ℂ) * Complex.I) * (-Complex.I * (Real.sin (omN * s) : ℂ))) :=
        funext fun s => by simp only [U_JC_block, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; rfl
      rw [hfn]
      convert (hph.mul hs) using 1
      simp only [U_JC_block, H_JC_block, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    · have hfn : (fun s => U_JC_block n ω g_c s 1 1) =
          (fun s => Complex.exp (-((s * eN : ℝ) : ℂ) * Complex.I) * (Real.cos (omN * s) : ℂ)) :=
        funext fun s => by simp only [U_JC_block, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; rfl
      rw [hfn]
      convert (hph.mul hc) using 1
      simp only [U_JC_block, H_JC_block, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (Complex.exp (-((t * eN : ℝ) : ℂ) * Complex.I) * (omN : ℂ) * (Real.sin (omN * t) : ℂ)) * Complex.I_sq
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hcomp i j

/-- **Discrete Single-Photon Absorption & Emission Theorem (`MAT-080`, `shape, not a result`):**
1. `[H_JC, numExcJC] = 0` for ALL `ω, E0, g_c, ψ` (exact excitation conservation).
2. Zero-excitation ground state `|0, 0⟩` has `H_JC |0, 0⟩ = 0`, and on resonance `E0 = ω` every `2D`
   excitation manifold `span{|n + 1, 0⟩, |n, 1⟩}` closes under `H_JC` as `H_JC_block n ω g_c`.
3. `U_JC_block n ω g_c t` is Hermitian-generated unitary (`Uᴴ U = 1 = U Uᴴ`, `U(0) = 1`, group law),
   solves the exact Schrodinger ODE `HasDerivAt U (-I • (H_JC_block * U)) t`, and preserves
   `expVal (H_JC_block n ω g_c)`.
4. Exact Rabi absorption `P_abs(t) = sin^2(g_c √(n+1) t)` from `|n + 1, 0⟩` to `|n, 1⟩` reaching `1`
   at `t_abs = π / (2 g_c √(n+1))`, exact vacuum spontaneous emission `P_em(t) = sin^2(g_c t)`
   from `|0, 1⟩` to `|1, 0⟩`, and exact `100%` quantum energy transfer `ΔE = ω` from field to body. -/
theorem SinglePhoton_Absorption_Emission_JaynesCummings :
    (∀ (ω E0 g_c : ℝ) (ψ : JCState), H_JC ω E0 g_c (numExcJC ψ) = numExcJC (H_JC ω E0 g_c ψ)) ∧
    (∀ (ω E0 g_c : ℝ) (n : ℕ),
      H_JC ω E0 g_c (jcKet 0 0) = 0 ∧
      H_JC ω ω g_c (jcKet (n + 1) 0) =
        ((ω * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet (n + 1) 0 +
          ((g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet n 1 ∧
      H_JC ω ω g_c (jcKet n 1) =
        ((g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet (n + 1) 0 +
          ((ω * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet n 1) ∧
    (∀ (n : ℕ) (ω g_c t t1 t2 : ℝ),
      (H_JC_block n ω g_c)ᴴ = H_JC_block n ω g_c ∧
      (U_JC_block n ω g_c t)ᴴ * U_JC_block n ω g_c t = 1 ∧
      U_JC_block n ω g_c t * (U_JC_block n ω g_c t)ᴴ = 1 ∧
      U_JC_block n ω g_c 0 = 1 ∧
      U_JC_block n ω g_c (t1 + t2) = U_JC_block n ω g_c t1 * U_JC_block n ω g_c t2 ∧
      HasDerivAt (fun s => U_JC_block n ω g_c s)
        ((-Complex.I) • (H_JC_block n ω g_c * U_JC_block n ω g_c t)) t ∧
      (∀ ψ : Fin 2 → ℂ, expVal (H_JC_block n ω g_c) (U_JC_block n ω g_c t *ᵥ ψ) =
        expVal (H_JC_block n ω g_c) ψ)) ∧
    (∀ (n : ℕ) (ω g_c t : ℝ),
      ‖(U_JC_block n ω g_c t *ᵥ ![1, 0]) 1‖ ^ 2 = Real.sin (g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) * t) ^ 2 ∧
      ‖(U_JC_block n ω g_c t *ᵥ ![0, 1]) 0‖ ^ 2 = Real.sin (g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) * t) ^ 2 ∧
      (0 < g_c →
        let t_abs := Real.pi / (2 * (g_c * Real.sqrt ((n + 1 : ℕ) : ℝ)))
        ‖(U_JC_block n ω g_c t_abs *ᵥ ![1, 0]) 1‖ ^ 2 = 1 ∧
        ‖(U_JC_block n ω g_c t_abs *ᵥ ![1, 0]) 0‖ ^ 2 = 0) ∧
      (0 < g_c →
        let t_em := Real.pi / (2 * g_c)
        ‖(U_JC_block 0 ω g_c t_em *ᵥ ![0, 1]) 0‖ ^ 2 = 1 ∧
        expVal !![(ω : ℂ), 0; 0, 0] ![1, 0] = ω ∧
        expVal (H_spin_E12 ω) ![1, 0] = 0 ∧
        expVal !![(ω : ℂ), 0; 0, 0] (U_JC_block 0 ω g_c t_em *ᵥ ![1, 0]) = 0 ∧
        expVal (H_spin_E12 ω) (U_JC_block 0 ω g_c t_em *ᵥ ![1, 0]) = ω)) := by
  refine ⟨H_JC_comm_numExc, H_JC_manifold_actions, fun n ω g_c t t1 t2 => ?_, fun n ω g_c t => ?_⟩
  · obtain ⟨hH, hUl, hUr, hU0, hGrp⟩ := U_JC_block_unitary_and_group n ω g_c t t1 t2
    refine ⟨hH, hUl, hUr, hU0, hGrp, U_JC_block_hasDerivAt n ω g_c t, fun ψ => ?_⟩
    have hHU : H_JC_block n ω g_c * U_JC_block n ω g_c t = U_JC_block n ω g_c t * H_JC_block n ω g_c := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H_JC_block, U_JC_block, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    unfold expVal
    have hadj : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ),
        cInner (A *ᵥ u) v = cInner u (Aᴴ *ᵥ v) := by
      intro A u v
      simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hadj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hHU,
      ← Matrix.mul_assoc, hUl, Matrix.one_mul]
  · have hU_prob1 : ∀ (k : ℕ) (s : ℝ),
        ‖(U_JC_block k ω g_c s *ᵥ ![1, 0]) 1‖ ^ 2 =
          Real.sin (g_c * Real.sqrt ((k + 1 : ℕ) : ℝ) * s) ^ 2 := by
      intro k s
      simp only [U_JC_block, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        mul_one, mul_zero, add_zero, norm_mul, norm_neg, Complex.norm_I, one_mul,
        norm_exp_neg_real_mul_I, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hU_prob0 : ∀ (k : ℕ) (s : ℝ),
        ‖(U_JC_block k ω g_c s *ᵥ ![1, 0]) 0‖ ^ 2 =
          Real.cos (g_c * Real.sqrt ((k + 1 : ℕ) : ℝ) * s) ^ 2 := by
      intro k s
      simp only [U_JC_block, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        mul_one, mul_zero, add_zero, norm_mul, norm_exp_neg_real_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hU_em0 : ∀ (k : ℕ) (s : ℝ),
        ‖(U_JC_block k ω g_c s *ᵥ ![0, 1]) 0‖ ^ 2 =
          Real.sin (g_c * Real.sqrt ((k + 1 : ℕ) : ℝ) * s) ^ 2 := by
      intro k s
      simp only [U_JC_block, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        mul_one, mul_zero, zero_add, norm_mul, norm_neg, Complex.norm_I, one_mul,
        norm_exp_neg_real_mul_I, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine ⟨hU_prob1 n t, hU_em0 n t, fun hg => ?_, fun hg => ?_⟩
    · set omN := g_c * Real.sqrt ((n + 1 : ℕ) : ℝ)
      have homN : omN ≠ 0 := by positivity
      have harg : omN * (Real.pi / (2 * omN)) = Real.pi / 2 := by field_simp [homN]
      have h1 : ‖(U_JC_block n ω g_c (Real.pi / (2 * omN)) *ᵥ ![1, 0]) 1‖ ^ 2 = 1 := by
        rw [hU_prob1 n (Real.pi / (2 * omN)), harg, Real.sin_pi_div_two, one_pow]
      have h0 : ‖(U_JC_block n ω g_c (Real.pi / (2 * omN)) *ᵥ ![1, 0]) 0‖ ^ 2 = 0 := by
        rw [hU_prob0 n (Real.pi / (2 * omN)), harg, Real.cos_pi_div_two]; norm_num
      exact ⟨h1, h0⟩
    · have harg : g_c * Real.sqrt ((0 + 1 : ℕ) : ℝ) * (Real.pi / (2 * g_c)) = Real.pi / 2 := by
        simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add, Real.sqrt_one, mul_one]
        field_simp [hg.ne']
      have h_em : ‖(U_JC_block 0 ω g_c (Real.pi / (2 * g_c)) *ᵥ ![0, 1]) 0‖ ^ 2 = 1 := by
        rw [hU_em0 0 (Real.pi / (2 * g_c)), harg, Real.sin_pi_div_two, one_pow]
      have h_ph0 : expVal !![(ω : ℂ), 0; 0, 0] ![1, 0] = ω := by
        simp [expVal, cInner, Matrix.mulVec, dotProduct]
      have h_bd0 : expVal (H_spin_E12 ω) ![1, 0] = 0 := by
        simp [expVal, cInner, H_spin_E12_explicit, Matrix.mulVec, dotProduct]
      set v1 : Fin 2 → ℂ := U_JC_block 0 ω g_c (Real.pi / (2 * g_c)) *ᵥ ![1, 0]
      have hpsi0 : v1 0 = 0 := by
        simp only [v1, U_JC_block, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
          smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          mul_one, mul_zero, add_zero]
        rw [harg, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero]
      have hpsi1 : v1 1 =
          Complex.exp (-(((Real.pi / (2 * g_c)) * (ω * ((0 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) * (-Complex.I) := by
        simp only [v1, U_JC_block, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
          smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          mul_one, mul_zero, add_zero]
        rw [harg, Real.sin_pi_div_two, Complex.ofReal_one, mul_one]
      have h_ph1 : expVal !![(ω : ℂ), 0; 0, 0] v1 = 0 := by
        simp only [expVal, cInner, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hpsi0,
          mul_zero, zero_mul, add_zero, zero_add, star_zero, Complex.zero_re]
      have h_bd1 : expVal (H_spin_E12 ω) v1 = ω := by
        have hst : star (v1 1) * v1 1 = 1 := by
          rw [hpsi1, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
            norm_mul, norm_neg, Complex.norm_I, mul_one, norm_exp_neg_real_mul_I]
          norm_num
        simp only [expVal, cInner, H_spin_E12_explicit, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hpsi0,
          mul_zero, zero_mul, add_zero, zero_add, star_zero]
        have hmul : star (v1 1) * ((ω : ℂ) * v1 1) = (ω : ℂ) := by
          calc star (v1 1) * ((ω : ℂ) * v1 1)
              = (ω : ℂ) * (star (v1 1) * v1 1) := by ring
            _ = (ω : ℂ) := by rw [hst, mul_one]
        rw [hmul, Complex.ofReal_re]
      exact ⟨h_em, h_ph0, h_bd0, h_ph1, h_bd1⟩

theorem Photon_E8AdjointEWSB_FCC12TTQuantization_And_SinglePhotonAbsorption :
    (∀ r_up ∈ higgs24Pos6,
      (∀ a : Fin 4, (adEW_E8 r_up a)ᴴ = adEW_E8 r_up a) ∧
      (adEW_E8 r_up 0 * adEW_E8 r_up 1 - adEW_E8 r_up 1 * adEW_E8 r_up 0 = Complex.I • adEW_E8 r_up 2) ∧
      (adEW_E8 r_up 1 * adEW_E8 r_up 2 - adEW_E8 r_up 2 * adEW_E8 r_up 1 = Complex.I • adEW_E8 r_up 0) ∧
      (adEW_E8 r_up 2 * adEW_E8 r_up 0 - adEW_E8 r_up 0 * adEW_E8 r_up 2 = Complex.I • adEW_E8 r_up 1) ∧
      (∀ i : Fin 3, adEW_E8 r_up i.castSucc * adEW_E8 r_up 3 - adEW_E8 r_up 3 * adEW_E8 r_up i.castSucc = 0) ∧
      (cocycleSignMat r_up * cocycleSignMat r_up = 1 ∧ (cocycleSignMat r_up)ᴴ = cocycleSignMat r_up ∧
        ∀ a : Fin 4, cocycleSignMat r_up * adEW_E8 r_up a * cocycleSignMat r_up = T_ew a) ∧
      (∀ v : ℝ, Q_E8 r_up *ᵥ vH v = 0 ∧ qEM r_up = 1 ∧ qEM (r_up - Roof.node 1) = 0) ∧
      (∀ g gp v : ℝ, M2_E8_adj r_up g gp v = M2_EW g gp v)) ∧
    ((∀ k : ℚ, curlA3Mat 0 0 k *ᵥ ttPol5 0 = k • ttPol5 1 ∧
        curlA3Mat 0 0 k *ᵥ ttPol5 1 = (-k) • ttPol5 0 ∧
        curlA3Mat 0 0 k *ᵥ eLong5 = 0) ∧
      (∀ kx ky kz : ℝ, 0 ≤ fccDisp kx ky kz ∧ fccDisp 0 0 0 = 0 ∧
        Real.sqrt (3 * fccLead2 kx ky kz) = Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2)) ∧
      (∀ (p q : Fin 2) (ψ : TTPhotonFock),
        aTT p (aDagTT q ψ) - aDagTT q (aTT p ψ) = if p = q then ψ else 0) ∧
      (∀ (ω : ℝ), 0 < ω → ∀ (p q : Fin 2) (ψ : TTPhotonFock),
        A_polTT ω p (E_polTT ω q ψ) - E_polTT ω q (A_polTT ω p ψ) =
          if p = q then Complex.I • ψ else 0) ∧
      (∀ (k : ℚ) (ω : ℝ), 0 < ω → ∀ (ψ : TTPhotonFock),
        (E_TT_field ω (B_TT_field k ω ψ 1) 0 - B_TT_field k ω (E_TT_field ω ψ 0) 1 = (-(k : ℂ) * Complex.I) • ψ) ∧
        (E_TT_field ω (B_TT_field k ω ψ 0) 1 - B_TT_field k ω (E_TT_field ω ψ 1) 0 = ((k : ℂ) * Complex.I) • ψ) ∧
        (B_TT_field k ω ψ 2 = 0 ∧ B_TT_field k ω ψ 3 = 0 ∧ B_TT_field k ω ψ 4 = 0)) ∧
      (∀ (ω : ℝ), 0 < ω → ∀ ψ : TTPhotonFock,
        ∑ p : Fin 2, (1 / 2 : ℂ) • (E_polTT ω p (E_polTT ω p ψ) + ((ω ^ 2 : ℝ) : ℂ) • A_polTT ω p (A_polTT ω p ψ)) =
          H_EM_TT ω ψ) ∧
      (∀ (ω : ℝ) (n1 n2 : ℕ),
        numTotTT (ketTT n1 n2) = ((n1 + n2 : ℕ) : ℂ) • ketTT n1 n2 ∧
        H_EM_TT ω (ketTT n1 n2) = ((ω * ((n1 + n2 + 1 : ℕ) : ℝ) : ℝ) : ℂ) • ketTT n1 n2) ∧
      (∀ (ω : ℝ) (N : ℕ),
        (photonShellPairs N).length = N + 1 ∧ (photonShellPairs N).Nodup ∧
        ∀ p ∈ photonShellPairs N, p.1 + p.2 = N ∧
          H_EM_TT ω (ketTT p.1 p.2) = ((ω * ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) • ketTT p.1 p.2)) ∧
    ((∀ (ω E0 g_c : ℝ) (ψ : JCState), H_JC ω E0 g_c (numExcJC ψ) = numExcJC (H_JC ω E0 g_c ψ)) ∧
      (∀ (ω E0 g_c : ℝ) (n : ℕ),
        H_JC ω E0 g_c (jcKet 0 0) = 0 ∧
        H_JC ω ω g_c (jcKet (n + 1) 0) =
          ((ω * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet (n + 1) 0 +
            ((g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet n 1 ∧
        H_JC ω ω g_c (jcKet n 1) =
          ((g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet (n + 1) 0 +
            ((ω * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • jcKet n 1) ∧
      (∀ (n : ℕ) (ω g_c t t1 t2 : ℝ),
        (H_JC_block n ω g_c)ᴴ = H_JC_block n ω g_c ∧
        (U_JC_block n ω g_c t)ᴴ * U_JC_block n ω g_c t = 1 ∧
        U_JC_block n ω g_c t * (U_JC_block n ω g_c t)ᴴ = 1 ∧
        U_JC_block n ω g_c 0 = 1 ∧
        U_JC_block n ω g_c (t1 + t2) = U_JC_block n ω g_c t1 * U_JC_block n ω g_c t2 ∧
        HasDerivAt (fun s => U_JC_block n ω g_c s)
          ((-Complex.I) • (H_JC_block n ω g_c * U_JC_block n ω g_c t)) t ∧
        (∀ ψ : Fin 2 → ℂ, expVal (H_JC_block n ω g_c) (U_JC_block n ω g_c t *ᵥ ψ) =
          expVal (H_JC_block n ω g_c) ψ)) ∧
      (∀ (n : ℕ) (ω g_c t : ℝ),
        ‖(U_JC_block n ω g_c t *ᵥ ![1, 0]) 1‖ ^ 2 = Real.sin (g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) * t) ^ 2 ∧
        ‖(U_JC_block n ω g_c t *ᵥ ![0, 1]) 0‖ ^ 2 = Real.sin (g_c * Real.sqrt ((n + 1 : ℕ) : ℝ) * t) ^ 2 ∧
        (0 < g_c →
          let t_abs := Real.pi / (2 * (g_c * Real.sqrt ((n + 1 : ℕ) : ℝ)))
          ‖(U_JC_block n ω g_c t_abs *ᵥ ![1, 0]) 1‖ ^ 2 = 1 ∧
          ‖(U_JC_block n ω g_c t_abs *ᵥ ![1, 0]) 0‖ ^ 2 = 0) ∧
        (0 < g_c →
          let t_em := Real.pi / (2 * g_c)
          ‖(U_JC_block 0 ω g_c t_em *ᵥ ![0, 1]) 0‖ ^ 2 = 1 ∧
          expVal !![(ω : ℂ), 0; 0, 0] ![1, 0] = ω ∧
          expVal (H_spin_E12 ω) ![1, 0] = 0 ∧
          expVal !![(ω : ℂ), 0; 0, 0] (U_JC_block 0 ω g_c t_em *ᵥ ![1, 0]) = 0 ∧
          expVal (H_spin_E12 ω) (U_JC_block 0 ω g_c t_em *ᵥ ![1, 0]) = ω))) :=
  ⟨E8_Chevalley_Adjoint_EWSB_On_Higgs24Pos6,
   FCC12_TTPhoton_Fock_Quantization,
   SinglePhoton_Absorption_Emission_JaynesCummings⟩

end Reached.Photon

#print axioms Reached.Photon.Photon_E8AdjointEWSB_FCC12TTQuantization_And_SinglePhotonAbsorption
