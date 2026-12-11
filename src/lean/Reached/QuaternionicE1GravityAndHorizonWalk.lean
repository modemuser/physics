import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.StandardModelBase
import Reached.SchwarzschildAndEinstein
import Reached.HorizonThermodynamics
import Reached.DegeneracyPressure

/-!
# Quaternionic `E_1`, Complex-Time Double Copy (`alpha_1 = 0`, `gamma = 1`), Unitary Cayley Painleve-Gullstrand Walk, and Fermionic Hawking Spectrum (`K1b`, `W2-1`, `W4-3`)

**Records:** CRY-176, CRY-180, CRY-464
**Shows:**
- **§1 Quaternionic `E_1` (`SU(2)`) + Complex Time (`i_c`) & Painleve-Gullstrand Horizon Identity (`K1b`):**
- Real quaternions `H = Fin 4 -> R` (`qmulR`, `qconjR`, `qnorm Sq R`) and complexified biquaternions `C (x) H = Fin 4 -> C` (`qmulC`, `qconjC`, `qnorm C`) represented explicitly in `M_2(C)` via `E_{12}` Pauli matrices (`BellAndSpeedLimit.weylPauli2`).
- Euclidean-to-Lorentzian complex-time flip (algebraic 4-tuple Fourier symbols, not differential operators): over real `H`, `q_conj * q = |q|^2 >= 0` (elliptic `dt^2 + |dx|^2`), whereas setting `q_0 = i_c * tau` flips `q_conj * q` and `D_L * D_R` to exact Lorentzian Minkowski signature `(-, +, +, +)`: `-(tau^2) + x^2 +.
- Exact unit-quaternion `E_1` Painleve-Gullstrand river identity wired to `SchwarzschildAndEinstein` (`alphaE1`, `omegaE1`, `psiE1`, `lapseIso`, `arealRadiusIso`, `horizonAreal`): `1 - (alphaE1 U / omegaE1 U)^2 = 2 * U / (psiE1 U)^2 = (omegaE1 U - alphaE1 U) / (omegaE1 U)^2 = r_s / R`.
- Unit-quaternion PG state `q_PG(N, v)` (`N^2 + v^2 = 1 <-> v^2 = r_s / R`) and exact complex-time continuation `N_C = I * sqrt(r_s / R - 1)` inside `0 < R < r_s` preserving `N_C^2 + v_C^2 = 1` identically across `R > r_s`, `R = r_s`, and `0 < R < r_s` while `N_C^2 = 1 - r_s / R < 0`.
**Does not show:**
- Continuum diffeomorphisms, continuum dispersion limit of `H_PG` (note `v` in §1 has `c_outPG = -v + 1` inward while §3 `H_PG v` covers arbitrary signed `v : Fin N -> R`), deriving the thermal Bogoliubov ratio `|beta|^2 / |alpha|^2 = exp(-omega / T_H)` or `Phi_Dirac := 2 * Phi_Weyl` dynamically from `U_Cayley dt (H_PG.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/CasiniBekensteinSecondLawAndHolography, Reached/QuaternionicE1GravityAndHorizonWalk, Reached/Z5AnarchyDW45EscapeAndBlochHorizonNoGo] is a top-down target specification.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Horizon Inversion And Lattice Turnaround, Reached/QuaternionicE1GravityAndHorizonWalk, Reached/SingularitiesFCC12LichnerowiczAndDynamical4DEinstein,.
**Rests on:** none (mathematics only)
-/

namespace Reached.QuaternionicE1GravityAndHorizonWalk

open Physics.SpaceTime Physics.Particles

open Matrix BigOperators Filter Topology MeasureTheory Set
open scoped Kronecker Topology
open Physics.SpaceTime.Core
open Physics.Particles.StandardModelBase
open Reached.SchwarzschildAndEinstein
open Reached.HorizonThermodynamics
open Reached.DegeneracyPressure
open Physics.Particles.E10126AndE11E12GravityLine

/-! ## §0 Local Finite-Index & Inner-Product Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma cNormSq_smul_complex {ι : Type*} [Fintype ι] (z : ℂ) (u : ι → ℂ) :
    cNormSq (z • u) = ‖z‖ ^ 2 * cNormSq u := by
  simp only [cNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

private lemma starRingEnd_eq_star (z : ℂ) : starRingEnd ℂ z = star z := rfl

private lemma cInner_hermitian_real {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (hH : Hᴴ = H) (ψ : ι → ℂ) :
    (cInner ψ (H *ᵥ ψ)).im = 0 := by
  have h1 : star (cInner ψ (H *ᵥ ψ)) = cInner (H *ᵥ ψ) ψ := (cInner_conj_symm ψ (H *ᵥ ψ)).symm
  have h2 : cInner (H *ᵥ ψ) ψ = cInner ψ (H *ᵥ ψ) := by
    rw [cInner_adjoint, hH]
  have hst : star (cInner ψ (H *ᵥ ψ)) = cInner ψ (H *ᵥ ψ) := h1.trans h2
  have him := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-! ## §1 Quaternionic `E_1` (`SU(2)`), Complex Time (`i_c`), and Painleve-Gullstrand Horizon Identity (`K1b`) -/

/-- Real quaternion multiplication on `H = Fin 4 -> R` (`(q_0, q_1, q_2, q_3)`). -/
def qmulR (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

/-- Real quaternion conjugate `(q_0, -q_1, -q_2, -q_3)`. -/
def qconjR (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0, -q 1, -q 2, -q 3]

/-- Euclidean quaternion squared norm `q_0^2 + q_1^2 + q_2^2 + q_3^2`. -/
def qnormSqR (q : Fin 4 → ℝ) : ℝ :=
  q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

/-- Complexified biquaternion multiplication on `C (x) H = Fin 4 -> C`. -/
def qmulC (p q : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

/-- Biquaternion conjugation flipping `(i, j, k)` while keeping complex time `i_c` fixed. -/
def qconjC (q : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![q 0, -q 1, -q 2, -q 3]

/-- Biquaternion quadratic norm `q_0^2 + q_1^2 + q_2^2 + q_3^2` in `C`. -/
def qnormC (q : Fin 4 → ℂ) : ℂ :=
  q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

/-- `2 x 2` `M_2(C)` representation of `C (x) H` via `1 -> I_2`, `i -> -i_c sigma_1`,
`j -> -i_c sigma_2`, `k -> -i_c sigma_3` (matching `BellAndSpeedLimit.weylPauli2`). -/
noncomputable def biquatMat (q : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  q 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((-Complex.I) * q 1) • BellAndSpeedLimit.weylPauli2 1 +
    ((-Complex.I) * q 2) • BellAndSpeedLimit.weylPauli2 2 +
    ((-Complex.I) * q 3) • BellAndSpeedLimit.weylPauli2 0

/-- Real first-order Euclidean quaternion Dirac operator `D_H = d_t + i d_x + j d_y + k d_z`. -/
def D_quatR (dt dx dy dz : ℝ) : Fin 4 → ℝ := ![dt, dx, dy, dz]

/-- Complex-time biquaternion Dirac operator `D_R = i_c d_tau + i d_x + j d_y + k d_z`. -/
def D_biquatR (dtau dx dy dz : ℝ) : Fin 4 → ℂ := ![Complex.I * (dtau : ℂ), dx, dy, dz]

/-- Quaternion-conjugate complex-time operator `D_L = qconjC D_R`. -/
def D_biquatL (dtau dx dy dz : ℝ) : Fin 4 → ℂ := qconjC (D_biquatR dtau dx dy dz)

/-- `2 x 2` matrix realization of `D_L` (`C (x) H = M_2(C)`). -/
noncomputable def D_L_mat (dtau dx dy dz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  biquatMat (D_biquatL dtau dx dy dz)

/-- `2 x 2` matrix realization of `D_R` (`C (x) H = M_2(C)`). -/
noncomputable def D_R_mat (dtau dx dy dz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  biquatMat (D_biquatR dtau dx dy dz)

/-- Unit imaginary quaternion `u_hat = (0, u_0, u_1, u_2)` in `H`. -/
def uQuatR (u : Fin 3 → ℝ) : Fin 4 → ℝ := ![0, u 0, u 1, u 2]

/-- Real unit-quaternion Painleve-Gullstrand state `q_PG(N, v) = N + v u_hat`. -/
def q_PG (N v : ℝ) (u : Fin 3 → ℝ) : Fin 4 → ℝ := ![N, v * u 0, v * u 1, v * u 2]

/-- Complexified biquaternion Painleve-Gullstrand state `q_PG_C(N, v) = N + v u_hat`. -/
def q_PG_C (N v : ℂ) (u : Fin 3 → ℝ) : Fin 4 → ℂ :=
  ![N, v * (u 0 : ℂ), v * (u 1 : ℂ), v * (u 2 : ℂ)]

/-- Piecewise complex-time PG lapse across the horizon: real `sqrt(1 - r_s/R)` for `R >= r_s`,
complex-time rotated `I * sqrt(r_s/R - 1)` inside `0 < R < r_s`. -/
noncomputable def N_PG_C (r_s R : ℝ) : ℂ :=
  if R < r_s then Complex.I * ((Real.sqrt (r_s / R - 1) : ℝ) : ℂ)
  else ((Real.sqrt (1 - r_s / R) : ℝ) : ℂ)

/-- `1+1D` Painleve-Gullstrand radial metric `ds^2 = -(1 - v^2) dt^2 + 2 v dt dr + dr^2`. -/
def g_PG (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 - v ^ 2), v; v, 1]

/-- Exact analytic inverse of `g_PG v` for ALL `v : R`. -/
def g_PG_inv (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, v; v, 1 - v ^ 2]

/-- Outgoing Painleve-Gullstrand radial null velocity `dr/dt = -v + 1`. -/
def c_outPG (v : ℝ) : ℝ := -v + 1

/-- Infalling Painleve-Gullstrand radial null velocity `dr/dt = -v - 1`. -/
def c_inPG (v : ℝ) : ℝ := -v - 1

private lemma biquatMat_entries (q : Fin 4 → ℂ) :
    biquatMat q =
      !![q 0 - Complex.I * q 3, -Complex.I * q 1 - q 2;
         -Complex.I * q 1 + q 2, q 0 + Complex.I * q 3] := by
  have hp := BellAndSpeedLimit.CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.2.2.1.2.2.2
  have hp0 : BellAndSpeedLimit.weylPauli2 0 = ![![(1 : ℂ), 0], ![0, -1]] := hp.1
  have hp1 : BellAndSpeedLimit.weylPauli2 1 = ![![(0 : ℂ), 1], ![1, 0]] := hp.2.1
  have hp2 : BellAndSpeedLimit.weylPauli2 2 = ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]] := hp.2.2
  unfold biquatMat
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [hp0, hp1, hp2]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
  · ring
  · linear_combination q 2 * Complex.I_sq
  · linear_combination -q 2 * Complex.I_sq

private lemma biquatMat_mul_clean (p q : Fin 4 → ℂ) :
    biquatMat (qmulC p q) = biquatMat p * biquatMat q := by
  rw [biquatMat_entries, biquatMat_entries, biquatMat_entries]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [qmulC, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -(p 1 * q 1 + p 3 * q 3) * hI2
  · linear_combination (p 1 * q 3 - p 3 * q 1) * hI2
  · linear_combination -(p 1 * q 3 - p 3 * q 1) * hI2
  · linear_combination -(p 1 * q 1 + p 3 * q 3) * hI2

private lemma biquatMat_real_conjTranspose (q : Fin 4 → ℝ) :
    (biquatMat (fun i => (q i : ℂ)))ᴴ = biquatMat (qconjC (fun i => (q i : ℂ))) := by
  rw [biquatMat_entries, biquatMat_entries]
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [Matrix.conjTranspose_apply, qconjC]
  all_goals ring

private lemma qmulC_conj_self (q : Fin 4 → ℂ) :
    qmulC (qconjC q) q = ![qnormC q, 0, 0, 0] := by
  ext i
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp [qmulC, qconjC, qnormC] <;> ring

private lemma qmulR_conj_self (q : Fin 4 → ℝ) :
    qmulR (qconjR q) q = ![qnormSqR q, 0, 0, 0] := by
  ext i
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp [qmulR, qconjR, qnormSqR] <;> ring

/-- **Theorem 1 (`QuaternionicE1_ComplexTime_LorentzFlip_And_PGHorizon`, `K1b`, `shape, not a result`):**
1. Euclidean real `H` (`SU(2)`) vs Lorentzian complex-time `C (x) H` (`M_2(C)`): `biquatMat` is an exact
   algebra homomorphism sending real unit quaternions into `SU(2)`, real `D_H^* D_H` to Euclidean
   `dt^2 + dx^2 + dy^2 + dz^2 >= 0`, and complex-time `D_L * D_R` to exact Minkowski signature
   `-(dtau^2) + dx^2 + dy^2 + dz^2`.
2. Exact unit-quaternion `E_1` PG river identity wired to `SchwarzschildAndEinstein` (`alphaE1`,
   `omegaE1`, `psiE1`, `lapseIso`, `arealRadiusIso`, `horizonAreal`): `1 - (alpha/omega)^2 = r_s/R`
   and complex-time continuation `N_PG_C^2 + v_C^2 = 1` uniformly across `R > r_s`, `R = r_s`, and `0 < R < r_s`.
3. Non-degenerate `1+1D` PG metric `det(g_PG) = -1` for ALL `v : R`, exact inverse, Schwarzschild
   coordinate map away from `v^2 = 1`, and horizon radial null-ray trapping (`c_outPG < 0` for `v > 1`). -/
theorem QuaternionicE1_ComplexTime_LorentzFlip_And_PGHorizon :
    (∀ p q : Fin 4 → ℂ, biquatMat (qmulC p q) = biquatMat p * biquatMat q) ∧
    (∀ q : Fin 4 → ℝ,
      qmulR (qconjR q) q = ![qnormSqR q, 0, 0, 0] ∧
      0 ≤ qnormSqR q ∧
      (qnormSqR q = 0 ↔ q = 0) ∧
      (biquatMat (fun i => (q i : ℂ)))ᴴ * biquatMat (fun i => (q i : ℂ)) =
        ((qnormSqR q : ℝ) : ℂ) • 1 ∧
      (biquatMat (fun i => (q i : ℂ))).det = (qnormSqR q : ℂ)) ∧
    (∀ dt dtau dx dy dz : ℝ,
      qmulR (qconjR (D_quatR dt dx dy dz)) (D_quatR dt dx dy dz) =
        ![dt ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2, 0, 0, 0] ∧
      qmulC (D_biquatL dtau dx dy dz) (D_biquatR dtau dx dy dz) =
        ![((-(dtau ^ 2) + dx ^ 2 + dy ^ 2 + dz ^ 2 : ℝ) : ℂ), 0, 0, 0] ∧
      D_L_mat dtau dx dy dz * D_R_mat dtau dx dy dz =
        ((-(dtau ^ 2) + dx ^ 2 + dy ^ 2 + dz ^ 2 : ℝ) : ℂ) • 1) ∧
    (∀ U r : ℝ, psiE1 U ≠ 0 → r ≠ 0 →
      let R := r * psiE1 U ^ 2
      let r_s := 2 * U * r
      1 - (alphaE1 U / omegaE1 U) ^ 2 = 2 * U / psiE1 U ^ 2 ∧
      2 * U / psiE1 U ^ 2 = (omegaE1 U - alphaE1 U) / omegaE1 U ^ 2 ∧
      2 * U / psiE1 U ^ 2 = r_s / R) ∧
    (∀ G M r : ℝ, 0 < G → 0 < M → 0 < r →
      1 - (alphaE1 (G * M / r) / omegaE1 (G * M / r)) ^ 2 =
        horizonAreal G M / arealRadiusIso G M r ∧
      horizonAreal G M / arealRadiusIso G M r = 1 - lapseIso G M r ^ 2) ∧
    (∀ (u : Fin 3 → ℝ), u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 →
      qmulR (uQuatR u) (uQuatR u) = ![-1, 0, 0, 0] ∧
      (∀ N v : ℝ, qnormSqR (q_PG N v u) = N ^ 2 + v ^ 2) ∧
      (∀ N v r_s R : ℝ, N ^ 2 = 1 - r_s / R →
        (qnormSqR (q_PG N v u) = 1 ↔ v ^ 2 = r_s / R)) ∧
      (∀ r_s R : ℝ, 0 ≤ r_s → 0 < R →
        qnormC (q_PG_C (N_PG_C r_s R) ((Real.sqrt (r_s / R) : ℝ) : ℂ) u) = 1 ∧
        N_PG_C r_s R ^ 2 + ((Real.sqrt (r_s / R) : ℝ) : ℂ) ^ 2 = 1 ∧
        (R < r_s →
          N_PG_C r_s R = Complex.I * ((Real.sqrt (r_s / R - 1) : ℝ) : ℂ) ∧
          N_PG_C r_s R ^ 2 = ((1 - r_s / R : ℝ) : ℂ) ∧
          (N_PG_C r_s R ^ 2).re < 0))) ∧
    (∀ v : ℝ,
      (g_PG v).det = -1 ∧
      g_PG v * g_PG_inv v = 1 ∧
      g_PG_inv v * g_PG v = 1 ∧
      (∀ dt dr : ℝ, v ^ 2 ≠ 1 →
        -(1 - v ^ 2) * (dt - (v / (1 - v ^ 2)) * dr) ^ 2 + (1 / (1 - v ^ 2)) * dr ^ 2 =
          ![dt, dr] ⬝ᵥ (g_PG v *ᵥ ![dt, dr])) ∧
      (∀ drdt : ℝ, ![1, drdt] ⬝ᵥ (g_PG v *ᵥ ![1, drdt]) = 0 ↔
        drdt = c_outPG v ∨ drdt = c_inPG v) ∧
      (v < 1 → 0 < c_outPG v) ∧
      c_outPG 1 = 0 ∧
      (1 < v → c_outPG v < 0) ∧
      (0 ≤ v → c_inPG v < 0)) := by
  refine ⟨biquatMat_mul_clean, fun q => ?_, fun dt dtau dx dy dz => ?_, fun U r hpsi hr => ?_,
    fun G M r hG hM hr => ?_, fun u hu => ?_, fun v => ?_⟩
  · have hpos : 0 ≤ qnormSqR q := by unfold qnormSqR; positivity
    have h0 : qnormSqR q = 0 ↔ q = 0 := by
      constructor
      · intro hq
        unfold qnormSqR at hq
        have hsq0 : q 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)])
        have hsq1 : q 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)])
        have hsq2 : q 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)])
        have hsq3 : q 3 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)])
        ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> assumption
      · rintro rfl; simp [qnormSqR]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hmat_unit : (biquatMat (fun i => (q i : ℂ)))ᴴ * biquatMat (fun i => (q i : ℂ)) =
        ((qnormSqR q : ℝ) : ℂ) • 1 := by
      rw [biquatMat_real_conjTranspose, ← biquatMat_mul_clean, qmulC_conj_self, biquatMat_entries]
      have hqn : qnormC (fun i => (q i : ℂ)) = (qnormSqR q : ℂ) := by
        simp [qnormC, qnormSqR]
      rw [hqn]
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
    have hdet : (biquatMat (fun i => (q i : ℂ))).det = (qnormSqR q : ℂ) := by
      rw [biquatMat_entries, Matrix.det_fin_two_of]
      simp only [Complex.ofReal_add, Complex.ofReal_pow, qnormSqR]
      linear_combination -((q 1 : ℂ) ^ 2 + (q 3 : ℂ) ^ 2) * hI2
    exact ⟨qmulR_conj_self q, hpos, h0, hmat_unit, hdet⟩
  · have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hEuc := qmulR_conj_self (D_quatR dt dx dy dz)
    have hLorQ : qmulC (D_biquatL dtau dx dy dz) (D_biquatR dtau dx dy dz) =
        ![((-(dtau ^ 2) + dx ^ 2 + dy ^ 2 + dz ^ 2 : ℝ) : ℂ), 0, 0, 0] := by
      rw [D_biquatL, qmulC_conj_self]
      ext i
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · simp [D_biquatR, qnormC]
        linear_combination (dtau : ℂ) ^ 2 * hI2
      · simp
      · simp
      · simp
    have hLorM : D_L_mat dtau dx dy dz * D_R_mat dtau dx dy dz =
        ((-(dtau ^ 2) + dx ^ 2 + dy ^ 2 + dz ^ 2 : ℝ) : ℂ) • 1 := by
      unfold D_L_mat D_R_mat
      rw [← biquatMat_mul_clean, hLorQ, biquatMat_entries]
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
    exact ⟨by simpa [qnormSqR, D_quatR] using hEuc, hLorQ, hLorM⟩
  · unfold psiE1 at *
    unfold alphaE1 omegaE1 at *
    have h1u : 1 + U / 2 ≠ 0 := by
      intro h0
      apply hpsi
      rw [h0]
      ring
    have h2u : 2 + U ≠ 0 := by
      intro h0
      apply h1u
      linarith
    have h4u : 4 + U * 4 + U ^ 2 ≠ 0 := by
      rw [show 4 + U * 4 + U ^ 2 = (2 + U) ^ 2 by ring]
      exact pow_ne_zero 2 h2u
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [h1u, h4u, hr] <;> ring
  · have hsq := lapseIso_sq_eq_areal hG hM hr
    have h1 : 1 - (alphaE1 (G * M / r) / omegaE1 (G * M / r)) ^ 2 =
        horizonAreal G M / arealRadiusIso G M r := by
      unfold alphaE1 omegaE1 horizonAreal arealRadiusIso
      have hc : 1 + G * M / (2 * r) ≠ 0 := by positivity
      field_simp [hr.ne', hc]
      ring
    exact ⟨h1, by rw [hsq]; unfold horizonAreal; ring⟩
  · refine ⟨?_, fun N v => ?_, fun N v r_s R hN => ?_, fun r_s R hrs hR => ?_⟩
    · ext i
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [uQuatR, qmulR]
      · linarith
      all_goals ring
    · unfold qnormSqR q_PG
      calc N ^ 2 + (v * u 0) ^ 2 + (v * u 1) ^ 2 + (v * u 2) ^ 2
          = N ^ 2 + v ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by ring
        _ = N ^ 2 + v ^ 2 := by rw [hu, mul_one]
    · unfold qnormSqR q_PG
      have hsq : (v * u 0) ^ 2 + (v * u 1) ^ 2 + (v * u 2) ^ 2 = v ^ 2 := by
        calc (v * u 0) ^ 2 + (v * u 1) ^ 2 + (v * u 2) ^ 2
            = v ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by ring
          _ = v ^ 2 := by rw [hu, mul_one]
      change N ^ 2 + (v * u 0) ^ 2 + (v * u 1) ^ 2 + (v * u 2) ^ 2 = 1 ↔ v ^ 2 = r_s / R
      rw [show N ^ 2 + (v * u 0) ^ 2 + (v * u 1) ^ 2 + (v * u 2) ^ 2 = N ^ 2 + v ^ 2 by linarith, hN]
      constructor <;> intro h <;> linarith
    · have hsr_nn : 0 ≤ r_s / R := div_nonneg hrs hR.le
      have hv2 : ((Real.sqrt (r_s / R) : ℝ) : ℂ) ^ 2 = ((r_s / R : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hsr_nn]
      have hN2 : N_PG_C r_s R ^ 2 = ((1 - r_s / R : ℝ) : ℂ) := by
        unfold N_PG_C
        split_ifs with hlt
        · have hdiff : 0 ≤ r_s / R - 1 := by
            have := (one_lt_div hR).mpr hlt
            linarith
          rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hdiff]
          push_cast; ring
        · have hle : r_s ≤ R := not_lt.mp hlt
          have hdiff : 0 ≤ 1 - r_s / R := sub_nonneg.mpr ((div_le_one hR).mpr hle)
          rw [← Complex.ofReal_pow, Real.sq_sqrt hdiff]
      have hsum1 : N_PG_C r_s R ^ 2 + ((Real.sqrt (r_s / R) : ℝ) : ℂ) ^ 2 = 1 := by
        rw [hN2, hv2, ← Complex.ofReal_add]
        norm_num
      have hqn : qnormC (q_PG_C (N_PG_C r_s R) ((Real.sqrt (r_s / R) : ℝ) : ℂ) u) = 1 := by
        unfold qnormC q_PG_C
        have huC : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 = 1 := by
          exact_mod_cast hu
        calc N_PG_C r_s R ^ 2 +
              (((Real.sqrt (r_s / R) : ℝ) : ℂ) * (u 0 : ℂ)) ^ 2 +
              (((Real.sqrt (r_s / R) : ℝ) : ℂ) * (u 1 : ℂ)) ^ 2 +
              (((Real.sqrt (r_s / R) : ℝ) : ℂ) * (u 2 : ℂ)) ^ 2
            = N_PG_C r_s R ^ 2 + ((Real.sqrt (r_s / R) : ℝ) : ℂ) ^ 2 *
                ((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2) := by ring
          _ = 1 := by rw [huC, mul_one, hsum1]
      refine ⟨hqn, hsum1, fun hlt => ?_⟩
      have hNC : N_PG_C r_s R = Complex.I * ((Real.sqrt (r_s / R - 1) : ℝ) : ℂ) := by
        unfold N_PG_C
        split_ifs
        rfl
      have hre : (N_PG_C r_s R ^ 2).re < 0 := by
        rw [hN2, Complex.ofReal_re]
        have := (one_lt_div hR).mpr hlt
        linarith
      exact ⟨hNC, hN2, hre⟩
  · have hdet : (g_PG v).det = -1 := by
      unfold g_PG
      rw [Matrix.det_fin_two_of]
      ring
    have hinv1 : g_PG v * g_PG_inv v = 1 := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [g_PG, g_PG_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hinv2 : g_PG_inv v * g_PG v = 1 := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [g_PG, g_PG_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hcoord : ∀ dt dr : ℝ, v ^ 2 ≠ 1 →
        -(1 - v ^ 2) * (dt - (v / (1 - v ^ 2)) * dr) ^ 2 + (1 / (1 - v ^ 2)) * dr ^ 2 =
          ![dt, dr] ⬝ᵥ (g_PG v *ᵥ ![dt, dr]) := by
      intro dt dr hv1
      have hne : 1 - v ^ 2 ≠ 0 := sub_ne_zero.mpr hv1.symm
      simp [g_PG, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      field_simp [hne]
      ring
    have hnull : ∀ drdt : ℝ, ![1, drdt] ⬝ᵥ (g_PG v *ᵥ ![1, drdt]) = 0 ↔
        drdt = c_outPG v ∨ drdt = c_inPG v := by
      intro drdt
      have hquad : ![1, drdt] ⬝ᵥ (g_PG v *ᵥ ![1, drdt]) =
          (drdt - c_outPG v) * (drdt - c_inPG v) := by
        simp [g_PG, c_outPG, c_inPG, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      rw [hquad, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    refine ⟨hdet, hinv1, hinv2, hcoord, hnull, fun hv => by unfold c_outPG; linarith,
      by unfold c_outPG; ring, fun hv => by unfold c_outPG; linarith,
      fun hv => by unfold c_inPG; linarith⟩


/-! ## §2 `C (x) H` Gravitomagnetism (`alpha_1 = -8 -> -4`), Bare `H (x) H` No-Go, Trace-Reversed `C (x) H (x) H` Double Copy (`alpha_1 = 0`, `gamma = 1`), and `E_8` Clash (`K1b` + `W2-1`) -/

/-- Weak-field `4 x 4` PPN metric perturbation `h_{mu nu}(gamma, alpha_1, U, w)` around `eta4`:
`h_{00} = 2 U`, `h_{0i} = -(4 + alpha_1/2) U w_i`, `h_{ij} = 2 gamma U delta_{ij}`. -/
noncomputable def hPPN (gamma alpha1 U : ℝ) (w : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2 * U, -(4 + alpha1 / 2) * U * w 0, -(4 + alpha1 / 2) * U * w 1, -(4 + alpha1 / 2) * U * w 2;
     -(4 + alpha1 / 2) * U * w 0, 2 * gamma * U, 0, 0;
     -(4 + alpha1 / 2) * U * w 1, 0, 2 * gamma * U, 0;
     -(4 + alpha1 / 2) * U * w 2, 0, 0, 2 * gamma * U]

/-- Single spin-1 biquaternion `C (x) H` Maxwell-GEM `4`-potential `A_mu = (U, -U w_i)`
coupled with spatial `gamma = 1` (`h_{0i} = -2 U w_i`, giving `alpha_1 = -4`). -/
noncomputable def hSpin1_GEM (U : ℝ) (w : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  hPPN 1 (-4) U w

/-- Bare symmetric rank-1 product `h^{(bare)}_{mu nu} = c u_mu u_nu` without trace reversal. -/
def hBare (c : ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun mu nu => c * u mu * u nu

/-- Static covariant 4-velocity `u = (1, 0, 0, 0)`. -/
def uStatic : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Linearized moving outer product `(u ⊗ u)_lin` for `u_mu = (1, -w_i)` dropping `O(w^2)`. -/
def uProdLin (w : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -w 0, -w 1, -w 2;
     -w 0, 0, 0, 0;
     -w 1, 0, 0, 0;
     -w 2, 0, 0, 0]

/-- Left quaternion multiplication matrix `L(p): x -> p * x` on `H ~= R^4`. -/
def Lmat (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p 0, -p 1, -p 2, -p 3;
     p 1,  p 0, -p 3,  p 2;
     p 2,  p 3,  p 0, -p 1;
     p 3, -p 2,  p 1,  p 0]

/-- Right conjugate quaternion multiplication matrix `Rbar(q): x -> x * q_bar` on `H ~= R^4`. -/
def RbarMat (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ q 0,  q 1,  q 2,  q 3;
     -q 1,  q 0, -q 3,  q 2;
     -q 2,  q 3,  q 0, -q 1;
     -q 3, -q 2,  q 1,  q 0]

/-- Minkowski trace `tr_eta(M) = sum_mu eta^{mu mu} M_{mu mu} = -M_{00} + M_{11} + M_{22} + M_{33}`. -/
def minkTrace (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ mu : Fin 4, SpecialRelativity.eta4 mu mu * M mu mu

/-- `D = 4` Minkowski trace reversal `M - (1/2) (tr_eta M) eta4`. -/
noncomputable def traceReverse (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  M - ((1 / 2 : ℝ) * minkTrace M) • SpecialRelativity.eta4

/-- Trace-reversed `C (x) H (x) H` spin-2 potential `hbar_{mu nu} = 4 U (u ⊗ u)_lin`. -/
def hbarSpin2Lin (U : ℝ) (w : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (4 * U) • uProdLin w

/-- `4` simple roots of `second_four` (`D_4` orthogonal to `first_four` inside `E_8`, from `PairOfFours`). -/
def secondFourSimple : Fin 4 → Fin 8 → ℤ :=
  ![![0, -1, -1, -2, -2, -2, -2, -1],
    ![0, 0, 0, 0, 0, 0, 0, -1],
    ![-2, -2, -3, -4, -3, -2, -1, 0],
    ![2, 2, 3, 4, 3, 2, 2, 1]]

private lemma secondFourSimple_mem_e8 : ∀ k : Fin 4, secondFourSimple k ∈ e8Roots := by
  decide +kernel

private lemma secondFourSimple_ortho_firstFour :
    ∀ k : Fin 4, ∀ j ∈ ([1, 2, 3, 4] : List (Fin 8)),
      Physics.Billiard.WebMotion.pair8 (secondFourSimple k) (Physics.E8.Roof.node j) = 0 := by
  decide +kernel

private lemma e8_node0_clashes :
    Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0) (Physics.E8.Roof.node 0) = 2 ∧
    Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0) (Physics.E8.Roof.node 2) = -1 ∧
    Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0) (secondFourSimple 0) = 1 ∧
    Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0) (secondFourSimple 2) = -1 := by
  decide

private lemma minkTrace_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    minkTrace M = -M 0 0 + M 1 1 + M 2 2 + M 3 3 := by
  simp only [minkTrace, SpecialRelativity.eta4, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp

private lemma traceReverse_invol (M : Matrix (Fin 4) (Fin 4) ℝ) :
    traceReverse (traceReverse M) = M := by
  have htr : minkTrace (traceReverse M) = -minkTrace M := by
    rw [minkTrace_eq (traceReverse M), minkTrace_eq M]
    simp [traceReverse, SpecialRelativity.eta4]
    rw [minkTrace_eq M]
    ring
  change traceReverse M - ((1 / 2 : ℝ) * minkTrace (traceReverse M)) • SpecialRelativity.eta4 = M
  rw [htr]
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [traceReverse, SpecialRelativity.eta4]

/-- **Theorem 2 (`Biquaternion_Gravitomagnetism_DoubleCopy_And_E8Clash`, `K1b` + `W2-1`, `shape, not a result`):**
1. **PPN `alpha_1 = -8 -> -4 -> 0` hierarchy:** scalar `E_1` (`h_{0i} = 0`) forces `alpha_1 = -8`;
   single spin-1 biquaternion `C (x) H` (`h_{0i} = -2 U w_i`) gives `alpha_1 = -4 != 0`.
2. **Bare `H (x) H` no-go:** static rank-1 outer product `hBare c uStatic` vanishes identically on
   spatial indices (`gamma = 0 != 1`, `hBare c uStatic != hPPN 1 alpha1 U w` for `U != 0`), and
   linearized `uProdLin` without trace reversal misses `h_{ij} = 2 U delta_{ij}` (`gamma = 0`).
3. **`H (x) H -> M_4(R)` & Trace-Reversed `C (x) H (x) H` Double Copy (`gamma = 1`, `alpha_1 = 0`):**
   `Lmat` and `RbarMat` realize commuting algebra homomorphisms `H (x) H -> M_4(R)`; `D = 4`
   trace reversal `traceReverse (4 U uProdLin w)` (`= 2 • traceReverse ((2 U) • uProdLin w)`)
   produces ALL `16` entries of `hPPN 1 0 U w` (`h_{00} = 2 U`, `h_{ij} = 2 U delta_{ij}`,
   `h_{0i} = -4 U w_i`, `gamma = 1, alpha_1 = 0, eta_N = 0`), matching `L1Boost4` and `rSplit 4 = 2`.
4. **Exact `E_8` `SU(3)_c` clash vs `E_{12}` `A_3^{space}`:** `Roof.node 0` (`SU(3)_c`) fails to
   commute with itself (`pair8 = 2 != 0`), `first_four` (`node 2`, `pair8 = -1`), and `second_four`
   (`pair8 = +-1`), whereas `E_{12}`'s `A_3^{space}` (`nodes 9, 10, 11`) is strictly orthogonal to `E_8`. -/
theorem Biquaternion_Gravitomagnetism_DoubleCopy_And_E8Clash :
    (∀ (alpha1 U : ℝ) (w : Fin 3 → ℝ) (i : Fin 3),
      U ≠ 0 → w i ≠ 0 →
      (hPPN 1 alpha1 U w 0 (Fin.succ i) = 0 ↔ alpha1 = -8) ∧
      (hPPN 1 alpha1 U w 0 (Fin.succ i) = -2 * U * w i ↔ alpha1 = -4) ∧
      hSpin1_GEM U w 0 (Fin.succ i) = -2 * U * w i ∧
      ppnGravitomagCoeff ⟨1, 1, 0, alpha1, 0, 0, 0, 0, 0, 0⟩ = -(4 + alpha1 / 2)) ∧
    (∀ (c gamma alpha1 U : ℝ) (w : Fin 3 → ℝ),
      (∀ i j : Fin 3, hBare c uStatic (Fin.succ i) (Fin.succ j) = 0) ∧
      (U ≠ 0 → hBare c uStatic ≠ hPPN 1 alpha1 U w) ∧
      (U ≠ 0 → hBare c uStatic = hPPN gamma alpha1 U w → gamma = 0) ∧
      ((2 * U) • uProdLin w) 1 1 = 0 ∧
      ((4 * U) • uProdLin w) 1 1 = 0 ∧
      (U ≠ 0 → ((4 * U) • uProdLin w) 0 0 ≠ 2 * U)) ∧
    (∀ p p1 p2 q q1 q2 x : Fin 4 → ℝ,
      Lmat p *ᵥ x = qmulR p x ∧
      RbarMat q *ᵥ x = qmulR x (qconjR q) ∧
      Lmat (qmulR p1 p2) = Lmat p1 * Lmat p2 ∧
      RbarMat (qmulR q1 q2) = RbarMat q1 * RbarMat q2 ∧
      Lmat p * RbarMat q = RbarMat q * Lmat p) ∧
    ((∀ M : Matrix (Fin 4) (Fin 4) ℝ, traceReverse (traceReverse M) = M) ∧
      (∀ (U : ℝ) (w : Fin 3 → ℝ),
        traceReverse (hbarSpin2Lin U w) = hPPN 1 0 U w ∧
        (2 : ℝ) • traceReverse ((2 * U) • uProdLin w) = hPPN 1 0 U w ∧
        (∀ i : Fin 3,
          hPPN 1 0 U w 0 0 = 2 * U ∧
          hPPN 1 0 U w 0 (Fin.succ i) = -4 * U * w i ∧
          hPPN 1 0 U w (Fin.succ i) (Fin.succ i) = 2 * U ∧
          ((L1Boost4 w)ᵀ * gStaticPPN4 1 U * L1Boost4 w) 0 (Fin.succ i) =
            hPPN 1 0 U w 0 (Fin.succ i))) ∧
      ppnGR.gamma = 1 ∧ ppnGR.alpha1 = 0 ∧ etaNordtvedt ppnGR = 0 ∧
      rSplit 4 = 2 ∧ h00 4 = 1 / 2 ∧ hsp 4 = 1 / 2) ∧
    (Physics.E8.Roof.node 0 ∈ e8Roots ∧
      Physics.E8.Roof.node 2 ∈ e8Roots ∧
      (∀ k : Fin 4, secondFourSimple k ∈ e8Roots ∧
        ∀ j ∈ ([1, 2, 3, 4] : List (Fin 8)),
          Physics.Billiard.WebMotion.pair8 (secondFourSimple k) (Physics.E8.Roof.node j) = 0) ∧
      Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0) (Physics.E8.Roof.node 0) = 2 ∧
      Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0) (Physics.E8.Roof.node 2) = -1 ∧
      Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0) (secondFourSimple 0) = 1 ∧
      Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0) (secondFourSimple 2) = -1 ∧
      (cartanE 12).submatrix idxE12_E8 idxE12_A3 = 0 ∧
      (cartanE 12).submatrix idxE12_A3 idxE12_A3 = CartanMatrix.A 3) := by
  obtain ⟨_, _, _, _, ⟨heta_gr, hgm_gr⟩, hboost_gr, _⟩ :=
    SchwarzschildAndEinstein_E1HarmonicFCC12_VacuumGmunuZero_And_PPNParameters
  obtain ⟨_, _, _, _, _, hh00_4, hhsp_4, hrSplit_4, _⟩ := Dim_TraceReversal_Unique_D4_RSplit2
  obtain ⟨_, _, _, ⟨_, hE12_A3, hE12_ortho⟩, _⟩ :=
    E8_To_E13_CartanDet_Signature_And_GravityLineCuts
  refine ⟨fun alpha1 U w i hU hw => ?_, fun c gamma alpha1 U w => ?_,
    fun p p1 p2 q q1 q2 x => ?_, ⟨traceReverse_invol, fun U w => ?_, rfl, rfl,
      heta_gr, hrSplit_4, hh00_4, hhsp_4⟩, ?_⟩
  · have hcomp : hPPN 1 alpha1 U w 0 (Fin.succ i) = -(4 + alpha1 / 2) * U * w i := by
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [hPPN]
    have hgem : hSpin1_GEM U w 0 (Fin.succ i) = -2 * U * w i := by
      unfold hSpin1_GEM
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [hPPN] <;> ring
    have hcoeff : ppnGravitomagCoeff ⟨1, 1, 0, alpha1, 0, 0, 0, 0, 0, 0⟩ = -(4 + alpha1 / 2) := by
      unfold ppnGravitomagCoeff; ring
    have hUw : U * w i ≠ 0 := mul_ne_zero hU hw
    refine ⟨?_, ?_, hgem, hcoeff⟩
    · rw [hcomp]
      constructor
      · intro h
        have hfac : -(4 + alpha1 / 2) = 0 := by
          by_contra hnz
          exact hUw ((mul_eq_zero.mp (by rw [mul_assoc] at h; exact h)).resolve_left hnz)
        linarith
      · intro h; rw [h]; ring
    · rw [hcomp]
      constructor
      · intro h
        have hsub : (-(4 + alpha1 / 2) + 2) * (U * w i) = 0 := by linarith
        have hfac : -(4 + alpha1 / 2) + 2 = 0 := (mul_eq_zero.mp hsub).resolve_right hUw
        linarith
      · intro h; rw [h]; ring
  · have hsp_zero : ∀ i j : Fin 3, hBare c uStatic (Fin.succ i) (Fin.succ j) = 0 := by
      intro i j
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [hBare, uStatic]
    refine ⟨hsp_zero, fun hU heq => ?_, fun hU heq => ?_, ?_, ?_, fun hU => ?_⟩
    · have h11 := congrFun (congrFun heq 1) 1
      have hs : hBare c uStatic 1 1 = 0 := by simpa using hsp_zero 0 0
      have hp : hPPN 1 alpha1 U w 1 1 = 2 * U := by simp [hPPN]
      rw [hs, hp] at h11
      apply hU; linarith
    · have h11 := congrFun (congrFun heq 1) 1
      have hs : hBare c uStatic 1 1 = 0 := by simpa using hsp_zero 0 0
      have hp : hPPN gamma alpha1 U w 1 1 = 2 * gamma * U := by simp [hPPN]
      rw [hs, hp] at h11
      have hgm : (2 * gamma) * U = 0 := by linarith
      have hg2 : 2 * gamma = 0 := (mul_eq_zero.mp hgm).resolve_right hU
      linarith
    · simp [uProdLin]
    · simp [uProdLin]
    · simp only [Matrix.smul_apply, smul_eq_mul, uProdLin, Matrix.of_apply,
        Matrix.cons_val_zero, mul_one]
      intro h4; apply hU; linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp [Lmat, qmulR, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
    · ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        simp [RbarMat, qmulR, qconjR, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
    · ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp [Lmat, qmulR, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    · ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp [RbarMat, qmulR, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    · ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp [Lmat, RbarMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · have htr_eq : traceReverse (hbarSpin2Lin U w) = hPPN 1 0 U w := by
      have htr : minkTrace (hbarSpin2Lin U w) = -(4 * U) := by
        rw [minkTrace_eq]
        simp [hbarSpin2Lin, uProdLin]
      unfold traceReverse
      rw [htr]
      ext i j
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp [hbarSpin2Lin, uProdLin, hPPN, SpecialRelativity.eta4] <;> ring
    have htwo : (2 : ℝ) • traceReverse ((2 * U) • uProdLin w) = hPPN 1 0 U w := by
      rw [← htr_eq]
      have htr2 : minkTrace ((2 * U) • uProdLin w) = -(2 * U) := by
        rw [minkTrace_eq]; simp [uProdLin]
      have htr4 : minkTrace (hbarSpin2Lin U w) = -(4 * U) := by
        rw [minkTrace_eq]; simp [hbarSpin2Lin, uProdLin]
      unfold traceReverse
      rw [htr2, htr4]
      ext i j
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp [hbarSpin2Lin, uProdLin, SpecialRelativity.eta4] <;> ring
    refine ⟨htr_eq, htwo, fun i => ?_⟩
    have h00_eq : hPPN 1 0 U w 0 0 = 2 * U := by simp [hPPN]
    have h0i_eq : hPPN 1 0 U w 0 (Fin.succ i) = -4 * U * w i := by
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [hPPN]
    have hii_eq : hPPN 1 0 U w (Fin.succ i) (Fin.succ i) = 2 * U := by
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [hPPN]
    have hboost := hboost_gr U w i
    rw [hgm_gr] at hboost
    exact ⟨h00_eq, h0i_eq, hii_eq, by rw [hboost, h0i_eq]⟩
  · refine ⟨(mem_e8Roots_iff_isRoot _).mpr (Physics.E8.Roof.node_isRoot 0),
      (mem_e8Roots_iff_isRoot _).mpr (Physics.E8.Roof.node_isRoot 2),
      fun k => ⟨secondFourSimple_mem_e8 k, secondFourSimple_ortho_firstFour k⟩,
      e8_node0_clashes.1, e8_node0_clashes.2.1, e8_node0_clashes.2.2.1,
      e8_node0_clashes.2.2.2, hE12_ortho, hE12_A3⟩

/-! ## §3 Strictly Unitary Cayley Painleve-Gullstrand Walk Across `|v| > 1` vs `SU(2)` Coin No-Go (`K1b` + `W2-1` + `W4-3`) -/

/-- `1`-hop `SU(2)`-candidate Painleve-Gullstrand coin `[[N, -v], [v, N]]`. -/
def coinPG (N v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![N, -v; v, N]

/-- Cayley forward factor `A_+(dt, H) = I + (i dt / 2) H`. -/
noncomputable def A_plus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  1 + (((dt / 2 : ℝ) : ℂ) * Complex.I) • H

/-- Cayley backward factor `A_-(dt, H) = I - (i dt / 2) H`. -/
noncomputable def A_minus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  1 - (((dt / 2 : ℝ) : ℂ) * Complex.I) • H

/-- Unconditional unitary Cayley time-evolution operator `U(dt, H) = A_-(dt, H) * A_+(dt, H)^{-1}`. -/
noncomputable def U_Cayley {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A_minus dt H * (A_plus dt H)⁻¹

/-- `1+1D` Wilson-Dirac on-site mass/Wilson block `sigma_x` (`W4-3`). -/
def hOnSitePG : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- `1+1D` Wilson-Dirac + Weyl-ordered PG advection forward hopping block `H_{x, x+1}` (`W4-3`). -/
noncomputable def hHopPG (vm : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-Complex.I / 2) * ((1 + vm : ℝ) : ℂ), -(1 / 2 : ℂ);
     -(1 / 2 : ℂ), (-Complex.I / 2) * ((vm - 1 : ℝ) : ℂ)]

/-- Conjugate-transpose backward hopping block `H_{x+1, x} = (H_{x, x+1})ᴴ`. -/
noncomputable def hHopAdjPG (vm : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Complex.I / 2) * ((1 + vm : ℝ) : ℂ), -(1 / 2 : ℂ);
     -(1 / 2 : ℂ), (Complex.I / 2) * ((vm - 1 : ℝ) : ℂ)]

/-- `1+1D` `2N x 2N` Hermitian Wilson-Dirac Painleve-Gullstrand Hamiltonian for arbitrary real
velocity profile `v : Fin N -> R` (including transonic and supersonic interiors `|v x| > 1`). -/
noncomputable def H_PG {N : ℕ} (v : Fin N → ℝ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then hOnSitePG p.2 q.2
    else if p.1.val + 1 = q.1.val then hHopPG ((v p.1 + v q.1) / 2) p.2 q.2
    else if q.1.val + 1 = p.1.val then hHopAdjPG ((v q.1 + v p.1) / 2) p.2 q.2
    else 0

/-- Site-diagonal Pauli `sigma_z` particle-hole involution on `Fin N x Fin 2`. -/
def sigmaZ_block (N : ℕ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 then (if p.2 = 0 then 1 else -1) else 0

private lemma cNormSq_eq_zero_iff_gen {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    cNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext i
    have hnn : ∀ j : ι, 0 ≤ ‖u j‖ ^ 2 := fun j => sq_nonneg _
    have hle : ‖u i‖ ^ 2 ≤ ∑ j : ι, ‖u j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    unfold cNormSq at h
    have hi : ‖u i‖ ^ 2 = 0 := le_antisymm (hle.trans h.le) (hnn i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · rintro rfl; simp [cNormSq]

private lemma A_plus_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (H : Matrix ι ι ℂ) (hH : Hᴴ = H) (ψ : ι → ℂ) :
    cNormSq (A_plus dt H *ᵥ ψ) = cNormSq ψ + (dt / 2) ^ 2 * cNormSq (H *ᵥ ψ) ∧
    cNormSq ψ ≤ cNormSq (A_plus dt H *ᵥ ψ) := by
  let z : ℂ := ((dt / 2 : ℝ) : ℂ) * Complex.I
  have hmulv : A_plus dt H *ᵥ ψ = ψ + z • (H *ᵥ ψ) := by
    unfold A_plus
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have him : (cInner ψ (H *ᵥ ψ)).im = 0 := cInner_hermitian_real H hH ψ
  have hre0 : (cInner ψ (z • (H *ᵥ ψ))).re = 0 := by
    rw [cInner_smul_right, Complex.mul_re]
    have hzre : z.re = 0 := by simp [z]
    rw [hzre, him]
    ring
  have hznorm : ‖z‖ ^ 2 = (dt / 2) ^ 2 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
  have hsq : cNormSq (A_plus dt H *ᵥ ψ) = cNormSq ψ + (dt / 2) ^ 2 * cNormSq (H *ᵥ ψ) := by
    rw [hmulv, cNormSq_add, hre0, mul_zero, add_zero, cNormSq_smul_complex, hznorm]
  have hnn : 0 ≤ (dt / 2) ^ 2 * cNormSq (H *ᵥ ψ) :=
    mul_nonneg (sq_nonneg _) (cNormSq_nonneg _)
  exact ⟨hsq, by linarith⟩

private lemma A_plus_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (H : Matrix ι ι ℂ) (hH : Hᴴ = H) : IsUnit (A_plus dt H).det := by
  refine isUnit_iff_ne_zero.mpr ?_
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  rcases hdet with ⟨ψ, hne, hzero⟩
  have hle := (A_plus_normSq dt H hH ψ).2
  rw [hzero, show cNormSq (0 : ι → ℂ) = 0 by simp [cNormSq]] at hle
  have h0 : cNormSq ψ = 0 := le_antisymm hle (cNormSq_nonneg ψ)
  exact hne ((cNormSq_eq_zero_iff_gen ψ).mp h0)

private lemma cayley_unitary_universal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (H : Matrix ι ι ℂ) (hH : Hᴴ = H) :
    IsUnit (A_plus dt H).det ∧
    A_plus dt H * (A_plus dt H)⁻¹ = 1 ∧
    (A_plus dt H)⁻¹ * A_plus dt H = 1 ∧
    U_Cayley dt H * (U_Cayley dt H)ᴴ = 1 ∧
    (U_Cayley dt H)ᴴ * U_Cayley dt H = 1 ∧
    (∀ ψ : ι → ℂ, cNormSq (U_Cayley dt H *ᵥ ψ) = cNormSq ψ) := by
  have hu : IsUnit (A_plus dt H).det := A_plus_isUnit_det dt H hH
  have hmul_inv : A_plus dt H * (A_plus dt H)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hinv_mul : (A_plus dt H)⁻¹ * A_plus dt H = 1 := Matrix.nonsing_inv_mul _ hu
  have hz_star : star (((dt / 2 : ℝ) : ℂ) * Complex.I) = -(((dt / 2 : ℝ) : ℂ) * Complex.I) := by
    simp
  have hp_dag : (A_plus dt H)ᴴ = A_minus dt H := by
    unfold A_plus A_minus
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH, hz_star,
      neg_smul, sub_eq_add_neg]
  have hm_dag : (A_minus dt H)ᴴ = A_plus dt H := by
    rw [← hp_dag, Matrix.conjTranspose_conjTranspose]
  have hcomm : A_plus dt H * A_minus dt H = A_minus dt H * A_plus dt H := by
    unfold A_plus A_minus
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    abel
  have hcomm_inv : A_minus dt H * (A_plus dt H)⁻¹ = (A_plus dt H)⁻¹ * A_minus dt H := by
    calc A_minus dt H * (A_plus dt H)⁻¹
        = ((A_plus dt H)⁻¹ * A_plus dt H) * (A_minus dt H * (A_plus dt H)⁻¹) := by
            rw [hinv_mul, one_mul]
      _ = (A_plus dt H)⁻¹ * (A_plus dt H * A_minus dt H) * (A_plus dt H)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (A_plus dt H)⁻¹ * (A_minus dt H * A_plus dt H) * (A_plus dt H)⁻¹ := by rw [hcomm]
      _ = (A_plus dt H)⁻¹ * A_minus dt H * (A_plus dt H * (A_plus dt H)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = (A_plus dt H)⁻¹ * A_minus dt H := by rw [hmul_inv, mul_one]
  have hinv_dag_m : ((A_plus dt H)⁻¹)ᴴ * A_minus dt H = 1 := by
    rw [← hp_dag, ← Matrix.conjTranspose_mul, hmul_inv, Matrix.conjTranspose_one]
  have hm_inv_dag : A_minus dt H * ((A_plus dt H)⁻¹)ᴴ = 1 := by
    rw [← hp_dag, ← Matrix.conjTranspose_mul, hinv_mul, Matrix.conjTranspose_one]
  have hUL : (U_Cayley dt H)ᴴ * U_Cayley dt H = 1 := by
    calc (U_Cayley dt H)ᴴ * U_Cayley dt H
        = (A_minus dt H * (A_plus dt H)⁻¹)ᴴ * ((A_plus dt H)⁻¹ * A_minus dt H) := by
            rw [U_Cayley, hcomm_inv]
      _ = ((A_plus dt H)⁻¹)ᴴ * (A_minus dt H)ᴴ * ((A_plus dt H)⁻¹ * A_minus dt H) := by
            rw [Matrix.conjTranspose_mul]
      _ = ((A_plus dt H)⁻¹)ᴴ * (A_plus dt H * (A_plus dt H)⁻¹) * A_minus dt H := by
            rw [hm_dag]; simp only [Matrix.mul_assoc]
      _ = ((A_plus dt H)⁻¹)ᴴ * A_minus dt H := by rw [hmul_inv, mul_one]
      _ = 1 := hinv_dag_m
  have hUR : U_Cayley dt H * (U_Cayley dt H)ᴴ = 1 := by
    calc U_Cayley dt H * (U_Cayley dt H)ᴴ
        = ((A_plus dt H)⁻¹ * A_minus dt H) * (A_minus dt H * (A_plus dt H)⁻¹)ᴴ := by
            rw [U_Cayley, hcomm_inv]
      _ = (A_plus dt H)⁻¹ * (A_minus dt H * ((A_plus dt H)⁻¹)ᴴ) * (A_minus dt H)ᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (A_plus dt H)⁻¹ * A_plus dt H := by rw [hm_inv_dag, mul_one, hm_dag]
      _ = 1 := hinv_mul
  refine ⟨hu, hmul_inv, hinv_mul, hUR, hUL, fun ψ => cNormSq_unitary (U_Cayley dt H) hUL ψ⟩

private lemma hOnSitePG_herm : hOnSitePGᴴ = hOnSitePG := by
  ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [hOnSitePG, Matrix.conjTranspose_apply]

private lemma hHopPG_herm (vm : ℝ) : (hHopPG vm)ᴴ = hHopAdjPG vm := by
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [hHopPG, hHopAdjPG, Matrix.conjTranspose_apply]

private lemma hHopPG_herm_entry (vm : ℝ) (a b : Fin 2) :
    starRingEnd ℂ (hHopPG vm b a) = hHopAdjPG vm a b := by
  have := congrFun (congrFun (hHopPG_herm vm) a) b
  simpa [Matrix.conjTranspose_apply] using this

private lemma hHopAdjPG_herm_entry (vm : ℝ) (a b : Fin 2) :
    starRingEnd ℂ (hHopAdjPG vm b a) = hHopPG vm a b := by
  have h : (hHopAdjPG vm)ᴴ = hHopPG vm := by
    rw [← hHopPG_herm, Matrix.conjTranspose_conjTranspose]
  have := congrFun (congrFun h a) b
  simpa [Matrix.conjTranspose_apply] using this

private lemma H_PG_hermitian {N : ℕ} (v : Fin N → ℝ) : (H_PG v)ᴴ = H_PG v := by
  ext p q
  simp only [Matrix.conjTranspose_apply, H_PG, Matrix.of_apply]
  by_cases h1 : p.1 = q.1
  · have h1' : q.1 = p.1 := h1.symm
    simp only [eq_true h1, eq_true h1', ite_true]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hOnSitePG_herm p.2) q.2
  · have h1' : q.1 ≠ p.1 := fun h => h1 h.symm
    by_cases h2 : p.1.val + 1 = q.1.val
    · have h3 : q.1.val + 1 ≠ p.1.val := by omega
      simp only [eq_false h1, eq_false h1', eq_true h2, eq_false h3, ite_false, ite_true]
      exact hHopAdjPG_herm_entry _ p.2 q.2
    · by_cases h3 : q.1.val + 1 = p.1.val
      · simp only [eq_false h1, eq_false h1', eq_false h2, eq_true h3, ite_false, ite_true]
        exact hHopPG_herm_entry _ p.2 q.2
      · simp only [eq_false h1, eq_false h1', eq_false h2, eq_false h3, ite_false, star_zero]

private lemma sigmaZ_block_mul_left_right {N : ℕ} (M : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)
    (p q : Fin N × Fin 2) :
    (sigmaZ_block N * M * sigmaZ_block N) p q =
      (if p.2 = 0 then (1 : ℂ) else -1) * M p q * (if q.2 = 0 then (1 : ℂ) else -1) := by
  have h1 : ∀ a : Fin N × Fin 2,
      (sigmaZ_block N * M) a q = (if a.2 = 0 then (1 : ℂ) else -1) * M a q := by
    intro a
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [sigmaZ_block]
    · intro b _ hb
      have hne : ¬(a.1 = b.1 ∧ a.2 = b.2) := fun ⟨h1, h2⟩ => hb (Prod.ext h1 h2).symm
      simp [sigmaZ_block, hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · rw [h1 p]
    simp [sigmaZ_block]
  · intro b _ hb
    have hne : ¬(b.1 = q.1 ∧ b.2 = q.2) := fun ⟨h1, h2⟩ => hb (Prod.ext h1 h2)
    simp [sigmaZ_block, hne]
  · intro hq; exact absurd (Finset.mem_univ q) hq

private lemma hOnSitePG_ph (a b : Fin 2) :
    (if a = 0 then (1 : ℂ) else -1) * starRingEnd ℂ (hOnSitePG a b) *
        (if b = 0 then (1 : ℂ) else -1) = -hOnSitePG a b := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [hOnSitePG]

private lemma hHopPG_ph (vm : ℝ) (a b : Fin 2) :
    (if a = 0 then (1 : ℂ) else -1) * starRingEnd ℂ (hHopPG vm a b) *
        (if b = 0 then (1 : ℂ) else -1) = -hHopPG vm a b := by
  have hstar2 : starRingEnd ℂ (2 : ℂ) = 2 := by
    simpa using Complex.conj_ofReal (2 : ℝ)
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [hHopPG, hstar2]
  all_goals ring

private lemma hHopAdjPG_ph (vm : ℝ) (a b : Fin 2) :
    (if a = 0 then (1 : ℂ) else -1) * starRingEnd ℂ (hHopAdjPG vm a b) *
        (if b = 0 then (1 : ℂ) else -1) = -hHopAdjPG vm a b := by
  have hstar2 : starRingEnd ℂ (2 : ℂ) = 2 := by
    simpa using Complex.conj_ofReal (2 : ℝ)
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [hHopAdjPG, hstar2]
  all_goals ring

private lemma H_PG_particle_hole {N : ℕ} (v : Fin N → ℝ) :
    sigmaZ_block N * sigmaZ_block N = 1 ∧
    sigmaZ_block N * (H_PG v).map (starRingEnd ℂ) * sigmaZ_block N = -H_PG v := by
  constructor
  · ext p q
    rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · by_cases hpq : p = q
      · subst hpq
        rcases fin2_cases p.2 with h0 | h0 <;> simp [sigmaZ_block, h0]
      · have hne : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ => hpq (Prod.ext h1 h2)
        simp [sigmaZ_block, hne, hpq]
    · intro b _ hb
      have hne : ¬(p.1 = b.1 ∧ p.2 = b.2) := fun ⟨h1, h2⟩ => hb (Prod.ext h1 h2).symm
      simp [sigmaZ_block, hne]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · ext p q
    rw [sigmaZ_block_mul_left_right]
    simp only [Matrix.neg_apply, Matrix.map_apply, H_PG, Matrix.of_apply]
    by_cases h1 : p.1 = q.1
    · simp only [eq_true h1, ite_true]
      exact hOnSitePG_ph p.2 q.2
    · by_cases h2 : p.1.val + 1 = q.1.val
      · simp only [eq_false h1, eq_true h2, ite_false, ite_true]
        exact hHopPG_ph _ p.2 q.2
      · by_cases h3 : q.1.val + 1 = p.1.val
        · simp only [eq_false h1, eq_false h2, eq_true h3, ite_false, ite_true]
          exact hHopAdjPG_ph _ p.2 q.2
        · simp only [eq_false h1, eq_false h2, eq_false h3, ite_false, map_zero, mul_zero,
            zero_mul, neg_zero]

/-- **Theorem 3 (`UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo`, `K1b` + `W2-1` + `W4-3`, `shape, not a result`):**
1. **`1`-hop `SU(2)` coin unitarity obstruction:** `coinPG N v` is unitary iff `N^2 + v^2 = 1` over `R`;
   for `|v| > 1` (`v^2 > 1`), NO real `N` satisfies `N^2 + v^2 = 1`, and complex-time continuation
   `N_C = I * sqrt(v^2 - 1)` lands in `SL(2, C)` (`det = 1`) with `coinPG^H * coinPG != 1`.
2. **Universal Cayley unitarity theorem:** for ANY finite type `iota`, ANY `dt : R`, and ANY Hermitian
   `H : Matrix ι ι C`, `A_plus dt H` is always invertible (`‖A_plus *ᵥ ψ‖^2 >= ‖ψ‖^2`), and
   `U_Cayley dt H` satisfies `U * Uᴴ = 1`, `Uᴴ * U = 1`, and `cNormSq (U *ᵥ ψ) = cNormSq ψ`.
3. **Concrete `1+1D` Wilson-Dirac PG walk across `|v| > 1`:** `H_PG v` is Hermitian for ALL profiles
   `v : Fin N -> R` (including supersonic `|v x| > 1`), making `U_Cayley dt (H_PG v)` unconditionally
   unitary across any transonic horizon, and obeys exact particle-hole symmetry
   `sigmaZ_block N * (H_PG v).map (starRingEnd C) * sigmaZ_block N = -H_PG v`. -/
theorem UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo :
    ((∀ N v : ℝ, (coinPG (N : ℂ) (v : ℂ))ᴴ * coinPG (N : ℂ) (v : ℂ) =
        ((N ^ 2 + v ^ 2 : ℝ) : ℂ) • 1) ∧
      (∀ v : ℝ, 1 < v ^ 2 →
        (¬ ∃ N : ℝ, N ^ 2 + v ^ 2 = 1) ∧
        (∀ N : ℝ, (coinPG (N : ℂ) (v : ℂ))ᴴ * coinPG (N : ℂ) (v : ℂ) ≠ 1) ∧
        let N_C : ℂ := Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)
        (coinPG N_C (v : ℂ)).det = 1 ∧
        (coinPG N_C (v : ℂ))ᴴ * coinPG N_C (v : ℂ) =
          !![((2 * v ^ 2 - 1 : ℝ) : ℂ),
              2 * Complex.I * ((v * Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ);
             -2 * Complex.I * ((v * Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ),
              ((2 * v ^ 2 - 1 : ℝ) : ℂ)] ∧
        (coinPG N_C (v : ℂ))ᴴ * coinPG N_C (v : ℂ) ≠ 1)) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (dt : ℝ) (H : Matrix ι ι ℂ),
      Hᴴ = H →
      IsUnit (A_plus dt H).det ∧
      A_plus dt H * (A_plus dt H)⁻¹ = 1 ∧
      (A_plus dt H)⁻¹ * A_plus dt H = 1 ∧
      U_Cayley dt H * (U_Cayley dt H)ᴴ = 1 ∧
      (U_Cayley dt H)ᴴ * U_Cayley dt H = 1 ∧
      (∀ ψ : ι → ℂ, cNormSq (A_plus dt H *ᵥ ψ) = cNormSq ψ + (dt / 2) ^ 2 * cNormSq (H *ᵥ ψ) ∧
        cNormSq ψ ≤ cNormSq (A_plus dt H *ᵥ ψ) ∧
        cNormSq (U_Cayley dt H *ᵥ ψ) = cNormSq ψ)) ∧
    (∀ (N : ℕ) (dt : ℝ) (v : Fin N → ℝ),
      (H_PG v)ᴴ = H_PG v ∧
      U_Cayley dt (H_PG v) * (U_Cayley dt (H_PG v))ᴴ = 1 ∧
      (U_Cayley dt (H_PG v))ᴴ * U_Cayley dt (H_PG v) = 1 ∧
      (∀ ψ : Fin N × Fin 2 → ℂ, cNormSq (U_Cayley dt (H_PG v) *ᵥ ψ) = cNormSq ψ) ∧
      sigmaZ_block N * sigmaZ_block N = 1 ∧
      sigmaZ_block N * (H_PG v).map (starRingEnd ℂ) * sigmaZ_block N = -H_PG v) := by
  refine ⟨⟨fun N v => ?_, fun v hv => ?_⟩, fun dt H hH => ?_, fun N dt v => ?_⟩
  · ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [coinPG, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  · refine ⟨fun ⟨N, hN⟩ => by nlinarith [sq_nonneg N], fun N hU => ?_, ?_, ?_, ?_⟩
    · have h00 := congrFun (congrFun hU 0) 0
      have hsq : ((coinPG (N : ℂ) (v : ℂ))ᴴ * coinPG (N : ℂ) (v : ℂ)) 0 0 =
          ((N ^ 2 + v ^ 2 : ℝ) : ℂ) := by
        simp [coinPG, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hsq] at h00
      have hreal : N ^ 2 + v ^ 2 = 1 := by
        simp only [Matrix.one_apply_eq] at h00
        exact_mod_cast h00
      nlinarith [sq_nonneg N]
    · have hsub : 0 ≤ v ^ 2 - 1 := by linarith
      have hNC2 : (Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) ^ 2 = -((v ^ 2 - 1 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hsub]
        push_cast; ring
      rw [coinPG, Matrix.det_fin_two_of]
      have hsq : Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ) *
          (Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) =
          (Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) ^ 2 := (sq _).symm
      rw [hsq, hNC2]
      push_cast; ring
    · have hsub : 0 ≤ v ^ 2 - 1 := by linarith
      have hrt2 : ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ) * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ) =
          ((v ^ 2 - 1 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsub]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hdiag : -(Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) *
          (Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) + (v : ℂ) * (v : ℂ) =
          2 * (v : ℂ) ^ 2 - 1 := by
        calc -(Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) *
              (Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) + (v : ℂ) * (v : ℂ)
            = -(Complex.I ^ 2) * (((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ) *
                ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) + (v : ℂ) ^ 2 := by ring
          _ = 2 * (v : ℂ) ^ 2 - 1 := by rw [hI2, hrt2]; push_cast; ring
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [coinPG, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdiag
      · ring
      · ring
      · linear_combination hdiag
    · intro hU
      have h00 := congrFun (congrFun hU 0) 0
      have hsub : 0 ≤ v ^ 2 - 1 := by linarith
      have hrt2 : ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ) * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ) =
          ((v ^ 2 - 1 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsub]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hdiag : -(Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) *
          (Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) + (v : ℂ) * (v : ℂ) =
          2 * (v : ℂ) ^ 2 - 1 := by
        calc -(Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) *
              (Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) + (v : ℂ) * (v : ℂ)
            = -(Complex.I ^ 2) * (((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ) *
                ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) + (v : ℂ) ^ 2 := by ring
          _ = 2 * (v : ℂ) ^ 2 - 1 := by rw [hI2, hrt2]; push_cast; ring
      have h00_val : ((coinPG (Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) (v : ℂ))ᴴ *
          coinPG (Complex.I * ((Real.sqrt (v ^ 2 - 1) : ℝ) : ℂ)) (v : ℂ)) 0 0 =
          ((2 * v ^ 2 - 1 : ℝ) : ℂ) := by
        simp [coinPG, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination hdiag
      rw [h00_val] at h00
      have hre : 2 * v ^ 2 - 1 = 1 := by
        simp only [Matrix.one_apply_eq] at h00
        exact_mod_cast h00
      linarith
  · obtain ⟨hu, hm, hi, hUR, hUL, hnorm⟩ := cayley_unitary_universal dt H hH
    exact ⟨hu, hm, hi, hUR, hUL, fun ψ =>
      ⟨(A_plus_normSq dt H hH ψ).1, (A_plus_normSq dt H hH ψ).2, hnorm ψ⟩⟩
  · have hH := H_PG_hermitian v
    obtain ⟨_, _, _, hUR, hUL, hnorm⟩ := cayley_unitary_universal dt (H_PG v) hH
    obtain ⟨hsz, hph⟩ := H_PG_particle_hole v
    exact ⟨hH, hUR, hUL, hnorm, hsz, hph⟩

/-! ## §4 Fermionic Bogoliubov Unitarity, CAR, Fermi-Dirac Spectrum, and Exact `1+1D` Dirac Hawking Flux / Entanglement Rate (`W4-3`) -/

/-- `2 x 2` fermionic `SU(2)` Bogoliubov transformation (`|alpha|^2 + |beta|^2 = 1`). -/
def B_fermi (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![α, β; -star β, star α]

/-- `2 x 2` bosonic `SU(1,1)` Bogoliubov transformation (`|alpha|^2 - |beta|^2 = 1`). -/
def B_bose (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![α, β; star β, star α]

/-- Mode-1 fermionic annihilation operator `c_1` on the two-mode Fock space `Fin 4 -> C`
(`0 = |00>`, `1 = |10>`, `2 = |01>`, `3 = |11>`). -/
def c1_ann : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

/-- Mode-2 fermionic annihilation operator `c_2` with Jordan-Wigner phase `c_2 |11> = -|10>`. -/
def c2_ann : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, -1;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Bogoliubov-transformed outgoing Hawking particle annihilator `c_out = alpha c_1 + beta c_2^dag`. -/
def c_out_fock (α β : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  α • c1_ann + β • c2_annᴴ

/-- Bogoliubov-transformed interior Hawking partner annihilator `d_out = -beta c_1^dag + alpha c_2`. -/
def d_out_fock (α β : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-β) • c1_annᴴ + α • c2_ann

/-- Two-mode infalling vacuum vector `|00>` in `Fin 4 -> C`. -/
def e0_fock : Fin 4 → ℂ := (Pi.single 0 (1 : ℂ) : Fin 4 → ℂ)

/-- Binary von Neumann entanglement entropy `H_2(p) = -p log p - (1 - p) log(1 - p)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

/-- Continuum `1+1D` single-chiral Weyl Hawking energy flux `(1 / (2 pi)) int_0^inf w nFD(1/T_H, w) dw`. -/
noncomputable def Phi_Weyl (T_H : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ ω in Set.Ioi (0 : ℝ), ω * nFD (1 / T_H) 0 ω

/-- Particle-hole doubled `1+1D` Dirac Hawking energy flux `2 * Phi_Weyl T_H`. -/
noncomputable def Phi_Dirac (T_H : ℝ) : ℝ :=
  2 * Phi_Weyl T_H

/-- Continuum `1+1D` single-chiral Weyl Hawking entanglement entropy rate
`(1 / (2 pi)) int_0^inf H_2(nFD(1/T_H, w)) dw`. -/
noncomputable def dS_Weyl (T_H : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ ω in Set.Ioi (0 : ℝ), binaryEntropy (nFD (1 / T_H) 0 ω)

/-- Particle-hole doubled `1+1D` Dirac Hawking entanglement entropy rate `2 * dS_Weyl T_H`. -/
noncomputable def dS_Dirac (T_H : ℝ) : ℝ :=
  2 * dS_Weyl T_H

private lemma star_mul_self_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private lemma mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_norm_sq]

private def matEqBool4 (A B : Matrix (Fin 4) (Fin 4) ℤ) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j => A i j == B i j

private lemma mat_eq_of_bool4 {A B : Matrix (Fin 4) (Fin 4) ℤ}
    (h : matEqBool4 A B = true) : A = B := by
  ext i j
  unfold matEqBool4 at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  exact h i j

private def c1_annZ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

private def c2_annZ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 0;
     0, 0, 0, -1;
     0, 0, 0, 0;
     0, 0, 0, 0]

private lemma c1_ann_eq_cast : c1_ann = c1_annZ.map (Int.cast : ℤ → ℂ) := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [c1_ann, c1_annZ]

private lemma c2_ann_eq_cast : c2_ann = c2_annZ.map (Int.cast : ℤ → ℂ) := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [c2_ann, c2_annZ]

private lemma fock_base_carZ :
    c1_annZ * c1_annZᵀ + c1_annZᵀ * c1_annZ = 1 ∧
    c2_annZ * c2_annZᵀ + c2_annZᵀ * c2_annZ = 1 ∧
    c1_annZ * c2_annZ + c2_annZ * c1_annZ = 0 ∧
    c1_annZ * c2_annZᵀ + c2_annZᵀ * c1_annZ = 0 ∧
    c1_annZᵀ * c2_annZᵀ + c2_annZᵀ * c1_annZᵀ = 0 ∧
    c1_annZᵀ * c2_annZ + c2_annZ * c1_annZᵀ = 0 := by
  refine ⟨mat_eq_of_bool4 (by decide), mat_eq_of_bool4 (by decide),
    mat_eq_of_bool4 (by decide), mat_eq_of_bool4 (by decide),
    mat_eq_of_bool4 (by decide), mat_eq_of_bool4 (by decide)⟩

private lemma fock_base_car :
    c1_ann * c1_annᴴ + c1_annᴴ * c1_ann = 1 ∧
    c2_ann * c2_annᴴ + c2_annᴴ * c2_ann = 1 ∧
    c1_ann * c2_ann + c2_ann * c1_ann = 0 ∧
    c1_ann * c2_annᴴ + c2_annᴴ * c1_ann = 0 ∧
    c1_annᴴ * c2_annᴴ + c2_annᴴ * c1_annᴴ = 0 ∧
    c1_annᴴ * c2_ann + c2_ann * c1_annᴴ = 0 := by
  have hT : ∀ A : Matrix (Fin 4) (Fin 4) ℤ,
      (A.map (Int.cast : ℤ → ℂ))ᴴ = Aᵀ.map (Int.cast : ℤ → ℂ) := by
    intro A; ext i j; simp
  have hadd : ∀ A B : Matrix (Fin 4) (Fin 4) ℤ,
      A.map (Int.cast : ℤ → ℂ) + B.map (Int.cast : ℤ → ℂ) =
        (A + B).map (Int.cast : ℤ → ℂ) := by
    intro A B; ext i j; simp
  have hzero : (0 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℂ) = 0 := by
    ext i j; simp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fock_base_carZ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c1_ann_eq_cast]; simp only [hT]; rw [← intCast_mat_mul, ← intCast_mat_mul, hadd, h1, intCast_mat_one]
  · rw [c2_ann_eq_cast]; simp only [hT]; rw [← intCast_mat_mul, ← intCast_mat_mul, hadd, h2, intCast_mat_one]
  · rw [c1_ann_eq_cast, c2_ann_eq_cast, ← intCast_mat_mul, ← intCast_mat_mul, hadd, h3, hzero]
  · rw [c1_ann_eq_cast, c2_ann_eq_cast]; simp only [hT]; rw [← intCast_mat_mul, ← intCast_mat_mul, hadd, h4, hzero]
  · rw [c1_ann_eq_cast, c2_ann_eq_cast]; simp only [hT]; rw [← intCast_mat_mul, ← intCast_mat_mul, hadd, h5, hzero]
  · rw [c1_ann_eq_cast, c2_ann_eq_cast]; simp only [hT]; rw [← intCast_mat_mul, ← intCast_mat_mul, hadd, h6, hzero]

private lemma hasSum_zeta_two_shifted :
    HasSum (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := _root_.hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at hz
  simpa [Finset.sum_range_one] using hz

private lemma hasSum_alt_zeta_two :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 12) := by
  have hf := hasSum_zeta_two_shifted
  let g : ℕ → ℝ := fun m => (1 - (-1 : ℝ) ^ m) / ((m + 1 : ℕ) : ℝ) ^ 2
  have hg_even : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ => 2 * k + 1) → g m = 0 := by
    intro m hm
    rcases Nat.even_or_odd m with hev | hodd
    · simp [g, hev.neg_one_pow]
    · obtain ⟨k, rfl⟩ := hodd
      exact absurd ⟨k, rfl⟩ hm
  have hg_inj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp at h; omega
  have hg_comp : (fun k : ℕ => g (2 * k + 1)) =
      fun k : ℕ => (1 / 2 : ℝ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    ext k
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp only [g, hodd.neg_one_pow]
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2ne : (2 * (k : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne, h2ne]
    ring
  have hg : HasSum g (Real.pi ^ 2 / 12) := by
    rw [← hg_inj.hasSum_iff hg_even]
    change HasSum (fun k : ℕ => g (2 * k + 1)) (Real.pi ^ 2 / 12)
    rw [hg_comp, show Real.pi ^ 2 / 12 = (1 / 2 : ℝ) * (Real.pi ^ 2 / 6) by ring]
    exact hf.mul_left (1 / 2)
  have hsub := hf.sub hg
  rw [show Real.pi ^ 2 / 6 - Real.pi ^ 2 / 12 = Real.pi ^ 2 / 12 by ring] at hsub
  refine hsub.congr_fun fun m => ?_
  dsimp [g]
  ring

private lemma fermi_flux_integral {β : ℝ} (hβ : 0 < β) :
    (∫ ω in Set.Ioi (0 : ℝ), ω * nFD β 0 ω) = (Real.pi ^ 2 / 12) / β ^ 2 := by
  let F : ℕ → ℝ → ℝ := fun m ω => (-1 : ℝ) ^ m * (ω * Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω))
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hbase : ∀ m : ℕ,
      (∫ ω in Set.Ioi (0 : ℝ), ω * Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω)) =
        (1 / β ^ 2) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    let c : ℝ := ((m + 1 : ℕ) : ℝ) * β
    have hc : 0 < c := by positivity
    have hpow : Set.EqOn (fun ω : ℝ => ω ^ ((2 : ℝ) - 1) * Real.exp (-(c * ω)))
        (fun ω : ℝ => ω * Real.exp (-(c * ω))) (Set.Ioi 0) := by
      intro ω _; dsimp only
      rw [show (2 : ℝ) - 1 = (1 : ℝ) by norm_num, Real.rpow_one]
    have hI0 : (∫ ω in Set.Ioi (0 : ℝ), ω * Real.exp (-(c * ω))) = 1 / c ^ 2 := by
      rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpow,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hc]
      have hG2 : Real.Gamma (2 : ℝ) = 1 := by
        rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num [Nat.factorial]
      have hp2 : (1 / c) ^ (2 : ℝ) = 1 / c ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, _root_.one_div_pow]
      rw [hG2, hp2, mul_one]
    have hEq : (fun ω : ℝ => ω * Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω)) =
        fun ω => ω * Real.exp (-(c * ω)) := by
      ext ω; dsimp only [c]; ring_nf
    rw [hEq, hI0]
    dsimp only [c]
    field_simp [hβ.ne']
  have hterm : ∀ m : ℕ, (∫ ω in Set.Ioi (0 : ℝ), F m ω) =
      (1 / β ^ 2) * ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    have hF_eq : F m = fun ω => (-1 : ℝ) ^ m * (ω * Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω)) := rfl
    rw [hF_eq, MeasureTheory.integral_const_mul, hbase m]
    ring
  have hF_int : ∀ m : ℕ, MeasureTheory.Integrable (F m) μ := by
    intro m
    refine MeasureTheory.Integrable.of_integral_ne_zero ?_
    change (∫ ω in Set.Ioi (0 : ℝ), F m ω) ≠ 0
    rw [hterm m]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    exact mul_ne_zero (by positivity) (div_ne_zero hpow_ne (pow_ne_zero 2 hm_ne))
  have hnorm_eq : ∀ m : ℕ, (∫ ω, ‖F m ω‖ ∂μ) =
      (1 / β ^ 2) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    have hnn : Set.EqOn (fun ω => ‖F m ω‖)
        (fun ω => ω * Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω)) (Set.Ioi 0) := by
      intro ω hω
      have hω0 : 0 < ω := hω
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity)]
    change (∫ ω in Set.Ioi (0 : ℝ), ‖F m ω‖) = _
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hnn, hbase m]
  have hnorm_sum : HasSum (fun m : ℕ => ∫ ω, ‖F m ω‖ ∂μ) ((1 / β ^ 2) * (Real.pi ^ 2 / 6)) := by
    simp_rw [hnorm_eq]
    exact hasSum_zeta_two_shifted.mul_left (1 / β ^ 2)
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hnorm_sum.summable
  have hpt_eq : Set.EqOn (fun ω => ∑' m : ℕ, F m ω) (fun ω => ω * nFD β 0 ω) (Set.Ioi 0) := by
    intro ω hω
    have hω0 : 0 < ω := hω
    have hr_pos : 0 < Real.exp (-β * ω) := Real.exp_pos _
    have hr_lt1 : Real.exp (-β * ω) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hr_norm : ‖-Real.exp (-β * ω)‖ < 1 := by
      rw [norm_neg, Real.norm_of_nonneg hr_pos.le]; exact hr_lt1
    have hgeo := (hasSum_geometric_of_norm_lt_one hr_norm).mul_left (ω * Real.exp (-β * ω))
    have hrhs : (ω * Real.exp (-β * ω)) * (1 - (-Real.exp (-β * ω)))⁻¹ = ω * nFD β 0 ω := by
      unfold nFD
      have hneg : Real.exp (-β * ω) = (Real.exp (β * ω))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have he_pos : 0 < Real.exp (β * ω) := Real.exp_pos _
      rw [sub_zero, hneg, sub_neg_eq_add]
      field_simp [he_pos.ne', (by positivity : Real.exp (β * ω) + 1 ≠ 0),
        (by positivity : 1 + (Real.exp (β * ω))⁻¹ ≠ 0)]
    have hF_sum : HasSum (fun m : ℕ => F m ω) (ω * nFD β 0 ω) := by
      rw [← hrhs]
      convert hgeo using 1
      ext m
      dsimp only [F]
      have hexp : Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω) =
          Real.exp (-β * ω) * Real.exp (-β * ω) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      calc (-1 : ℝ) ^ m * (ω * Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω))
          = (-1 : ℝ) ^ m * (ω * (Real.exp (-β * ω) * Real.exp (-β * ω) ^ m)) := by rw [hexp]
        _ = ω * Real.exp (-β * ω) * ((-1 : ℝ) ^ m * Real.exp (-β * ω) ^ m) := by ring
        _ = ω * Real.exp (-β * ω) * (-Real.exp (-β * ω)) ^ m := by
              rw [← mul_pow, neg_one_mul]
    exact hF_sum.tsum_eq
  have hsum_val : HasSum (fun m : ℕ => ∫ ω, F m ω ∂μ) ((Real.pi ^ 2 / 12) / β ^ 2) := by
    have hterm' : ∀ m : ℕ, (∫ ω, F m ω ∂μ) =
        (1 / β ^ 2) * ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) := hterm
    simp_rw [hterm']
    rw [show (Real.pi ^ 2 / 12) / β ^ 2 = (1 / β ^ 2) * (Real.pi ^ 2 / 12) by ring]
    exact hasSum_alt_zeta_two.mul_left (1 / β ^ 2)
  calc (∫ ω in Set.Ioi (0 : ℝ), ω * nFD β 0 ω)
      = ∫ ω in Set.Ioi (0 : ℝ), (∑' m : ℕ, F m ω) :=
          (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt_eq).symm
    _ = ∑' m : ℕ, ∫ ω, F m ω ∂μ := htsum_int.symm
    _ = (Real.pi ^ 2 / 12) / β ^ 2 := hsum_val.tsum_eq

private lemma fermi_log_integral {β : ℝ} (hβ : 0 < β) :
    (∫ ω in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-β * ω))) = (Real.pi ^ 2 / 12) / β := by
  let L : ℕ → ℝ → ℝ := fun m ω =>
    ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) * Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω)
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hbase : ∀ m : ℕ,
      (∫ ω in Set.Ioi (0 : ℝ), Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω)) =
        1 / (((m + 1 : ℕ) : ℝ) * β) := by
    intro m
    let c : ℝ := ((m + 1 : ℕ) : ℝ) * β
    have hc : 0 < c := by positivity
    have hpow : Set.EqOn (fun ω : ℝ => ω ^ ((1 : ℝ) - 1) * Real.exp (-(c * ω)))
        (fun ω : ℝ => Real.exp (-(c * ω))) (Set.Ioi 0) := by
      intro ω _; dsimp only
      rw [sub_self, Real.rpow_zero, one_mul]
    have hI0 : (∫ ω in Set.Ioi (0 : ℝ), Real.exp (-(c * ω))) = 1 / c := by
      rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpow,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hc, Real.rpow_one, Real.Gamma_one, mul_one]
    have hEq : (fun ω : ℝ => Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω)) =
        fun ω => Real.exp (-(c * ω)) := by
      ext ω; dsimp only [c]; ring_nf
    rw [hEq, hI0]
  have hterm : ∀ m : ℕ, (∫ ω in Set.Ioi (0 : ℝ), L m ω) =
      (1 / β) * ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    have hL_eq : L m = fun ω => ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω) := rfl
    rw [hL_eq, MeasureTheory.integral_const_mul, hbase m]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hβ.ne', hm_ne]
  have hL_int : ∀ m : ℕ, MeasureTheory.Integrable (L m) μ := by
    intro m
    refine MeasureTheory.Integrable.of_integral_ne_zero ?_
    change (∫ ω in Set.Ioi (0 : ℝ), L m ω) ≠ 0
    rw [hterm m]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    exact mul_ne_zero (by positivity) (div_ne_zero hpow_ne (pow_ne_zero 2 hm_ne))
  have hnorm_eq : ∀ m : ℕ, (∫ ω, ‖L m ω‖ ∂μ) =
      (1 / β) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    have hnn : Set.EqOn (fun ω => ‖L m ω‖)
        (fun ω => (1 / ((m + 1 : ℕ) : ℝ)) * Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω)) (Set.Ioi 0) := by
      intro ω _
      dsimp only [L]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ)),
        abs_of_nonneg (Real.exp_pos _).le]
    change (∫ ω in Set.Ioi (0 : ℝ), ‖L m ω‖) = _
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hnn,
      MeasureTheory.integral_const_mul, hbase m]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hβ.ne', hm_ne]
  have hnorm_sum : HasSum (fun m : ℕ => ∫ ω, ‖L m ω‖ ∂μ) ((1 / β) * (Real.pi ^ 2 / 6)) := by
    simp_rw [hnorm_eq]
    exact hasSum_zeta_two_shifted.mul_left (1 / β)
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hL_int hnorm_sum.summable
  have hpt_eq : Set.EqOn (fun ω => ∑' m : ℕ, L m ω)
      (fun ω => Real.log (1 + Real.exp (-β * ω))) (Set.Ioi 0) := by
    intro ω hω
    have hω0 : 0 < ω := hω
    have hr_pos : 0 < Real.exp (-β * ω) := Real.exp_pos _
    have hr_lt1 : Real.exp (-β * ω) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h_abs : |-Real.exp (-β * ω)| < 1 := by
      rw [abs_neg, abs_of_pos hr_pos]; exact hr_lt1
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one h_abs).neg
    have hlog_eq : -(-Real.log (1 - (-Real.exp (-β * ω)))) = Real.log (1 + Real.exp (-β * ω)) := by
      rw [neg_neg, sub_neg_eq_add]
    rw [hlog_eq] at hlog
    have hL_sum : HasSum (fun m : ℕ => L m ω) (Real.log (1 + Real.exp (-β * ω))) := by
      convert hlog using 1
      ext m
      dsimp only [L]
      have hexp : Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω) = Real.exp (-β * ω) ^ (m + 1) := by
        rw [← Real.exp_nat_mul]
        congr 1; push_cast; ring
      calc ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) * Real.exp (-(((m + 1 : ℕ) : ℝ) * β) * ω)
          = -(((-1 : ℝ) ^ (m + 1) * Real.exp (-β * ω) ^ (m + 1)) / ((m : ℝ) + 1)) := by
              rw [hexp, pow_succ (-1 : ℝ) m]
              push_cast; ring
        _ = -((-Real.exp (-β * ω)) ^ (m + 1) / ((m : ℝ) + 1)) := by
              rw [← mul_pow, neg_one_mul]
    exact hL_sum.tsum_eq
  have hsum_val : HasSum (fun m : ℕ => ∫ ω, L m ω ∂μ) ((Real.pi ^ 2 / 12) / β) := by
    have hterm' : ∀ m : ℕ, (∫ ω, L m ω ∂μ) =
        (1 / β) * ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) := hterm
    simp_rw [hterm']
    rw [show (Real.pi ^ 2 / 12) / β = (1 / β) * (Real.pi ^ 2 / 12) by ring]
    exact hasSum_alt_zeta_two.mul_left (1 / β)
  calc (∫ ω in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-β * ω)))
      = ∫ ω in Set.Ioi (0 : ℝ), (∑' m : ℕ, L m ω) :=
          (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt_eq).symm
    _ = ∑' m : ℕ, ∫ ω, L m ω ∂μ := htsum_int.symm
    _ = (Real.pi ^ 2 / 12) / β := hsum_val.tsum_eq

private lemma binaryEntropy_nFD_eq (β ω : ℝ) :
    binaryEntropy (nFD β 0 ω) = β * (ω * nFD β 0 ω) + Real.log (1 + Real.exp (-β * ω)) := by
  let E : ℝ := Real.exp (β * ω)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE1_pos : 0 < E + 1 := by positivity
  have hp : nFD β 0 ω = 1 / (E + 1) := by unfold nFD E; simp
  have h1p : 1 - nFD β 0 ω = E / (E + 1) := by
    rw [hp]
    field_simp [hE1_pos.ne']
    ring
  have hlog_p : Real.log (1 / (E + 1)) = -Real.log (E + 1) := by
    rw [one_div, Real.log_inv]
  have hlog_1p : Real.log (E / (E + 1)) = Real.log E - Real.log (E + 1) :=
    Real.log_div hE_pos.ne' hE1_pos.ne'
  have hlog_E : Real.log E = β * ω := Real.log_exp (β * ω)
  have hneg_exp : 1 + Real.exp (-β * ω) = (E + 1) / E := by
    have hneg : Real.exp (-β * ω) = E⁻¹ := by
      dsimp only [E]; rw [← Real.exp_neg]; congr 1; ring
    rw [hneg]
    field_simp [hE_pos.ne']
  have hlog_neg : Real.log (1 + Real.exp (-β * ω)) = Real.log (E + 1) - β * ω := by
    rw [hneg_exp, Real.log_div hE1_pos.ne' hE_pos.ne', hlog_E]
  unfold binaryEntropy
  rw [h1p, hp, hlog_p, hlog_1p, hlog_E, hlog_neg]
  field_simp [hE1_pos.ne']
  ring

private lemma fermi_entropy_integral {β : ℝ} (hβ : 0 < β) :
    (∫ ω in Set.Ioi (0 : ℝ), binaryEntropy (nFD β 0 ω)) = (Real.pi ^ 2 / 6) / β := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hf1_val : (∫ ω in Set.Ioi (0 : ℝ), β * (ω * nFD β 0 ω)) = (Real.pi ^ 2 / 12) / β := by
    rw [MeasureTheory.integral_const_mul, fermi_flux_integral hβ]
    field_simp [hβ.ne']
  have hf2_val : (∫ ω in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-β * ω))) = (Real.pi ^ 2 / 12) / β :=
    fermi_log_integral hβ
  have hInt1 : MeasureTheory.Integrable (fun ω => β * (ω * nFD β 0 ω)) μ := by
    refine MeasureTheory.Integrable.of_integral_ne_zero ?_
    change (∫ ω in Set.Ioi (0 : ℝ), β * (ω * nFD β 0 ω)) ≠ 0
    rw [hf1_val]
    positivity
  have hInt2 : MeasureTheory.Integrable (fun ω => Real.log (1 + Real.exp (-β * ω))) μ := by
    refine MeasureTheory.Integrable.of_integral_ne_zero ?_
    change (∫ ω in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-β * ω))) ≠ 0
    rw [hf2_val]
    positivity
  change (∫ ω, binaryEntropy (nFD β 0 ω) ∂μ) = (Real.pi ^ 2 / 6) / β
  have hpt : ∀ ω, binaryEntropy (nFD β 0 ω) =
      β * (ω * nFD β 0 ω) + Real.log (1 + Real.exp (-β * ω)) := binaryEntropy_nFD_eq β
  simp_rw [hpt]
  rw [MeasureTheory.integral_add hInt1 hInt2]
  change (∫ ω in Set.Ioi (0 : ℝ), β * (ω * nFD β 0 ω)) +
      (∫ ω in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-β * ω))) = (Real.pi ^ 2 / 6) / β
  rw [hf1_val, hf2_val]
  ring

/-- **Theorem 4 (`FermionicBogoliubov_CAR_HawkingSpectrum_And_DiracFlux`, `W4-3`, `shape, not a result`):**
1. **`2 x 2` fermionic `SU(2)` Bogoliubov vs bosonic `SU(1,1)`:** `B_fermi` is unitary (`SU(2)`)
   under `|alpha|^2 + |beta|^2 = 1`, contrasting with `B_bose` / `UnruhEffect.B_bogoC` (`SU(1,1)`,
   `|alpha|^2 - |beta|^2 = 1`).
2. **Exact CAR preservation & vacuum pair creation:** `c_out_fock` and `d_out_fock` obey all four
   canonical anticommutation relations (`{c_out, c_out^dag} = 1`, `{d_out, d_out^dag} = 1`,
   `{c_out, d_out} = 0`, `{c_out, d_out^dag} = 0`) and yield Hawking pair occupation `|beta|^2`
   in the infalling vacuum `|00>`.
3. **Uniqueness & monotonicity of Fermi-Dirac Hawking occupation:** `|alpha|^2 + |beta|^2 = 1` and
   `|beta|^2 / |alpha|^2 = exp(-omega / T_H)` (`T_H = kappa / (2 pi)`) uniquely force
   `|beta|^2 = 1 / (exp(omega / T_H) + 1) = nFD (1 / T_H) 0 omega`, strictly in `(0, 1/2)`,
   monotonically decreasing in `omega`, and strictly increasing in `kappa`.
4. **Exact `1+1D` Weyl vs particle-hole-doubled Dirac Stefan-Boltzmann Hawking flux & entropy rate:**
   `Phi_Weyl T_H = (pi / 24) T_H^2`, `Phi_Dirac T_H = 2 * Phi_Weyl T_H = (pi / 12) T_H^2`,
   `dS_Weyl T_H = (pi / 12) T_H`, `dS_Dirac T_H = 2 * dS_Weyl T_H = (pi / 6) T_H`,
   exact `kappa^2` / `kappa` scaling, and `Phi_Dirac / (T_H * dS_Dirac) = 1 / 2`. -/
theorem FermionicBogoliubov_CAR_HawkingSpectrum_And_DiracFlux :
    (∀ α β : ℂ,
      (‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
        (B_fermi α β)ᴴ * B_fermi α β = 1 ∧
        B_fermi α β * (B_fermi α β)ᴴ = 1 ∧
        (B_fermi α β).det = 1 ∧
        c_out_fock α β * (c_out_fock α β)ᴴ + (c_out_fock α β)ᴴ * c_out_fock α β = 1 ∧
        d_out_fock α β * (d_out_fock α β)ᴴ + (d_out_fock α β)ᴴ * d_out_fock α β = 1 ∧
        c_out_fock α β * d_out_fock α β + d_out_fock α β * c_out_fock α β = 0 ∧
        c_out_fock α β * (d_out_fock α β)ᴴ + (d_out_fock α β)ᴴ * c_out_fock α β = 0 ∧
        cInner e0_fock (((c_out_fock α β)ᴴ * c_out_fock α β) *ᵥ e0_fock) = ((‖β‖ ^ 2 : ℝ) : ℂ) ∧
        cInner e0_fock (((d_out_fock α β)ᴴ * d_out_fock α β) *ᵥ e0_fock) = ((‖β‖ ^ 2 : ℝ) : ℂ)) ∧
      (‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 →
        (B_bose α β)ᴴ * UnruhEffect.eta2C * B_bose α β = UnruhEffect.eta2C)) ∧
    (∀ (α β : ℂ) (ω κ : ℝ), 0 < ω → 0 < κ →
      let T_H := UnruhEffect.tempUnruh κ
      ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
      ‖β‖ ^ 2 / ‖α‖ ^ 2 = Real.exp (-ω / T_H) →
      ‖α‖ ^ 2 = 1 / (1 + Real.exp (-ω / T_H)) ∧
      ‖β‖ ^ 2 = 1 / (Real.exp (ω / T_H) + 1) ∧
      ‖β‖ ^ 2 = nFD (1 / T_H) 0 ω ∧
      0 < ‖β‖ ^ 2 ∧ ‖β‖ ^ 2 < 1 / 2) ∧
    (∀ κ ω₁ ω₂ : ℝ, 0 < κ → 0 < ω₁ → ω₁ < ω₂ →
      nFD (1 / UnruhEffect.tempUnruh κ) 0 ω₂ < nFD (1 / UnruhEffect.tempUnruh κ) 0 ω₁) ∧
    (∀ κ₁ κ₂ ω : ℝ, 0 < κ₁ → κ₁ < κ₂ → 0 < ω →
      nFD (1 / UnruhEffect.tempUnruh κ₁) 0 ω < nFD (1 / UnruhEffect.tempUnruh κ₂) 0 ω) ∧
    (∀ T_H : ℝ, 0 < T_H →
      Phi_Weyl T_H = (Real.pi / 24) * T_H ^ 2 ∧
      Phi_Dirac T_H = 2 * Phi_Weyl T_H ∧
      Phi_Dirac T_H = (Real.pi / 12) * T_H ^ 2 ∧
      dS_Weyl T_H = (Real.pi / 12) * T_H ∧
      dS_Dirac T_H = 2 * dS_Weyl T_H ∧
      dS_Dirac T_H = (Real.pi / 6) * T_H ∧
      Phi_Dirac T_H / (T_H * dS_Dirac T_H) = 1 / 2) ∧
    (∀ κ : ℝ, 0 < κ →
      Phi_Dirac (UnruhEffect.tempUnruh κ) = κ ^ 2 / (48 * Real.pi) ∧
      dS_Dirac (UnruhEffect.tempUnruh κ) = κ / 12) ∧
    (∀ G M : ℝ, 0 < G → 0 < M →
      UnruhEffect.tempUnruh (surfaceGravitySchw G M) = tempHawking G M ∧
      1 / tempHawking G M = betaHawking G M ∧
      Phi_Dirac (tempHawking G M) = (Real.pi / 12) * tempHawking G M ^ 2 ∧
      dS_Dirac (tempHawking G M) = (Real.pi / 6) * tempHawking G M) := by
  refine ⟨fun α β => ⟨fun hF => ?_, fun hB => ?_⟩, fun α β ω κ hω hκ => ?_,
    fun κ ω₁ ω₂ hκ hω₁ h12 => ?_, fun κ₁ κ₂ ω hκ₁ h12 hω => ?_, fun T_H hTH => ?_,
    fun κ hκ => ?_, fun G M hG hM => ?_⟩
  · have hC : star α * α + star β * β = 1 := by
      rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, ← Complex.ofReal_add, hF,
        Complex.ofReal_one]
    have hC' : α * star α + β * star β = 1 := by
      simpa [mul_comm] using hC
    have hC_conj : starRingEnd ℂ α * α + starRingEnd ℂ β * β = 1 := hC
    have hU1 : (B_fermi α β)ᴴ * B_fermi α β = 1 := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [B_fermi, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hC_conj
      · ring
      · ring
      · linear_combination hC_conj
    have hU2 : B_fermi α β * (B_fermi α β)ᴴ = 1 := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [B_fermi, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hC_conj
      · ring
      · ring
      · linear_combination hC_conj
    have hdet : (B_fermi α β).det = 1 := by
      rw [B_fermi, Matrix.det_fin_two_of]
      calc α * star α - β * -star β = α * star α + β * star β := by ring
        _ = 1 := hC'
    obtain ⟨hc1, hc2, hc12, hc12d, hc1d2d, hc1d2⟩ := fock_base_car
    have hcd_out : c_out_fock α β * (c_out_fock α β)ᴴ + (c_out_fock α β)ᴴ * c_out_fock α β = 1 := by
      unfold c_out_fock
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      trans (α * star α) • (c1_ann * c1_annᴴ + c1_annᴴ * c1_ann) +
          (β * star β) • (c2_ann * c2_annᴴ + c2_annᴴ * c2_ann) +
          (α * star β) • (c1_ann * c2_ann + c2_ann * c1_ann) +
          (star α * β) • (c1_annᴴ * c2_annᴴ + c2_annᴴ * c1_annᴴ)
      · simp only [smul_add, mul_comm (star α) α, mul_comm (star β) β, mul_comm β (star α),
          mul_comm (star β) α]
        abel
      · rw [hc1, hc2, hc12, hc1d2d, smul_zero, smul_zero, add_zero, add_zero, ← add_smul, hC',
          one_smul]
    have hdd_out : d_out_fock α β * (d_out_fock α β)ᴴ + (d_out_fock α β)ᴴ * d_out_fock α β = 1 := by
      unfold d_out_fock
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_neg, neg_mul,
        mul_neg, neg_neg]
      trans (α * star α) • (c2_ann * c2_annᴴ + c2_annᴴ * c2_ann) +
          (β * star β) • (c1_ann * c1_annᴴ + c1_annᴴ * c1_ann) -
          (α * star β) • (c1_ann * c2_ann + c2_ann * c1_ann) -
          (star α * β) • (c1_annᴴ * c2_annᴴ + c2_annᴴ * c1_annᴴ)
      · simp only [smul_add, neg_smul, mul_comm (star α) α, mul_comm (star β) β,
          mul_comm β (star α), mul_comm (star β) α]
        abel
      · rw [hc1, hc2, hc12, hc1d2d, smul_zero, smul_zero, sub_zero, sub_zero, ← add_smul, hC',
          one_smul]
    have hcd_ac : c_out_fock α β * d_out_fock α β + d_out_fock α β * c_out_fock α β = 0 := by
      unfold c_out_fock d_out_fock
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, mul_neg]
      trans (α * α) • (c1_ann * c2_ann + c2_ann * c1_ann) -
          (β * β) • (c1_annᴴ * c2_annᴴ + c2_annᴴ * c1_annᴴ) +
          (α * β) • (c2_ann * c2_annᴴ + c2_annᴴ * c2_ann -
            (c1_ann * c1_annᴴ + c1_annᴴ * c1_ann))
      · simp only [smul_add, smul_sub, neg_smul, mul_comm β α]
        abel
      · rw [hc12, hc1d2d, hc1, hc2, sub_self, smul_zero, smul_zero, smul_zero, sub_zero,
          add_zero]
    have hcd_dag_ac : c_out_fock α β * (d_out_fock α β)ᴴ +
        (d_out_fock α β)ᴴ * c_out_fock α β = 0 := by
      have h11 : c1_ann * c1_ann = 0 := by
        ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
          simp [c1_ann, Matrix.mul_apply, Fin.sum_univ_four]
      have h22 : c2_annᴴ * c2_annᴴ = 0 := by
        ext i j; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
          simp [c2_ann, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
      unfold c_out_fock d_out_fock
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_neg, neg_mul,
        mul_neg, h11, h22, smul_zero, add_zero, zero_add]
      trans (α * star α) • (c1_ann * c2_annᴴ + c2_annᴴ * c1_ann) -
          (β * star β) • (c1_ann * c2_annᴴ + c2_annᴴ * c1_ann)
      · simp only [smul_add, neg_smul, mul_comm (star α) α, mul_comm (star β) β]
        abel
      · rw [hc12d, smul_zero, smul_zero, sub_self]
    have hvac_c : cInner e0_fock (((c_out_fock α β)ᴴ * c_out_fock α β) *ᵥ e0_fock) =
        ((‖β‖ ^ 2 : ℝ) : ℂ) := by
      have hact : c_out_fock α β *ᵥ e0_fock = β • (Pi.single 2 (1 : ℂ) : Fin 4 → ℂ) := by
        ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          simp [c_out_fock, e0_fock, c1_ann, c2_ann, Matrix.mulVec, dotProduct,
            Matrix.conjTranspose_apply, Pi.single_apply]
      have hnorm2 : cInner (Pi.single 2 (1 : ℂ) : Fin 4 → ℂ) (Pi.single 2 (1 : ℂ) : Fin 4 → ℂ) = 1 := by
        simp [cInner, Pi.single_apply]
      rw [← Matrix.mulVec_mulVec, ← cInner_adjoint, hact,
        cInner_smul_left, cInner_smul_right, hnorm2, mul_one, star_mul_self_eq_norm_sq]
    have hvac_d : cInner e0_fock (((d_out_fock α β)ᴴ * d_out_fock α β) *ᵥ e0_fock) =
        ((‖β‖ ^ 2 : ℝ) : ℂ) := by
      have hact : d_out_fock α β *ᵥ e0_fock = (-β) • (Pi.single 1 (1 : ℂ) : Fin 4 → ℂ) := by
        ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          simp [d_out_fock, e0_fock, c1_ann, c2_ann, Matrix.mulVec, dotProduct,
            Matrix.conjTranspose_apply, Pi.single_apply]
      have hnorm1 : cInner (Pi.single 1 (1 : ℂ) : Fin 4 → ℂ) (Pi.single 1 (1 : ℂ) : Fin 4 → ℂ) = 1 := by
        simp [cInner, Pi.single_apply]
      rw [← Matrix.mulVec_mulVec, ← cInner_adjoint, hact,
        cInner_smul_left, cInner_smul_right, hnorm1, mul_one, star_mul_self_eq_norm_sq, norm_neg]
    exact ⟨hU1, hU2, hdet, hcd_out, hdd_out, hcd_ac, hcd_dag_ac, hvac_c, hvac_d⟩
  · have hC : star α * α - star β * β = 1 := by
      rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, ← Complex.ofReal_sub, hB,
        Complex.ofReal_one]
    have hC_conj : starRingEnd ℂ α * α - starRingEnd ℂ β * β = 1 := hC
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [B_bose, UnruhEffect.eta2C, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.diagonal_apply]
    · linear_combination hC_conj
    · ring
    · ring
    · linear_combination -hC_conj
  · intro T_H hsum hrat
    have hTH_pos : 0 < T_H := by dsimp only [T_H]; unfold UnruhEffect.tempUnruh; positivity
    have hE_pos : 0 < Real.exp (-ω / T_H) := Real.exp_pos _
    have ha_ne : ‖α‖ ^ 2 ≠ 0 := by
      intro ha0
      rw [ha0, div_zero] at hrat
      exact hE_pos.ne' hrat.symm
    have hb_eq_mul : ‖β‖ ^ 2 = ‖α‖ ^ 2 * Real.exp (-ω / T_H) := by
      rw [(div_eq_iff ha_ne).mp hrat, mul_comm]
    have hden_pos : 0 < 1 + Real.exp (-ω / T_H) := by positivity
    have ha_eq : ‖α‖ ^ 2 = 1 / (1 + Real.exp (-ω / T_H)) := by
      have h1 : ‖α‖ ^ 2 * (1 + Real.exp (-ω / T_H)) = 1 := by linarith
      exact (eq_div_iff hden_pos.ne').mpr h1
    have hb_eq1 : ‖β‖ ^ 2 = Real.exp (-ω / T_H) / (1 + Real.exp (-ω / T_H)) := by
      rw [hb_eq_mul, ha_eq]; ring
    have hneg : Real.exp (-ω / T_H) = (Real.exp (ω / T_H))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hE_p_gt1 : 1 < Real.exp (ω / T_H) := Real.one_lt_exp_iff.mpr (div_pos hω hTH_pos)
    have hE_p_pos : 0 < Real.exp (ω / T_H) := by linarith
    have hb_eq2 : ‖β‖ ^ 2 = 1 / (Real.exp (ω / T_H) + 1) := by
      rw [hb_eq1, hneg]
      field_simp [hE_p_pos.ne', (by linarith : Real.exp (ω / T_H) + 1 ≠ 0),
        (by positivity : 1 + (Real.exp (ω / T_H))⁻¹ ≠ 0)]
    have hb_nFD : ‖β‖ ^ 2 = nFD (1 / T_H) 0 ω := by
      rw [hb_eq2]
      unfold nFD
      rw [show (1 / T_H) * (ω - 0) = ω / T_H by ring]
    have hb_pos : 0 < ‖β‖ ^ 2 := by rw [hb_eq2]; positivity
    have hb_half : ‖β‖ ^ 2 < 1 / 2 := by
      rw [hb_eq2]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    exact ⟨ha_eq, hb_eq2, hb_nFD, hb_pos, hb_half⟩
  · have hβ_pos : 0 < 1 / UnruhEffect.tempUnruh κ := by
      unfold UnruhEffect.tempUnruh; positivity
    exact FermiDirac_Occupation_PauliBound_And_ZeroTempStepLimit.2.1
      (1 / UnruhEffect.tempUnruh κ) 0 ω₁ ω₂ hβ_pos h12
  · have hκ₂ : 0 < κ₂ := lt_trans hκ₁ h12
    have hT1 : 0 < UnruhEffect.tempUnruh κ₁ := by unfold UnruhEffect.tempUnruh; positivity
    have hT2 : 0 < UnruhEffect.tempUnruh κ₂ := by unfold UnruhEffect.tempUnruh; positivity
    have hTlt : UnruhEffect.tempUnruh κ₁ < UnruhEffect.tempUnruh κ₂ := by
      unfold UnruhEffect.tempUnruh
      exact div_lt_div_of_pos_right h12 (by positivity)
    have harg : ω / UnruhEffect.tempUnruh κ₂ < ω / UnruhEffect.tempUnruh κ₁ :=
      div_lt_div_of_pos_left hω hT1 hTlt
    have hexp_lt : Real.exp ((1 / UnruhEffect.tempUnruh κ₂) * (ω - 0)) <
        Real.exp ((1 / UnruhEffect.tempUnruh κ₁) * (ω - 0)) := by
      rw [show (1 / UnruhEffect.tempUnruh κ₂) * (ω - 0) = ω / UnruhEffect.tempUnruh κ₂ by ring,
        show (1 / UnruhEffect.tempUnruh κ₁) * (ω - 0) = ω / UnruhEffect.tempUnruh κ₁ by ring]
      exact Real.exp_lt_exp.mpr harg
    unfold nFD
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · have hβ_pos : 0 < 1 / T_H := one_div_pos.mpr hTH
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hphiW : Phi_Weyl T_H = (Real.pi / 24) * T_H ^ 2 := by
      unfold Phi_Weyl
      rw [fermi_flux_integral hβ_pos]
      field_simp [hpi.ne', hβ_pos.ne', hTH.ne']
      ring
    have hphiD : Phi_Dirac T_H = (Real.pi / 12) * T_H ^ 2 := by
      unfold Phi_Dirac; rw [hphiW]; ring
    have hdSW : dS_Weyl T_H = (Real.pi / 12) * T_H := by
      unfold dS_Weyl
      rw [fermi_entropy_integral hβ_pos]
      field_simp [hpi.ne', hβ_pos.ne', hTH.ne']
      ring
    have hdSD : dS_Dirac T_H = (Real.pi / 6) * T_H := by
      unfold dS_Dirac; rw [hdSW]; ring
    have hrat : Phi_Dirac T_H / (T_H * dS_Dirac T_H) = 1 / 2 := by
      rw [hphiD, hdSD]
      field_simp [hpi.ne', hTH.ne']
      ring
    exact ⟨hphiW, rfl, hphiD, hdSW, rfl, hdSD, hrat⟩
  · have hTH : 0 < UnruhEffect.tempUnruh κ := by unfold UnruhEffect.tempUnruh; positivity
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h1 := (fermi_flux_integral (one_div_pos.mpr hTH))
    have h2 := (fermi_entropy_integral (one_div_pos.mpr hTH))
    constructor
    · unfold Phi_Dirac Phi_Weyl
      rw [h1]
      unfold UnruhEffect.tempUnruh
      field_simp [hpi.ne', hκ.ne']
      ring
    · unfold dS_Dirac dS_Weyl
      rw [h2]
      unfold UnruhEffect.tempUnruh
      field_simp [hpi.ne', hκ.ne']
      ring
  · have hT_eq : UnruhEffect.tempUnruh (surfaceGravitySchw G M) = tempHawking G M := rfl
    have hκ_pos : 0 < surfaceGravitySchw G M := by
      unfold surfaceGravitySchw; positivity
    have hT_pos : 0 < tempHawking G M := by
      rw [← hT_eq]; unfold UnruhEffect.tempUnruh; positivity
    have hinv : 1 / tempHawking G M = betaHawking G M := by
      unfold tempHawking betaHawking UnruhEffect.tempUnruh UnruhEffect.betaUnruh
      rw [one_div_div]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h1 := fermi_flux_integral (one_div_pos.mpr hT_pos)
    have h2 := fermi_entropy_integral (one_div_pos.mpr hT_pos)
    refine ⟨hT_eq, hinv, ?_, ?_⟩
    · unfold Phi_Dirac Phi_Weyl
      rw [h1]
      field_simp [hpi.ne', hT_pos.ne']
    · unfold dS_Dirac dS_Weyl
      rw [h2]
      field_simp [hpi.ne', hT_pos.ne']

/-! ## §5 Combined Clean-Crystal Headline Theorem (`K1b`, `W2-1`, `W4-3`) -/

/-- **Combined Headline Theorem (`QuaternionicE1_PGHorizon_DoubleCopy_And_UnitaryHawking`, `shape, not a result`):**
Unifies all four clean-crystal pillars directly in its statement:
1. **§1 Quaternionic `E_1` + Complex Time (`i_c`) & Painleve-Gullstrand Horizon:** Euclidean-to-Lorentzian
   complex-time flip `D_L_mat * D_R_mat = (-dtau^2 + dx^2 + dy^2 + dz^2) • 1` (with `biquatMat`
   homomorphism proved in `QuaternionicE1_ComplexTime_LorentzFlip_And_PGHorizon`), exact `E_1` PG
   river identity `1 - (alphaE1/omegaE1)^2 = horizonAreal / arealRadiusIso`, uniform complex-time
   unit norm `N_PG_C^2 + v_C^2 = 1` across `R < r_s`, and `det(g_PG) = -1` with trapped outgoing
   null ray `c_outPG < 0` for `v > 1`.
2. **§2 `C (x) H` Gravitomagnetism, Bare `H (x) H` No-Go, `C (x) H (x) H` Double Copy & `E_8` Clash:**
   `alpha_1 = -8 -> -4 -> 0` hierarchy, static bare `hBare` missing `gamma = 1`, `traceReverse (hbarSpin2Lin U w) = hPPN 1 0 U w` (`gamma = 1, alpha_1 = 0, eta_N = 0, rSplit 4 = 2`), and
   `Roof.node 0` clashing with itself and `secondFourSimple` (`first_four` clash proved in Theorem 2)
   vs `E_{12}` `A_3^{space}` orthogonal to `E_8`.
3. **§3 Universal Unitary Cayley PG Walk vs `SU(2)` Coin No-Go:** `coinPG` failure for `v^2 > 1`,
   universal `U_Cayley dt H` unitarity (`U * Uᴴ = 1`, `Uᴴ * U = 1`, exact norm preservation), and
   concrete `H_PG v` Hermiticity + unitary Cayley walk + particle-hole symmetry across `|v| > 1`.
4. **§4 Fermionic Bogoliubov CAR & `1+1D` Dirac Hawking Flux / Entanglement Rate:** `B_fermi` `SU(2)`
   CAR preservation and vacuum occupation `nFD (1 / T_H) 0 omega` in `(0, 1/2)`, exact integrals
   `Phi_Dirac T_H = (pi / 12) T_H^2` and `dS_Dirac T_H = (pi / 6) T_H` (`Phi_Dirac / (T_H * dS_Dirac) = 1 / 2`)
   wired to `HorizonThermodynamics.tempHawking`. -/
theorem QuaternionicE1_PGHorizon_DoubleCopy_And_UnitaryHawking :
    ((∀ dt dtau dx dy dz : ℝ,
        qmulR (qconjR (D_quatR dt dx dy dz)) (D_quatR dt dx dy dz) =
          ![dt ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2, 0, 0, 0] ∧
        D_L_mat dtau dx dy dz * D_R_mat dtau dx dy dz =
          ((-(dtau ^ 2) + dx ^ 2 + dy ^ 2 + dz ^ 2 : ℝ) : ℂ) • 1) ∧
      (∀ G M r : ℝ, 0 < G → 0 < M → 0 < r →
        1 - (alphaE1 (G * M / r) / omegaE1 (G * M / r)) ^ 2 =
          horizonAreal G M / arealRadiusIso G M r) ∧
      (∀ r_s R : ℝ, 0 ≤ r_s → 0 < R →
        N_PG_C r_s R ^ 2 + ((Real.sqrt (r_s / R) : ℝ) : ℂ) ^ 2 = 1 ∧
        (R < r_s → (N_PG_C r_s R ^ 2).re < 0)) ∧
      (∀ v : ℝ, (g_PG v).det = -1 ∧ (1 < v → c_outPG v < 0))) ∧
    ((∀ (alpha1 U : ℝ) (w : Fin 3 → ℝ) (i : Fin 3), U ≠ 0 → w i ≠ 0 →
        (hPPN 1 alpha1 U w 0 (Fin.succ i) = 0 ↔ alpha1 = -8) ∧
        (hPPN 1 alpha1 U w 0 (Fin.succ i) = -2 * U * w i ↔ alpha1 = -4)) ∧
      (∀ (c U : ℝ) (w : Fin 3 → ℝ), U ≠ 0 → hBare c uStatic ≠ hPPN 1 0 U w) ∧
      (∀ (U : ℝ) (w : Fin 3 → ℝ), traceReverse (hbarSpin2Lin U w) = hPPN 1 0 U w) ∧
      ppnGR.gamma = 1 ∧ ppnGR.alpha1 = 0 ∧ etaNordtvedt ppnGR = 0 ∧ rSplit 4 = 2 ∧
      Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0) (secondFourSimple 0) = 1 ∧
      (cartanE 12).submatrix idxE12_E8 idxE12_A3 = 0) ∧
    ((∀ v : ℝ, 1 < v ^ 2 → ¬ ∃ N : ℝ, N ^ 2 + v ^ 2 = 1) ∧
      (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (dt : ℝ) (H : Matrix ι ι ℂ), Hᴴ = H →
        U_Cayley dt H * (U_Cayley dt H)ᴴ = 1 ∧ (U_Cayley dt H)ᴴ * U_Cayley dt H = 1) ∧
      (∀ (N : ℕ) (dt : ℝ) (v : Fin N → ℝ),
        (H_PG v)ᴴ = H_PG v ∧
        (∀ ψ : Fin N × Fin 2 → ℂ, cNormSq (U_Cayley dt (H_PG v) *ᵥ ψ) = cNormSq ψ) ∧
        sigmaZ_block N * (H_PG v).map (starRingEnd ℂ) * sigmaZ_block N = -H_PG v)) ∧
    ((∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
        c_out_fock α β * (c_out_fock α β)ᴴ + (c_out_fock α β)ᴴ * c_out_fock α β = 1) ∧
      (∀ (α β : ℂ) (ω κ : ℝ), 0 < ω → 0 < κ →
        ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
        ‖β‖ ^ 2 / ‖α‖ ^ 2 = Real.exp (-ω / UnruhEffect.tempUnruh κ) →
        ‖β‖ ^ 2 = nFD (1 / UnruhEffect.tempUnruh κ) 0 ω) ∧
      (∀ T_H : ℝ, 0 < T_H →
        Phi_Dirac T_H = (Real.pi / 12) * T_H ^ 2 ∧
        dS_Dirac T_H = (Real.pi / 6) * T_H ∧
        Phi_Dirac T_H / (T_H * dS_Dirac T_H) = 1 / 2) ∧
      (∀ G M : ℝ, 0 < G → 0 < M →
        Phi_Dirac (tempHawking G M) = (Real.pi / 12) * tempHawking G M ^ 2)) := by
  obtain ⟨_, _, h1_flip, _, h1_e1, h1_qpg, h1_metric⟩ :=
    QuaternionicE1_ComplexTime_LorentzFlip_And_PGHorizon
  obtain ⟨h2_ppn, h2_nogo, _, ⟨_, h2_tr, h2_gam, h2_a1, h2_eta, h2_rs4, _⟩,
      ⟨_, _, _, _, _, h2_clash, _, h2_e12, _⟩⟩ :=
    Biquaternion_Gravitomagnetism_DoubleCopy_And_E8Clash
  obtain ⟨⟨_, h3_coin⟩, h3_cayley, h3_hpg⟩ := UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo
  obtain ⟨h4_bogo, h4_fd, _, _, h4_flux, _, h4_gm⟩ :=
    FermionicBogoliubov_CAR_HawkingSpectrum_And_DiracFlux
  refine ⟨⟨fun dt dtau dx dy dz => ⟨(h1_flip dt dtau dx dy dz).1, (h1_flip dt dtau dx dy dz).2.2⟩,
    fun G M r hG hM hr => (h1_e1 G M r hG hM hr).1,
    fun r_s R hrs hR => ?_, fun v => ⟨(h1_metric v).1, (h1_metric v).2.2.2.2.2.2.2.1⟩⟩,
    ⟨fun alpha1 U w i hU hw => ⟨(h2_ppn alpha1 U w i hU hw).1, (h2_ppn alpha1 U w i hU hw).2.1⟩,
    fun c U w hU => (h2_nogo c 1 0 U w).2.1 hU, fun U w => (h2_tr U w).1,
    h2_gam, h2_a1, h2_eta, h2_rs4, h2_clash, h2_e12⟩,
    ⟨fun v hv => (h3_coin v hv).1,
    fun dt H hH => ⟨(h3_cayley dt H hH).2.2.2.1, (h3_cayley dt H hH).2.2.2.2.1⟩,
    fun N dt v => ⟨(h3_hpg N dt v).1, (h3_hpg N dt v).2.2.2.1, (h3_hpg N dt v).2.2.2.2.2⟩⟩,
    ⟨fun α β h => ((h4_bogo α β).1 h).2.2.2.1,
    fun α β ω κ hω hκ hsum hrat => (h4_fd α β ω κ hω hκ hsum hrat).2.2.1,
    fun T_H hTH => ⟨(h4_flux T_H hTH).2.2.1, (h4_flux T_H hTH).2.2.2.2.2.1,
      (h4_flux T_H hTH).2.2.2.2.2.2⟩,
    fun G M hG hM => (h4_gm G M hG hM).2.2.1⟩⟩
  · have hq := (h1_qpg ![1, 0, 0] (by norm_num)).2.2.2 r_s R hrs hR
    exact ⟨hq.2.1, fun hlt => (hq.2.2 hlt).2.2⟩

#print axioms QuaternionicE1_PGHorizon_DoubleCopy_And_UnitaryHawking

end Reached.QuaternionicE1GravityAndHorizonWalk
