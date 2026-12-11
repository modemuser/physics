import Mathlib
import Physics.SpaceTime.Core
import Reached.CoulombAndPeierls
import Reached.QuantumMotionAndTunnelling
import Reached.NewtonAndRedshift
import Reached.PlancksLaw

/-!
# Clean-lattice Discrete Cosmology: Closed-Torus `FCC12` Zero Flux, `4 x 4` FLRW Friedmann Equations, Hubble Expansion, Null-Geodesic Redshift, and Adiabatic CMB with `FCC` `O(k^3)` Spectral Distortion

**Records:** CRY-079, CRY-081, CRY-133, CRY-136, CRY-454
**Shows:**
- **`Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions` (`CRY-079`):**
- lattice-native closed-torus zero flux `sum_x lapFCC phi x = 0` over all `864` sites of `FCC12` via the shift bijection `Equiv.addRight (fccShiftVec e)`.
- Put-in flat FLRW `4 x 4` metric `gFLRW4 a` (`diag(-1, a^2, a^2, a^2)`) with `a t > 0`, inverse `gFLRW4Inv`, `HasDerivAt` metric derivatives `dgFLRW4`, Koszul Christoffel derivation `koszulFLRW4 = gammaFLRW4`, `HasDerivAt` Christoffel derivatives `dgammaFLRW4`, and exact closed forms for all `16` components of.
- Direct equivalence `einsteinTensorFLRW4 = (8 * pi * G) * T_FLRW4 a rho P` iff both Friedmann equations `(a'/a)^2 = (8 * pi * G / 3) * rho` and `a''/a = -(4 * pi * G / 3) * (rho + 3 * P)`.
- Exact fluid continuity equivalence (`HasDerivAt`, by differentiating the first Friedmann equation): under the 1st Friedmann equation and `a' != 0`, the 2nd Friedmann equation holds iff covariant energy conservation `rho' + 3 (a'/a) (rho + P) = 0` iff `d(rho a^3)/dt = -P d(a^3)/dt`.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/DiscreteCosmology] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/BigBangHeatDeathCMBAndArrowOfTime, Reached/DiscreteCosmology, Reached/RiemannBigBangBounceThomsonCMBAndKacEnsembleArrow] is a top-down target specification (continuum.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/ClassicGRKerrRNBirkhoffAndPlanckLocking, Reached/DiscreteCosmology] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice.
**Rests on:** none (mathematics only)
-/

namespace Reached.DiscreteCosmology

open Matrix BigOperators Filter Topology MeasureTheory Set intervalIntegral
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core
open Reached.CoulombAndPeierls
open Reached.DiscreteMaxwellFCC
open Reached.QuantumMotionAndTunnelling
open Reached.NewtonAndRedshift
open Reached.Photon
open Reached.PlancksLaw

/-! ## §0 Shared Helpers and Closed-Torus `FCC12` Zero Flux -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma hasDerivAt_comp_val {f g : ℝ → ℝ} {x0 y0 f' g' : ℝ}
    (hf : HasDerivAt f f' y0) (hg : HasDerivAt g g' x0) (hgy : g x0 = y0) :
    HasDerivAt (fun s => f (g s)) (f' * g') x0 := by
  have hf' : HasDerivAt f f' (g x0) := by rw [hgy]; exact hf
  exact hf'.comp x0 hg

private lemma fcc_sum_addRight {R : Type*} [AddCommMonoid R] (s : FCC12) (f : FCC12 → R) :
    (∑ x : FCC12, f (x + s)) = ∑ x : FCC12, f x :=
  Fintype.sum_equiv (Equiv.addRight s) (fun x => f (x + s)) f (fun _ => rfl)

private lemma lapFCC_zero_flux (φ : FCC12 → ℝ) :
    ∑ x : FCC12, lapFCC φ x = 0 := by
  unfold lapFCC divFCC d0FCC
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Finset.sum_sub_distrib, fcc_sum_addRight, sub_self]


/-! ## §1 Closed-Torus `FCC12` Zero Flux & Full `4 x 4` FLRW Koszul-Ricci-Einstein Friedmann Equations (`CRY-079`) -/

/-- Flat `4 x 4` FLRW spacetime metric `diag(-1, a^2, a^2, a^2)`. -/
noncomputable def gFLRW4 (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, a ^ 2, a ^ 2, a ^ 2]

/-- Inverse flat `4 x 4` FLRW spacetime metric `diag(-1, (a^2)^(-1), (a^2)^(-1), (a^2)^(-1))`. -/
noncomputable def gFLRW4Inv (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, (a ^ 2)⁻¹, (a ^ 2)⁻¹, (a ^ 2)⁻¹]

/-- Coordinate partial derivatives `d_mu g_{alpha beta}` of `gFLRW4` (nonzero only for `mu = 0`). -/
noncomputable def dgFLRW4 (a a' : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => Matrix.diagonal ![0, 2 * a * a', 2 * a * a', 2 * a * a']
  | 1 => 0
  | 2 => 0
  | 3 => 0

/-- Textbook Koszul Christoffel formula `(1/2) sum_rho g^{lam rho} (d_mu g_{nu rho} + d_nu g_{mu rho} - d_rho g_{mu nu})`. -/
noncomputable def koszulFLRW4 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (lam mu nu : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ rho : Fin 4, gInv lam rho * (dg mu nu rho + dg nu mu rho - dg rho mu nu)

/-- Explicit Christoffel connection `Gamma^lam_{mu nu}` of the flat FLRW metric (`Gamma^0_{ii} = a a'`, `Gamma^i_{0i} = Gamma^i_{i0} = a'/a`). -/
noncomputable def gammaFLRW4 (a a' : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => Matrix.diagonal ![0, a * a', a * a', a * a']
  | 1 => !![0, a' / a, 0, 0;
            a' / a, 0, 0, 0;
            0, 0, 0, 0;
            0, 0, 0, 0]
  | 2 => !![0, 0, a' / a, 0;
            0, 0, 0, 0;
            a' / a, 0, 0, 0;
            0, 0, 0, 0]
  | 3 => !![0, 0, 0, a' / a;
            0, 0, 0, 0;
            0, 0, 0, 0;
            a' / a, 0, 0, 0]

/-- Coordinate partial derivatives `d_alpha Gamma^lam_{mu nu}` of the flat FLRW connection. -/
noncomputable def dgammaFLRW4 (a a' a'' : ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => Matrix.diagonal ![0, a' ^ 2 + a * a'', a' ^ 2 + a * a'', a' ^ 2 + a * a'']
  | 0, 1 => !![0, (a'' * a - a' ^ 2) / a ^ 2, 0, 0;
               (a'' * a - a' ^ 2) / a ^ 2, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, 0]
  | 0, 2 => !![0, 0, (a'' * a - a' ^ 2) / a ^ 2, 0;
               0, 0, 0, 0;
               (a'' * a - a' ^ 2) / a ^ 2, 0, 0, 0;
               0, 0, 0, 0]
  | 0, 3 => !![0, 0, 0, (a'' * a - a' ^ 2) / a ^ 2;
               0, 0, 0, 0;
               0, 0, 0, 0;
               (a'' * a - a' ^ 2) / a ^ 2, 0, 0, 0]
  | _, _ => 0

/-- Full `4 x 4` Ricci tensor `R_{mu nu}` contracted from `gamma` and `dgamma`. -/
noncomputable def ricciTensorFLRW4 (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (mu nu : Fin 4) : ℝ :=
  ∑ lam : Fin 4,
    (dgamma lam lam mu nu - dgamma nu lam mu lam +
      ∑ sig : Fin 4, (gamma lam lam sig * gamma sig mu nu - gamma lam nu sig * gamma sig mu lam))

/-- Full `4 x 4` Ricci scalar `R = sum_{mu, nu} g^{mu nu} R_{mu nu}`. -/
noncomputable def ricciScalarFLRW4 (gInv R : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ mu : Fin 4, ∑ nu : Fin 4, gInv mu nu * R mu nu

/-- Full `4 x 4` Einstein tensor `G_{mu nu} = R_{mu nu} - (1/2) g_{mu nu} R`. -/
noncomputable def einsteinTensorFLRW4 (g R : Matrix (Fin 4) (Fin 4) ℝ) (Rscal : ℝ) (mu nu : Fin 4) : ℝ :=
  R mu nu - (1 / 2 : ℝ) * g mu nu * Rscal

/-- Co-moving perfect-fluid stress-energy tensor `T_{mu nu} = diag(rho, a^2 P, a^2 P, a^2 P)`. -/
noncomputable def T_FLRW4 (a rho P : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![rho, a ^ 2 * P, a ^ 2 * P, a ^ 2 * P]

/-- Critical energy density `rho_crit(G, H) = 3 H^2 / (8 pi G)`. -/
noncomputable def rhoCrit (G H : ℝ) : ℝ :=
  3 * H ^ 2 / (8 * Real.pi * G)

/-- Friedmann curvature equation `(a'/a)^2 + k / a^2 = (8 pi G / 3) * rho`. -/
def friedmannCurv (G k a a' rho : ℝ) : Prop :=
  (a' / a) ^ 2 + k / a ^ 2 = (8 * Real.pi * G / 3) * rho

/-- Constant-equation-of-state energy density `rho_0 * a^(-3 (1 + w))`. -/
noncomputable def rho_eos (rho0 w a : ℝ) : ℝ :=
  rho0 * a ^ (-3 * (1 + w))

/-- Exact radiation-era scale factor `a_rad(t0, t) = (t / t0)^(1/2)`. -/
noncomputable def a_rad (t0 t : ℝ) : ℝ :=
  (t / t0) ^ ((1 : ℝ) / 2)

/-- First time derivative `(1 / (2 t)) * a_rad(t0, t)` of `a_rad`. -/
noncomputable def a_rad' (t0 t : ℝ) : ℝ :=
  (1 / (2 * t)) * a_rad t0 t

/-- Second time derivative `-(1 / (4 t^2)) * a_rad(t0, t)` of `a_rad`. -/
noncomputable def a_rad'' (t0 t : ℝ) : ℝ :=
  -(1 / (4 * t ^ 2)) * a_rad t0 t

/-- Radiation-era Friedmann density `rho(t) = 3 / (32 pi G t^2)`. -/
noncomputable def rho_radSol (G t : ℝ) : ℝ :=
  3 / (32 * Real.pi * G * t ^ 2)

/-- Radiation-era pressure `P = (1/3) rho`. -/
noncomputable def P_radSol (G t : ℝ) : ℝ :=
  (1 / 3 : ℝ) * rho_radSol G t

/-- Exact matter-dominated (dust) scale factor `a_dust(t0, t) = (t / t0)^(2/3)`. -/
noncomputable def a_dust (t0 t : ℝ) : ℝ :=
  (t / t0) ^ ((2 : ℝ) / 3)

/-- First time derivative `(2 / (3 t)) * a_dust(t0, t)` of `a_dust`. -/
noncomputable def a_dust' (t0 t : ℝ) : ℝ :=
  (2 / (3 * t)) * a_dust t0 t

/-- Second time derivative `-(2 / (9 t^2)) * a_dust(t0, t)` of `a_dust`. -/
noncomputable def a_dust'' (t0 t : ℝ) : ℝ :=
  -(2 / (9 * t ^ 2)) * a_dust t0 t

/-- Dust-era Friedmann density `rho(t) = 1 / (6 pi G t^2)`. -/
noncomputable def rho_dustSol (G t : ℝ) : ℝ :=
  1 / (6 * Real.pi * G * t ^ 2)

/-- Exact de Sitter scale factor `a_dS(a0, H0, t) = a0 * exp(H0 * t)`. -/
noncomputable def a_dS (a0 H0 t : ℝ) : ℝ :=
  a0 * Real.exp (H0 * t)

/-- First time derivative `H0 * a_dS(a0, H0, t)` of `a_dS`. -/
noncomputable def a_dS' (a0 H0 t : ℝ) : ℝ :=
  H0 * a_dS a0 H0 t

/-- Second time derivative `H0^2 * a_dS(a0, H0, t)` of `a_dS`. -/
noncomputable def a_dS'' (a0 H0 t : ℝ) : ℝ :=
  H0 ^ 2 * a_dS a0 H0 t

/-- de Sitter vacuum energy density `rho = 3 H0^2 / (8 pi G)`. -/
noncomputable def rho_dSSol (G H0 : ℝ) : ℝ :=
  3 * H0 ^ 2 / (8 * Real.pi * G)

/-- de Sitter vacuum pressure `P = -rho`. -/
noncomputable def P_dSSol (G H0 : ℝ) : ℝ :=
  -rho_dSSol G H0

private lemma gFLRW4_mul_inv {a : ℝ} (ha : a ≠ 0) :
    gFLRW4 a * gFLRW4Inv a = 1 := by
  ext i j
  simp only [gFLRW4, gFLRW4Inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp
  · field_simp [ha]
  · field_simp [ha]
  · field_simp [ha]

private lemma gFLRW4_hasDerivAt_t {a a' : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt a (a' t) t) (mu nu : Fin 4) :
    HasDerivAt (fun s => gFLRW4 (a s) mu nu) (dgFLRW4 (a t) (a' t) 0 mu nu) t := by
  fin_cases mu <;> fin_cases nu <;>
    simp [gFLRW4, dgFLRW4] <;>
    try exact hasDerivAt_const t _
  · exact (ha.fun_pow 2).congr_deriv (by simp)
  · exact (ha.fun_pow 2).congr_deriv (by simp)
  · exact (ha.fun_pow 2).congr_deriv (by simp)

private lemma koszulFLRW4_eq_gammaFLRW4 {a a' : ℝ} (ha : a ≠ 0) (lam mu nu : Fin 4) :
    koszulFLRW4 (gFLRW4Inv a) (dgFLRW4 a a') lam mu nu = gammaFLRW4 a a' lam mu nu := by
  fin_cases lam
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulFLRW4, Fin.sum_univ_four, gFLRW4Inv, dgFLRW4, gammaFLRW4] <;>
      ring
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulFLRW4, Fin.sum_univ_four, gFLRW4Inv, dgFLRW4, gammaFLRW4] <;>
      (try field_simp [ha])
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulFLRW4, Fin.sum_univ_four, gFLRW4Inv, dgFLRW4, gammaFLRW4] <;>
      (try field_simp [ha])
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszulFLRW4, Fin.sum_univ_four, gFLRW4Inv, dgFLRW4, gammaFLRW4] <;>
      (try field_simp [ha])

private lemma gammaFLRW4_hasDerivAt_t {a a' a'' : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt a (a' t) t) (ha' : HasDerivAt a' (a'' t) t)
    (ha0 : a t ≠ 0) (lam mu nu : Fin 4) :
    HasDerivAt (fun s => gammaFLRW4 (a s) (a' s) lam mu nu)
      (dgammaFLRW4 (a t) (a' t) (a'' t) 0 lam mu nu) t := by
  have h0ii : HasDerivAt (fun s => a s * a' s) (a' t ^ 2 + a t * a'' t) t := by
    refine (ha.fun_mul ha').congr_deriv ?_; ring
  have hi0i : HasDerivAt (fun s => a' s / a s) ((a'' t * a t - a' t ^ 2) / a t ^ 2) t := by
    refine (ha'.fun_div ha ha0).congr_deriv ?_; ring
  fin_cases lam
  · fin_cases mu <;> fin_cases nu <;> simp [gammaFLRW4, dgammaFLRW4] <;>
      try exact hasDerivAt_const t _
    · exact h0ii
    · exact h0ii
    · exact h0ii
  · fin_cases mu <;> fin_cases nu <;> simp [gammaFLRW4, dgammaFLRW4] <;>
      try exact hasDerivAt_const t _
    · exact hi0i
    · exact hi0i
  · fin_cases mu <;> fin_cases nu <;> simp [gammaFLRW4, dgammaFLRW4] <;>
      try exact hasDerivAt_const t _
    · exact hi0i
    · exact hi0i
  · fin_cases mu <;> fin_cases nu <;> simp [gammaFLRW4, dgammaFLRW4] <;>
      try exact hasDerivAt_const t _
    · exact hi0i
    · exact hi0i

private lemma flrw_ricci_einstein_components {a a' a'' : ℝ} (ha : a ≠ 0) :
    let gam := gammaFLRW4 a a'
    let dgam := dgammaFLRW4 a a' a''
    let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
    let Rscal := ricciScalarFLRW4 (gFLRW4Inv a) Rmat
    let Gmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (einsteinTensorFLRW4 (gFLRW4 a) Rmat Rscal)
    Rmat 0 0 = -3 * a'' / a ∧
    (Rmat 1 1 = a * a'' + 2 * a' ^ 2 ∧
     Rmat 2 2 = a * a'' + 2 * a' ^ 2 ∧
     Rmat 3 3 = a * a'' + 2 * a' ^ 2) ∧
    (∀ mu nu : Fin 4, mu ≠ nu → Rmat mu nu = 0) ∧
    Rscal = 6 * (a'' / a + (a' / a) ^ 2) ∧
    Gmat 0 0 = 3 * (a' / a) ^ 2 ∧
    (Gmat 1 1 = -(2 * a * a'' + a' ^ 2) ∧
     Gmat 2 2 = -(2 * a * a'' + a' ^ 2) ∧
     Gmat 3 3 = -(2 * a * a'' + a' ^ 2)) ∧
    (∀ mu nu : Fin 4, mu ≠ nu → Gmat mu nu = 0) := by
  intro gam dgam Rmat Rscal Gmat
  have hR00 : Rmat 0 0 = -3 * a'' / a := by
    dsimp only [Rmat, gam, dgam]
    simp only [Matrix.of_apply, ricciTensorFLRW4, Fin.sum_univ_four, gammaFLRW4, dgammaFLRW4]
    simp; field_simp [ha]; ring
  have hR11 : Rmat 1 1 = a * a'' + 2 * a' ^ 2 := by
    dsimp only [Rmat, gam, dgam]
    simp only [Matrix.of_apply, ricciTensorFLRW4, Fin.sum_univ_four, gammaFLRW4, dgammaFLRW4]
    simp; field_simp [ha]; ring
  have hR22 : Rmat 2 2 = a * a'' + 2 * a' ^ 2 := by
    dsimp only [Rmat, gam, dgam]
    simp only [Matrix.of_apply, ricciTensorFLRW4, Fin.sum_univ_four, gammaFLRW4, dgammaFLRW4]
    simp; field_simp [ha]; ring
  have hR33 : Rmat 3 3 = a * a'' + 2 * a' ^ 2 := by
    dsimp only [Rmat, gam, dgam]
    simp only [Matrix.of_apply, ricciTensorFLRW4, Fin.sum_univ_four, gammaFLRW4, dgammaFLRW4]
    simp; field_simp [ha]; ring
  have hRoff : ∀ mu nu : Fin 4, mu ≠ nu → Rmat mu nu = 0 := by
    intro mu nu hne
    dsimp only [Rmat, gam, dgam]
    simp only [Matrix.of_apply, ricciTensorFLRW4, Fin.sum_univ_four, gammaFLRW4, dgammaFLRW4]
    fin_cases mu <;> fin_cases nu <;>
      first | exact absurd rfl hne | simp
  have hRscal : Rscal = 6 * (a'' / a + (a' / a) ^ 2) := by
    dsimp only [Rscal, ricciScalarFLRW4]
    simp only [Fin.sum_univ_four, gFLRW4Inv, Matrix.diagonal_apply]
    simp [hR00, hR11, hR22, hR33]
    field_simp [ha]; ring
  have hG00 : Gmat 0 0 = 3 * (a' / a) ^ 2 := by
    dsimp only [Gmat]
    simp only [Matrix.of_apply, einsteinTensorFLRW4, hR00, hRscal, gFLRW4, Matrix.diagonal_apply]
    simp; field_simp [ha]; ring
  have hG11 : Gmat 1 1 = -(2 * a * a'' + a' ^ 2) := by
    dsimp only [Gmat]
    simp only [Matrix.of_apply, einsteinTensorFLRW4, hR11, hRscal, gFLRW4, Matrix.diagonal_apply]
    simp; field_simp [ha]; ring
  have hG22 : Gmat 2 2 = -(2 * a * a'' + a' ^ 2) := by
    dsimp only [Gmat]
    simp only [Matrix.of_apply, einsteinTensorFLRW4, hR22, hRscal, gFLRW4, Matrix.diagonal_apply]
    simp; field_simp [ha]; ring
  have hG33 : Gmat 3 3 = -(2 * a * a'' + a' ^ 2) := by
    dsimp only [Gmat]
    simp only [Matrix.of_apply, einsteinTensorFLRW4, hR33, hRscal, gFLRW4, Matrix.diagonal_apply]
    simp; field_simp [ha]; ring
  have hGoff : ∀ mu nu : Fin 4, mu ≠ nu → Gmat mu nu = 0 := by
    intro mu nu hne
    dsimp only [Gmat]
    simp only [Matrix.of_apply, einsteinTensorFLRW4, hRoff mu nu hne, zero_sub]
    have hg0 : gFLRW4 a mu nu = 0 := by
      unfold gFLRW4; simp [hne]
    rw [hg0]; ring
  exact ⟨hR00, ⟨hR11, hR22, hR33⟩, hRoff, hRscal, hG00, ⟨hG11, hG22, hG33⟩, hGoff⟩

private lemma einsteinFLRW4_iff_friedmann {G a a' a'' rho P : ℝ} (ha : a ≠ 0) :
    let gam := gammaFLRW4 a a'
    let dgam := dgammaFLRW4 a a' a''
    let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
    let Rscal := ricciScalarFLRW4 (gFLRW4Inv a) Rmat
    let Gmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (einsteinTensorFLRW4 (gFLRW4 a) Rmat Rscal)
    (Gmat = (8 * Real.pi * G) • T_FLRW4 a rho P ↔
      (a' / a) ^ 2 = (8 * Real.pi * G / 3) * rho ∧
      a'' / a = -(4 * Real.pi * G / 3) * (rho + 3 * P)) := by
  intro gam dgam Rmat Rscal Gmat
  obtain ⟨_, _, _, _, hG00, ⟨hG11, hG22, hG33⟩, hGoff⟩ := flrw_ricci_einstein_components (a := a) (a' := a') (a'' := a'') ha
  constructor
  · intro hmat
    have h00 := congrFun (congrFun hmat 0) 0
    have h11 := congrFun (congrFun hmat 1) 1
    dsimp only [Gmat, Rscal, Rmat, dgam, gam] at h00 h11
    simp only [Matrix.smul_apply, smul_eq_mul, T_FLRW4, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte] at h00 h11
    rw [hG00] at h00
    rw [hG11] at h11
    have hF1 : (a' / a) ^ 2 = (8 * Real.pi * G / 3) * rho := by linarith
    have hF2 : a'' / a = -(4 * Real.pi * G / 3) * (rho + 3 * P) := by
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
      have hdiv : -(2 * (a'' / a) + (a' / a) ^ 2) = 8 * Real.pi * G * P := by
        calc -(2 * (a'' / a) + (a' / a) ^ 2)
            = -(2 * a * a'' + a' ^ 2) / a ^ 2 := by field_simp [ha]
          _ = (8 * Real.pi * G * (a ^ 2 * P)) / a ^ 2 := by rw [h11]
          _ = 8 * Real.pi * G * P := by field_simp [ha]
      linarith [hF1, hdiv]
    exact ⟨hF1, hF2⟩
  · rintro ⟨hF1, hF2⟩
    have hT00 : ((8 * Real.pi * G) • T_FLRW4 a rho P) 0 0 = 8 * Real.pi * G * rho := by simp [T_FLRW4]
    have hT11 : ((8 * Real.pi * G) • T_FLRW4 a rho P) 1 1 = 8 * Real.pi * G * (a ^ 2 * P) := by simp [T_FLRW4]
    have hT22 : ((8 * Real.pi * G) • T_FLRW4 a rho P) 2 2 = 8 * Real.pi * G * (a ^ 2 * P) := by simp [T_FLRW4]
    have hT33 : ((8 * Real.pi * G) • T_FLRW4 a rho P) 3 3 = 8 * Real.pi * G * (a ^ 2 * P) := by simp [T_FLRW4]
    have h1 : -(2 * a * a'' + a' ^ 2) = -(a ^ 2) * (2 * (a'' / a) + (a' / a) ^ 2) := by
      field_simp [ha]
    ext mu nu
    dsimp only [Gmat, Rscal, Rmat, dgam, gam]
    rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases nu with rfl | rfl | rfl | rfl
    · rw [hG00, hT00]; linarith
    · rw [hGoff 0 1 (by decide)]; simp [T_FLRW4]
    · rw [hGoff 0 2 (by decide)]; simp [T_FLRW4]
    · rw [hGoff 0 3 (by decide)]; simp [T_FLRW4]
    · rw [hGoff 1 0 (by decide)]; simp [T_FLRW4]
    · rw [hG11, hT11, h1, hF1, hF2]; ring
    · rw [hGoff 1 2 (by decide)]; simp [T_FLRW4]
    · rw [hGoff 1 3 (by decide)]; simp [T_FLRW4]
    · rw [hGoff 2 0 (by decide)]; simp [T_FLRW4]
    · rw [hGoff 2 1 (by decide)]; simp [T_FLRW4]
    · rw [hG22, hT22, h1, hF1, hF2]; ring
    · rw [hGoff 2 3 (by decide)]; simp [T_FLRW4]
    · rw [hGoff 3 0 (by decide)]; simp [T_FLRW4]
    · rw [hGoff 3 1 (by decide)]; simp [T_FLRW4]
    · rw [hGoff 3 2 (by decide)]; simp [T_FLRW4]
    · rw [hG33, hT33, h1, hF1, hF2]; ring

private lemma friedmann_continuity_iff {G t : ℝ} {a a' a'' rho rho' P : ℝ → ℝ}
    (ha0 : 0 < a t) (ha'0 : a' t ≠ 0)
    (ha : HasDerivAt a (a' t) t) (ha' : HasDerivAt a' (a'' t) t)
    (hrho : HasDerivAt rho (rho' t) t)
    (hF1 : ∀ s : ℝ, (a' s / a s) ^ 2 = (8 * Real.pi * G / 3) * rho s) :
    (a'' t / a t = -(4 * Real.pi * G / 3) * (rho t + 3 * P t) ↔
      rho' t + 3 * (a' t / a t) * (rho t + P t) = 0) ∧
    (rho' t + 3 * (a' t / a t) * (rho t + P t) = 0 ↔
      HasDerivAt (fun s => rho s * a s ^ 3) (-P t * (3 * a t ^ 2 * a' t)) t) := by
  have hH_d : HasDerivAt (fun s => a' s / a s) ((a'' t * a t - a' t ^ 2) / a t ^ 2) t := by
    refine (ha'.fun_div ha ha0.ne').congr_deriv ?_; ring
  have hH2_d : HasDerivAt (fun s => (a' s / a s) ^ 2)
      (2 * (a' t / a t) * ((a'' t * a t - a' t ^ 2) / a t ^ 2)) t := by
    refine (hH_d.fun_pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hR_d : HasDerivAt (fun s => (8 * Real.pi * G / 3) * rho s)
      ((8 * Real.pi * G / 3) * rho' t) t :=
    hrho.const_mul (8 * Real.pi * G / 3)
  have hfn : (fun s => (a' s / a s) ^ 2) = (fun s => (8 * Real.pi * G / 3) * rho s) := by
    funext s; exact hF1 s
  rw [hfn] at hH2_d
  have huniq : (8 * Real.pi * G / 3) * rho' t =
      2 * (a' t / a t) * ((a'' t * a t - a' t ^ 2) / a t ^ 2) :=
    hR_d.unique hH2_d
  have hF1t : (a' t / a t) ^ 2 = (8 * Real.pi * G / 3) * rho t := hF1 t
  have hH0 : a' t / a t ≠ 0 := div_ne_zero ha'0 ha0.ne'
  have hk0 : 8 * Real.pi * G / 3 ≠ 0 := by
    intro hk
    rw [hk, zero_mul] at hF1t
    exact (sq_pos_of_ne_zero hH0).ne' hF1t
  have hrel : (8 * Real.pi * G / 3) * (rho' t + 3 * (a' t / a t) * (rho t + P t)) =
      2 * (a' t / a t) * (a'' t / a t + (4 * Real.pi * G / 3) * (rho t + 3 * P t)) := by
    have hsplit : (a'' t * a t - a' t ^ 2) / a t ^ 2 = a'' t / a t - (a' t / a t) ^ 2 := by
      field_simp [ha0.ne']
    rw [hsplit] at huniq
    linear_combination huniq - 2 * (a' t / a t) * hF1t
  have hiff1 : a'' t / a t = -(4 * Real.pi * G / 3) * (rho t + 3 * P t) ↔
      rho' t + 3 * (a' t / a t) * (rho t + P t) = 0 := by
    constructor
    · intro h2
      have hzero : 2 * (a' t / a t) * (a'' t / a t + (4 * Real.pi * G / 3) * (rho t + 3 * P t)) = 0 := by
        rw [h2]; ring
      rw [← hrel] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left hk0
    · intro hc
      have hzero : (8 * Real.pi * G / 3) * (rho' t + 3 * (a' t / a t) * (rho t + P t)) = 0 := by
        rw [hc, mul_zero]
      rw [hrel] at hzero
      have hfac : a'' t / a t + (4 * Real.pi * G / 3) * (rho t + 3 * P t) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero two_ne_zero hH0)
      linarith
  have hprod : HasDerivAt (fun s => rho s * a s ^ 3)
      (rho' t * a t ^ 3 + rho t * (3 * a t ^ 2 * a' t)) t := by
    refine (hrho.fun_mul (ha.fun_pow 3)).congr_deriv ?_
    rw [show (3 - 1 : ℕ) = 2 by rfl]
    simp only [Nat.cast_ofNat]
  have hident : a t ^ 3 * (rho' t + 3 * (a' t / a t) * (rho t + P t)) =
      (rho' t * a t ^ 3 + rho t * (3 * a t ^ 2 * a' t)) - (-P t * (3 * a t ^ 2 * a' t)) := by
    field_simp [ha0.ne']; ring
  have hiff2 : rho' t + 3 * (a' t / a t) * (rho t + P t) = 0 ↔
      HasDerivAt (fun s => rho s * a s ^ 3) (-P t * (3 * a t ^ 2 * a' t)) t := by
    constructor
    · intro hc
      refine hprod.congr_deriv ?_
      have hmul : a t ^ 3 * (rho' t + 3 * (a' t / a t) * (rho t + P t)) = 0 := by rw [hc, mul_zero]
      rw [hident] at hmul
      linarith
    · intro hd
      have hu := hprod.unique hd
      have ha3 : a t ^ 3 ≠ 0 := pow_ne_zero 3 ha0.ne'
      have hmul : a t ^ 3 * (rho' t + 3 * (a' t / a t) * (rho t + P t)) = 0 := by
        rw [hident, hu, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left ha3
  exact ⟨hiff1, hiff2⟩

private lemma rho_eos_deriv {rho0 w t : ℝ} {a a' : ℝ → ℝ}
    (ha0 : 0 < a t) (ha : HasDerivAt a (a' t) t) :
    HasDerivAt (fun s => rho_eos rho0 w (a s))
      (-(3 * (1 + w)) * (a' t / a t) * rho_eos rho0 w (a t)) t ∧
    (-(3 * (1 + w)) * (a' t / a t) * rho_eos rho0 w (a t)) +
      3 * (a' t / a t) * (rho_eos rho0 w (a t) + w * rho_eos rho0 w (a t)) = 0 := by
  have hrp := ha.rpow_const (p := -3 * (1 + w)) (Or.inl ha0.ne')
  have hmul := hrp.const_mul rho0
  have hfun : (fun s => rho0 * a s ^ (-3 * (1 + w))) = fun s => rho_eos rho0 w (a s) := rfl
  rw [hfun] at hmul
  have hd : HasDerivAt (fun s => rho_eos rho0 w (a s))
      (-(3 * (1 + w)) * (a' t / a t) * rho_eos rho0 w (a t)) t := by
    refine hmul.congr_deriv ?_
    rw [Real.rpow_sub_one ha0.ne' (-3 * (1 + w))]
    unfold rho_eos
    field_simp [ha0.ne']
  exact ⟨hd, by ring⟩

private lemma exact_friedmann_solutions (t0 t a0 H0 G : ℝ)
    (ht0 : 0 < t0) (ht : 0 < t) (ha0 : 0 < a0) (hG : 0 < G) :
    (0 < a_rad t0 t ∧
      HasDerivAt (a_rad t0) (a_rad' t0 t) t ∧
      HasDerivAt (a_rad' t0) (a_rad'' t0 t) t ∧
      a_rad' t0 t / a_rad t0 t = 1 / (2 * t) ∧
      (a_rad' t0 t / a_rad t0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_radSol G t ∧
      a_rad'' t0 t / a_rad t0 t = -(4 * Real.pi * G / 3) * (rho_radSol G t + 3 * P_radSol G t) ∧
      Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a_rad t0 t))
        (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_rad t0 t) (a_rad' t0 t))
          (dgammaFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t))))
        (ricciScalarFLRW4 (gFLRW4Inv (a_rad t0 t))
          (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_rad t0 t) (a_rad' t0 t))
            (dgammaFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t)))))) =
        (8 * Real.pi * G) • T_FLRW4 (a_rad t0 t) (rho_radSol G t) (P_radSol G t)) ∧
    (0 < a_dust t0 t ∧
      HasDerivAt (a_dust t0) (a_dust' t0 t) t ∧
      HasDerivAt (a_dust' t0) (a_dust'' t0 t) t ∧
      a_dust' t0 t / a_dust t0 t = 2 / (3 * t) ∧
      (a_dust' t0 t / a_dust t0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_dustSol G t ∧
      a_dust'' t0 t / a_dust t0 t = -(4 * Real.pi * G / 3) * (rho_dustSol G t + 3 * 0) ∧
      Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a_dust t0 t))
        (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dust t0 t) (a_dust' t0 t))
          (dgammaFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t))))
        (ricciScalarFLRW4 (gFLRW4Inv (a_dust t0 t))
          (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dust t0 t) (a_dust' t0 t))
            (dgammaFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t)))))) =
        (8 * Real.pi * G) • T_FLRW4 (a_dust t0 t) (rho_dustSol G t) 0) ∧
    (0 < a_dS a0 H0 t ∧
      HasDerivAt (a_dS a0 H0) (a_dS' a0 H0 t) t ∧
      HasDerivAt (a_dS' a0 H0) (a_dS'' a0 H0 t) t ∧
      a_dS' a0 H0 t / a_dS a0 H0 t = H0 ∧
      (a_dS' a0 H0 t / a_dS a0 H0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_dSSol G H0 ∧
      a_dS'' a0 H0 t / a_dS a0 H0 t = -(4 * Real.pi * G / 3) * (rho_dSSol G H0 + 3 * P_dSSol G H0) ∧
      Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a_dS a0 H0 t))
        (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dS a0 H0 t) (a_dS' a0 H0 t))
          (dgammaFLRW4 (a_dS a0 H0 t) (a_dS' a0 H0 t) (a_dS'' a0 H0 t))))
        (ricciScalarFLRW4 (gFLRW4Inv (a_dS a0 H0 t))
          (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dS a0 H0 t) (a_dS' a0 H0 t))
            (dgammaFLRW4 (a_dS a0 H0 t) (a_dS' a0 H0 t) (a_dS'' a0 H0 t)))))) =
        (8 * Real.pi * G) • T_FLRW4 (a_dS a0 H0 t) (rho_dSSol G H0) (P_dSSol G H0)) := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have htt0 : 0 < t / t0 := div_pos ht ht0
  have hlin : HasDerivAt (fun s : ℝ => s / t0) (1 / t0) t := by
    simpa using hid.div_const t0
  -- Radiation
  have har_pos : 0 < a_rad t0 t := Real.rpow_pos_of_pos htt0 _
  have har_d : HasDerivAt (a_rad t0) (a_rad' t0 t) t := by
    have hrp := hlin.rpow_const (p := (1 : ℝ) / 2) (Or.inl htt0.ne')
    have hfun : (fun s => (s / t0) ^ ((1 : ℝ) / 2)) = a_rad t0 := rfl
    rw [hfun] at hrp
    refine hrp.congr_deriv ?_
    rw [Real.rpow_sub_one htt0.ne' ((1 : ℝ) / 2)]
    unfold a_rad' a_rad
    field_simp [ht0.ne', ht.ne']
  have har'_d : HasDerivAt (a_rad' t0) (a_rad'' t0 t) t := by
    have hq := (har_d.fun_div hid ht.ne').const_mul (1 / 2 : ℝ)
    have hfn : (fun s => (1 / 2 : ℝ) * (a_rad t0 s / s)) = a_rad' t0 := by
      funext s; unfold a_rad'; ring
    rw [hfn] at hq
    refine hq.congr_deriv ?_
    unfold a_rad' a_rad''
    field_simp [ht.ne']; ring
  have har_H : a_rad' t0 t / a_rad t0 t = 1 / (2 * t) := by
    unfold a_rad'; field_simp [har_pos.ne', ht.ne']
  have har_F1 : (a_rad' t0 t / a_rad t0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_radSol G t := by
    rw [har_H]; unfold rho_radSol; field_simp [hpi, hG.ne', ht.ne']; ring
  have har_F2 : a_rad'' t0 t / a_rad t0 t = -(4 * Real.pi * G / 3) * (rho_radSol G t + 3 * P_radSol G t) := by
    have h2 : a_rad'' t0 t / a_rad t0 t = -(1 / (4 * t ^ 2)) := by
      unfold a_rad''; field_simp [har_pos.ne', ht.ne']
    rw [h2]; unfold P_radSol rho_radSol; field_simp [hpi, hG.ne', ht.ne']; ring
  have har_E := (einsteinFLRW4_iff_friedmann (G := G) (a := a_rad t0 t) (a' := a_rad' t0 t)
    (a'' := a_rad'' t0 t) (rho := rho_radSol G t) (P := P_radSol G t) har_pos.ne').mpr ⟨har_F1, har_F2⟩
  -- Dust
  have had_pos : 0 < a_dust t0 t := Real.rpow_pos_of_pos htt0 _
  have had_d : HasDerivAt (a_dust t0) (a_dust' t0 t) t := by
    have hrp := hlin.rpow_const (p := (2 : ℝ) / 3) (Or.inl htt0.ne')
    have hfun : (fun s => (s / t0) ^ ((2 : ℝ) / 3)) = a_dust t0 := rfl
    rw [hfun] at hrp
    refine hrp.congr_deriv ?_
    rw [Real.rpow_sub_one htt0.ne' ((2 : ℝ) / 3)]
    unfold a_dust' a_dust
    field_simp [ht0.ne', ht.ne']
  have had'_d : HasDerivAt (a_dust' t0) (a_dust'' t0 t) t := by
    have hq := (had_d.fun_div hid ht.ne').const_mul (2 / 3 : ℝ)
    have hfn : (fun s => (2 / 3 : ℝ) * (a_dust t0 s / s)) = a_dust' t0 := by
      funext s; unfold a_dust'; ring
    rw [hfn] at hq
    refine hq.congr_deriv ?_
    unfold a_dust' a_dust''
    field_simp [ht.ne']; ring
  have had_H : a_dust' t0 t / a_dust t0 t = 2 / (3 * t) := by
    unfold a_dust'; field_simp [had_pos.ne', ht.ne']
  have had_F1 : (a_dust' t0 t / a_dust t0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_dustSol G t := by
    rw [had_H]; unfold rho_dustSol; field_simp [hpi, hG.ne', ht.ne']; ring
  have had_F2 : a_dust'' t0 t / a_dust t0 t = -(4 * Real.pi * G / 3) * (rho_dustSol G t + 3 * 0) := by
    have h2 : a_dust'' t0 t / a_dust t0 t = -(2 / (9 * t ^ 2)) := by
      unfold a_dust''; field_simp [had_pos.ne', ht.ne']
    rw [h2]; unfold rho_dustSol; field_simp [hpi, hG.ne', ht.ne']; ring
  have had_E := (einsteinFLRW4_iff_friedmann (G := G) (a := a_dust t0 t) (a' := a_dust' t0 t)
    (a'' := a_dust'' t0 t) (rho := rho_dustSol G t) (P := 0) had_pos.ne').mpr ⟨had_F1, had_F2⟩
  -- de Sitter
  have hads_pos : 0 < a_dS a0 H0 t := mul_pos ha0 (Real.exp_pos _)
  have hads_d : HasDerivAt (a_dS a0 H0) (a_dS' a0 H0 t) t := by
    have he := ((hid.const_mul H0).exp).const_mul a0
    have hfun : (fun s => a0 * Real.exp (H0 * s)) = a_dS a0 H0 := rfl
    rw [hfun] at he
    refine he.congr_deriv ?_
    unfold a_dS' a_dS; ring
  have hads'_d : HasDerivAt (a_dS' a0 H0) (a_dS'' a0 H0 t) t := by
    have hq := hads_d.const_mul H0
    have hfn : (fun s => H0 * a_dS a0 H0 s) = a_dS' a0 H0 := rfl
    rw [hfn] at hq
    refine hq.congr_deriv ?_
    unfold a_dS'' a_dS'; ring
  have hads_H : a_dS' a0 H0 t / a_dS a0 H0 t = H0 := by
    unfold a_dS'; field_simp [hads_pos.ne']
  have hads_F1 : (a_dS' a0 H0 t / a_dS a0 H0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_dSSol G H0 := by
    rw [hads_H]; unfold rho_dSSol; field_simp [hpi, hG.ne']
  have hads_F2 : a_dS'' a0 H0 t / a_dS a0 H0 t =
      -(4 * Real.pi * G / 3) * (rho_dSSol G H0 + 3 * P_dSSol G H0) := by
    have h2 : a_dS'' a0 H0 t / a_dS a0 H0 t = H0 ^ 2 := by
      unfold a_dS''; field_simp [hads_pos.ne']
    rw [h2]; unfold P_dSSol rho_dSSol; field_simp [hpi, hG.ne']; ring
  have hads_E := (einsteinFLRW4_iff_friedmann (G := G) (a := a_dS a0 H0 t) (a' := a_dS' a0 H0 t)
    (a'' := a_dS'' a0 H0 t) (rho := rho_dSSol G H0) (P := P_dSSol G H0) hads_pos.ne').mpr
    ⟨hads_F1, hads_F2⟩
  exact ⟨⟨har_pos, har_d, har'_d, har_H, har_F1, har_F2, har_E⟩,
    ⟨had_pos, had_d, had'_d, had_H, had_F1, had_F2, had_E⟩,
    ⟨hads_pos, hads_d, hads'_d, hads_H, hads_F1, hads_F2, hads_E⟩⟩

/-- **Theorem 1 (`CRY-079`, `shape, not a result`, FLRW `a(t)`, `G`, and `P = w rho` put in):**
1. Crystal-native closed-torus `FCC12` (`864` sites) zero flux `sum_x lapFCC phi x = 0` via shift bijection.
2. Full `4 x 4` flat-FLRW metric `gFLRW4`, inverse, `HasDerivAt` metric/Christoffel derivatives,
   Koszul connection `koszulFLRW4 = gammaFLRW4`, and closed forms for all `16` components of
   `ricciTensorFLRW4`, `ricciScalarFLRW4`, and `einsteinTensorFLRW4`.
3. Direct derivation of both Friedmann equations from `G_{mu nu} = 8 * pi * G * T_{mu nu}`.
4. Exact `HasDerivAt` fluid continuity equivalence (by differentiating the first Friedmann
   equation) `d(rho a^3) + P d(a^3) = 0`.
5. Constant-`w` equation of state (`a^{-4}`, `a^{-3}`, `const`) and exact radiation, dust, and
   de Sitter solutions, plus curvature-`k` critical density and `k = +1` turnaround condition. -/
theorem Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions :
    (Fintype.card FCC12 = 864 ∧ ∀ φ : FCC12 → ℝ, ∑ x : FCC12, lapFCC φ x = 0) ∧
    (∀ (a a' a'' : ℝ → ℝ) (t : ℝ),
      a t ≠ 0 →
      HasDerivAt a (a' t) t →
      HasDerivAt a' (a'' t) t →
      gFLRW4 (a t) * gFLRW4Inv (a t) = 1 ∧
      (∀ mu nu : Fin 4,
        HasDerivAt (fun s => gFLRW4 (a s) mu nu) (dgFLRW4 (a t) (a' t) 0 mu nu) t) ∧
      (∀ lam mu nu : Fin 4,
        koszulFLRW4 (gFLRW4Inv (a t)) (dgFLRW4 (a t) (a' t)) lam mu nu =
          gammaFLRW4 (a t) (a' t) lam mu nu ∧
        HasDerivAt (fun s => gammaFLRW4 (a s) (a' s) lam mu nu)
          (dgammaFLRW4 (a t) (a' t) (a'' t) 0 lam mu nu) t) ∧
      (let gam := gammaFLRW4 (a t) (a' t)
       let dgam := dgammaFLRW4 (a t) (a' t) (a'' t)
       let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
       let Rscal := ricciScalarFLRW4 (gFLRW4Inv (a t)) Rmat
       let Gmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a t)) Rmat Rscal)
       Rmat 0 0 = -3 * a'' t / a t ∧
       (Rmat 1 1 = a t * a'' t + 2 * a' t ^ 2 ∧
        Rmat 2 2 = a t * a'' t + 2 * a' t ^ 2 ∧
        Rmat 3 3 = a t * a'' t + 2 * a' t ^ 2) ∧
       (∀ mu nu : Fin 4, mu ≠ nu → Rmat mu nu = 0) ∧
       Rscal = 6 * (a'' t / a t + (a' t / a t) ^ 2) ∧
       Gmat 0 0 = 3 * (a' t / a t) ^ 2 ∧
       (Gmat 1 1 = -(2 * a t * a'' t + a' t ^ 2) ∧
        Gmat 2 2 = -(2 * a t * a'' t + a' t ^ 2) ∧
        Gmat 3 3 = -(2 * a t * a'' t + a' t ^ 2)) ∧
       (∀ mu nu : Fin 4, mu ≠ nu → Gmat mu nu = 0))) ∧
    (∀ (G a a' a'' rho P : ℝ), a ≠ 0 →
      let gam := gammaFLRW4 a a'
      let dgam := dgammaFLRW4 a a' a''
      let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
      let Rscal := ricciScalarFLRW4 (gFLRW4Inv a) Rmat
      let Gmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (einsteinTensorFLRW4 (gFLRW4 a) Rmat Rscal)
      (Gmat = (8 * Real.pi * G) • T_FLRW4 a rho P ↔
        (a' / a) ^ 2 = (8 * Real.pi * G / 3) * rho ∧
        a'' / a = -(4 * Real.pi * G / 3) * (rho + 3 * P))) ∧
    (∀ (G t : ℝ) (a a' a'' rho rho' P : ℝ → ℝ),
      0 < a t → a' t ≠ 0 →
      HasDerivAt a (a' t) t → HasDerivAt a' (a'' t) t → HasDerivAt rho (rho' t) t →
      (∀ s : ℝ, (a' s / a s) ^ 2 = (8 * Real.pi * G / 3) * rho s) →
      (a'' t / a t = -(4 * Real.pi * G / 3) * (rho t + 3 * P t) ↔
        rho' t + 3 * (a' t / a t) * (rho t + P t) = 0) ∧
      (rho' t + 3 * (a' t / a t) * (rho t + P t) = 0 ↔
        HasDerivAt (fun s => rho s * a s ^ 3) (-P t * (3 * a t ^ 2 * a' t)) t)) ∧
    ((∀ (rho0 w t : ℝ) (a a' : ℝ → ℝ),
        0 < a t → HasDerivAt a (a' t) t →
        HasDerivAt (fun s => rho_eos rho0 w (a s))
          (-(3 * (1 + w)) * (a' t / a t) * rho_eos rho0 w (a t)) t ∧
        (-(3 * (1 + w)) * (a' t / a t) * rho_eos rho0 w (a t)) +
          3 * (a' t / a t) * (rho_eos rho0 w (a t) + w * rho_eos rho0 w (a t)) = 0) ∧
      (∀ rho0 a : ℝ, 0 < a →
        rho_eos rho0 (1 / 3) a = rho0 / a ^ 4 ∧
        rho_eos rho0 0 a = rho0 / a ^ 3 ∧
        rho_eos rho0 (-1) a = rho0) ∧
      (∀ t0 t a0 H0 G : ℝ, 0 < t0 → 0 < t → 0 < a0 → 0 < G →
        (0 < a_rad t0 t ∧
          HasDerivAt (a_rad t0) (a_rad' t0 t) t ∧
          HasDerivAt (a_rad' t0) (a_rad'' t0 t) t ∧
          a_rad' t0 t / a_rad t0 t = 1 / (2 * t) ∧
          (a_rad' t0 t / a_rad t0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_radSol G t ∧
          a_rad'' t0 t / a_rad t0 t = -(4 * Real.pi * G / 3) * (rho_radSol G t + 3 * P_radSol G t) ∧
          Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a_rad t0 t))
            (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_rad t0 t) (a_rad' t0 t))
              (dgammaFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t))))
            (ricciScalarFLRW4 (gFLRW4Inv (a_rad t0 t))
              (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_rad t0 t) (a_rad' t0 t))
                (dgammaFLRW4 (a_rad t0 t) (a_rad' t0 t) (a_rad'' t0 t)))))) =
            (8 * Real.pi * G) • T_FLRW4 (a_rad t0 t) (rho_radSol G t) (P_radSol G t)) ∧
        (0 < a_dust t0 t ∧
          HasDerivAt (a_dust t0) (a_dust' t0 t) t ∧
          HasDerivAt (a_dust' t0) (a_dust'' t0 t) t ∧
          a_dust' t0 t / a_dust t0 t = 2 / (3 * t) ∧
          (a_dust' t0 t / a_dust t0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_dustSol G t ∧
          a_dust'' t0 t / a_dust t0 t = -(4 * Real.pi * G / 3) * (rho_dustSol G t + 3 * 0) ∧
          Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a_dust t0 t))
            (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dust t0 t) (a_dust' t0 t))
              (dgammaFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t))))
            (ricciScalarFLRW4 (gFLRW4Inv (a_dust t0 t))
              (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dust t0 t) (a_dust' t0 t))
                (dgammaFLRW4 (a_dust t0 t) (a_dust' t0 t) (a_dust'' t0 t)))))) =
            (8 * Real.pi * G) • T_FLRW4 (a_dust t0 t) (rho_dustSol G t) 0) ∧
        (0 < a_dS a0 H0 t ∧
          HasDerivAt (a_dS a0 H0) (a_dS' a0 H0 t) t ∧
          HasDerivAt (a_dS' a0 H0) (a_dS'' a0 H0 t) t ∧
          a_dS' a0 H0 t / a_dS a0 H0 t = H0 ∧
          (a_dS' a0 H0 t / a_dS a0 H0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_dSSol G H0 ∧
          a_dS'' a0 H0 t / a_dS a0 H0 t = -(4 * Real.pi * G / 3) * (rho_dSSol G H0 + 3 * P_dSSol G H0) ∧
          Matrix.of (einsteinTensorFLRW4 (gFLRW4 (a_dS a0 H0 t))
            (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dS a0 H0 t) (a_dS' a0 H0 t))
              (dgammaFLRW4 (a_dS a0 H0 t) (a_dS' a0 H0 t) (a_dS'' a0 H0 t))))
            (ricciScalarFLRW4 (gFLRW4Inv (a_dS a0 H0 t))
              (Matrix.of (ricciTensorFLRW4 (gammaFLRW4 (a_dS a0 H0 t) (a_dS' a0 H0 t))
                (dgammaFLRW4 (a_dS a0 H0 t) (a_dS' a0 H0 t) (a_dS'' a0 H0 t)))))) =
            (8 * Real.pi * G) • T_FLRW4 (a_dS a0 H0 t) (rho_dSSol G H0) (P_dSSol G H0))) ∧
      (∀ G k a a' rho : ℝ, 0 < G → a ≠ 0 →
        friedmannCurv G k a a' rho →
        (k = 0 ↔ rho = rhoCrit G (a' / a))) ∧
      (∀ G a a' rho : ℝ, a ≠ 0 →
        friedmannCurv G 1 a a' rho →
        (a' = 0 ↔ (8 * Real.pi * G / 3) * rho * a ^ 2 = 1))) := by
  have hcard : Fintype.card FCC12 = 864 :=
    NewtonAndRedshift.FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1.1
  refine ⟨⟨hcard, lapFCC_zero_flux⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a a' a'' t ha0 ha ha'
    exact ⟨gFLRW4_mul_inv ha0,
      fun mu nu => gFLRW4_hasDerivAt_t ha mu nu,
      fun lam mu nu => ⟨koszulFLRW4_eq_gammaFLRW4 ha0 lam mu nu,
        gammaFLRW4_hasDerivAt_t ha ha' ha0 lam mu nu⟩,
      flrw_ricci_einstein_components ha0⟩
  · intro G a a' a'' rho P ha0
    exact einsteinFLRW4_iff_friedmann ha0
  · intro G t a a' a'' rho rho' P ha0 ha'0 ha ha' hrho hF1
    exact friedmann_continuity_iff ha0 ha'0 ha ha' hrho hF1
  · intro rho0 w t a a' ha0 ha
    exact rho_eos_deriv ha0 ha
  · intro rho0 a ha
    refine ⟨?_, ?_, ?_⟩
    · unfold rho_eos
      rw [show -3 * (1 + (1 : ℝ) / 3) = -(4 : ℝ) by norm_num, Real.rpow_neg ha.le,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    · unfold rho_eos
      rw [show -3 * (1 + (0 : ℝ)) = -(3 : ℝ) by norm_num, Real.rpow_neg ha.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    · unfold rho_eos
      rw [show -3 * (1 + (-1 : ℝ)) = 0 by norm_num, Real.rpow_zero, mul_one]
  · intro t0 t a0 H0 G ht0 ht ha0 hG
    exact exact_friedmann_solutions t0 t a0 H0 G ht0 ht ha0 hG
  · intro G k a a' rho hG ha hFC
    unfold friedmannCurv at hFC
    unfold rhoCrit
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    constructor
    · intro hk0; rw [hk0, zero_div, add_zero] at hFC
      field_simp [hpi, hG.ne'] at hFC ⊢; linarith
    · intro hrc; rw [hrc] at hFC
      have hk0 : k / a ^ 2 = 0 := by
        have hrr : (8 * Real.pi * G / 3) * (3 * (a' / a) ^ 2 / (8 * Real.pi * G)) = (a' / a) ^ 2 := by
          field_simp [hpi, hG.ne']
        linarith
      exact (div_eq_zero_iff.mp hk0).resolve_right (pow_ne_zero 2 ha)
  · intro G a a' rho ha hFC
    unfold friedmannCurv at hFC
    constructor
    · intro ha'0; rw [ha'0, zero_div, zero_pow (by norm_num), zero_add] at hFC
      have hmul := congrArg (fun x => x * a ^ 2) hFC
      field_simp [ha] at hmul; linarith
    · intro h1
      have hdiv : 1 / a ^ 2 = (8 * Real.pi * G / 3) * rho := by
        field_simp [ha]; linarith
      have hsq : (a' / a) ^ 2 = 0 := by linarith
      exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq)).resolve_right ha


/-! ## §2 Hubble's Law, Copernican Observer Invariance, & Deceleration (`CRY-136`) -/

/-- Hubble expansion parameter `H = a' / a`. -/
noncomputable def hubbleRate (a a' : ℝ) : ℝ :=
  a' / a

/-- Comoving physical position vector `x_phys(t) = a(t) * x_comov` on `Fin 3 -> R`. -/
def xPhys (a : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => a * x i

/-- Physical proper separation `d_phys(t) = a(t) * r_comov`. -/
def dPhys (a r : ℝ) : ℝ :=
  a * r

/-- Physical recession velocity `v_phys(t) = a'(t) * r_comov`. -/
def vPhys (a' r : ℝ) : ℝ :=
  a' * r

/-- Deceleration parameter `q = -(a * a'') / a'^2`. -/
noncomputable def decelParam (a a' a'' : ℝ) : ℝ :=
  -(a * a'') / a' ^ 2

/-- Centered Euclidean comoving lattice distance between two `FCC12` sites via `zmod12Signed`. -/
noncomputable def r_FCC (x y : FCC12) : ℝ :=
  rNorm3 (fun i => (zmod12Signed (y.1 i - x.1 i) : ℝ))

private lemma zmod12Signed_eq_zero_iff (d : ZMod 12) :
    zmod12Signed d = 0 ↔ d = 0 := by
  unfold zmod12Signed
  have hlt : d.val < 12 := ZMod.val_lt d
  split_ifs with h
  · constructor
    · intro hz
      have hv : d.val = 0 := by omega
      exact Fin.ext hv
    · rintro rfl; simp
  · constructor
    · intro hz; omega
    · rintro rfl; simp at h

private lemma r_FCC_props (x y : FCC12) :
    0 ≤ r_FCC x y ∧ (r_FCC x y = 0 ↔ x = y) := by
  have hnn : 0 ≤ r_FCC x y := Real.sqrt_nonneg _
  refine ⟨hnn, ?_⟩
  constructor
  · intro h0
    unfold r_FCC rNorm3 dot3R at h0
    have hdot_nn : 0 ≤ ∑ a : Fin 3, (zmod12Signed (y.1 a - x.1 a) : ℝ) *
        (zmod12Signed (y.1 a - x.1 a) : ℝ) :=
      Finset.sum_nonneg fun a _ => mul_self_nonneg _
    have hdot0 : (∑ a : Fin 3, (zmod12Signed (y.1 a - x.1 a) : ℝ) *
        (zmod12Signed (y.1 a - x.1 a) : ℝ)) = 0 :=
      (Real.sqrt_eq_zero hdot_nn).mp h0
    have hcomp : ∀ i : Fin 3, zmod12Signed (y.1 i - x.1 i) = 0 := by
      intro i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        mul_self_nonneg (zmod12Signed (y.1 a - x.1 a) : ℝ)).mp hdot0 i (Finset.mem_univ i)
      exact_mod_cast mul_self_eq_zero.mp hterm
    apply Subtype.ext
    ext i
    have hd0 := (zmod12Signed_eq_zero_iff (y.1 i - x.1 i)).mp (hcomp i)
    exact (sub_eq_zero.mp hd0).symm
  · rintro rfl
    unfold r_FCC rNorm3 dot3R
    have h0 : zmod12Signed (0 : ZMod 12) = 0 := by simp [zmod12Signed]
    simp [sub_self, h0]

/-- **Theorem 2 (`CRY-136`, `shape, not a result`, comoving scaling `a(t)` put in):**
1. Exact `FCC12` comoving lattice distance properties (`0 <= r_FCC x y`, `r_FCC x y = 0 <-> x = y`).
2. For any `a(t) > 0` with `HasDerivAt a a' t` and any comoving separation `r` (and specifically `r_FCC x y`),
   `d/dt dPhys = vPhys = H * dPhys`.
3. Copernican / homogeneity observer invariance: for ANY two comoving observers `x1, x2 : Fin 3 -> R`,
   their relative physical velocity equals `H` times their relative physical displacement (`x2 - x1`),
   and their Euclidean physical separation equals `dPhys (a t) (rNorm3 (x2 - x1))`.
4. Hubble sphere `1 < vPhys <-> 1 / H < dPhys` for `0 < H, 0 < a`.
5. Exact deceleration parameter `q = (1 + 3 w) / 2` (`1`, `1/2`, `-1`) and acceleration equivalence
   `0 < a'' <-> w < -1/3`. -/
theorem HubblesLaw_FCC12Comoving_CopernicanInvariance_And_Deceleration :
    (∀ x y : FCC12, 0 ≤ r_FCC x y ∧ (r_FCC x y = 0 ↔ x = y)) ∧
    (∀ (a : ℝ → ℝ) (t a' r : ℝ),
      0 < a t → HasDerivAt a a' t →
      HasDerivAt (fun s => dPhys (a s) r) (vPhys a' r) t ∧
      vPhys a' r = hubbleRate (a t) a' * dPhys (a t) r) ∧
    (∀ (a : ℝ → ℝ) (t a' : ℝ) (x y : FCC12),
      0 < a t → HasDerivAt a a' t →
      HasDerivAt (fun s => dPhys (a s) (r_FCC x y)) (vPhys a' (r_FCC x y)) t ∧
      vPhys a' (r_FCC x y) = hubbleRate (a t) a' * dPhys (a t) (r_FCC x y)) ∧
    (∀ (a : ℝ → ℝ) (t a' : ℝ) (x1 x2 : Fin 3 → ℝ),
      0 < a t → HasDerivAt a a' t →
      (∀ i : Fin 3,
        HasDerivAt (fun s => xPhys (a s) x2 i - xPhys (a s) x1 i)
          (hubbleRate (a t) a' * (xPhys (a t) x2 i - xPhys (a t) x1 i)) t) ∧
      rNorm3 (fun i => xPhys (a t) x2 i - xPhys (a t) x1 i) =
        dPhys (a t) (rNorm3 (fun i => x2 i - x1 i))) ∧
    (∀ a a' r : ℝ, 0 < a → 0 < hubbleRate a a' →
      (1 < vPhys a' r ↔ 1 / hubbleRate a a' < dPhys a r)) ∧
    ((∀ G a a' a'' rho w : ℝ,
        0 < a → a' ≠ 0 → 0 < G →
        (a' / a) ^ 2 = (8 * Real.pi * G / 3) * rho →
        a'' / a = -(4 * Real.pi * G / 3) * (rho + 3 * (w * rho)) →
        decelParam a a' a'' = (1 + 3 * w) / 2) ∧
      ((1 + 3 * (1 / 3 : ℝ)) / 2 = 1 ∧
       (1 + 3 * (0 : ℝ)) / 2 = 1 / 2 ∧
       (1 + 3 * (-1 : ℝ)) / 2 = -1) ∧
      (∀ G a a'' rho w : ℝ,
        0 < a → 0 < G → 0 < rho →
        a'' / a = -(4 * Real.pi * G / 3) * (rho + 3 * (w * rho)) →
        (0 < a'' ↔ w < -(1 / 3 : ℝ)))) := by
  refine ⟨r_FCC_props, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro a t a' r ha0 ha
    refine ⟨?_, ?_⟩
    · have h := ha.mul_const r
      have hfun : (fun s => a s * r) = fun s => dPhys (a s) r := rfl
      rw [hfun] at h
      exact h
    · unfold vPhys hubbleRate dPhys
      field_simp [ha0.ne']
  · intro a t a' x y ha0 ha
    refine ⟨?_, ?_⟩
    · have h := ha.mul_const (r_FCC x y)
      have hfun : (fun s => a s * r_FCC x y) = fun s => dPhys (a s) (r_FCC x y) := rfl
      rw [hfun] at h
      exact h
    · unfold vPhys hubbleRate dPhys
      field_simp [ha0.ne']
  · intro a t a' x1 x2 ha0 ha
    refine ⟨fun i => ?_, ?_⟩
    · have h := (ha.mul_const (x2 i)).fun_sub (ha.mul_const (x1 i))
      have hfun : (fun s => a s * x2 i - a s * x1 i) =
          (fun s => xPhys (a s) x2 i - xPhys (a s) x1 i) := rfl
      rw [hfun] at h
      refine h.congr_deriv ?_
      unfold hubbleRate xPhys
      field_simp [ha0.ne']
    · unfold rNorm3 dot3R xPhys dPhys
      have hsum : (∑ i : Fin 3, (a t * x2 i - a t * x1 i) * (a t * x2 i - a t * x1 i)) =
          a t ^ 2 * ∑ i : Fin 3, (x2 i - x1 i) * (x2 i - x1 i) := by
        simp only [Fin.sum_univ_three]; ring
      rw [hsum, Real.sqrt_mul (sq_nonneg (a t)), Real.sqrt_sq ha0.le]
  · intro a a' r ha0 hH
    have hv : vPhys a' r = hubbleRate a a' * dPhys a r := by
      unfold vPhys hubbleRate dPhys; field_simp [ha0.ne']
    rw [hv]
    constructor
    · intro h1
      calc 1 / hubbleRate a a' < (hubbleRate a a' * dPhys a r) / hubbleRate a a' :=
            div_lt_div_of_pos_right h1 hH
        _ = dPhys a r := by field_simp [hH.ne']
    · intro h1
      have hmul := mul_lt_mul_of_pos_left h1 hH
      rwa [mul_one_div_cancel hH.ne'] at hmul
  · intro G a a' a'' rho w ha0 ha'0 hG hF1 hF2
    have hH2_pos : 0 < (a' / a) ^ 2 := sq_pos_of_ne_zero (div_ne_zero ha'0 ha0.ne')
    have hpiG : 0 < 8 * Real.pi * G / 3 := by positivity
    have hrho_pos : 0 < rho := by nlinarith
    unfold decelParam
    have ha'' : a'' = -(4 * Real.pi * G / 3) * a * rho * (1 + 3 * w) := by
      have hm := congrArg (fun x => x * a) hF2
      rw [div_mul_cancel₀ _ ha0.ne'] at hm
      linarith
    have ha'2 : a' ^ 2 = (8 * Real.pi * G / 3) * a ^ 2 * rho := by
      have hm := congrArg (fun x => x * a ^ 2) hF1
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha0.ne')] at hm
      linarith
    rw [ha'', ha'2]
    field_simp [Real.pi_ne_zero, hG.ne', ha0.ne', hrho_pos.ne']
    ring
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · intro G a a'' rho w ha0 hG hrho hF2
    have hpiG : 0 < 4 * Real.pi * G / 3 := by positivity
    have ha'' : a'' = -(4 * Real.pi * G / 3) * a * rho * (1 + 3 * w) := by
      have hm := congrArg (fun x => x * a) hF2
      rw [div_mul_cancel₀ _ ha0.ne'] at hm
      linarith
    rw [ha'']
    have hfac : 0 < (4 * Real.pi * G / 3) * a * rho := by positivity
    constructor
    · intro hp
      have hneg : 1 + 3 * w < 0 := by nlinarith
      linarith
    · intro hw
      have hneg : 1 + 3 * w < 0 := by linarith
      nlinarith


/-! ## §3 Cosmological Redshift via FLRW Null Geodesics & `FCC12` Mode Dilution (`CRY-081`) -/

/-- FLRW conformal time `eta(t) = int_{t0}^t ds / a(s)`. -/
noncomputable def etaFLRW (a : ℝ → ℝ) (t0 t : ℝ) : ℝ :=
  ∫ s in t0..t, (a s)⁻¹

/-- Cosmological redshift `z(a_emit, a_obs) = a_obs / a_emit - 1`. -/
noncomputable def zCosmo (a_emit a_obs : ℝ) : ℝ :=
  a_obs / a_emit - 1

/-- Physical frequency `omega_phys = omega_FCC(m) / a` of comoving `FCC12` mode `m`. -/
noncomputable def omegaPhysFCC (m : FCCBrillouin864) (a : ℝ) : ℝ :=
  omegaFCC_grid m / a

private lemma etaFLRW_props {a : ℝ → ℝ} (ha_cont : Continuous a) (ha_pos : ∀ t : ℝ, 0 < a t)
    (t0 : ℝ) :
    (∀ t : ℝ, HasDerivAt (etaFLRW a t0) (a t)⁻¹ t) ∧
    StrictMono (etaFLRW a t0) := by
  have hinv_cont : Continuous (fun s : ℝ => (a s)⁻¹) :=
    ha_cont.inv₀ (fun s => (ha_pos s).ne')
  have hderiv : ∀ t : ℝ, HasDerivAt (etaFLRW a t0) (a t)⁻¹ t := fun t =>
    (hinv_cont.integral_hasStrictDerivAt t0 t).hasDerivAt
  have hmono : StrictMono (etaFLRW a t0) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(hderiv t).deriv]
    exact inv_pos.mpr (ha_pos t)
  exact ⟨hderiv, hmono⟩

/-- **Theorem 3 (`CRY-081`, `shape, not a result`, `a(t) > 0` put in):**
1. Conformal time `etaFLRW a t0` has exact FTC derivative `1 / a(t)` and is strictly monotone.
2. FLRW null-geodesic wave-crest arrival derivative: along `etaFLRW a t0 (tObs s) - etaFLRW a t0 s = chi_0`,
   `HasDerivAt tObs tObs' te` forces scalar `tObs' = a (tObs te) / a te = 1 + zCosmo (a te) (a (tObs te))`.
3. Multiplicative redshift cocycle `(1 + zCosmo a1 a3) = (1 + zCosmo a1 a2) * (1 + zCosmo a2 a3)`,
   strict redshift `0 < zCosmo a_e a_o <-> a_e < a_o`, and leading-order Hubble-redshift slope
   `HasDerivAt (fun t => zCosmo (a te) (a t)) (hubbleRate (a te) a') te` (with scalar `a'`).
4. Comoving `FCC12` mode redshift `omegaPhysFCC m a_e / omegaPhysFCC m a_o = 1 + zCosmo a_e a_o`
   and `a^{-4}` single-mode photon energy density dilution across all `863` nonzero `FCC12` modes. -/
theorem CosmologicalRedshift_FLRWNullGeodesic_Cocycle_And_FCC12Modes :
    (∀ (a : ℝ → ℝ) (t0 : ℝ),
      Continuous a → (∀ t : ℝ, 0 < a t) →
      (∀ t : ℝ, HasDerivAt (etaFLRW a t0) (a t)⁻¹ t) ∧
      StrictMono (etaFLRW a t0)) ∧
    (∀ (a tObs : ℝ → ℝ) (t0 te tObs' chi0 : ℝ),
      Continuous a → (∀ t : ℝ, 0 < a t) →
      HasDerivAt tObs tObs' te →
      (∀ s : ℝ, etaFLRW a t0 (tObs s) - etaFLRW a t0 s = chi0) →
      tObs' = a (tObs te) / a te ∧
      tObs' = 1 + zCosmo (a te) (a (tObs te))) ∧
    ((∀ a1 a2 a3 : ℝ, 0 < a1 → 0 < a2 → 0 < a3 →
        1 + zCosmo a1 a3 = (1 + zCosmo a1 a2) * (1 + zCosmo a2 a3)) ∧
      (∀ a_e a_o : ℝ, 0 < a_e → (0 < zCosmo a_e a_o ↔ a_e < a_o)) ∧
      (∀ (a : ℝ → ℝ) (te a' : ℝ),
        0 < a te → HasDerivAt a a' te →
        HasDerivAt (fun t => zCosmo (a te) (a t)) (hubbleRate (a te) a') te)) ∧
    (∀ (m : FCCBrillouin864), m ≠ (0, 0, 0) → ∀ a_e a_o : ℝ, 0 < a_e → 0 < a_o →
      0 < omegaPhysFCC m a_e ∧ 0 < omegaPhysFCC m a_o ∧
      omegaPhysFCC m a_e / omegaPhysFCC m a_o = 1 + zCosmo a_e a_o ∧
      (a_e < a_o → omegaPhysFCC m a_o < omegaPhysFCC m a_e) ∧
      omegaPhysFCC m a_e / a_e ^ 3 = omegaFCC_grid m / a_e ^ 4) := by
  refine ⟨fun a t0 hc hp => etaFLRW_props hc hp t0, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a tObs t0 te tObs' chi0 hc hp htObs hnull
    have hη := (etaFLRW_props hc hp t0).1
    have hL := hasDerivAt_comp_val (hη (tObs te)) htObs rfl
    have hR := hη te
    have hsub := hL.fun_sub hR
    have hfn : (fun s => etaFLRW a t0 (tObs s) - etaFLRW a t0 s) = fun _ => chi0 := by
      funext s; exact hnull s
    rw [hfn] at hsub
    have h0 : (a (tObs te))⁻¹ * tObs' - (a te)⁻¹ = 0 :=
      hsub.unique (hasDerivAt_const te chi0)
    have ht' : tObs' = a (tObs te) / a te := by
      have hae : a te ≠ 0 := (hp te).ne'
      have hao : a (tObs te) ≠ 0 := (hp (tObs te)).ne'
      have h1 : (a (tObs te))⁻¹ * tObs' = (a te)⁻¹ := sub_eq_zero.mp h0
      calc tObs' = a (tObs te) * ((a (tObs te))⁻¹ * tObs') := by field_simp [hao]
        _ = a (tObs te) * (a te)⁻¹ := by rw [h1]
        _ = a (tObs te) / a te := (div_eq_mul_inv _ _).symm
    refine ⟨ht', ?_⟩
    unfold zCosmo
    rw [ht']; ring
  · intro a1 a2 a3 ha1 ha2 ha3
    unfold zCosmo; field_simp [ha1.ne', ha2.ne', ha3.ne']; ring
  · intro a_e a_o hae
    unfold zCosmo
    constructor
    · intro hz
      have h1 : 1 < a_o / a_e := by linarith
      exact (one_lt_div hae).mp h1
    · intro hlt
      have h1 : 1 < a_o / a_e := (one_lt_div hae).mpr hlt
      linarith
  · intro a te a' hae ha
    have h := (ha.div_const (a te)).sub_const 1
    have hfun : (fun t => a t / a te - 1) = fun t => zCosmo (a te) (a t) := rfl
    rw [hfun] at h
    exact h
  · intro m hm a_e a_o hae hao
    have hω : 0 < omegaFCC_grid m :=
      FCC12_Discrete_Blackbody_Sum.2.2.1 m hm
    unfold omegaPhysFCC zCosmo
    refine ⟨div_pos hω hae, div_pos hω hao, ?_, ?_, ?_⟩
    · field_simp [hω.ne', hae.ne', hao.ne']; ring
    · intro hlt
      exact div_lt_div_of_pos_left hω hae hlt
    · field_simp [hae.ne']


/-! ## §4 Adiabatic Cosmic Microwave Background (CMB) & `FCC` `O(k^3)` Spectral Distortion (`CRY-133`) -/

/-- Continuum Stefan-Boltzmann blackbody energy density `(pi^2 / 15) * T^4`. -/
noncomputable def rhoRadCMB (T : ℝ) : ℝ :=
  (Real.pi ^ 2 / 15 : ℝ) * T ^ 4

/-- Continuum blackbody radiation entropy density `(4 pi^2 / 45) * T^3`. -/
noncomputable def sRadCMB (T : ℝ) : ℝ :=
  (4 * Real.pi ^ 2 / 45 : ℝ) * T ^ 3

/-- Comoving physical `FCC12` (`863`-mode) thermal radiation energy density `E_FCC12_thermal(1/(a*T)) / a^4`. -/
noncomputable def rhoFCC12CMB (a T : ℝ) : ℝ :=
  E_FCC12_thermal (1 / (a * T)) / a ^ 4

/-- Continuum-normalized `FCC12` dispersion frequency `omega_FCC(k) = sqrt(3 * fccDisp(kx, ky, kz))`. -/
noncomputable def omegaFCCNorm (kx ky kz : ℝ) : ℝ :=
  Real.sqrt (3 * fccDisp kx ky kz)

/-- Exact directional `O(k^3)` `FCC` dispersion softening coefficient `(1 + u0^2 u1^2 + u0^2 u2^2 + u1^2 u2^2) / 24`. -/
noncomputable def c3FCC (u : Fin 3 → ℝ) : ℝ :=
  (1 + u 0 ^ 2 * u 1 ^ 2 + u 0 ^ 2 * u 2 ^ 2 + u 1 ^ 2 * u 2 ^ 2) / 24

private lemma nBose_strictAnti {β ω₁ ω₂ : ℝ} (hβ : 0 < β) (hω₁ : 0 < ω₁) (h12 : ω₁ < ω₂) :
    nBose β ω₂ < nBose β ω₁ := by
  have hBose := BoseEinstein_SingleMode_And_TwoPol_Partition
  have hω₂ : 0 < ω₂ := lt_trans hω₁ h12
  rw [(hBose β ω₁ hβ hω₁).2.2.2.1, (hBose β ω₂ hβ hω₂).2.2.2.1]
  have hd1 : 0 < Real.exp (β * ω₁) - 1 := by
    have := Real.one_lt_exp_iff.mpr (mul_pos hβ hω₁); linarith
  have hlt : Real.exp (β * ω₁) - 1 < Real.exp (β * ω₂) - 1 := by
    have := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h12 hβ)
    linarith
  exact div_lt_div_of_pos_left one_pos hd1 hlt

private lemma adiabatic_bose_temp_iff {ω₀ T₀ a₀ a₁ T₁ : ℝ}
    (hω₀ : 0 < ω₀) (hT₀ : 0 < T₀) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hT₁ : 0 < T₁) :
    nBose (1 / T₁) ((a₀ / a₁) * ω₀) = nBose (1 / T₀) ω₀ ↔ T₁ = T₀ * (a₀ / a₁) := by
  have hBose := BoseEinstein_SingleMode_And_TwoPol_Partition
  have hβ₁ : 0 < 1 / T₁ := one_div_pos.mpr hT₁
  have hβ₀ : 0 < 1 / T₀ := one_div_pos.mpr hT₀
  have hω₁ : 0 < (a₀ / a₁) * ω₀ := mul_pos (div_pos ha₀ ha₁) hω₀
  rw [(hBose (1 / T₁) ((a₀ / a₁) * ω₀) hβ₁ hω₁).2.2.2.1, (hBose (1 / T₀) ω₀ hβ₀ hω₀).2.2.2.1]
  have hd1 : 0 < Real.exp ((1 / T₁) * ((a₀ / a₁) * ω₀)) - 1 := by
    have := Real.one_lt_exp_iff.mpr (mul_pos hβ₁ hω₁); linarith
  have hd0 : 0 < Real.exp ((1 / T₀) * ω₀) - 1 := by
    have := Real.one_lt_exp_iff.mpr (mul_pos hβ₀ hω₀); linarith
  constructor
  · intro heq
    rw [div_eq_div_iff hd1.ne' hd0.ne', one_mul, one_mul] at heq
    have hexp : Real.exp ((1 / T₁) * ((a₀ / a₁) * ω₀)) = Real.exp ((1 / T₀) * ω₀) := by
      linarith only [heq]
    have harg := Real.exp_injective hexp
    have hcancel : (1 / T₁) * (a₀ / a₁) = 1 / T₀ := by
      apply mul_right_cancel₀ hω₀.ne'
      rw [mul_assoc]
      exact harg
    calc T₁ = T₁ * (1 / T₀) * T₀ := by field_simp [hT₀.ne']
      _ = T₁ * ((1 / T₁) * (a₀ / a₁)) * T₀ := by rw [← hcancel]
      _ = T₀ * (a₀ / a₁) := by field_simp [hT₁.ne', ha₁.ne']
  · intro hT
    rw [hT]
    have harg : (1 / (T₀ * (a₀ / a₁))) * ((a₀ / a₁) * ω₀) = (1 / T₀) * ω₀ := by
      field_simp [hT₀.ne', ha₀.ne', ha₁.ne']
    rw [harg]

private lemma rhoFCC12CMB_sum_eq {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    rhoFCC12CMB a T =
      (∑ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
        2 * meanModeE (1 / T) (omegaPhysFCC k a)) / a ^ 3 := by
  have hBose := BoseEinstein_SingleMode_And_TwoPol_Partition
  have hFCC := FCC12_Discrete_Blackbody_Sum
  have haT : 0 < 1 / (a * T) := one_div_pos.mpr (mul_pos ha hT)
  have hTinv : 0 < 1 / T := one_div_pos.mpr hT
  have hterm : ∀ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
      2 * meanModeE (1 / T) (omegaPhysFCC k a) =
        (1 / a) * (2 * meanModeE (1 / (a * T)) (omegaFCC_grid k)) := by
    intro k hk
    have hω : 0 < omegaFCC_grid k := hFCC.2.2.1 k (Finset.mem_erase.mp hk).1
    have hωp : 0 < omegaPhysFCC k a := div_pos hω ha
    unfold meanModeE
    rw [(hBose (1 / T) (omegaPhysFCC k a) hTinv hωp).2.2.2.1,
      (hBose (1 / (a * T)) (omegaFCC_grid k) haT hω).2.2.2.1]
    have harg : (1 / T) * omegaPhysFCC k a = (1 / (a * T)) * omegaFCC_grid k := by
      unfold omegaPhysFCC; field_simp [ha.ne', hT.ne']
    rw [harg]
    unfold omegaPhysFCC
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  unfold rhoFCC12CMB E_FCC12_thermal
  field_simp [ha.ne']

private lemma fcc_100_trig (r : ℝ) :
    3 * fccDisp r 0 0 = 2 * (1 - Real.cos r) ∧
    3 * fccDisp r 0 0 = 4 * Real.sin (r / 2) ^ 2 := by
  have hcf := CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1
  have h1 : 3 * fccDisp r 0 0 = 2 * (1 - Real.cos r) := by
    rw [hcf r 0 0, Real.cos_zero]
    ring
  have hcos : Real.cos r = Real.cos (r / 2) ^ 2 - Real.sin (r / 2) ^ 2 := by
    have h1' : Real.cos (r / 2 + r / 2) = Real.cos (r / 2) ^ 2 - Real.sin (r / 2) ^ 2 := by
      rw [Real.cos_add, sq, sq]
    rwa [add_halves] at h1'
  have h2 : 2 * (1 - Real.cos r) = 4 * Real.sin (r / 2) ^ 2 := by
    rw [hcos]
    nlinarith [Real.sin_sq_add_cos_sq (r / 2)]
  exact ⟨h1, h1.trans h2⟩

private lemma c3FCC_values_and_bounds :
    (c3FCC ![1, 0, 0] = 1 / 24 ∧
     c3FCC ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] = 5 / 96 ∧
     c3FCC ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] = 1 / 18 ∧
     (1 / 24 : ℝ) < 5 / 96 ∧ (5 / 96 : ℝ) < 1 / 18) ∧
    (∀ u : Fin 3 → ℝ, dot3R u u = 1 → 1 / 24 ≤ c3FCC u ∧ c3FCC u ≤ 1 / 18) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_, ?_, ?_, by norm_num, by norm_num⟩, ?_⟩
  · unfold c3FCC; simp
  · unfold c3FCC; simp [hs2]; norm_num
  · unfold c3FCC; simp [hs3]; norm_num
  · intro u hu
    have hu_sum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      unfold dot3R at hu
      simp only [Fin.sum_univ_three] at hu
      linarith
    have hnn : 0 ≤ u 0 ^ 2 * u 1 ^ 2 + u 0 ^ 2 * u 2 ^ 2 + u 1 ^ 2 * u 2 ^ 2 := by positivity
    have hub : 3 * (u 0 ^ 2 * u 1 ^ 2 + u 0 ^ 2 * u 2 ^ 2 + u 1 ^ 2 * u 2 ^ 2) ≤ 1 := by
      have hsq : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) ^ 2 = 1 := by rw [hu_sum]; norm_num
      nlinarith [sq_nonneg (u 0 ^ 2 - u 1 ^ 2), sq_nonneg (u 0 ^ 2 - u 2 ^ 2),
        sq_nonneg (u 1 ^ 2 - u 2 ^ 2)]
    unfold c3FCC
    exact ⟨by linarith, by linarith⟩

private lemma omegaFCCNorm_dir_O5 {u : Fin 3 → ℝ} (hu : dot3R u u = 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < omegaFCCNorm (r * u 0) (r * u 1) (r * u 2) ∧
    omegaFCCNorm (r * u 0) (r * u 1) (r * u 2) < r ∧
    |(r - omegaFCCNorm (r * u 0) (r * u 1) (r * u 2)) / r ^ 3 - c3FCC u| ≤ (1 / 20 : ℝ) * r ^ 2 := by
  have hc3_b := c3FCC_values_and_bounds.2 u hu
  have hc3_lo : (1 / 24 : ℝ) ≤ c3FCC u := hc3_b.1
  have hc3_hi : c3FCC u ≤ (1 / 18 : ℝ) := hc3_b.2
  have hu_sum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    unfold dot3R at hu
    simp only [Fin.sum_univ_three] at hu
    linarith only [hu]
  have hpoly : 3 * fccPoly4 (r * u 0) (r * u 1) (r * u 2) = r ^ 2 - 2 * c3FCC u * r ^ 4 := by
    unfold fccPoly4 fccLead2 fccQuart4 c3FCC
    have hsq : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) ^ 2 = 1 := by rw [hu_sum]; norm_num
    linear_combination (-(r ^ 4 / 12)) * hsq + (r ^ 2) * hu_sum
  have htb := CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.2.1 (r * u 0) (r * u 1) (r * u 2)
  have hnorm2 : (r * u 0) ^ 2 + (r * u 1) ^ 2 + (r * u 2) ^ 2 = r ^ 2 := by
    linear_combination (r ^ 2) * hu_sum
  rw [hnorm2] at htb
  have htb3 : |3 * fccDisp (r * u 0) (r * u 1) (r * u 2) - (r ^ 2 - 2 * c3FCC u * r ^ 4)| ≤
      (1 / 30 : ℝ) * r ^ 6 := by
    rw [← hpoly, show 3 * fccDisp (r * u 0) (r * u 1) (r * u 2) - 3 * fccPoly4 (r * u 0) (r * u 1) (r * u 2) =
        3 * (fccDisp (r * u 0) (r * u 1) (r * u 2) - fccPoly4 (r * u 0) (r * u 1) (r * u 2)) by ring,
      abs_mul, show |(3 : ℝ)| = 3 by norm_num]
    linarith only [htb]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr3_pos : 0 < r ^ 3 := pow_pos hr0 3
  have hr4_pos : 0 < r ^ 4 := pow_pos hr0 4
  have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
  have hr6_le4 : r ^ 6 ≤ r ^ 4 := by nlinarith only [hr2_le1, hr4_pos]
  have hr4_le2 : r ^ 4 ≤ r ^ 2 := by nlinarith only [hr2_pos, hr2_le1]
  have hr6_le2 : r ^ 6 ≤ r ^ 2 := le_trans hr6_le4 hr4_le2
  obtain ⟨htb_lo, htb_hi⟩ := abs_le.mp htb3
  have hdisp_lo : (16 / 25 : ℝ) * r ^ 2 ≤ 3 * fccDisp (r * u 0) (r * u 1) (r * u 2) := by
    have h1 : (r ^ 2 - 2 * c3FCC u * r ^ 4) - (1 / 30 : ℝ) * r ^ 6 ≤
        3 * fccDisp (r * u 0) (r * u 1) (r * u 2) := by linarith only [htb_lo]
    have h2 : 2 * c3FCC u * r ^ 4 ≤ (1 / 9 : ℝ) * r ^ 2 := by
      calc 2 * c3FCC u * r ^ 4
          ≤ (1 / 9 : ℝ) * r ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [hc3_hi]) hr4_pos.le
        _ ≤ (1 / 9 : ℝ) * r ^ 2 := by linarith only [hr4_le2]
    have h3 : (1 / 30 : ℝ) * r ^ 6 ≤ (1 / 30 : ℝ) * r ^ 2 := by linarith only [hr6_le2]
    linarith only [h1, h2, h3, hr2_pos]
  have hdisp_pos : 0 < 3 * fccDisp (r * u 0) (r * u 1) (r * u 2) := by
    have : 0 < (16 / 25 : ℝ) * r ^ 2 := by positivity
    linarith only [this, hdisp_lo]
  have hdisp_lt : 3 * fccDisp (r * u 0) (r * u 1) (r * u 2) < r ^ 2 := by
    have h1 : 3 * fccDisp (r * u 0) (r * u 1) (r * u 2) ≤
        (r ^ 2 - 2 * c3FCC u * r ^ 4) + (1 / 30 : ℝ) * r ^ 6 := by linarith only [htb_hi]
    have h2 : (1 / 12 : ℝ) * r ^ 4 ≤ 2 * c3FCC u * r ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith only [hc3_lo]) hr4_pos.le
    have h3 : (1 / 30 : ℝ) * r ^ 6 ≤ (1 / 30 : ℝ) * r ^ 4 := by linarith only [hr6_le4]
    linarith only [h1, h2, h3, hr4_pos]
  set ω := omegaFCCNorm (r * u 0) (r * u 1) (r * u 2)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hdisp_pos
  have hω_lt : ω < r :=
    calc ω = Real.sqrt (3 * fccDisp (r * u 0) (r * u 1) (r * u 2)) := rfl
      _ < Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt hdisp_pos.le hdisp_lt
      _ = r := Real.sqrt_sq hr0.le
  have hω_sq : ω ^ 2 = 3 * fccDisp (r * u 0) (r * u 1) (r * u 2) :=
    Real.sq_sqrt hdisp_pos.le
  have hω_lo : (4 / 5 : ℝ) * r ≤ ω := by
    apply Real.le_sqrt_of_sq_le
    rw [show ((4 / 5 : ℝ) * r) ^ 2 = (16 / 25 : ℝ) * r ^ 2 by ring]
    exact hdisp_lo
  have happrox_lo : (4 / 5 : ℝ) * r ≤ r - c3FCC u * r ^ 3 := by
    have hr3_le1 : r ^ 3 ≤ r := by nlinarith only [hr0, hr2_le1]
    have hc3_r3 : c3FCC u * r ^ 3 ≤ (1 / 18 : ℝ) * r :=
      calc c3FCC u * r ^ 3
          ≤ (1 / 18 : ℝ) * r ^ 3 := mul_le_mul_of_nonneg_right hc3_hi hr3_pos.le
        _ ≤ (1 / 18 : ℝ) * r := by linarith only [hr3_le1]
    linarith only [hc3_r3, hr0]
  have hsum_lo : r ≤ ω + (r - c3FCC u * r ^ 3) := by linarith only [hω_lo, happrox_lo, hr0]
  have hsq_diff : |ω ^ 2 - (r - c3FCC u * r ^ 3) ^ 2| ≤ (1 / 20 : ℝ) * r ^ 6 := by
    have hid : ω ^ 2 - (r - c3FCC u * r ^ 3) ^ 2 =
        (3 * fccDisp (r * u 0) (r * u 1) (r * u 2) - (r ^ 2 - 2 * c3FCC u * r ^ 4)) -
          c3FCC u ^ 2 * r ^ 6 := by
      rw [hω_sq]; ring
    have hc3_sq : c3FCC u ^ 2 ≤ (1 / 324 : ℝ) := by nlinarith only [hc3_lo, hc3_hi]
    have h0 : 0 ≤ c3FCC u ^ 2 * r ^ 6 := by positivity
    rw [hid]
    calc |(3 * fccDisp (r * u 0) (r * u 1) (r * u 2) - (r ^ 2 - 2 * c3FCC u * r ^ 4)) -
            c3FCC u ^ 2 * r ^ 6|
        ≤ |3 * fccDisp (r * u 0) (r * u 1) (r * u 2) - (r ^ 2 - 2 * c3FCC u * r ^ 4)| +
            |c3FCC u ^ 2 * r ^ 6| := abs_sub _ _
      _ ≤ (1 / 30 : ℝ) * r ^ 6 + c3FCC u ^ 2 * r ^ 6 := by
            rw [abs_of_nonneg h0]; linarith only [htb3]
      _ ≤ (1 / 20 : ℝ) * r ^ 6 := by
            have hr6_nn : 0 ≤ r ^ 6 := by positivity
            have hc3_r6 : c3FCC u ^ 2 * r ^ 6 ≤ (1 / 324 : ℝ) * r ^ 6 :=
              mul_le_mul_of_nonneg_right hc3_sq hr6_nn
            linarith only [hc3_r6, hr6_nn]
  have hprod_eq : |(r - ω) - c3FCC u * r ^ 3| * (ω + (r - c3FCC u * r ^ 3)) =
      |ω ^ 2 - (r - c3FCC u * r ^ 3) ^ 2| := by
    rw [show ω ^ 2 - (r - c3FCC u * r ^ 3) ^ 2 =
        -((r - ω) - c3FCC u * r ^ 3) * (ω + (r - c3FCC u * r ^ 3)) by ring,
      abs_mul, abs_neg, abs_of_nonneg (le_trans hr0.le hsum_lo)]
  have hlin_bd : |(r - ω) - c3FCC u * r ^ 3| * r ≤ (1 / 20 : ℝ) * r ^ 6 := by
    have hnn : 0 ≤ |(r - ω) - c3FCC u * r ^ 3| := abs_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hsum_lo hnn
    linarith only [hmul, hprod_eq, hsq_diff]
  have herr_num : |(r - ω) - c3FCC u * r ^ 3| ≤ (1 / 20 : ℝ) * r ^ 5 := by
    have hdiv := div_le_div_of_nonneg_right hlin_bd hr0.le
    rw [mul_div_cancel_right₀ _ hr0.ne'] at hdiv
    rw [show (1 / 20 : ℝ) * r ^ 6 / r = (1 / 20 : ℝ) * r ^ 5 by field_simp [hr0.ne']] at hdiv
    exact hdiv
  have herr_div : |(r - ω) / r ^ 3 - c3FCC u| ≤ (1 / 20 : ℝ) * r ^ 2 := by
    have heq : (r - ω) / r ^ 3 - c3FCC u = ((r - ω) - c3FCC u * r ^ 3) / r ^ 3 := by
      field_simp [hr0.ne']
    rw [heq, abs_div, abs_of_pos hr3_pos]
    have hdiv := div_le_div_of_nonneg_right herr_num hr3_pos.le
    rw [show (1 / 20 : ℝ) * r ^ 5 / r ^ 3 = (1 / 20 : ℝ) * r ^ 2 by field_simp [hr0.ne']] at hdiv
    exact hdiv
  exact ⟨hω_pos, hω_lt, herr_div⟩

private lemma omegaFCCNorm_dir_limit {u : Fin 3 → ℝ} (hu : dot3R u u = 1) :
    Tendsto (fun r : ℝ => (r - omegaFCCNorm (r * u 0) (r * u 1) (r * u 2)) / r ^ 3)
      (𝓝[>] 0) (𝓝 (c3FCC u)) := by
  let err : ℝ → ℝ := fun r => |(r - omegaFCCNorm (r * u 0) (r * u 1) (r * u 2)) / r ^ 3 - c3FCC u|
  have hlim_ub : Tendsto (fun r : ℝ => (1 / 20 : ℝ) * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun r : ℝ => (1 / 20 : ℝ) * r ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (((continuous_id.pow 2).const_mul (1 / 20 : ℝ)).tendsto 0)
    exact tendsto_nhdsWithin_of_tendsto_nhds hc
  have hlim_err : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlim_ub
    · exact Filter.Eventually.of_forall fun r => abs_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      exact (omegaFCCNorm_dir_O5 hu hr.1 hr.2.le).2.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [err, Real.norm_eq_abs] using hlim_err

/-- **Theorem 4 (`CRY-133`, `shape, not a result`, `a(t) > 0` and `T_0 > 0` put in):**
1. Exact adiabatic Bose-Einstein invariance `nBose(1/T1, (a0/a1)*omega0) = nBose(1/T0, omega0) <-> T1 = T0*(a0/a1)`.
2. Continuum Liouville spectral intensity invariance `uPlanck(1/(T0*(a0/a1)), (a0/a1)*omega0) = (a0/a1)^3 * uPlanck(1/T0, omega0)`,
   Stefan-Boltzmann `∫_0^∞ uPlanck(1/T) = rhoRadCMB T ~ a^{-4}`, and conserved comoving entropy
   `sRadCMB T * a^3 = const` with `rhoRadCMB T = (3/4) T sRadCMB T`.
3. Discrete `863`-mode `FCC12` thermal bath: `rhoFCC12CMB a T` equals the physical two-polarization
   mode energy sum divided by `a^3`, adiabatic expansion preserves every mode occupation `nBose`,
   and `rhoFCC12CMB a1 (T0 * (a0 / a1)) = (a0 / a1)^4 * rhoFCC12CMB a0 T0`.
4. Exact clean-crystal `FCC` `O(k^3)` anisotropic spectral distortion:
   - `c3FCC` values `1/24 < 5/96 < 1/18` (`[100]`, `[110]`, `[111]`) and general unit-vector bounds `[1/24, 1/18]`;
   - exact `[1,0,0]` formula `3 * fccDisp r 0 0 = 2 (1 - cos r) = 4 sin(r/2)^2`, `omegaFCCNorm r 0 0 = 2 sin(r/2)`,
     and strict UV softening `0 < omegaFCCNorm r 0 0 < r` (`0 < r < 2 * pi`);
   - exact `3 * fccQuart4` coefficients `-1/12, -5/48, -1/9`;
   - general `O(r^5)` bound `|(r - omegaFCCNorm(r*u))/r^3 - c3FCC u| <= (1/20) r^2` (`0 < r <= 1`),
     limit `-> c3FCC u` as `r -> 0+`, and strict UV Bose-Einstein excess `nBose beta |k| < nBose beta (omegaFCCNorm k)`. -/
theorem MicrowaveBackground_AdiabaticPlanck_FCC12Bath_And_O3Distortion :
    (∀ ω₀ T₀ a₀ a₁ T₁ : ℝ, 0 < ω₀ → 0 < T₀ → 0 < a₀ → 0 < a₁ → 0 < T₁ →
      (nBose (1 / T₁) ((a₀ / a₁) * ω₀) = nBose (1 / T₀) ω₀ ↔ T₁ = T₀ * (a₀ / a₁))) ∧
    ((∀ T₀ a₀ a₁ ω₀ : ℝ, 0 < T₀ → 0 < a₀ → 0 < a₁ →
        uPlanck (1 / (T₀ * (a₀ / a₁))) ((a₀ / a₁) * ω₀) =
          (a₀ / a₁) ^ 3 * uPlanck (1 / T₀) ω₀) ∧
      (∀ T : ℝ, 0 < T →
        (∫ ω in Set.Ioi (0 : ℝ), uPlanck (1 / T) ω) = rhoRadCMB T ∧
        rhoRadCMB T = (3 / 4 : ℝ) * T * sRadCMB T) ∧
      (∀ T₀ a₀ a₁ : ℝ, 0 < a₁ →
        rhoRadCMB (T₀ * (a₀ / a₁)) = (a₀ / a₁) ^ 4 * rhoRadCMB T₀ ∧
        sRadCMB (T₀ * (a₀ / a₁)) * a₁ ^ 3 = sRadCMB T₀ * a₀ ^ 3)) ∧
    ((∀ a T : ℝ, 0 < a → 0 < T →
        rhoFCC12CMB a T =
          (∑ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
            2 * meanModeE (1 / T) (omegaPhysFCC k a)) / a ^ 3) ∧
      (∀ T₀ a₀ a₁ : ℝ, 0 < T₀ → 0 < a₀ → 0 < a₁ →
        (∀ m : FCCBrillouin864, m ≠ (0, 0, 0) →
          nBose (1 / (T₀ * (a₀ / a₁))) (omegaPhysFCC m a₁) = nBose (1 / T₀) (omegaPhysFCC m a₀)) ∧
        rhoFCC12CMB a₁ (T₀ * (a₀ / a₁)) = (a₀ / a₁) ^ 4 * rhoFCC12CMB a₀ T₀)) ∧
    ((∀ kx ky kz : ℝ, omegaFCCNorm kx ky kz = omegaFCC kx ky kz) ∧
      ((c3FCC ![1, 0, 0] = 1 / 24 ∧
        c3FCC ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] = 5 / 96 ∧
        c3FCC ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] = 1 / 18 ∧
        (1 / 24 : ℝ) < 5 / 96 ∧ (5 / 96 : ℝ) < 1 / 18) ∧
       (∀ u : Fin 3 → ℝ, dot3R u u = 1 → 1 / 24 ≤ c3FCC u ∧ c3FCC u ≤ 1 / 18)) ∧
      (∀ r : ℝ,
        3 * fccDisp r 0 0 = 2 * (1 - Real.cos r) ∧
        3 * fccDisp r 0 0 = 4 * Real.sin (r / 2) ^ 2 ∧
        (0 ≤ r → r ≤ 2 * Real.pi → omegaFCCNorm r 0 0 = 2 * Real.sin (r / 2)) ∧
        (0 < r → r < 2 * Real.pi → 0 < omegaFCCNorm r 0 0 ∧ omegaFCCNorm r 0 0 < r)) ∧
      (∀ r : ℝ,
        3 * fccQuart4 r 0 0 = -(r ^ 4) / 12 ∧
        3 * fccQuart4 (r / Real.sqrt 2) (r / Real.sqrt 2) 0 = -(5 * r ^ 4) / 48 ∧
        3 * fccQuart4 (r / Real.sqrt 3) (r / Real.sqrt 3) (r / Real.sqrt 3) = -(r ^ 4) / 9) ∧
      (∀ u : Fin 3 → ℝ, dot3R u u = 1 →
        (∀ r : ℝ, 0 < r → r ≤ 1 →
          0 < omegaFCCNorm (r * u 0) (r * u 1) (r * u 2) ∧
          omegaFCCNorm (r * u 0) (r * u 1) (r * u 2) < r ∧
          |(r - omegaFCCNorm (r * u 0) (r * u 1) (r * u 2)) / r ^ 3 - c3FCC u| ≤ (1 / 20 : ℝ) * r ^ 2) ∧
        Tendsto (fun r : ℝ => (r - omegaFCCNorm (r * u 0) (r * u 1) (r * u 2)) / r ^ 3)
          (𝓝[>] 0) (𝓝 (c3FCC u))) ∧
      ((∀ β r : ℝ, 0 < β → 0 < r → r < 2 * Real.pi →
          nBose β r < nBose β (omegaFCCNorm r 0 0)) ∧
       (∀ β r : ℝ, ∀ u : Fin 3 → ℝ, 0 < β → 0 < r → r ≤ 1 → dot3R u u = 1 →
          nBose β r < nBose β (omegaFCCNorm (r * u 0) (r * u 1) (r * u 2))) ∧
       (∀ β kx ky kz : ℝ, 0 < β →
          0 < omegaFCCNorm kx ky kz →
          omegaFCCNorm kx ky kz < rNorm3 ![kx, ky, kz] →
          nBose β (rNorm3 ![kx, ky, kz]) < nBose β (omegaFCCNorm kx ky kz)))) := by
  refine ⟨fun _ _ _ _ _ h1 h2 h3 h4 h5 => adiabatic_bose_temp_iff h1 h2 h3 h4 h5,
    ⟨?_, ?_, ?_⟩, ⟨fun a T ha hT => rhoFCC12CMB_sum_eq ha hT, ?_⟩,
    ⟨fun _ _ _ => rfl, c3FCC_values_and_bounds, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩⟩
  · intro T₀ a₀ a₁ ω₀ hT₀ ha₀ ha₁
    unfold uPlanck
    have harg : (1 / (T₀ * (a₀ / a₁))) * ((a₀ / a₁) * ω₀) = (1 / T₀) * ω₀ := by
      field_simp [hT₀.ne', ha₀.ne', ha₁.ne']
    rw [harg]
    ring
  · intro T hT
    have hSB := (Planck_Spectrum_RayleighJeans_Wien_And_StefanBoltzmann.2 (1 / T) (one_div_pos.mpr hT)).2.2.2
    rw [one_div_one_div] at hSB
    refine ⟨hSB, ?_⟩
    unfold rhoRadCMB sRadCMB; ring
  · intro T₀ a₀ a₁ ha₁
    unfold rhoRadCMB sRadCMB
    refine ⟨by ring, ?_⟩
    field_simp [ha₁.ne']
  · intro T₀ a₀ a₁ hT₀ ha₀ ha₁
    have hFCC := FCC12_Discrete_Blackbody_Sum
    refine ⟨fun m hm => ?_, ?_⟩
    · have hω : 0 < omegaFCC_grid m := hFCC.2.2.1 m hm
      have hω₀ : 0 < omegaPhysFCC m a₀ := div_pos hω ha₀
      have heq : omegaPhysFCC m a₁ = (a₀ / a₁) * omegaPhysFCC m a₀ := by
        unfold omegaPhysFCC; field_simp [ha₀.ne', ha₁.ne']
      rw [heq]
      exact (adiabatic_bose_temp_iff hω₀ hT₀ ha₀ ha₁ (mul_pos hT₀ (div_pos ha₀ ha₁))).mpr rfl
    · unfold rhoFCC12CMB
      have harg : 1 / (a₁ * (T₀ * (a₀ / a₁))) = 1 / (a₀ * T₀) := by
        field_simp [hT₀.ne', ha₀.ne', ha₁.ne']
      rw [harg]
      field_simp [ha₀.ne', ha₁.ne']
  · intro r
    obtain ⟨h1, h2⟩ := fcc_100_trig r
    refine ⟨h1, h2, ?_, ?_⟩
    · intro hr0 hr2pi
      have hsin_nn : 0 ≤ Real.sin (r / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      unfold omegaFCCNorm
      rw [h2, show 4 * Real.sin (r / 2) ^ 2 = (2 * Real.sin (r / 2)) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    · intro hr0 hr2pi
      have hsin_nn : 0 ≤ Real.sin (r / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hsin_pos : 0 < Real.sin (r / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hom_eq : omegaFCCNorm r 0 0 = 2 * Real.sin (r / 2) := by
        unfold omegaFCCNorm
        rw [h2, show 4 * Real.sin (r / 2) ^ 2 = (2 * Real.sin (r / 2)) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      rw [hom_eq]
      exact ⟨by linarith, by have hlt := Real.sin_lt (show 0 < r / 2 by linarith); linarith⟩
  · intro r
    obtain ⟨_, _, _, hquart, _⟩ := CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2
    have hq := hquart r
    refine ⟨by linarith [hq.1], by linarith [hq.2.1], by linarith [hq.2.2]⟩
  · intro u hu
    exact ⟨fun r hr0 hr1 => omegaFCCNorm_dir_O5 hu hr0 hr1, omegaFCCNorm_dir_limit hu⟩
  · intro β r hβ hr0 hr2pi
    have hsin_nn : 0 ≤ Real.sin (r / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsin_pos : 0 < Real.sin (r / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 := (fcc_100_trig r).2
    have hom_eq : omegaFCCNorm r 0 0 = 2 * Real.sin (r / 2) := by
      unfold omegaFCCNorm
      rw [h2, show 4 * Real.sin (r / 2) ^ 2 = (2 * Real.sin (r / 2)) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    have hom_pos : 0 < omegaFCCNorm r 0 0 := by rw [hom_eq]; linarith
    have hom_lt : omegaFCCNorm r 0 0 < r := by
      rw [hom_eq]; have := Real.sin_lt (show 0 < r / 2 by linarith); linarith
    exact nBose_strictAnti hβ hom_pos hom_lt
  · intro β r u hβ hr0 hr1 hu
    obtain ⟨hpos, hlt, _⟩ := omegaFCCNorm_dir_O5 hu hr0 hr1
    exact nBose_strictAnti hβ hpos hlt
  · intro β kx ky kz hβ hpos hlt
    exact nBose_strictAnti hβ hpos hlt


/-! ## §5 Combined Clean-Crystal Headline Theorem (`CRY-079`, `CRY-136`, `CRY-081`, `CRY-133`) -/

/-- **Combined Headline Cosmology Theorem (`CRY-079`, `CRY-136`, `CRY-081`, `CRY-133`, `shape, not a result`):**
Unifies all four open cosmology summits directly in one clean-crystal statement (with `a(t) > 0`,
`G`, `P = w rho`, and `3+1` isotropy explicitly put in):
1. **Friedmann (`CRY-079`):** Closed-torus `FCC12` (`864` sites) zero flux `sum_x lapFCC phi x = 0`;
   FLRW Einstein tensor `G_00 = 3 (a'/a)^2`, `G_11 = -(2 a a'' + a'^2)`, off-diagonal `0`, and
   `G = (8 pi G) * T_FLRW4` iff both Friedmann equations hold (see Theorem 1 for `G_22, G_33`,
   Ricci/Koszul/Christoffel formulas, and `HasDerivAt` metric/Christoffel derivatives); `HasDerivAt`
   fluid continuity equivalence `d(rho a^3)/dt = -P d(a^3)/dt` (by differentiating the first
   Friedmann equation; see Theorem 1 for the intermediate `rho' + 3 (a'/a) (rho + P) = 0`
   equivalence); and the first Friedmann identity `(a'/a)^2 = (8 pi G / 3) rho` for `a_rad`,
   `a_dust`, and `a_dS` (see Theorem 1 for their `HasDerivAt`, 2nd Friedmann equation, constant-`w`
   scaling, `k = +1` turnaround, and `4 x 4` Einstein-tensor verification);
2. **Hubble's law (`CRY-136`):** `FCC12` comoving separation `dPhys (a t) (r_FCC x y)` obeying
   `d/dt dPhys = vPhys = H * dPhys`, `xPhys` Copernican shift invariance across all observer pairs
   `x1, x2 : Fin 3 -> R`, and deceleration parameter `decelParam = (1 + 3 w)/2` (see Theorem 2 for
   `r_FCC` positivity/definiteness, `rNorm3` observer separation, Hubble sphere
   `1 < vPhys <-> 1/H < dPhys`, `q` values `1, 1/2, -1`, and `0 < a'' <-> w < -1/3`);
3. **Cosmological redshift (`CRY-081`):** Along constant conformal-time difference
   `etaFLRW a t0 (tObs s) - etaFLRW a t0 s = chi0`, `HasDerivAt tObs tObs' te` forces scalar
   `tObs' = a(tObs te)/a te = 1 + zCosmo`, Hubble-redshift slope `hubbleRate (a te) a'` (scalar
   `a'`), and `FCC12` nonzero-mode redshift with `a^{-4}` single-mode energy density scaling (see
   Theorem 3 for `etaFLRW` FTC derivative/monotonicity, the multiplicative redshift cocycle, and
   strict redshift `0 < zCosmo <-> a_e < a_o`);
4. **Microwave background (`CRY-133`):** Exact adiabatic Bose-Einstein invariance `T1 = T0 (a0/a1)`,
   `rhoRadCMB ~ (a0/a1)^4` and `863`-mode `FCC12` bath `rhoFCC12CMB ~ (a0/a1)^4`, exact `c3FCC`
   values `1/24`, `5/96`, `1/18`, `r -> 0+` directional limit `c3FCC u`, and `[1,0,0]` UV
   Bose-Einstein excess `nBose beta r < nBose beta (omegaFCCNorm r 0 0)` (see Theorem 4 for
   `uPlanck` Liouville scaling, Stefan-Boltzmann integral, `sRadCMB` comoving entropy conservation,
   `c3FCC` `<` ordering and `[1/24, 1/18]` bounds, `fcc_100_trig` / `fccQuart4` identities,
   `O(r^5)` error bound, and general-direction UV excess). -/
theorem DiscreteCosmology_FCC12Friedmann_Hubble_FLRWRedshift_And_AdiabaticCMB :
    ((Fintype.card FCC12 = 864 ∧ ∀ φ : FCC12 → ℝ, ∑ x : FCC12, lapFCC φ x = 0) ∧
      (∀ (G a a' a'' rho P : ℝ), a ≠ 0 →
        let gam := gammaFLRW4 a a'
        let dgam := dgammaFLRW4 a a' a''
        let Rmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (ricciTensorFLRW4 gam dgam)
        let Rscal := ricciScalarFLRW4 (gFLRW4Inv a) Rmat
        let Gmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (einsteinTensorFLRW4 (gFLRW4 a) Rmat Rscal)
        Gmat 0 0 = 3 * (a' / a) ^ 2 ∧
        Gmat 1 1 = -(2 * a * a'' + a' ^ 2) ∧
        (∀ mu nu : Fin 4, mu ≠ nu → Gmat mu nu = 0) ∧
        (Gmat = (8 * Real.pi * G) • T_FLRW4 a rho P ↔
          (a' / a) ^ 2 = (8 * Real.pi * G / 3) * rho ∧
          a'' / a = -(4 * Real.pi * G / 3) * (rho + 3 * P))) ∧
      (∀ (G t : ℝ) (a a' a'' rho rho' P : ℝ → ℝ),
        0 < a t → a' t ≠ 0 →
        HasDerivAt a (a' t) t → HasDerivAt a' (a'' t) t → HasDerivAt rho (rho' t) t →
        (∀ s : ℝ, (a' s / a s) ^ 2 = (8 * Real.pi * G / 3) * rho s) →
        (a'' t / a t = -(4 * Real.pi * G / 3) * (rho t + 3 * P t) ↔
          HasDerivAt (fun s => rho s * a s ^ 3) (-P t * (3 * a t ^ 2 * a' t)) t)) ∧
      (∀ t0 t a0 H0 G : ℝ, 0 < t0 → 0 < t → 0 < a0 → 0 < G →
        (a_rad' t0 t / a_rad t0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_radSol G t ∧
        (a_dust' t0 t / a_dust t0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_dustSol G t ∧
        (a_dS' a0 H0 t / a_dS a0 H0 t) ^ 2 = (8 * Real.pi * G / 3) * rho_dSSol G H0)) ∧
    ((∀ (a : ℝ → ℝ) (t a' : ℝ) (x y : FCC12),
        0 < a t → HasDerivAt a a' t →
        HasDerivAt (fun s => dPhys (a s) (r_FCC x y)) (vPhys a' (r_FCC x y)) t ∧
        vPhys a' (r_FCC x y) = hubbleRate (a t) a' * dPhys (a t) (r_FCC x y)) ∧
      (∀ (a : ℝ → ℝ) (t a' : ℝ) (x1 x2 : Fin 3 → ℝ),
        0 < a t → HasDerivAt a a' t →
        ∀ i : Fin 3,
          HasDerivAt (fun s => xPhys (a s) x2 i - xPhys (a s) x1 i)
            (hubbleRate (a t) a' * (xPhys (a t) x2 i - xPhys (a t) x1 i)) t) ∧
      (∀ G a a' a'' rho w : ℝ,
        0 < a → a' ≠ 0 → 0 < G →
        (a' / a) ^ 2 = (8 * Real.pi * G / 3) * rho →
        a'' / a = -(4 * Real.pi * G / 3) * (rho + 3 * (w * rho)) →
        decelParam a a' a'' = (1 + 3 * w) / 2)) ∧
    ((∀ (a tObs : ℝ → ℝ) (t0 te tObs' chi0 : ℝ),
        Continuous a → (∀ t : ℝ, 0 < a t) →
        HasDerivAt tObs tObs' te →
        (∀ s : ℝ, etaFLRW a t0 (tObs s) - etaFLRW a t0 s = chi0) →
        tObs' = a (tObs te) / a te ∧
        tObs' = 1 + zCosmo (a te) (a (tObs te))) ∧
      (∀ (a : ℝ → ℝ) (te a' : ℝ),
        0 < a te → HasDerivAt a a' te →
        HasDerivAt (fun t => zCosmo (a te) (a t)) (hubbleRate (a te) a') te) ∧
      (∀ m : FCCBrillouin864, m ≠ (0, 0, 0) → ∀ a_e a_o : ℝ, 0 < a_e → 0 < a_o →
        omegaPhysFCC m a_e / omegaPhysFCC m a_o = 1 + zCosmo a_e a_o ∧
        omegaPhysFCC m a_e / a_e ^ 3 = omegaFCC_grid m / a_e ^ 4)) ∧
    ((∀ ω₀ T₀ a₀ a₁ T₁ : ℝ, 0 < ω₀ → 0 < T₀ → 0 < a₀ → 0 < a₁ → 0 < T₁ →
        (nBose (1 / T₁) ((a₀ / a₁) * ω₀) = nBose (1 / T₀) ω₀ ↔ T₁ = T₀ * (a₀ / a₁))) ∧
      (∀ T₀ a₀ a₁ : ℝ, 0 < T₀ → 0 < a₀ → 0 < a₁ →
        rhoRadCMB (T₀ * (a₀ / a₁)) = (a₀ / a₁) ^ 4 * rhoRadCMB T₀ ∧
        rhoFCC12CMB a₁ (T₀ * (a₀ / a₁)) = (a₀ / a₁) ^ 4 * rhoFCC12CMB a₀ T₀) ∧
      (c3FCC ![1, 0, 0] = 1 / 24 ∧
       c3FCC ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] = 5 / 96 ∧
       c3FCC ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] = 1 / 18) ∧
      (∀ u : Fin 3 → ℝ, dot3R u u = 1 →
        Tendsto (fun r : ℝ => (r - omegaFCCNorm (r * u 0) (r * u 1) (r * u 2)) / r ^ 3)
          (𝓝[>] 0) (𝓝 (c3FCC u))) ∧
      (∀ β r : ℝ, 0 < β → 0 < r → r < 2 * Real.pi →
        nBose β r < nBose β (omegaFCCNorm r 0 0))) := by
  obtain ⟨h1_flux, _, h1_einst_iff, h1_cont, _, _, h1_sols, _, _⟩ :=
    Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions
  obtain ⟨_, _, h2_fcc, h2_cop, _, h2_decel, _, _⟩ :=
    HubblesLaw_FCC12Comoving_CopernicanInvariance_And_Deceleration
  obtain ⟨_, h3_null, ⟨_, _, h3_hubble⟩, h3_fcc⟩ :=
    CosmologicalRedshift_FLRWNullGeodesic_Cocycle_And_FCC12Modes
  obtain ⟨h4_adiab, ⟨_, _, h4_rho_rad⟩, ⟨_, h4_fcc_bath⟩, _,
      ⟨⟨hc3_100, hc3_110, hc3_111, _, _⟩, _⟩, _, _, h4_dir, h4_excess_100, _, _⟩ :=
    MicrowaveBackground_AdiabaticPlanck_FCC12Bath_And_O3Distortion
  refine ⟨⟨h1_flux, fun G a a' a'' rho P ha0 => ?_,
      fun G t a a' a'' rho rho' P ha0 ha'0 ha ha' hrho hF1 => ?_,
      fun t0 t a0 H0 G ht0 ht ha0 hG => ?_⟩,
    ⟨h2_fcc, fun a t a' x1 x2 ha0 ha => (h2_cop a t a' x1 x2 ha0 ha).1, h2_decel⟩,
    ⟨h3_null, h3_hubble, fun m hm a_e a_o hae hao => ?_⟩,
    ⟨h4_adiab, fun T₀ a₀ a₁ hT₀ ha₀ ha₁ => ?_, ⟨hc3_100, hc3_110, hc3_111⟩,
      fun u hu => (h4_dir u hu).2, h4_excess_100⟩⟩
  · have hc := flrw_ricci_einstein_components (a := a) (a' := a') (a'' := a'') ha0
    exact ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1.1, hc.2.2.2.2.2.2, h1_einst_iff G a a' a'' rho P ha0⟩
  · have hco := h1_cont G t a a' a'' rho rho' P ha0 ha'0 ha ha' hrho hF1
    exact hco.1.trans hco.2
  · have hs := h1_sols t0 t a0 H0 G ht0 ht ha0 hG
    exact ⟨hs.1.2.2.2.2.1, hs.2.1.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
  · have hm := h3_fcc m hm a_e a_o hae hao
    exact ⟨hm.2.2.1, hm.2.2.2.2⟩
  · exact ⟨(h4_rho_rad T₀ a₀ a₁ ha₁).1, (h4_fcc_bath T₀ a₀ a₁ hT₀ ha₀ ha₁).2⟩

#print axioms Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions
#print axioms HubblesLaw_FCC12Comoving_CopernicanInvariance_And_Deceleration
#print axioms CosmologicalRedshift_FLRWNullGeodesic_Cocycle_And_FCC12Modes
#print axioms MicrowaveBackground_AdiabaticPlanck_FCC12Bath_And_O3Distortion

end Reached.DiscreteCosmology

#print axioms Reached.DiscreteCosmology.DiscreteCosmology_FCC12Friedmann_Hubble_FLRWRedshift_And_AdiabaticCMB
