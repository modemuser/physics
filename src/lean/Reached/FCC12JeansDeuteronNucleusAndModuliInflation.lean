import Mathlib
import Physics.SpaceTime.Core
import Reached.CoulombAndPeierls
import Reached.QuantumMotionAndTunnelling
import Reached.Photon
import Reached.PlancksLaw
import Reached.NewtonAndRedshift
import Reached.DiscreteCosmology
import Reached.StrongForce
import Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking

/-!
# Clean-lattice `FCC12` Jeans Structure Formation (`CRY-139`), `FCC12` Yukawa Deuteron & Nuclear Saturation/Fission (`CRY-158`), and Moduli Inflation

**Records:** CRY-139, CRY-141, CRY-158, CRY-491
**Shows:**
- **`StructureFormation_FCC12JeansInstability_And_DustFLRWClumping_CRY139` (`CRY-139`):**
- Exact discrete Laplacian eigenvalues `(1 / 4) * lapFCC_C (fccMode k) x = -(omegaFCC_grid k ^ 2) * fccMode k x` across all `864` sites of `FCC12` and all `864` modes of `FCCBrillouin864` (plus continuous wavevector `fccModeZ3` on `Z^3` with exact spectrum `-(omegaFCC k)^2 in [-4, 0]`).
- Exact zero-mean Poisson conservation (`sum_x lapFCC delta x = 0`), modewise Poisson equation, exact `green0FCC` Fourier inversion (`omegaFCC_grid k ^ 2 * sum_x G_0(x) * star(fccMode k x) = 3`), and real-space `green0FCC` convolution Poisson identity `(1 / 4) * lapFCC Phi_grav = 4 * pi * G * rho_0 * a^2 * delta`.
- Static Jeans dispersion ODE (`HasDerivAt` hyperbolic collapse `cosh(gamma t) -> +infty` vs acoustic oscillation `cos(Omega t)` bounded by `1`, verified as exact ODE solutions alongside the `FCC12` Poisson identity) and exact `863`-mode partition at `k_J = 4/5` into `18` collapsing modes vs `845` acoustic modes via.
- Expanding flat dust-FLRW Euler-Cauchy ODE (`delta'' + (4/(3 t)) delta' + ((alpha - 2/3)/t^2) delta = 0`, posited directly with constant `alpha`, corresponding to `c_s^2 proportional to a^{-1}`): `HasDerivAt` power-law clumping `t ^ p_+(alpha) -> +infty` (`p_+(0) = 2/3`), `HasDerivAt` damped acoustic oscillations.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/FCC12JeansDeuteronNucleusAndModuliInflation] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/FCC12JeansDeuteronNucleusAndModuliInflation, Reached/Quantum Completion And Moduli Inflation] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/ClassicGRKerrRNBirkhoffAndPlanckLocking, Reached/FCC12JeansDeuteronNucleusAndModuliInflation] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
**Rests on:** none (mathematics only)
-/

namespace Reached.FCC12JeansDeuteronNucleusAndModuliInflation

open Matrix BigOperators Filter Topology MeasureTheory Set intervalIntegral
open scoped Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.Core
open Reached.DiscreteMaxwellFCC
open Reached.CoulombAndPeierls
open Reached.QuantumMotionAndTunnelling
open Reached.Photon
open Reached.PlancksLaw
open Reached.NewtonAndRedshift
open Reached.DiscreteCosmology
open Reached.StrongForce

/-! ## §0. Shared Algebraic & Radical Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma sqrt3_bounds : (173 / 100 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (174 / 100 : ℝ) := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

private lemma fcc_sum_addRight_local {R : Type*} [AddCommMonoid R] (s : FCC12) (f : FCC12 → R) :
    (∑ x : FCC12, f (x + s)) = ∑ x : FCC12, f x :=
  Fintype.sum_equiv (Equiv.addRight s) (fun x => f (x + s)) f (fun _ => rfl)

private lemma fccOpp12_invol_local (e : Fin 12) : fccOpp12 (fccOpp12 e) = e := by
  fin_cases e <;> rfl

private lemma fccShiftVec_neg_opp_local (e : Fin 12) :
    fccShiftVec (fccOpp12 e) = -fccShiftVec e := by
  ext i
  fin_cases e <;> fin_cases i <;> decide


/-! ## §1. Structure Formation (`CRY-139`): `864`-Site `FCC12` Jeans Instability, `green0FCC` Inversion, & Dust-FLRW Power-Law Clumping -/

/-- Map an `864`-point `FCCBrillouin864` index `Fin 12 × Fin 12 × Fin 6` into `Grid12 = Fin 3 → ZMod 12`. -/
def bzToGrid12 (k : FCCBrillouin864) : Grid12 :=
  ![((k.1.val : ℕ) : ZMod 12), ((k.2.1.val : ℕ) : ZMod 12), ((k.2.2.val : ℕ) : ZMod 12)]

/-- Discrete `FCC12` plane wave `exp(i * 2π (k · x) / 12)` on `864`-site `FCC12` (`blochFCC`). -/
noncomputable def fccMode (k : FCCBrillouin864) (x : FCC12) : ℂ :=
  blochFCC (bzToGrid12 k) x

/-- Continuous-wavevector `FCC` plane wave `exp(i * (k · x))` on `ℤ × ℤ × ℤ`. -/
noncomputable def fccModeZ3 (k : Fin 3 → ℝ) (x : ℤ × ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * ((k 0 * (x.1 : ℝ) + k 1 * (x.2.1 : ℝ) + k 2 * (x.2.2 : ℝ) : ℝ) : ℂ))

/-- Complex extension of `CoulombAndPeierls.lapFCC` on `FCC12 → ℂ`. -/
def lapFCC_C (φ : FCC12 → ℂ) (x : FCC12) : ℂ :=
  divFCC (d0FCC φ) x

/-- Discrete `12`-neighbor Laplacian on `ℤ × ℤ × ℤ → ℂ` using `fccShiftsZ`. -/
def lapFCC_Z3 (φ : ℤ × ℤ × ℤ → ℂ) (x : ℤ × ℤ × ℤ) : ℂ :=
  ∑ e : Fin 12, (φ (x.1 + fccShiftsZ e 0, x.2.1 + fccShiftsZ e 1, x.2.2 + fccShiftsZ e 2) - φ x)

/-- Real-space `green0FCC` Newtonian gravitational potential `Φ_grav` on `FCC12` for zero-mean `δ`. -/
noncomputable def Phi_grav_FCC (G ρ₀ a : ℝ) (δ : FCC12 → ℝ) (x : FCC12) : ℝ :=
  -(4 * Real.pi * G * ρ₀ * a ^ 2 / 3) * ∑ y : FCC12, green0FCC (x - y) * δ y

/-- Collapsing static Jeans mode amplitude `cosh(γ t)`. -/
noncomputable def deltaStaticGrow (γ t : ℝ) : ℝ :=
  Real.cosh (γ * t)

/-- Acoustic oscillating static Jeans mode amplitude `cos(Ω t)`. -/
noncomputable def deltaStaticOsc (Ω t : ℝ) : ℝ :=
  Real.cos (Ω * t)

/-- Exact `Z[√3]` integer encoding `(A, B)` of `4 * ω_FCC(k)^2 = A + B √3` on `FCCBrillouin864`. -/
def cos12TwoZSqrt3 (m : ℕ) : ℤ × ℤ :=
  match m % 12 with
  | 0 => (2, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (0, 0) | 4 => (-1, 0) | 5 => (0, -1)
  | 6 => (-2, 0) | 7 => (0, -1) | 8 => (-1, 0) | 9 => (0, 0) | 10 => (1, 0) | _ => (0, 1)

def mulZSqrt3 (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 + 3 * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Exact `(A, B)` with `4 * ω_FCC(k)^2 = A + B * √3`. -/
def fccOmegaSq4Pair (k : FCCBrillouin864) : ℤ × ℤ :=
  let c1 := cos12TwoZSqrt3 k.1.val
  let c2 := cos12TwoZSqrt3 k.2.1.val
  let c3 := cos12TwoZSqrt3 k.2.2.val
  let p12 := mulZSqrt3 c1 c2
  let p13 := mulZSqrt3 c1 c3
  let p23 := mulZSqrt3 c2 c3
  (12 - (p12.1 + p13.1 + p23.1), -(p12.2 + p13.2 + p23.2))

/-- Decidable `Z[√3]` threshold test for `ω_FCC(k)^2 < 16/25` (`k_J = 4/5`) on `FCCBrillouin864`. -/
def fccModeCollapses (k : FCCBrillouin864) : Bool :=
  let p := fccOmegaSq4Pair k
  let hi := 100 * p.1 + (if 0 ≤ p.2 then 174 * p.2 else 173 * p.2)
  decide (hi < 256)

/-- Exact growing dust-FLRW Jeans exponent `p_+(α) = (-1/3 + √(1/9 + 4 (2/3 - α))) / 2`. -/
noncomputable def pPlusFLRW (α : ℝ) : ℝ :=
  (-1 / 3 + Real.sqrt (1 / 9 + 4 * (2 / 3 - α))) / 2

/-- Growing power-law dust-FLRW Jeans solution `t ^ p_+(α)`. -/
noncomputable def deltaDustGrow (α t : ℝ) : ℝ :=
  t ^ pPlusFLRW α

/-- Damped acoustic dust-FLRW Jeans solution `t^(-1/6) cos(√(α - 25/36) ln t)`. -/
noncomputable def deltaDustOsc (α t : ℝ) : ℝ :=
  t ^ (-(1 / 6 : ℝ)) * Real.cos (Real.sqrt (α - 25 / 36) * Real.log t)

private lemma fccShiftsZ_val_local :
    (fccShiftsZ 0 0 = 1 ∧ fccShiftsZ 0 1 = 1 ∧ fccShiftsZ 0 2 = 0) ∧
    (fccShiftsZ 1 0 = 1 ∧ fccShiftsZ 1 1 = -1 ∧ fccShiftsZ 1 2 = 0) ∧
    (fccShiftsZ 2 0 = 1 ∧ fccShiftsZ 2 1 = 0 ∧ fccShiftsZ 2 2 = 1) ∧
    (fccShiftsZ 3 0 = 1 ∧ fccShiftsZ 3 1 = 0 ∧ fccShiftsZ 3 2 = -1) ∧
    (fccShiftsZ 4 0 = 0 ∧ fccShiftsZ 4 1 = 1 ∧ fccShiftsZ 4 2 = 1) ∧
    (fccShiftsZ 5 0 = 0 ∧ fccShiftsZ 5 1 = 1 ∧ fccShiftsZ 5 2 = -1) ∧
    (fccShiftsZ 6 0 = -1 ∧ fccShiftsZ 6 1 = -1 ∧ fccShiftsZ 6 2 = 0) ∧
    (fccShiftsZ 7 0 = -1 ∧ fccShiftsZ 7 1 = 1 ∧ fccShiftsZ 7 2 = 0) ∧
    (fccShiftsZ 8 0 = -1 ∧ fccShiftsZ 8 1 = 0 ∧ fccShiftsZ 8 2 = -1) ∧
    (fccShiftsZ 9 0 = -1 ∧ fccShiftsZ 9 1 = 0 ∧ fccShiftsZ 9 2 = 1) ∧
    (fccShiftsZ 10 0 = 0 ∧ fccShiftsZ 10 1 = -1 ∧ fccShiftsZ 10 2 = -1) ∧
    (fccShiftsZ 11 0 = 0 ∧ fccShiftsZ 11 1 = -1 ∧ fccShiftsZ 11 2 = 1) := by
  decide

private lemma omegaFCC_sq_eq (kx ky kz : ℝ) :
    omegaFCC kx ky kz ^ 2 = 3 * fccDisp kx ky kz := by
  have hcf := CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1 kx ky kz
  have hprod : ∀ a b : ℝ, Real.cos a * Real.cos b ≤ 1 := fun a b => by
    have ha := abs_le.mp (Real.abs_cos_le_one a)
    have hb := abs_le.mp (Real.abs_cos_le_one b)
    nlinarith
  have hnn : 0 ≤ 3 * fccDisp kx ky kz := by
    rw [hcf]
    linarith [hprod kx ky, hprod kx kz, hprod ky kz]
  unfold omegaFCC
  exact Real.sq_sqrt hnn

private lemma omegaFCC_sq_bounds (kx ky kz : ℝ) :
    0 ≤ omegaFCC kx ky kz ^ 2 ∧ omegaFCC kx ky kz ^ 2 ≤ 4 := by
  have hcf := CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1 kx ky kz
  rw [omegaFCC_sq_eq, hcf]
  have ha := abs_le.mp (Real.abs_cos_le_one kx)
  have hb := abs_le.mp (Real.abs_cos_le_one ky)
  have hc := abs_le.mp (Real.abs_cos_le_one kz)
  have hsum_ub : Real.cos kx * Real.cos ky + Real.cos kx * Real.cos kz + Real.cos ky * Real.cos kz ≤ 3 := by
    nlinarith
  have hsum_lb : -1 ≤ Real.cos kx * Real.cos ky + Real.cos kx * Real.cos kz + Real.cos ky * Real.cos kz := by
    have h1 : 0 ≤ (1 + Real.cos kx) * (1 + Real.cos ky) * (1 + Real.cos kz) := by
      have : 0 ≤ 1 + Real.cos kx := by linarith [ha.1]
      have : 0 ≤ 1 + Real.cos ky := by linarith [hb.1]
      have : 0 ≤ 1 + Real.cos kz := by linarith [hc.1]
      positivity
    have h2 : 0 ≤ (1 - Real.cos kx) * (1 - Real.cos ky) * (1 - Real.cos kz) := by
      have : 0 ≤ 1 - Real.cos kx := by linarith [ha.2]
      have : 0 ≤ 1 - Real.cos ky := by linarith [hb.2]
      have : 0 ≤ 1 - Real.cos kz := by linarith [hc.2]
      positivity
    linarith [show (1 + Real.cos kx) * (1 + Real.cos ky) * (1 + Real.cos kz) +
      (1 - Real.cos kx) * (1 - Real.cos ky) * (1 - Real.cos kz) =
      2 * (1 + Real.cos kx * Real.cos ky + Real.cos kx * Real.cos kz + Real.cos ky * Real.cos kz) by ring]
  exact ⟨by linarith, by linarith⟩

private lemma bzToGrid12_val (k : FCCBrillouin864) :
    ((bzToGrid12 k 0).val : ℝ) = (k.1.val : ℝ) ∧
    ((bzToGrid12 k 1).val : ℝ) = (k.2.1.val : ℝ) ∧
    ((bzToGrid12 k 2).val : ℝ) = (k.2.2.val : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [bzToGrid12, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ZMod.val_natCast]
  · rw [Nat.mod_eq_of_lt k.1.isLt]
  · rw [Nat.mod_eq_of_lt k.2.1.isLt]
  · rw [Nat.mod_eq_of_lt (lt_trans k.2.2.isLt (by norm_num))]

private lemma fccMode_exp_formula (k : FCCBrillouin864) (x : FCC12) :
    fccMode k x = Complex.exp (Complex.I * ((2 * Real.pi *
      ((k.1.val : ℝ) * ((x.1 0).val : ℝ) + (k.2.1.val : ℝ) * ((x.1 1).val : ℝ) +
       (k.2.2.val : ℝ) * ((x.1 2).val : ℝ)) / 12 : ℝ) : ℂ)) := by
  let z : ℤ := (k.1.val : ℤ) * ((x.1 0).val : ℤ) +
    (k.2.1.val : ℤ) * ((x.1 1).val : ℤ) + (k.2.2.val : ℤ) * ((x.1 2).val : ℤ)
  have hcast : bzToGrid12 k 0 * x.1 0 + bzToGrid12 k 1 * x.1 1 + bzToGrid12 k 2 * x.1 2 = (z : ZMod 12) := by
    dsimp only [z, bzToGrid12]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have hval : ((bzToGrid12 k 0 * x.1 0 + bzToGrid12 k 1 * x.1 1 + bzToGrid12 k 2 * x.1 2).val : ℝ) +
      12 * (((z / 12 : ℤ) : ℝ)) = (z : ℝ) := by
    have hz_eq : ((z : ZMod 12).val : ℤ) + 12 * (z / 12) = z := by
      have hr_nn : 0 ≤ z % 12 := Int.emod_nonneg z (by decide)
      have hr_lt : (z % 12).toNat < 12 := by omega
      have h12 : ((12 : ℤ) : ZMod 12) = 0 := by decide
      have hcast_r : (z : ZMod 12) = ((z % 12).toNat : ZMod 12) := by
        calc (z : ZMod 12)
            = ((z % 12 + 12 * (z / 12) : ℤ) : ZMod 12) := by
                rw [Int.emod_add_mul_ediv]
          _ = (((z % 12).toNat : ℤ) : ZMod 12) + ((12 : ℤ) : ZMod 12) * ((z / 12 : ℤ) : ZMod 12) := by
                rw [Int.toNat_of_nonneg hr_nn]; push_cast; rfl
          _ = ((z % 12).toNat : ZMod 12) := by
                rw [h12, zero_mul, add_zero, Int.cast_natCast]
      have hv : ((z : ZMod 12).val : ℤ) = z % 12 := by
        rw [hcast_r, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
        exact Int.toNat_of_nonneg hr_nn
      rw [hv]
      exact Int.emod_add_mul_ediv z 12
    rw [hcast]
    exact_mod_cast hz_eq
  have hq : Complex.exp (((z / 12 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I (z / 12)
  unfold fccMode blochFCC phase12
  calc Complex.exp (((2 * Real.pi * ((bzToGrid12 k 0 * x.1 0 + bzToGrid12 k 1 * x.1 1 +
          bzToGrid12 k 2 * x.1 2).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((2 * Real.pi * ((bzToGrid12 k 0 * x.1 0 + bzToGrid12 k 1 * x.1 1 +
          bzToGrid12 k 2 * x.1 2).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((z / 12 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
            rw [hq, mul_one]
    _ = Complex.exp ((((2 * Real.pi * ((bzToGrid12 k 0 * x.1 0 + bzToGrid12 k 1 * x.1 1 +
          bzToGrid12 k 2 * x.1 2).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) +
          (((z / 12 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) := (Complex.exp_add _ _).symm
    _ = Complex.exp (Complex.I * ((2 * Real.pi * ((k.1.val : ℝ) * ((x.1 0).val : ℝ) +
          (k.2.1.val : ℝ) * ((x.1 1).val : ℝ) + (k.2.2.val : ℝ) * ((x.1 2).val : ℝ)) / 12 : ℝ) : ℂ)) := by
          congr 1
          have hc : ((bzToGrid12 k 0 * x.1 0 + bzToGrid12 k 1 * x.1 1 +
              bzToGrid12 k 2 * x.1 2).val : ℂ) + 12 * ((z / 12 : ℤ) : ℂ) = (z : ℂ) := by
            exact_mod_cast hval
          have hz : (z : ℂ) = ((k.1.val : ℝ) : ℂ) * ((x.1 0).val : ℂ) +
              ((k.2.1.val : ℝ) : ℂ) * ((x.1 1).val : ℂ) + ((k.2.2.val : ℝ) : ℂ) * ((x.1 2).val : ℂ) := by
            dsimp only [z]; push_cast; ring
          push_cast
          linear_combination ((2 * (Real.pi : ℂ) * Complex.I) / 12) * (hc.trans hz)

private lemma lapFCC_C_real (φ : FCC12 → ℝ) (x : FCC12) :
    (lapFCC φ x : ℂ) = lapFCC_C (fun y => (φ y : ℂ)) x := by
  unfold lapFCC lapFCC_C divFCC d0FCC
  push_cast
  rfl

private lemma lapFCC_C_of_re_im (φ : FCC12 → ℂ) (x : FCC12) :
    (lapFCC (fun y => (φ y).re) x : ℂ) + Complex.I * (lapFCC (fun y => (φ y).im) x : ℂ) =
      lapFCC_C φ x := by
  unfold lapFCC lapFCC_C divFCC d0FCC
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

private lemma fccMode_lap_eigen (k : FCCBrillouin864) (x : FCC12) :
    (1 / 4 : ℂ) * lapFCC_C (fccMode k) x = -((omegaFCC_grid k ^ 2 : ℝ) : ℂ) * fccMode k x ∧
    (1 / 4 : ℝ) * lapFCC (fun y => (fccMode k y).re) x = -(omegaFCC_grid k ^ 2) * (fccMode k x).re ∧
    (1 / 4 : ℝ) * lapFCC (fun y => (fccMode k y).im) x = -(omegaFCC_grid k ^ 2) * (fccMode k x).im := by
  have hbl := (CleanCrystal_GalileoInertia_FreeLatticeMomentum_OnZ12_And_FCC12.2.2 0 (bzToGrid12 k)).2.2.2.2 x
  have hU0 : ∀ (y : FCC12) (e : Fin 12), Reached.PathIntegralAndAharonovBohm.U_flat 0 y e = 1 := by
    intro y e; simp [Reached.PathIntegralAndAharonovBohm.U_flat]
  have hcov_eq : Reached.PathIntegralAndAharonovBohm.covHop
      (Reached.PathIntegralAndAharonovBohm.U_flat 0) (blochFCC (bzToGrid12 k)) x =
      ∑ e : Fin 12, fccMode k (x + fccShiftVec e) := by
    unfold Reached.PathIntegralAndAharonovBohm.covHop fccMode
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hU0 x e, one_mul]
  have hlap_eq : lapFCC_C (fccMode k) x =
      ∑ e : Fin 12, fccMode k (x + fccShiftVec e) - 12 * fccMode k x := by
    unfold lapFCC_C divFCC d0FCC
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hcos_eq : (∑ e' : Fin 12, Real.cos (2 * Real.pi *
      (((bzToGrid12 k 0).val : ℝ) * (fccShiftsZ e' 0 : ℝ) +
       ((bzToGrid12 k 1).val : ℝ) * (fccShiftsZ e' 1 : ℝ) +
       ((bzToGrid12 k 2).val : ℝ) * (fccShiftsZ e' 2 : ℝ)) / 12)) =
      12 - 4 * omegaFCC_grid k ^ 2 := by
    obtain ⟨hv0, hv1, hv2⟩ := bzToGrid12_val k
    have hω : omegaFCC_grid k ^ 2 = 3 * fccDisp (2 * Real.pi * (k.1.val : ℝ) / 12)
        (2 * Real.pi * (k.2.1.val : ℝ) / 12) (2 * Real.pi * (k.2.2.val : ℝ) / 12) :=
      omegaFCC_sq_eq _ _ _
    rw [hω]
    unfold fccDisp
    simp only [hv0, hv1, hv2]
    have hsum12 : (∑ e' : Fin 12, (1 - Real.cos ((fccShiftsZ e' 0 : ℝ) * (2 * Real.pi * (k.1.val : ℝ) / 12) +
        (fccShiftsZ e' 1 : ℝ) * (2 * Real.pi * (k.2.1.val : ℝ) / 12) +
        (fccShiftsZ e' 2 : ℝ) * (2 * Real.pi * (k.2.2.val : ℝ) / 12)))) =
        12 - ∑ e' : Fin 12, Real.cos (2 * Real.pi *
          ((k.1.val : ℝ) * (fccShiftsZ e' 0 : ℝ) + (k.2.1.val : ℝ) * (fccShiftsZ e' 1 : ℝ) +
           (k.2.2.val : ℝ) * (fccShiftsZ e' 2 : ℝ)) / 12) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun e' _ => ?_
      congr 1; ring
    rw [hsum12]; ring
  have hC : (1 / 4 : ℂ) * lapFCC_C (fccMode k) x = -((omegaFCC_grid k ^ 2 : ℝ) : ℂ) * fccMode k x := by
    rw [hlap_eq, ← hcov_eq, hbl, hcos_eq]
    change (1 / 4 : ℂ) * ((((12 - 4 * omegaFCC_grid k ^ 2 : ℝ) : ℂ) * fccMode k x) - 12 * fccMode k x) = _
    push_cast; ring
  have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  have hre : (1 / 4 : ℝ) * lapFCC (fun y => (fccMode k y).re) x = -(omegaFCC_grid k ^ 2) * (fccMode k x).re := by
    have hreC := congrArg Complex.re hC
    have hre_lap : (lapFCC_C (fccMode k) x).re = lapFCC (fun y => (fccMode k y).re) x := by
      rw [← lapFCC_C_of_re_im (fccMode k) x]
      simp
    have hC_lhs : ((1 / 4 : ℂ) * lapFCC_C (fccMode k) x).re = (1 / 4 : ℝ) * (lapFCC_C (fccMode k) x).re := by
      rw [h14]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hC_rhs : (-((omegaFCC_grid k ^ 2 : ℝ) : ℂ) * fccMode k x).re = -(omegaFCC_grid k ^ 2) * (fccMode k x).re := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, zero_mul, sub_zero]
    linarith [hreC, hre_lap, hC_lhs, hC_rhs]
  have him : (1 / 4 : ℝ) * lapFCC (fun y => (fccMode k y).im) x = -(omegaFCC_grid k ^ 2) * (fccMode k x).im := by
    have himC := congrArg Complex.im hC
    have him_lap : (lapFCC_C (fccMode k) x).im = lapFCC (fun y => (fccMode k y).im) x := by
      rw [← lapFCC_C_of_re_im (fccMode k) x]
      simp
    have hC_lhs : ((1 / 4 : ℂ) * lapFCC_C (fccMode k) x).im = (1 / 4 : ℝ) * (lapFCC_C (fccMode k) x).im := by
      rw [h14]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hC_rhs : (-((omegaFCC_grid k ^ 2 : ℝ) : ℂ) * fccMode k x).im = -(omegaFCC_grid k ^ 2) * (fccMode k x).im := by
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, zero_mul, add_zero]
    linarith [himC, him_lap, hC_lhs, hC_rhs]
  exact ⟨hC, hre, him⟩

private lemma fccModeZ3_lap_eigen (k : Fin 3 → ℝ) (x : ℤ × ℤ × ℤ) :
    (1 / 4 : ℂ) * lapFCC_Z3 (fccModeZ3 k) x = -((omegaFCC (k 0) (k 1) (k 2) ^ 2 : ℝ) : ℂ) * fccModeZ3 k x := by
  let θ : Fin 12 → ℝ := fun e =>
    (fccShiftsZ e 0 : ℝ) * k 0 + (fccShiftsZ e 1 : ℝ) * k 1 + (fccShiftsZ e 2 : ℝ) * k 2
  have hθ_opp : ∀ e : Fin 12, θ (fccOpp12 e) = -θ e := by
    intro e
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := fccShiftsZ_val_local
    fin_cases e <;> simp [θ, fccOpp12, h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2,
      h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2,
      h6.1, h6.2.1, h6.2.2, h7.1, h7.2.1, h7.2.2, h8.1, h8.2.1, h8.2.2, h9.1, h9.2.1, h9.2.2,
      h10.1, h10.2.1, h10.2.2, h11.1, h11.2.1, h11.2.2] <;> ring
  have hstep : ∀ e : Fin 12,
      fccModeZ3 k (x.1 + fccShiftsZ e 0, x.2.1 + fccShiftsZ e 1, x.2.2 + fccShiftsZ e 2) =
      Complex.exp (Complex.I * (θ e : ℂ)) * fccModeZ3 k x := by
    intro e
    unfold fccModeZ3
    rw [← Complex.exp_add]
    congr 1
    dsimp only [θ]
    push_cast
    ring
  have hsum_cos : (∑ e : Fin 12, (Complex.exp (Complex.I * (θ e : ℂ)) - 1)) =
      -((∑ e : Fin 12, (1 - Real.cos (θ e)) : ℝ) : ℂ) := by
    let eOpp : Fin 12 ≃ Fin 12 := ⟨fccOpp12, fccOpp12, fccOpp12_invol_local, fccOpp12_invol_local⟩
    have hswap : (∑ e : Fin 12, Complex.exp (Complex.I * (θ e : ℂ))) =
        ∑ e : Fin 12, Complex.exp (-Complex.I * (θ e : ℂ)) := by
      rw [← Equiv.sum_comp eOpp (fun e => Complex.exp (Complex.I * (θ e : ℂ)))]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [eOpp, Equiv.coe_fn_mk, hθ_opp e]
      congr 1; push_cast; ring
    have h2 : (2 : ℂ) * (∑ e : Fin 12, Complex.exp (Complex.I * (θ e : ℂ))) =
        ∑ e : Fin 12, (Complex.exp (Complex.I * (θ e : ℂ)) + Complex.exp (-Complex.I * (θ e : ℂ))) := by
      rw [Finset.sum_add_distrib, ← hswap, two_mul]
    have hpair : ∀ e : Fin 12, Complex.exp (Complex.I * (θ e : ℂ)) + Complex.exp (-Complex.I * (θ e : ℂ)) =
        ((2 * Real.cos (θ e) : ℝ) : ℂ) := fun e => by
      rw [mul_comm Complex.I (θ e : ℂ),
        show -Complex.I * (θ e : ℂ) = ((-θ e : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I (θ e), Complex.exp_ofReal_mul_I (-θ e), Real.cos_neg, Real.sin_neg]
      push_cast; ring
    simp_rw [hpair, ← Complex.ofReal_sum, ← Finset.mul_sum] at h2
    have hcos_sum : (∑ e : Fin 12, Complex.exp (Complex.I * (θ e : ℂ))) =
        ((∑ e : Fin 12, Real.cos (θ e) : ℝ) : ℂ) := by
      have h2' : (2 : ℂ) * (∑ e : Fin 12, Complex.exp (Complex.I * (θ e : ℂ))) =
          (2 : ℂ) * ((∑ e : Fin 12, Real.cos (θ e) : ℝ) : ℂ) := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using h2
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2'
    rw [Finset.sum_sub_distrib, hcos_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  have hdisp : (∑ e : Fin 12, (1 - Real.cos (θ e))) = 4 * omegaFCC (k 0) (k 1) (k 2) ^ 2 := by
    rw [omegaFCC_sq_eq]
    unfold fccDisp
    dsimp only [θ]
    ring
  unfold lapFCC_Z3
  simp_rw [hstep, ← sub_one_mul, ← Finset.sum_mul, hsum_cos, hdisp]
  push_cast; ring

private lemma fccMode_sum_zero {k : FCCBrillouin864} (hk : k ≠ (0, 0, 0)) :
    ∑ x : FCC12, fccMode k x = 0 := by
  let g := bzToGrid12 k
  have hshift : ∀ e : Fin 12, (∑ x : FCC12, fccMode k x) =
      phase12 (g 0 * fccShifts12 e 0 + g 1 * fccShifts12 e 1 + g 2 * fccShifts12 e 2) *
        ∑ x : FCC12, fccMode k x := by
    intro e
    have hT := (CleanCrystal_GalileoInertia_FreeLatticeMomentum_OnZ12_And_FCC12.2.2 e g).2.2.2.1
    calc ∑ x : FCC12, fccMode k x
        = ∑ x : FCC12, fccMode k (x + fccShiftVec e) := (fcc_sum_addRight_local (fccShiftVec e) _).symm
      _ = ∑ x : FCC12, T_fcc e (blochFCC g) x := rfl
      _ = ∑ x : FCC12, phase12 (g 0 * fccShifts12 e 0 + g 1 * fccShifts12 e 1 + g 2 * fccShifts12 e 2) *
            fccMode k x := Finset.sum_congr rfl fun x _ => hT x
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hex : ∃ e : Fin 12, g 0 * fccShifts12 e 0 + g 1 * fccShifts12 e 1 + g 2 * fccShifts12 e 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have hs0 : fccShifts12 0 = ![1, 1, 0] := by decide
    have hs1 : fccShifts12 1 = ![1, -1, 0] := by decide
    have hs2 : fccShifts12 2 = ![1, 0, 1] := by decide
    simp only [hs0, hs1, hs2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one, mul_neg, mul_zero, add_zero] at h0 h1 h2
    have hg1 : g 1 = -g 0 := eq_neg_of_add_eq_zero_right h0
    have hg0_2 : (2 : ZMod 12) * g 0 = 0 := by
      have : g 0 + -(-g 0) = 0 := by rw [← hg1]; exact h1
      linear_combination this
    have hg2 : g 2 = -g 0 := eq_neg_of_add_eq_zero_right h2
    have hk2_lt6 : k.2.2.val < 6 := k.2.2.isLt
    have hg2_val : (g 2).val < 6 := by
      have hk2 : (g 2).val = k.2.2.val := by exact_mod_cast (bzToGrid12_val k).2.2
      omega
    have hg0_cases : (g 0).val = 0 ∨ (g 0).val = 6 := by
      have hlt : (g 0).val < 12 := ZMod.val_lt (g 0)
      have hdiv : (12 : ℕ) ∣ 2 * (g 0).val := by
        have hz : ((2 * (g 0).val : ℕ) : ZMod 12) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; exact hg0_2
        exact (ZMod.natCast_eq_zero_iff _ 12).mp hz
      omega
    have hg0_z : g 0 = 0 := by
      rcases hg0_cases with hz | h6
      · exact Fin.ext hz
      · exfalso
        have h6g : g 0 = 6 := Fin.ext (show (g 0).val = (6 : Fin 12).val from h6.trans (by decide))
        have hg2_6 : g 2 = 6 := by rw [hg2, h6g]; decide
        have hv6 : (g 2).val = 6 := by rw [hg2_6]; decide
        omega
    have hg1_z : g 1 = 0 := by rw [hg1, hg0_z, neg_zero]
    have hg2_z : g 2 = 0 := by rw [hg2, hg0_z, neg_zero]
    apply hk
    have hv0 : k.1.val = 0 := by
      have : (g 0).val = k.1.val := by exact_mod_cast (bzToGrid12_val k).1
      rw [← this, hg0_z]; rfl
    have hv1 : k.2.1.val = 0 := by
      have : (g 1).val = k.2.1.val := by exact_mod_cast (bzToGrid12_val k).2.1
      rw [← this, hg1_z]; rfl
    have hv2 : k.2.2.val = 0 := by
      have : (g 2).val = k.2.2.val := by exact_mod_cast (bzToGrid12_val k).2.2
      rw [← this, hg2_z]; rfl
    exact Prod.ext (Fin.ext hv0) (Prod.ext (Fin.ext hv1) (Fin.ext hv2))
  obtain ⟨e, he⟩ := hex
  have hne1 : phase12 (g 0 * fccShifts12 e 0 + g 1 * fccShifts12 e 1 + g 2 * fccShifts12 e 2) ≠ 1 := by
    intro h1
    let m : ZMod 12 := g 0 * fccShifts12 e 0 + g 1 * fccShifts12 e 1 + g 2 * fccShifts12 e 2
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have him0 := congrArg Complex.im hn
    have him : 2 * Real.pi * (m.val : ℝ) / 12 = (n : ℝ) * (2 * Real.pi) := by
      have hl : (((2 * Real.pi * (m.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I).im =
          2 * Real.pi * (m.val : ℝ) / 12 := by simp
      have hr : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
        rw [← Complex.ofReal_intCast n]
        simp [Complex.mul_im]
      have him1 : (((2 * Real.pi * (m.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I).im =
          ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im := him0
      linarith
    have hdiv : (m.val : ℝ) / 12 = (n : ℝ) := by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      apply mul_right_cancel₀ hpi
      calc ((m.val : ℝ) / 12) * (2 * Real.pi)
          = 2 * Real.pi * (m.val : ℝ) / 12 := by ring
        _ = (n : ℝ) * (2 * Real.pi) := him
    have hmz : (m.val : ℤ) = 12 * n := by
      have hm' : (m.val : ℝ) = 12 * (n : ℝ) := by linarith
      exact_mod_cast hm'
    have hm0 : m.val = 0 := by have hlt : m.val < 12 := m.isLt; omega
    exact he (Fin.ext hm0)
  have hmul : (1 - phase12 (g 0 * fccShifts12 e 0 + g 1 * fccShifts12 e 1 + g 2 * fccShifts12 e 2)) *
      ∑ x : FCC12, fccMode k x = 0 := by
    have hs := hshift e
    rw [sub_mul, one_mul, ← hs, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hne1))

private lemma lapFCC_C_selfAdjoint (φ ψ : FCC12 → ℂ) :
    ∑ x : FCC12, φ x * lapFCC_C ψ x = ∑ x : FCC12, lapFCC_C φ x * ψ x := by
  have hsum : ∀ u v : FCC12 → ℂ,
      (∑ x : FCC12, u x * ∑ e : Fin 12, v (x + fccShiftVec e)) =
      ∑ x : FCC12, (∑ e : Fin 12, u (x + fccShiftVec e)) * v x := by
    intro u v
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hpair : ∀ e : Fin 12,
        (∑ x : FCC12, u x * v (x + fccShiftVec e)) =
        ∑ x : FCC12, u (x + fccShiftVec (fccOpp12 e)) * v x := fun e => by
      rw [← fcc_sum_addRight_local (fccShiftVec (fccOpp12 e)) (fun x => u x * v (x + fccShiftVec e))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_assoc, fccShiftVec_neg_opp_local, neg_add_cancel, add_zero]
    simp_rw [hpair]
    let eOpp : Fin 12 ≃ Fin 12 := ⟨fccOpp12, fccOpp12, fccOpp12_invol_local, fccOpp12_invol_local⟩
    have heOpp : ∀ e : Fin 12, fccOpp12 e = eOpp e := fun _ => rfl
    simp_rw [heOpp]
    rw [Equiv.sum_comp eOpp (fun e => ∑ x : FCC12, u (x + fccShiftVec e) * v x)]
    exact Finset.sum_comm
  have hexp : ∀ u : FCC12 → ℂ, ∀ x : FCC12,
      lapFCC_C u x = ∑ e : Fin 12, u (x + fccShiftVec e) - 12 * u x := fun u x => by
    unfold lapFCC_C divFCC d0FCC
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  simp_rw [hexp, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hsum φ ψ]
  congr 1
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma green0FCC_fourier_inversion {k : FCCBrillouin864} (hk : k ≠ (0, 0, 0)) :
    ((omegaFCC_grid k ^ 2 : ℝ) : ℂ) * ∑ x : FCC12, (green0FCC x : ℂ) * star (fccMode k x) = 3 := by
  have hG := FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1
  have hlapG : ∀ x : FCC12, -(1 / 4 : ℝ) * lapFCC green0FCC x =
      3 * ((if x = 0 then (1 : ℝ) else 0) - 1 / 864) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0 := hG.2.2.1
      simp only [↓reduceIte]
      linarith
    · have hx' := hG.2.2.2.1 x hx
      simp only [hx, ↓reduceIte]
      linarith
  have hconj_lap : ∀ x : FCC12,
      (1 / 4 : ℂ) * lapFCC_C (fun y => star (fccMode k y)) x =
      -((omegaFCC_grid k ^ 2 : ℝ) : ℂ) * star (fccMode k x) := by
    intro x
    have hre := (fccMode_lap_eigen k x).2.1
    have him := (fccMode_lap_eigen k x).2.2
    have hlin : lapFCC_C (fun y => star (fccMode k y)) x =
        (lapFCC (fun y => (fccMode k y).re) x : ℂ) - Complex.I * (lapFCC (fun y => (fccMode k y).im) x : ℂ) := by
      rw [← lapFCC_C_of_re_im (fun y => star (fccMode k y)) x]
      have hre_s : (fun y => (star (fccMode k y)).re) = fun y => (fccMode k y).re := by
        ext y; simp only [Complex.star_def, Complex.conj_re]
      have him_s : (fun y => (star (fccMode k y)).im) = fun y => -(fccMode k y).im := by
        ext y; simp only [Complex.star_def, Complex.conj_im]
      rw [hre_s, him_s]
      have hneg : lapFCC (fun y => -(fccMode k y).im) x = -lapFCC (fun y => (fccMode k y).im) x := by
        unfold lapFCC divFCC d0FCC
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hneg]
      push_cast; ring
    rw [hlin]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re]
      norm_num; linarith
    · simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
        Complex.star_def, Complex.conj_im]
      norm_num; linarith
  have h0_val : fccMode k 0 = 1 := by
    rw [fccMode_exp_formula]
    simp
  have hsum_star : ∑ x : FCC12, star (fccMode k x) = 0 := by
    have h0 := congrArg star (fccMode_sum_zero hk)
    simpa [star_sum, star_zero] using h0
  have hRHS : ∑ x : FCC12, (-(1 / 4 : ℂ) * lapFCC_C (fun y => (green0FCC y : ℂ)) x) * star (fccMode k x) = 3 := by
    have hpt : ∀ x : FCC12, (-(1 / 4 : ℂ) * lapFCC_C (fun y => (green0FCC y : ℂ)) x) * star (fccMode k x) =
        (if x = 0 then (3 : ℂ) * star (fccMode k 0) else 0) - (3 / 864 : ℂ) * star (fccMode k x) := fun x => by
      have hc : -(1 / 4 : ℂ) * lapFCC_C (fun y => (green0FCC y : ℂ)) x =
          ((-(1 / 4 : ℝ) * lapFCC green0FCC x : ℝ) : ℂ) := by
        rw [← lapFCC_C_real green0FCC x]; push_cast; rfl
      rw [hc, hlapG x]
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]; push_cast; ring
      · simp only [hx, ↓reduceIte]; push_cast; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, hsum_star, mul_zero, sub_zero, h0_val, star_one, mul_one]
  have hLHS : ∑ x : FCC12, (-(1 / 4 : ℂ) * lapFCC_C (fun y => (green0FCC y : ℂ)) x) * star (fccMode k x) =
      ((omegaFCC_grid k ^ 2 : ℝ) : ℂ) * ∑ x : FCC12, (green0FCC x : ℂ) * star (fccMode k x) := by
    calc ∑ x : FCC12, (-(1 / 4 : ℂ) * lapFCC_C (fun y => (green0FCC y : ℂ)) x) * star (fccMode k x)
        = -(1 / 4 : ℂ) * ∑ x : FCC12, lapFCC_C (fun y => (green0FCC y : ℂ)) x * star (fccMode k x) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = -(1 / 4 : ℂ) * ∑ x : FCC12, (green0FCC x : ℂ) * lapFCC_C (fun y => star (fccMode k y)) x := by
            rw [lapFCC_C_selfAdjoint]
      _ = ∑ x : FCC12, -(green0FCC x : ℂ) * ((1 / 4 : ℂ) * lapFCC_C (fun y => star (fccMode k y)) x) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : FCC12, ((omegaFCC_grid k ^ 2 : ℝ) : ℂ) * ((green0FCC x : ℂ) * star (fccMode k x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [hconj_lap x]; ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  exact hLHS.symm.trans hRHS

private lemma phi_grav_FCC_poisson (G ρ₀ a : ℝ) (δ : FCC12 → ℝ) (hzero : ∑ y : FCC12, δ y = 0)
    (x : FCC12) :
    (1 / 4 : ℝ) * lapFCC (Phi_grav_FCC G ρ₀ a δ) x = 4 * Real.pi * G * ρ₀ * a ^ 2 * δ x := by
  have hG := FCC12_DiscretePoissonGravity_And_DwellFlipFreeFall.2.1.1
  have hlapG : ∀ z : FCC12, -(1 / 4 : ℝ) * lapFCC green0FCC z =
      3 * ((if z = 0 then (1 : ℝ) else 0) - 1 / 864) := fun z => by
    by_cases hz : z = 0
    · subst hz; have h0 := hG.2.2.1; simp only [↓reduceIte]; linarith
    · have hz' := hG.2.2.2.1 z hz; simp only [hz, ↓reduceIte]; linarith
  have hshift_sub : ∀ (y : FCC12) (e : Fin 12), (x + fccShiftVec e) - y = (x - y) + fccShiftVec e := by
    intro y e; abel
  have hlap_eq : lapFCC (Phi_grav_FCC G ρ₀ a δ) x =
      -(4 * Real.pi * G * ρ₀ * a ^ 2 / 3) * ∑ y : FCC12, lapFCC green0FCC (x - y) * δ y := by
    unfold Phi_grav_FCC lapFCC divFCC d0FCC
    simp_rw [← mul_sub, ← Finset.mul_sum]
    congr 1
    simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hshift_sub y e]
  rw [hlap_eq]
  have hmul : (1 / 4 : ℝ) * (-(4 * Real.pi * G * ρ₀ * a ^ 2 / 3) * ∑ y : FCC12, lapFCC green0FCC (x - y) * δ y) =
      (4 * Real.pi * G * ρ₀ * a ^ 2 / 3) * ∑ y : FCC12, (-(1 / 4 : ℝ) * lapFCC green0FCC (x - y)) * δ y := by
    rw [← mul_assoc (1 / 4 : ℝ), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hmul]
  have hterm : ∀ y : FCC12, (-(1 / 4 : ℝ) * lapFCC green0FCC (x - y)) * δ y =
      3 * ((if y = x then δ x else 0) - (1 / 864 : ℝ) * δ y) := fun y => by
    rw [hlapG (x - y)]
    by_cases hyx : y = x
    · subst hyx; simp; ring
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      simp [hyx, hne]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum, hzero, mul_zero, sub_zero]
  ring

private lemma static_jeans_ode_solutions (c_s ω k_J : ℝ) :
    (c_s ^ 2 * ω ^ 2 < k_J ^ 2 →
      let γ := Real.sqrt (k_J ^ 2 - c_s ^ 2 * ω ^ 2)
      0 < γ ∧
      (∀ t : ℝ,
        HasDerivAt (deltaStaticGrow γ) (γ * Real.sinh (γ * t)) t ∧
        HasDerivAt (fun s => γ * Real.sinh (γ * s))
          ((k_J ^ 2 - c_s ^ 2 * ω ^ 2) * deltaStaticGrow γ t) t ∧
        (k_J ^ 2 - c_s ^ 2 * ω ^ 2) * deltaStaticGrow γ t +
          (c_s ^ 2 * ω ^ 2 - k_J ^ 2) * deltaStaticGrow γ t = 0) ∧
      Tendsto (deltaStaticGrow γ) atTop atTop) ∧
    (k_J ^ 2 < c_s ^ 2 * ω ^ 2 →
      let Ω := Real.sqrt (c_s ^ 2 * ω ^ 2 - k_J ^ 2)
      0 < Ω ∧
      (∀ t : ℝ,
        HasDerivAt (deltaStaticOsc Ω) (-Ω * Real.sin (Ω * t)) t ∧
        HasDerivAt (fun s => -Ω * Real.sin (Ω * s))
          (-(c_s ^ 2 * ω ^ 2 - k_J ^ 2) * deltaStaticOsc Ω t) t ∧
        -(c_s ^ 2 * ω ^ 2 - k_J ^ 2) * deltaStaticOsc Ω t +
          (c_s ^ 2 * ω ^ 2 - k_J ^ 2) * deltaStaticOsc Ω t = 0) ∧
      ∀ t : ℝ, |deltaStaticOsc Ω t| ≤ 1) := by
  constructor
  · intro hlt γ
    have hpos : 0 < k_J ^ 2 - c_s ^ 2 * ω ^ 2 := sub_pos.mpr hlt
    have hγ : 0 < γ := Real.sqrt_pos.mpr hpos
    have hγ2 : γ ^ 2 = k_J ^ 2 - c_s ^ 2 * ω ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨hγ, fun t => ?_, ?_⟩
    · have hlin : HasDerivAt (fun s : ℝ => γ * s) γ t := by
        simpa using (hasDerivAt_id' t).const_mul γ
      have hd1 : HasDerivAt (deltaStaticGrow γ) (γ * Real.sinh (γ * t)) t := by
        refine hlin.cosh.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun s => γ * Real.sinh (γ * s))
          ((k_J ^ 2 - c_s ^ 2 * ω ^ 2) * deltaStaticGrow γ t) t := by
        refine (hlin.sinh.const_mul γ).congr_deriv ?_
        unfold deltaStaticGrow
        calc γ * (Real.cosh (γ * t) * γ) = γ ^ 2 * Real.cosh (γ * t) := by ring
          _ = (k_J ^ 2 - c_s ^ 2 * ω ^ 2) * Real.cosh (γ * t) := by rw [hγ2]
      exact ⟨hd1, hd2, by ring⟩
    · have hmul : Tendsto (fun t : ℝ => γ * t) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hγ tendsto_id
      have hcosh_ge : ∀ y : ℝ, (1 / 2 : ℝ) * Real.exp y ≤ Real.cosh y := fun y => by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-y)]
      have hexp_mul : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (γ * t)) atTop atTop :=
        (Real.tendsto_exp_atTop.comp hmul).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      exact Filter.tendsto_atTop_mono (fun t => hcosh_ge (γ * t)) hexp_mul
  · intro hlt Ω
    have hpos : 0 < c_s ^ 2 * ω ^ 2 - k_J ^ 2 := sub_pos.mpr hlt
    have hΩ : 0 < Ω := Real.sqrt_pos.mpr hpos
    have hΩ2 : Ω ^ 2 = c_s ^ 2 * ω ^ 2 - k_J ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨hΩ, fun t => ?_, fun t => Real.abs_cos_le_one (Ω * t)⟩
    · have hlin : HasDerivAt (fun s : ℝ => Ω * s) Ω t := by
        simpa using (hasDerivAt_id' t).const_mul Ω
      have hd1 : HasDerivAt (deltaStaticOsc Ω) (-Ω * Real.sin (Ω * t)) t := by
        refine hlin.cos.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun s => -Ω * Real.sin (Ω * s))
          (-(c_s ^ 2 * ω ^ 2 - k_J ^ 2) * deltaStaticOsc Ω t) t := by
        refine (hlin.sin.const_mul (-Ω)).congr_deriv ?_
        unfold deltaStaticOsc
        calc -Ω * (Real.cos (Ω * t) * Ω) = -(Ω ^ 2) * Real.cos (Ω * t) := by ring
          _ = -(c_s ^ 2 * ω ^ 2 - k_J ^ 2) * Real.cos (Ω * t) := by rw [hΩ2]
      exact ⟨hd1, hd2, by ring⟩

private lemma nat_lt_12_cases {n : ℕ} (h : n < 12) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
    n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by
  omega

private lemma cos_2pi_div12_zsqrt3 (m : ℕ) :
    2 * Real.cos (2 * Real.pi * (m : ℝ) / 12) =
      ((cos12TwoZSqrt3 m).1 : ℝ) + ((cos12TwoZSqrt3 m).2 : ℝ) * Real.sqrt 3 := by
  have hmod : ∃ q : ℕ, m = 12 * q + m % 12 := ⟨m / 12, (Nat.div_add_mod m 12).symm⟩
  rcases hmod with ⟨q, hqm⟩
  have hper : Real.cos (2 * Real.pi * (m : ℝ) / 12) = Real.cos (2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12) := by
    have harg : 2 * Real.pi * (m : ℝ) / 12 = 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 + (q : ℕ) * (2 * Real.pi) := by
      conv_lhs => rw [hqm]
      push_cast; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  rw [hper]
  have hpi6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hpi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hpi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have h2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, hpi3]
  have h5pi6 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, hpi6]
  have h7pi6 : Real.cos (7 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, hpi6]
  have h4pi3 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, hpi3]
  have h3pi2 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, hpi2, neg_zero]
  have h5pi3 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, hpi3]
  have h11pi6 : Real.cos (11 * Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [show 11 * Real.pi / 6 = 2 * Real.pi - Real.pi / 6 by ring, Real.cos_two_pi_sub, hpi6]
  rcases nat_lt_12_cases (Nat.mod_lt m (by norm_num)) with
    hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
  · rw [show cos12TwoZSqrt3 m = (2, 0) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = 0 by rw [hm]; push_cast; ring, Real.cos_zero]
    push_cast; ring
  · rw [show cos12TwoZSqrt3 m = (0, 1) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = Real.pi / 6 by rw [hm]; push_cast; ring, hpi6]
    push_cast; ring
  · rw [show cos12TwoZSqrt3 m = (1, 0) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = Real.pi / 3 by rw [hm]; push_cast; ring, hpi3]
    push_cast; ring
  · rw [show cos12TwoZSqrt3 m = (0, 0) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = Real.pi / 2 by rw [hm]; push_cast; ring, hpi2]
    push_cast; ring
  · rw [show cos12TwoZSqrt3 m = (-1, 0) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = 2 * Real.pi / 3 by rw [hm]; push_cast; ring, h2pi3]
    push_cast; ring
  · rw [show cos12TwoZSqrt3 m = (0, -1) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = 5 * Real.pi / 6 by rw [hm]; push_cast; ring, h5pi6]
    push_cast; ring
  · rw [show cos12TwoZSqrt3 m = (-2, 0) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = Real.pi by rw [hm]; push_cast; ring, Real.cos_pi]
    push_cast; ring
  · rw [show cos12TwoZSqrt3 m = (0, -1) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = 7 * Real.pi / 6 by rw [hm]; push_cast; ring, h7pi6]
    push_cast; ring
  · rw [show cos12TwoZSqrt3 m = (-1, 0) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = 4 * Real.pi / 3 by rw [hm]; push_cast; ring, h4pi3]
    push_cast; ring
  · rw [show cos12TwoZSqrt3 m = (0, 0) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = 3 * Real.pi / 2 by rw [hm]; push_cast; ring, h3pi2]
    push_cast; ring
  · rw [show cos12TwoZSqrt3 m = (1, 0) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = 5 * Real.pi / 3 by rw [hm]; push_cast; ring, h5pi3]
    push_cast; ring
  · rw [show cos12TwoZSqrt3 m = (0, 1) by unfold cos12TwoZSqrt3; rw [hm]; rfl]
    rw [show 2 * Real.pi * ((m % 12 : ℕ) : ℝ) / 12 = 11 * Real.pi / 6 by rw [hm]; push_cast; ring, h11pi6]
    push_cast; ring

private lemma fccOmegaSq4Pair_exact (k : FCCBrillouin864) :
    4 * omegaFCC_grid k ^ 2 =
      ((fccOmegaSq4Pair k).1 : ℝ) + ((fccOmegaSq4Pair k).2 : ℝ) * Real.sqrt 3 := by
  have hcf := CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1
  have hω : omegaFCC_grid k ^ 2 = 3 * fccDisp (2 * Real.pi * (k.1.val : ℝ) / 12)
      (2 * Real.pi * (k.2.1.val : ℝ) / 12) (2 * Real.pi * (k.2.2.val : ℝ) / 12) :=
    omegaFCC_sq_eq _ _ _
  rw [hω, hcf]
  have hc1 := cos_2pi_div12_zsqrt3 k.1.val
  have hc2 := cos_2pi_div12_zsqrt3 k.2.1.val
  have hc3 := cos_2pi_div12_zsqrt3 k.2.2.val
  have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hmul : ∀ u v : ℤ × ℤ,
      ((u.1 : ℝ) + (u.2 : ℝ) * Real.sqrt 3) * ((v.1 : ℝ) + (v.2 : ℝ) * Real.sqrt 3) =
      ((mulZSqrt3 u v).1 : ℝ) + ((mulZSqrt3 u v).2 : ℝ) * Real.sqrt 3 := fun u v => by
    unfold mulZSqrt3
    push_cast
    linear_combination (u.2 : ℝ) * (v.2 : ℝ) * h3sq
  have hp12 := hmul (cos12TwoZSqrt3 k.1.val) (cos12TwoZSqrt3 k.2.1.val)
  have hp13 := hmul (cos12TwoZSqrt3 k.1.val) (cos12TwoZSqrt3 k.2.2.val)
  have hp23 := hmul (cos12TwoZSqrt3 k.2.1.val) (cos12TwoZSqrt3 k.2.2.val)
  have h4cos : 4 * (3 * (1 - (1 / 3 : ℝ) * (Real.cos (2 * Real.pi * (k.1.val : ℝ) / 12) * Real.cos (2 * Real.pi * (k.2.1.val : ℝ) / 12) +
      Real.cos (2 * Real.pi * (k.1.val : ℝ) / 12) * Real.cos (2 * Real.pi * (k.2.2.val : ℝ) / 12) +
      Real.cos (2 * Real.pi * (k.2.1.val : ℝ) / 12) * Real.cos (2 * Real.pi * (k.2.2.val : ℝ) / 12)))) =
      12 - ((2 * Real.cos (2 * Real.pi * (k.1.val : ℝ) / 12)) * (2 * Real.cos (2 * Real.pi * (k.2.1.val : ℝ) / 12)) +
            (2 * Real.cos (2 * Real.pi * (k.1.val : ℝ) / 12)) * (2 * Real.cos (2 * Real.pi * (k.2.2.val : ℝ) / 12)) +
            (2 * Real.cos (2 * Real.pi * (k.2.1.val : ℝ) / 12)) * (2 * Real.cos (2 * Real.pi * (k.2.2.val : ℝ) / 12))) := by
    ring
  rw [h4cos, hc1, hc2, hc3, hp12, hp13, hp23]
  unfold fccOmegaSq4Pair
  push_cast; ring

private def fccModeCountList (flag : Bool) : ℕ :=
  ((List.finRange 12).map fun i : Fin 12 =>
    ((List.finRange 12).map fun j : Fin 12 =>
      ((List.finRange 6).map fun k : Fin 6 =>
        if (i, j, k) ≠ (0, 0, 0) ∧ fccModeCollapses (i, j, k) = flag then 1 else 0).sum).sum).sum

private lemma fccModeCount_true : fccModeCountList true = 18 := by decide +kernel
private lemma fccModeCount_false : fccModeCountList false = 845 := by decide +kernel

private lemma fccModeSplit_all :
    ∀ (i : Fin 12) (j : Fin 12) (k : Fin 6), (i, j, k) ≠ (0, 0, 0) →
      let p := fccOmegaSq4Pair (i, j, k)
      if fccModeCollapses (i, j, k) then
        100 * p.1 + (if 0 ≤ p.2 then 174 * p.2 else 173 * p.2) < 256
      else
        256 < 100 * p.1 + (if 0 ≤ p.2 then 173 * p.2 else 174 * p.2) := by
  decide +kernel

private lemma fcc_jeans_863_mode_split_check :
    (((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).filter (fun k => fccModeCollapses k = true)).card = 18 ∧
    (((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).filter (fun k => fccModeCollapses k = false)).card = 845 ∧
    (∀ k : FCCBrillouin864, k ≠ (0, 0, 0) →
      let p := fccOmegaSq4Pair k
      if fccModeCollapses k then
        100 * p.1 + (if 0 ≤ p.2 then 174 * p.2 else 173 * p.2) < 256
      else
        256 < 100 * p.1 + (if 0 ≤ p.2 then 173 * p.2 else 174 * p.2)) := by
  have hcnt : ∀ flag : Bool,
      (((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).filter (fun k => fccModeCollapses k = flag)).card =
      fccModeCountList flag := by
    intro flag
    rw [Finset.card_filter]
    have hcongr : (∑ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
        if fccModeCollapses k = flag then 1 else 0) =
        ∑ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
          if k ≠ (0, 0, 0) ∧ fccModeCollapses k = flag then 1 else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ (0, 0, 0) := (Finset.mem_erase.mp hk).1
      simp [hne]
    rw [hcongr]
    have hadd : (∑ k : FCCBrillouin864, if k ≠ (0, 0, 0) ∧ fccModeCollapses k = flag then 1 else 0) =
        ∑ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
          if k ≠ (0, 0, 0) ∧ fccModeCollapses k = flag then 1 else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0, 0, 0))]
      simp
    rw [← hadd]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_def]
    rfl
  exact ⟨(hcnt true).trans fccModeCount_true, (hcnt false).trans fccModeCount_false,
    fun k hk => fccModeSplit_all k.1 k.2.1 k.2.2 hk⟩

private lemma zsqrt3_lt_bound (a b s3 x : ℝ)
    (hs3_lo : 173 / 100 < s3) (hs3_hi : s3 < 174 / 100)
    (hx : x = a + b * s3)
    (hhi : 100 * a + (if 0 ≤ b then 174 * b else 173 * b) < 256) :
    x < 64 / 25 := by
  by_cases hb : 0 ≤ b
  · simp only [hb, ↓reduceIte] at hhi
    have hmul : b * s3 ≤ b * (174 / 100) := mul_le_mul_of_nonneg_left hs3_hi.le hb
    linarith
  · simp only [hb, ↓reduceIte] at hhi
    have hb_le : b ≤ 0 := le_of_not_ge hb
    have hmul : b * s3 ≤ b * (173 / 100) := mul_le_mul_of_nonpos_left hs3_lo.le hb_le
    linarith

private lemma zsqrt3_gt_bound (a b s3 x : ℝ)
    (hs3_lo : 173 / 100 < s3) (hs3_hi : s3 < 174 / 100)
    (hx : x = a + b * s3)
    (hlo : 256 < 100 * a + (if 0 ≤ b then 173 * b else 174 * b)) :
    64 / 25 < x := by
  by_cases hb : 0 ≤ b
  · simp only [hb, ↓reduceIte] at hlo
    have hmul : b * (173 / 100) ≤ b * s3 := mul_le_mul_of_nonneg_left hs3_lo.le hb
    linarith
  · simp only [hb, ↓reduceIte] at hlo
    have hb_le : b ≤ 0 := le_of_not_ge hb
    have hmul : b * (174 / 100) ≤ b * s3 := mul_le_mul_of_nonpos_left hs3_hi.le hb_le
    linarith

private lemma fcc_jeans_mode_counts_and_extremes :
    (((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).filter (fun k => fccModeCollapses k = true)).card = 18 ∧
    (((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).filter (fun k => fccModeCollapses k = false)).card = 845 ∧
    (∀ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
      (fccModeCollapses k = true → omegaFCC_grid k ^ 2 < 16 / 25) ∧
      (fccModeCollapses k = false → 16 / 25 < omegaFCC_grid k ^ 2)) ∧
    omegaFCC_grid (0, 0, 1) ^ 2 = (2 * Real.sin (Real.pi / 12)) ^ 2 ∧
    omegaFCC_grid (0, 0, 1) ^ 2 = 2 - Real.sqrt 3 ∧
    omegaFCC_grid (6, 0, 0) ^ 2 = 4 := by
  rcases fcc_jeans_863_mode_split_check with ⟨h18, h845, hsplit⟩
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt3_bounds
  refine ⟨h18, h845, fun k hk => ?_, ?_, ?_, ?_⟩
  · have hkne : k ≠ (0, 0, 0) := (Finset.mem_erase.mp hk).1
    have hsp := hsplit k hkne
    have h4 := fccOmegaSq4Pair_exact k
    set p := fccOmegaSq4Pair k
    constructor
    · intro ht
      simp only [ht, ↓reduceIte] at hsp
      have hhi_r : 100 * (p.1 : ℝ) + (if 0 ≤ (p.2 : ℝ) then 174 * (p.2 : ℝ) else 173 * (p.2 : ℝ)) < 256 := by
        by_cases hp : 0 ≤ p.2
        · have hpR : 0 ≤ (p.2 : ℝ) := by exact_mod_cast hp
          simp only [hp, ↓reduceIte] at hsp
          simp only [hpR, ↓reduceIte]
          exact_mod_cast hsp
        · have hpR : ¬ 0 ≤ (p.2 : ℝ) := fun h => hp (by exact_mod_cast h)
          simp only [hp, ↓reduceIte] at hsp
          simp only [hpR, ↓reduceIte]
          exact_mod_cast hsp
      have hbound : 4 * omegaFCC_grid k ^ 2 < 64 / 25 :=
        zsqrt3_lt_bound (p.1 : ℝ) (p.2 : ℝ) (Real.sqrt 3) (4 * omegaFCC_grid k ^ 2)
          hs3_lo hs3_hi h4 hhi_r
      linarith
    · intro hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hsp
      have hlo_r : (256 : ℝ) < 100 * (p.1 : ℝ) + (if 0 ≤ (p.2 : ℝ) then 173 * (p.2 : ℝ) else 174 * (p.2 : ℝ)) := by
        by_cases hp : 0 ≤ p.2
        · have hpR : 0 ≤ (p.2 : ℝ) := by exact_mod_cast hp
          simp only [hp, ↓reduceIte] at hsp
          simp only [hpR, ↓reduceIte]
          exact_mod_cast hsp
        · have hpR : ¬ 0 ≤ (p.2 : ℝ) := fun h => hp (by exact_mod_cast h)
          simp only [hp, ↓reduceIte] at hsp
          simp only [hpR, ↓reduceIte]
          exact_mod_cast hsp
      have hbound : 64 / 25 < 4 * omegaFCC_grid k ^ 2 :=
        zsqrt3_gt_bound (p.1 : ℝ) (p.2 : ℝ) (Real.sqrt 3) (4 * omegaFCC_grid k ^ 2)
          hs3_lo hs3_hi h4 hlo_r
      linarith
  · have hcf := CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1
    have hω := omegaFCC_sq_eq (2 * Real.pi * ((0 : Fin 12).val : ℝ) / 12)
      (2 * Real.pi * ((0 : Fin 12).val : ℝ) / 12) (2 * Real.pi * ((1 : Fin 6).val : ℝ) / 12)
    change omegaFCC_grid (0, 0, 1) ^ 2 = _
    unfold omegaFCC_grid
    rw [hω, hcf]
    have hcos : Real.cos (Real.pi / 6) = 1 - 2 * Real.sin (Real.pi / 12) ^ 2 := by
      have h2 := Real.cos_two_mul (Real.pi / 12)
      rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring] at h2
      have hsin2 := Real.sin_sq_add_cos_sq (Real.pi / 12)
      linarith [h2, hsin2]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div,
      Real.cos_zero, mul_one, one_mul]
    rw [show 2 * Real.pi / 12 = Real.pi / 6 by ring, hcos]
    ring
  · have h4 := fccOmegaSq4Pair_exact (0, 0, 1)
    have hp : fccOmegaSq4Pair (0, 0, 1) = (8, -4) := by decide
    rw [hp] at h4
    push_cast at h4
    linarith
  · have h4 := fccOmegaSq4Pair_exact (6, 0, 0)
    have hp : fccOmegaSq4Pair (6, 0, 0) = (16, 0) := by decide
    rw [hp] at h4
    push_cast at h4
    linarith

private lemma dust_flrw_jeans_solutions :
    (∀ α : ℝ, α < 2 / 3 →
      0 < pPlusFLRW α ∧
      (α = 0 → pPlusFLRW 0 = 2 / 3) ∧
      (∀ t : ℝ, 0 < t →
        HasDerivAt (deltaDustGrow α) (pPlusFLRW α * t ^ (pPlusFLRW α - 1)) t ∧
        HasDerivAt (fun s => pPlusFLRW α * s ^ (pPlusFLRW α - 1))
          (pPlusFLRW α * (pPlusFLRW α - 1) * t ^ (pPlusFLRW α - 2)) t ∧
        (pPlusFLRW α * (pPlusFLRW α - 1) * t ^ (pPlusFLRW α - 2)) +
          (4 / (3 * t)) * (pPlusFLRW α * t ^ (pPlusFLRW α - 1)) +
          ((α - 2 / 3) / t ^ 2) * deltaDustGrow α t = 0) ∧
      Tendsto (deltaDustGrow α) atTop atTop) ∧
    (∀ α : ℝ, 25 / 36 < α →
      let ω_log := Real.sqrt (α - 25 / 36)
      0 < ω_log ∧
      (∀ t : ℝ, 0 < t →
        let d1 := fun s => s ^ (-(7 / 6 : ℝ)) *
          (-(1 / 6 : ℝ) * Real.cos (ω_log * Real.log s) - ω_log * Real.sin (ω_log * Real.log s))
        HasDerivAt (deltaDustOsc α) (d1 t) t ∧
        HasDerivAt d1
          (t ^ (-(13 / 6 : ℝ)) *
            (((7 / 36 - ω_log ^ 2) * Real.cos (ω_log * Real.log t) +
              (4 / 3) * ω_log * Real.sin (ω_log * Real.log t)))) t ∧
        (t ^ (-(13 / 6 : ℝ)) *
            (((7 / 36 - ω_log ^ 2) * Real.cos (ω_log * Real.log t) +
              (4 / 3) * ω_log * Real.sin (ω_log * Real.log t)))) +
          (4 / (3 * t)) * d1 t + ((α - 2 / 3) / t ^ 2) * deltaDustOsc α t = 0) ∧
      (∀ t : ℝ, 0 < t → |deltaDustOsc α t| ≤ t ^ (-(1 / 6 : ℝ))) ∧
      Tendsto (deltaDustOsc α) atTop (𝓝 0)) ∧
    (∀ α1 α2 : ℝ, α1 < 2 / 3 → 25 / 36 < α2 →
      (∀ t : ℝ, 0 < t → deltaDustGrow α1 t / t ^ (-(1 / 6 : ℝ)) = t ^ (pPlusFLRW α1 + 1 / 6)) ∧
      Tendsto (fun t : ℝ => deltaDustGrow α1 t / t ^ (-(1 / 6 : ℝ))) atTop atTop) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    have hD_gt : 1 / 9 < 1 / 9 + 4 * (2 / 3 - α) := by linarith
    have hD_pos : 0 < 1 / 9 + 4 * (2 / 3 - α) := by linarith
    have hsqrt_gt : (1 / 3 : ℝ) < Real.sqrt (1 / 9 + 4 * (2 / 3 - α)) := by
      rw [show (1 / 3 : ℝ) = Real.sqrt (1 / 9) by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) hD_gt
    have hp_pos : 0 < pPlusFLRW α := by unfold pPlusFLRW; linarith
    have hp0 : α = 0 → pPlusFLRW 0 = 2 / 3 := fun _ => by
      unfold pPlusFLRW
      norm_num [show (1 / 9 : ℝ) + 4 * (2 / 3 - 0) = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq]
    have hp_quad : pPlusFLRW α ^ 2 + (1 / 3 : ℝ) * pPlusFLRW α + (α - 2 / 3) = 0 := by
      have hsq : Real.sqrt (1 / 9 + 4 * (2 / 3 - α)) ^ 2 = 1 / 9 + 4 * (2 / 3 - α) :=
        Real.sq_sqrt hD_pos.le
      unfold pPlusFLRW
      linear_combination (1 / 4 : ℝ) * hsq
    refine ⟨hp_pos, hp0, fun t ht => ?_, tendsto_rpow_atTop hp_pos⟩
    have hd1 : HasDerivAt (deltaDustGrow α) (pPlusFLRW α * t ^ (pPlusFLRW α - 1)) t := by
      unfold deltaDustGrow
      exact Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hd2 : HasDerivAt (fun s => pPlusFLRW α * s ^ (pPlusFLRW α - 1))
        (pPlusFLRW α * (pPlusFLRW α - 1) * t ^ (pPlusFLRW α - 2)) t := by
      have hr := (Real.hasDerivAt_rpow_const (p := pPlusFLRW α - 1) (Or.inl ht.ne')).const_mul (pPlusFLRW α)
      refine hr.congr_deriv ?_
      rw [show pPlusFLRW α - 1 - 1 = pPlusFLRW α - 2 by ring]
      ring
    have hpow1 : t ^ (pPlusFLRW α - 1) / t = t ^ (pPlusFLRW α - 2) := by
      have hsub := Real.rpow_sub ht (pPlusFLRW α - 1) 1
      rw [Real.rpow_one] at hsub
      rw [← hsub]
      congr 1; ring
    have hpow0 : t ^ pPlusFLRW α / t ^ 2 = t ^ (pPlusFLRW α - 2) := by
      rw [← Real.rpow_natCast t 2, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, ← Real.rpow_sub ht]
    have hode : (pPlusFLRW α * (pPlusFLRW α - 1) * t ^ (pPlusFLRW α - 2)) +
        (4 / (3 * t)) * (pPlusFLRW α * t ^ (pPlusFLRW α - 1)) +
        ((α - 2 / 3) / t ^ 2) * deltaDustGrow α t = 0 := by
      unfold deltaDustGrow
      calc (pPlusFLRW α * (pPlusFLRW α - 1) * t ^ (pPlusFLRW α - 2)) +
            (4 / (3 * t)) * (pPlusFLRW α * t ^ (pPlusFLRW α - 1)) +
            ((α - 2 / 3) / t ^ 2) * t ^ pPlusFLRW α
          = pPlusFLRW α * (pPlusFLRW α - 1) * t ^ (pPlusFLRW α - 2) +
              (4 / 3) * pPlusFLRW α * (t ^ (pPlusFLRW α - 1) / t) +
              (α - 2 / 3) * (t ^ pPlusFLRW α / t ^ 2) := by ring
        _ = (pPlusFLRW α ^ 2 + (1 / 3 : ℝ) * pPlusFLRW α + (α - 2 / 3)) * t ^ (pPlusFLRW α - 2) := by
              rw [hpow1, hpow0]; ring
        _ = 0 := by rw [hp_quad, zero_mul]
    exact ⟨hd1, hd2, hode⟩
  · intro α hα ω_log
    have hpos : 0 < α - 25 / 36 := sub_pos.mpr hα
    have hω_pos : 0 < ω_log := Real.sqrt_pos.mpr hpos
    have hω2 : ω_log ^ 2 = α - 25 / 36 := Real.sq_sqrt hpos.le
    refine ⟨hω_pos, fun t ht => ?_, ?_, ?_⟩
    · intro d1
      have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
      have harg : HasDerivAt (fun s => ω_log * Real.log s) (ω_log / t) t := by
        refine (hlog.const_mul ω_log).congr_deriv ?_; ring
      have hcos : HasDerivAt (fun s => Real.cos (ω_log * Real.log s))
          (-Real.sin (ω_log * Real.log t) * (ω_log / t)) t := harg.cos
      have hsin : HasDerivAt (fun s => Real.sin (ω_log * Real.log s))
          (Real.cos (ω_log * Real.log t) * (ω_log / t)) t := harg.sin
      have hrp1 : HasDerivAt (fun s => s ^ (-(1 / 6 : ℝ))) ((-(1 / 6 : ℝ)) * t ^ (-(7 / 6 : ℝ))) t := by
        have hr := Real.hasDerivAt_rpow_const (p := -(1 / 6 : ℝ)) (Or.inl ht.ne')
        refine hr.congr_deriv ?_
        rw [show -(1 / 6 : ℝ) - 1 = -(7 / 6 : ℝ) by norm_num]
      have hrp2 : HasDerivAt (fun s => s ^ (-(7 / 6 : ℝ))) ((-(7 / 6 : ℝ)) * t ^ (-(13 / 6 : ℝ))) t := by
        have hr := Real.hasDerivAt_rpow_const (p := -(7 / 6 : ℝ)) (Or.inl ht.ne')
        refine hr.congr_deriv ?_
        rw [show -(7 / 6 : ℝ) - 1 = -(13 / 6 : ℝ) by norm_num]
      have hpow1 : t ^ (-(1 / 6 : ℝ)) / t = t ^ (-(7 / 6 : ℝ)) := by
        rw [show -(7 / 6 : ℝ) = -(1 / 6 : ℝ) - 1 by norm_num, Real.rpow_sub ht, Real.rpow_one]
      have hpow2 : t ^ (-(7 / 6 : ℝ)) / t = t ^ (-(13 / 6 : ℝ)) := by
        rw [show -(13 / 6 : ℝ) = -(7 / 6 : ℝ) - 1 by norm_num, Real.rpow_sub ht, Real.rpow_one]
      have hpow0 : t ^ (-(1 / 6 : ℝ)) / t ^ 2 = t ^ (-(13 / 6 : ℝ)) := by
        rw [← Real.rpow_natCast t 2, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
          ← Real.rpow_sub ht, show -(1 / 6 : ℝ) - 2 = -(13 / 6 : ℝ) by norm_num]
      have hd1_proof : HasDerivAt (deltaDustOsc α) (d1 t) t := by
        have hfn : deltaDustOsc α = fun s => s ^ (-(1 / 6 : ℝ)) * Real.cos (ω_log * Real.log s) := rfl
        rw [hfn]
        refine (hrp1.fun_mul hcos).congr_deriv ?_
        dsimp only [d1]
        calc (-(1 / 6 : ℝ) * t ^ (-(7 / 6 : ℝ))) * Real.cos (ω_log * Real.log t) +
              t ^ (-(1 / 6 : ℝ)) * (-Real.sin (ω_log * Real.log t) * (ω_log / t))
            = t ^ (-(7 / 6 : ℝ)) * (-(1 / 6 : ℝ) * Real.cos (ω_log * Real.log t)) -
                (t ^ (-(1 / 6 : ℝ)) / t) * (ω_log * Real.sin (ω_log * Real.log t)) := by ring
          _ = t ^ (-(7 / 6 : ℝ)) * (-(1 / 6 : ℝ) * Real.cos (ω_log * Real.log t) -
                ω_log * Real.sin (ω_log * Real.log t)) := by rw [hpow1]; ring
      have hd_comb : HasDerivAt (fun s => -(1 / 6 : ℝ) * Real.cos (ω_log * Real.log s) -
          ω_log * Real.sin (ω_log * Real.log s))
          ((ω_log / 6 * Real.sin (ω_log * Real.log t) - ω_log ^ 2 * Real.cos (ω_log * Real.log t)) / t) t := by
        have h1 := (hcos.const_mul (-(1 / 6 : ℝ))).fun_sub (hsin.const_mul ω_log)
        refine h1.congr_deriv ?_; ring
      have hd2_proof : HasDerivAt d1 (t ^ (-(13 / 6 : ℝ)) *
          (((7 / 36 - ω_log ^ 2) * Real.cos (ω_log * Real.log t) +
            (4 / 3) * ω_log * Real.sin (ω_log * Real.log t)))) t := by
        have hm := hrp2.fun_mul hd_comb
        refine hm.congr_deriv ?_
        calc (-(7 / 6 : ℝ) * t ^ (-(13 / 6 : ℝ))) *
              (-(1 / 6 : ℝ) * Real.cos (ω_log * Real.log t) - ω_log * Real.sin (ω_log * Real.log t)) +
              t ^ (-(7 / 6 : ℝ)) *
              ((ω_log / 6 * Real.sin (ω_log * Real.log t) - ω_log ^ 2 * Real.cos (ω_log * Real.log t)) / t)
            = t ^ (-(13 / 6 : ℝ)) * ((7 / 36 : ℝ) * Real.cos (ω_log * Real.log t) + (7 / 6) * ω_log * Real.sin (ω_log * Real.log t)) +
              (t ^ (-(7 / 6 : ℝ)) / t) * (ω_log / 6 * Real.sin (ω_log * Real.log t) - ω_log ^ 2 * Real.cos (ω_log * Real.log t)) := by ring
          _ = t ^ (-(13 / 6 : ℝ)) * (((7 / 36 - ω_log ^ 2) * Real.cos (ω_log * Real.log t) +
                (4 / 3) * ω_log * Real.sin (ω_log * Real.log t))) := by rw [hpow2]; ring
      have hode : (t ^ (-(13 / 6 : ℝ)) *
          (((7 / 36 - ω_log ^ 2) * Real.cos (ω_log * Real.log t) +
            (4 / 3) * ω_log * Real.sin (ω_log * Real.log t)))) +
          (4 / (3 * t)) * d1 t + ((α - 2 / 3) / t ^ 2) * deltaDustOsc α t = 0 := by
        have hosc : deltaDustOsc α t = t ^ (-(1 / 6 : ℝ)) * Real.cos (ω_log * Real.log t) := rfl
        rw [hosc]
        dsimp only [d1]
        calc (t ^ (-(13 / 6 : ℝ)) *
              (((7 / 36 - ω_log ^ 2) * Real.cos (ω_log * Real.log t) +
                (4 / 3) * ω_log * Real.sin (ω_log * Real.log t)))) +
              (4 / (3 * t)) * (t ^ (-(7 / 6 : ℝ)) *
                (-(1 / 6 : ℝ) * Real.cos (ω_log * Real.log t) - ω_log * Real.sin (ω_log * Real.log t))) +
              ((α - 2 / 3) / t ^ 2) * (t ^ (-(1 / 6 : ℝ)) * Real.cos (ω_log * Real.log t))
            = t ^ (-(13 / 6 : ℝ)) * (((7 / 36 - ω_log ^ 2) * Real.cos (ω_log * Real.log t) +
                (4 / 3) * ω_log * Real.sin (ω_log * Real.log t))) +
              (4 / 3) * (t ^ (-(7 / 6 : ℝ)) / t) *
                (-(1 / 6 : ℝ) * Real.cos (ω_log * Real.log t) - ω_log * Real.sin (ω_log * Real.log t)) +
              (α - 2 / 3) * (t ^ (-(1 / 6 : ℝ)) / t ^ 2) * Real.cos (ω_log * Real.log t) := by ring
          _ = t ^ (-(13 / 6 : ℝ)) * ((7 / 36 - ω_log ^ 2 - 2 / 9 + α - 2 / 3) * Real.cos (ω_log * Real.log t)) := by
                rw [hpow2, hpow0]; ring
          _ = 0 := by rw [hω2]; ring
      exact ⟨hd1_proof, hd2_proof, hode⟩
    · intro t ht
      have htp : 0 ≤ t ^ (-(1 / 6 : ℝ)) := (Real.rpow_pos_of_pos ht _).le
      unfold deltaDustOsc
      rw [abs_mul, abs_of_nonneg htp]
      exact mul_le_of_le_one_right htp (Real.abs_cos_le_one _)
    · have hlim_pow : Tendsto (fun t : ℝ => t ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim_pow
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htp : 0 ≤ t ^ (-(1 / 6 : ℝ)) := (Real.rpow_pos_of_pos ht _).le
      dsimp only [Function.comp_apply]
      unfold deltaDustOsc
      rw [abs_mul, abs_of_nonneg htp]
      exact mul_le_of_le_one_right htp (Real.abs_cos_le_one _)
  · intro α1 α2 hα1 _hα2
    have hD_gt : 1 / 9 < 1 / 9 + 4 * (2 / 3 - α1) := by linarith
    have hsqrt_gt : (1 / 3 : ℝ) < Real.sqrt (1 / 9 + 4 * (2 / 3 - α1)) := by
      rw [show (1 / 3 : ℝ) = Real.sqrt (1 / 9) by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) hD_gt
    have hp_pos : 0 < pPlusFLRW α1 := by unfold pPlusFLRW; linarith
    have hpow_pos : 0 < pPlusFLRW α1 + 1 / 6 := by linarith
    have hrat : ∀ t : ℝ, 0 < t → deltaDustGrow α1 t / t ^ (-(1 / 6 : ℝ)) = t ^ (pPlusFLRW α1 + 1 / 6) := by
      intro t ht
      unfold deltaDustGrow
      rw [Real.rpow_neg ht.le, div_inv_eq_mul, ← Real.rpow_add ht]
    refine ⟨hrat, ?_⟩
    exact (tendsto_rpow_atTop hpow_pos).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (hrat t ht).symm)

/-- **Section 1 Headline Theorem (`CRY-139`, `shape, not a result`):**
Exact `864`-site `FCC12` discrete Laplacian plane-wave spectrum (`-omega_FCC(k)^2 in [-4, 0]`),
zero-mean Poisson conservation and `green0FCC` Fourier/convolution inversion, exact `18` collapsing
vs `845` acoustic mode split at `k_J = 4/5`, and exact `HasDerivAt` ODE solutions for the static
Jeans ODE and the expanding dust-FLRW Euler-Cauchy ODE (constant `alpha`, corresponding to
`c_s^2 proportional to a^{-1}`): power-law clumping `t^{p_+}` vs damped acoustic decay
`t^{-1/6} cos` with unbounded contrast amplification `t^{p_+ + 1/6} -> +infty`. -/
theorem StructureFormation_FCC12JeansInstability_And_DustFLRWClumping_CRY139 :
    ((∀ (k : FCCBrillouin864) (x : FCC12),
        (1 / 4 : ℂ) * lapFCC_C (fccMode k) x = -((omegaFCC_grid k ^ 2 : ℝ) : ℂ) * fccMode k x ∧
        (1 / 4 : ℝ) * lapFCC (fun y => (fccMode k y).re) x = -(omegaFCC_grid k ^ 2) * (fccMode k x).re ∧
        (1 / 4 : ℝ) * lapFCC (fun y => (fccMode k y).im) x = -(omegaFCC_grid k ^ 2) * (fccMode k x).im) ∧
      (∀ (k : Fin 3 → ℝ) (x : ℤ × ℤ × ℤ),
        (1 / 4 : ℂ) * lapFCC_Z3 (fccModeZ3 k) x = -((omegaFCC (k 0) (k 1) (k 2) ^ 2 : ℝ) : ℂ) * fccModeZ3 k x ∧
        0 ≤ omegaFCC (k 0) (k 1) (k 2) ^ 2 ∧ omegaFCC (k 0) (k 1) (k 2) ^ 2 ≤ 4)) ∧
    ((∀ δ : FCC12 → ℝ, ∑ x : FCC12, lapFCC δ x = 0) ∧
      (∀ (k : FCCBrillouin864), k ≠ (0, 0, 0) → ∀ (G ρ₀ a δ_k : ℝ) (x : FCC12),
        let Φ_k : FCC12 → ℂ := fun y => -(((4 * Real.pi * G * ρ₀ * a ^ 2 / omegaFCC_grid k ^ 2) * δ_k : ℝ) : ℂ) * fccMode k y
        (1 / 4 : ℂ) * lapFCC_C Φ_k x = ((4 * Real.pi * G * ρ₀ * a ^ 2 * δ_k : ℝ) : ℂ) * fccMode k x) ∧
      (∀ (k : FCCBrillouin864), k ≠ (0, 0, 0) →
        ((omegaFCC_grid k ^ 2 : ℝ) : ℂ) * ∑ x : FCC12, (green0FCC x : ℂ) * star (fccMode k x) = 3) ∧
      (∀ (G ρ₀ a : ℝ) (δ : FCC12 → ℝ), ∑ y : FCC12, δ y = 0 →
        ∀ x : FCC12, (1 / 4 : ℝ) * lapFCC (Phi_grav_FCC G ρ₀ a δ) x = 4 * Real.pi * G * ρ₀ * a ^ 2 * δ x)) ∧
    ((∀ c_s ω k_J : ℝ,
        (c_s ^ 2 * ω ^ 2 < k_J ^ 2 →
          let γ := Real.sqrt (k_J ^ 2 - c_s ^ 2 * ω ^ 2)
          0 < γ ∧
          (∀ t : ℝ,
            HasDerivAt (deltaStaticGrow γ) (γ * Real.sinh (γ * t)) t ∧
            HasDerivAt (fun s => γ * Real.sinh (γ * s))
              ((k_J ^ 2 - c_s ^ 2 * ω ^ 2) * deltaStaticGrow γ t) t ∧
            (k_J ^ 2 - c_s ^ 2 * ω ^ 2) * deltaStaticGrow γ t +
              (c_s ^ 2 * ω ^ 2 - k_J ^ 2) * deltaStaticGrow γ t = 0) ∧
          Tendsto (deltaStaticGrow γ) atTop atTop) ∧
        (k_J ^ 2 < c_s ^ 2 * ω ^ 2 →
          let Ω := Real.sqrt (c_s ^ 2 * ω ^ 2 - k_J ^ 2)
          0 < Ω ∧
          (∀ t : ℝ,
            HasDerivAt (deltaStaticOsc Ω) (-Ω * Real.sin (Ω * t)) t ∧
            HasDerivAt (fun s => -Ω * Real.sin (Ω * s))
              (-(c_s ^ 2 * ω ^ 2 - k_J ^ 2) * deltaStaticOsc Ω t) t ∧
            -(c_s ^ 2 * ω ^ 2 - k_J ^ 2) * deltaStaticOsc Ω t +
              (c_s ^ 2 * ω ^ 2 - k_J ^ 2) * deltaStaticOsc Ω t = 0) ∧
          ∀ t : ℝ, |deltaStaticOsc Ω t| ≤ 1)) ∧
      ((((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).filter (fun k => fccModeCollapses k = true)).card = 18 ∧
       (((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).filter (fun k => fccModeCollapses k = false)).card = 845 ∧
       (∀ k ∈ (Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0),
         (fccModeCollapses k = true → omegaFCC_grid k ^ 2 < 16 / 25) ∧
         (fccModeCollapses k = false → 16 / 25 < omegaFCC_grid k ^ 2)) ∧
       omegaFCC_grid (0, 0, 1) ^ 2 = (2 * Real.sin (Real.pi / 12)) ^ 2 ∧
       omegaFCC_grid (6, 0, 0) ^ 2 = 4)) ∧
    ((∀ α : ℝ, α < 2 / 3 →
        0 < pPlusFLRW α ∧ (α = 0 → pPlusFLRW 0 = 2 / 3) ∧
        (∀ t : ℝ, 0 < t →
          HasDerivAt (deltaDustGrow α) (pPlusFLRW α * t ^ (pPlusFLRW α - 1)) t ∧
          HasDerivAt (fun s => pPlusFLRW α * s ^ (pPlusFLRW α - 1))
            (pPlusFLRW α * (pPlusFLRW α - 1) * t ^ (pPlusFLRW α - 2)) t ∧
          (pPlusFLRW α * (pPlusFLRW α - 1) * t ^ (pPlusFLRW α - 2)) +
            (4 / (3 * t)) * (pPlusFLRW α * t ^ (pPlusFLRW α - 1)) +
            ((α - 2 / 3) / t ^ 2) * deltaDustGrow α t = 0) ∧
        Tendsto (deltaDustGrow α) atTop atTop) ∧
      (∀ α : ℝ, 25 / 36 < α →
        let ω_log := Real.sqrt (α - 25 / 36)
        0 < ω_log ∧
        (∀ t : ℝ, 0 < t →
          let d1 := fun s => s ^ (-(7 / 6 : ℝ)) *
            (-(1 / 6 : ℝ) * Real.cos (ω_log * Real.log s) - ω_log * Real.sin (ω_log * Real.log s))
          HasDerivAt (deltaDustOsc α) (d1 t) t ∧
          HasDerivAt d1
            (t ^ (-(13 / 6 : ℝ)) *
              (((7 / 36 - ω_log ^ 2) * Real.cos (ω_log * Real.log t) +
                (4 / 3) * ω_log * Real.sin (ω_log * Real.log t)))) t ∧
          (t ^ (-(13 / 6 : ℝ)) *
              (((7 / 36 - ω_log ^ 2) * Real.cos (ω_log * Real.log t) +
                (4 / 3) * ω_log * Real.sin (ω_log * Real.log t)))) +
            (4 / (3 * t)) * d1 t + ((α - 2 / 3) / t ^ 2) * deltaDustOsc α t = 0) ∧
        (∀ t : ℝ, 0 < t → |deltaDustOsc α t| ≤ t ^ (-(1 / 6 : ℝ))) ∧
        Tendsto (deltaDustOsc α) atTop (𝓝 0)) ∧
      (∀ α1 α2 : ℝ, α1 < 2 / 3 → 25 / 36 < α2 →
        (∀ t : ℝ, 0 < t → deltaDustGrow α1 t / t ^ (-(1 / 6 : ℝ)) = t ^ (pPlusFLRW α1 + 1 / 6)) ∧
        Tendsto (fun t : ℝ => deltaDustGrow α1 t / t ^ (-(1 / 6 : ℝ))) atTop atTop)) := by
  refine ⟨⟨fccMode_lap_eigen, fun k x => ⟨fccModeZ3_lap_eigen k x, omegaFCC_sq_bounds (k 0) (k 1) (k 2)⟩⟩,
    ⟨DiscreteCosmology.Friedmann_FCC12ZeroFlux_FLRWEinsteinTensor_And_ExactSolutions.1.2,
     ?_, fun k hk => green0FCC_fourier_inversion hk, phi_grav_FCC_poisson⟩,
    ⟨static_jeans_ode_solutions, ?_⟩, dust_flrw_jeans_solutions⟩
  · intro k hk G ρ₀ a δ_k x Φ_k
    have hω_pos : 0 < omegaFCC_grid k := PlancksLaw.FCC12_Discrete_Blackbody_Sum.2.2.1 k hk
    have hω_ne : (omegaFCC_grid k : ℂ) ≠ 0 := by exact_mod_cast hω_pos.ne'
    have hlin : lapFCC_C Φ_k x = -(((4 * Real.pi * G * ρ₀ * a ^ 2 / omegaFCC_grid k ^ 2) * δ_k : ℝ) : ℂ) *
        lapFCC_C (fccMode k) x := by
      dsimp only [Φ_k]
      unfold lapFCC_C divFCC d0FCC
      simp_rw [← mul_sub, ← Finset.mul_sum]
    rw [hlin, mul_left_comm, (fccMode_lap_eigen k x).1]
    push_cast
    field_simp [hω_ne]
  · obtain ⟨h18, h845, hsplit, h001, _, h600⟩ := fcc_jeans_mode_counts_and_extremes
    exact ⟨h18, h845, hsplit, h001, h600⟩


/-! ## §2. The Atomic Nucleus (`CRY-158`): `64 = 20 + 40 + 4` `SU(4)` Projectors, `FCC12` Yukawa Deuteron vs Unbound Singlet, `FCC` Saturation (`N_bonds < 6 A`), & Ellipsoidal Bohr-Wheeler Fission -/

/-- Exact denominator `24642859837115520` of the `44`-orbit `O_h` Yukawa Green's function (`μ = 1/2`) on `FCC12`. -/
def yukawaDenom : ℕ := 24642859837115520

/-- Exact `44`-orbit `O_h`-symmetric `FCC12` Yukawa Green's numerators (`yukawaDenom * G_Y(x; μ = 1/2)`). -/
def yukawaOrd3 : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 0 => 21591008597979752
  | 0, 0, 2 => 829058156776812
  | 0, 0, 4 => 83715116077452
  | 0, 0, 6 => 20807068425016
  | 0, 1, 1 => 2345900910359170
  | 0, 1, 3 => 216367365979308
  | 0, 1, 5 => 29983196744490
  | 0, 2, 2 => 368985856119226
  | 0, 2, 4 => 54887459065938
  | 0, 2, 6 => 15725899322516
  | 0, 3, 3 => 74218350354040
  | 0, 3, 5 => 15976266351708
  | 0, 4, 4 => 18032645096026
  | 0, 4, 6 => 7444470283348
  | 0, 5, 5 => 6183338349730
  | 0, 6, 6 => 4165522869960
  | 1, 1, 2 => 546699811574567
  | 1, 1, 4 => 67581122566647
  | 1, 1, 6 => 18060113104830
  | 1, 2, 3 => 123783650704574
  | 1, 2, 5 => 21681771722247
  | 1, 3, 4 => 30336808286294
  | 1, 3, 6 => 10561125273348
  | 1, 4, 5 => 9197055472007
  | 1, 5, 6 => 4718686206310
  | 2, 2, 2 => 167963827368003
  | 2, 2, 4 => 36594833989139
  | 2, 2, 6 => 11982955635454
  | 2, 3, 3 => 45552023856300
  | 2, 3, 5 => 11855023771094
  | 2, 4, 4 => 12936235625043
  | 2, 4, 6 => 5843319224790
  | 2, 5, 5 => 4870858140407
  | 2, 6, 6 => 3387104379644
  | 3, 3, 4 => 14922830589420
  | 3, 3, 6 => 6414788906920
  | 3, 4, 5 => 5498608070654
  | 3, 5, 6 => 3112097076948
  | 4, 4, 4 => 5718181027139
  | 4, 4, 6 => 3137712151774
  | 4, 5, 5 => 2670858404967
  | 4, 6, 6 => 2008477012060
  | 5, 5, 6 => 1748833313310
  | 6, 6, 6 => 1399066650648
  | _, _, _ => 0

/-- Evaluate `yukawaOrd3` on `(i, j, k)` via `fold12` and `O_h` sorting. -/
def yukawaNat (i j k : ℕ) : ℤ :=
  let a := fold12 i
  let b := fold12 j
  let c := fold12 k
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  let (x', z1) := if x ≤ c then (x, c) else (c, x)
  let (y', z') := if y ≤ z1 then (y, z1) else (z1, y)
  yukawaOrd3 x' y' z'

/-- Sum of `yukawaNat` over the `12` `FCC12` nearest neighbors of `(i, j, k)`. -/
def yukawaShiftSumNat (i j k : ℕ) : ℤ :=
  yukawaNat (i + 1) (j + 1) k + yukawaNat (i + 1) (j + 11) k +
  yukawaNat (i + 1) j (k + 1) + yukawaNat (i + 1) j (k + 11) +
  yukawaNat i (j + 1) (k + 1) + yukawaNat i (j + 1) (k + 11) +
  yukawaNat (i + 11) (j + 11) k + yukawaNat (i + 11) (j + 1) k +
  yukawaNat (i + 11) j (k + 11) + yukawaNat (i + 11) j (k + 1) +
  yukawaNat i (j + 11) (k + 11) + yukawaNat i (j + 11) (k + 1)

/-- Exact periodic `FCC12` Yukawa Green's function `G_Y(x; μ = 1/2)`. -/
noncomputable def yukawaG_FCC (x : FCC12) : ℝ :=
  ((yukawaNat (x.1 0).val (x.1 1).val (x.1 2).val : ℤ) : ℝ) / (yukawaDenom : ℝ)

/-- Effective Yukawa attraction `g_eff = g_0 + g_σ (σ₁·σ₂)(τ₁·τ₂) + g_S (σ₁·σ₂)`. -/
def gEffChannel (g0 gSig gS sd st : ℝ) : ℝ :=
  g0 + gSig * st + gS * sd

/-- `S_3` totally symmetric projector `P_S` on the `64`-dimensional `(SU(4))^3` spin-isospin space `(Fin 4)^3 → ℂ`. -/
noncomputable def PS64 (f : Fin 4 × Fin 4 × Fin 4 → ℂ) (p : Fin 4 × Fin 4 × Fin 4) : ℂ :=
  (1 / 6 : ℂ) * (f p + f (p.2.1, p.1, p.2.2) + f (p.1, p.2.2, p.2.1) +
    f (p.2.2, p.2.1, p.1) + f (p.2.1, p.2.2, p.1) + f (p.2.2, p.1, p.2.1))

/-- `S_3` mixed-symmetry projector `P_M` (`dim = 40`) on `(Fin 4)^3 → ℂ`. -/
noncomputable def PM64 (f : Fin 4 × Fin 4 × Fin 4 → ℂ) (p : Fin 4 × Fin 4 × Fin 4) : ℂ :=
  (1 / 3 : ℂ) * (2 * f p - f (p.2.1, p.2.2, p.1) - f (p.2.2, p.1, p.2.1))

/-- `S_3` totally antisymmetric projector `P_A` (`dim = 4`) on `(Fin 4)^3 → ℂ`. -/
noncomputable def PA64 (f : Fin 4 × Fin 4 × Fin 4 → ℂ) (p : Fin 4 × Fin 4 × Fin 4) : ℂ :=
  (1 / 6 : ℂ) * (f p - f (p.2.1, p.1, p.2.2) - f (p.1, p.2.2, p.2.1) -
    f (p.2.2, p.2.1, p.1) + f (p.2.1, p.2.2, p.1) + f (p.2.2, p.1, p.2.1))

/-- `665`-site Dirichlet `FCC12` interior box `max(|x|, |y|, |z|) < 6` (`p_j = x_j + 5 ∈ [0..10]`, `x+y+z` even). -/
abbrev DirFCC := { p : Fin 11 × Fin 11 × Fin 11 // (p.1.val + p.2.1.val + p.2.2.val) % 2 = 1 }

/-- Origin `(0, 0, 0)` in `DirFCC` coordinates `(5, 5, 5)`. -/
def dirOrigin : DirFCC := ⟨(5, 5, 5), by decide⟩

/-- Convert `DirFCC` point to canonical `O_h` coordinates `(a, b, c)` with `0 ≤ a ≤ b ≤ c ≤ 5`. -/
def dirAbsOrb (p : Fin 11 × Fin 11 × Fin 11) : ℕ × ℕ × ℕ :=
  let a := if p.1.val ≤ 5 then 5 - p.1.val else p.1.val - 5
  let b := if p.2.1.val ≤ 5 then 5 - p.2.1.val else p.2.1.val - 5
  let c := if p.2.2.val ≤ 5 then 5 - p.2.2.val else p.2.2.val - 5
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  let (x', z1) := if x ≤ c then (x, c) else (c, x)
  let (y', z') := if y ≤ z1 then (y, z1) else (z1, y)
  (x', y', z')

/-- Embed `DirFCC` into `FCC12`. -/
def dirToFCC12 (p : DirFCC) : FCC12 :=
  ⟨![((p.1.1.val + 7 : ℕ) : ZMod 12), ((p.1.2.1.val + 7 : ℕ) : ZMod 12),
     ((p.1.2.2.val + 7 : ℕ) : ZMod 12)], by
    show halfMod12 _ = 0
    unfold halfMod12
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hp := p.2
    have hcast : (((p.1.1.val + 7 : ℕ) : ZMod 12) + ((p.1.2.1.val + 7 : ℕ) : ZMod 12) +
        ((p.1.2.2.val + 7 : ℕ) : ZMod 12)) =
        ((p.1.1.val + p.1.2.1.val + p.1.2.2.val + 21 : ℕ) : ZMod 12) := by
      push_cast; ring
    rw [hcast, map_natCast, ZMod.natCast_eq_zero_iff]
    exact ⟨(p.1.1.val + p.1.2.1.val + p.1.2.2.val + 21) / 2, by omega⟩⟩

/-- Neighbor lookup on `DirFCC` returning `none` when exiting the Dirichlet boundary `max(|x|,|y|,|z|) = 6`. -/
def dirShiftOpt (p : DirFCC) (e : Fin 12) : Option DirFCC :=
  let nx : ℤ := (p.1.1.val : ℤ) + fccShiftsZ e 0
  let ny : ℤ := (p.1.2.1.val : ℤ) + fccShiftsZ e 1
  let nz : ℤ := (p.1.2.2.val : ℤ) + fccShiftsZ e 2
  if h : 0 ≤ nx ∧ nx < 11 ∧ 0 ≤ ny ∧ ny < 11 ∧ 0 ≤ nz ∧ nz < 11 ∧
      (nx.toNat + ny.toNat + nz.toNat) % 2 = 1 then
    some ⟨(⟨nx.toNat, by omega⟩, ⟨ny.toNat, by omega⟩, ⟨nz.toNat, by omega⟩), h.2.2.2.2.2.2⟩
  else none

/-- Exact `665`-site Dirichlet two-nucleon Yukawa + repulsive-core Hamiltonian `H_NN_dir V_core g_eff`. -/
noncomputable def H_NN_dir (Vcore g_eff : ℝ) (ψ : DirFCC → ℝ) (p : DirFCC) : ℝ :=
  12 * ψ p - (∑ e : Fin 12, match dirShiftOpt p e with | some q => ψ q | none => 0) +
    (if p = dirOrigin then Vcore else -g_eff * yukawaG_FCC (dirToFCC12 p)) * ψ p

/-- `28`-orbit integer Doob positivity witness `φ_sing` (`(S=0, I=1)` singlet, `Vcore = 80, g = 30`). -/
def phiSingletOrb : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 0 => 1308 | 0, 0, 2 => 7917 | 0, 0, 4 => 2981 | 0, 1, 1 => 10000
  | 0, 1, 3 => 4698 | 0, 1, 5 => 1324 | 0, 2, 2 => 5575 | 0, 2, 4 => 2388
  | 0, 3, 3 => 2823 | 0, 3, 5 => 880  | 0, 4, 4 => 1195 | 0, 5, 5 => 293
  | 1, 1, 2 => 6585 | 1, 1, 4 => 2668 | 1, 2, 3 => 3626 | 1, 2, 5 => 1085
  | 1, 3, 4 => 1724 | 1, 4, 5 => 563  | 2, 2, 2 => 4182 | 2, 2, 4 => 1937
  | 2, 3, 3 => 2272 | 2, 3, 5 => 729  | 2, 4, 4 => 990  | 2, 5, 5 => 246
  | 3, 3, 4 => 1151 | 3, 4, 5 => 387  | 4, 4, 4 => 525  | 4, 5, 5 => 133
  | _, _, _ => 1

/-- `28`-orbit integer trial state `ψ_deut` (`(S=1, I=0)` deuteron, `Vcore = 80, g = 40, 50`). -/
def psiDeutOrb : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 0 => 13 | 0, 0, 2 => 72 | 0, 0, 4 => 22 | 0, 1, 1 => 100
  | 0, 1, 3 => 37 | 0, 1, 5 => 9  | 0, 2, 2 => 46 | 0, 2, 4 => 17
  | 0, 3, 3 => 20 | 0, 3, 5 => 6  | 0, 4, 4 => 8  | 0, 5, 5 => 2
  | 1, 1, 2 => 57 | 1, 1, 4 => 19 | 1, 2, 3 => 27 | 1, 2, 5 => 7
  | 1, 3, 4 => 12 | 1, 4, 5 => 4  | 2, 2, 2 => 32 | 2, 2, 4 => 13
  | 2, 3, 3 => 16 | 2, 3, 5 => 5  | 2, 4, 4 => 6  | 2, 5, 5 => 1
  | 3, 3, 4 => 7  | 3, 4, 5 => 2  | 4, 4, 4 => 3  | 4, 5, 5 => 1
  | _, _, _ => 0

noncomputable def phiSinglet (p : DirFCC) : ℝ :=
  let o := dirAbsOrb p.1
  (phiSingletOrb o.1 o.2.1 o.2.2 : ℝ)

noncomputable def psiDeuteron (p : DirFCC) : ℝ :=
  let o := dirAbsOrb p.1
  (psiDeutOrb o.1 o.2.1 o.2.2 : ℝ)

/-- Exact integer `3D` shift vectors on `ℤ × ℤ × ℤ` (`0..5` lexicographically positive, `6..11` negative). -/
def fccShifts3Z (e : Fin 12) : ℤ × ℤ × ℤ :=
  (fccShiftsZ e 0, fccShiftsZ e 1, fccShiftsZ e 2)

/-- Exact undirected nearest-neighbor bond count on any finite `FCC` cluster `S : Finset (ℤ × ℤ × ℤ)`. -/
def fccClusterBonds (S : Finset (ℤ × ℤ × ℤ)) : ℕ :=
  ∑ x ∈ S, (Finset.univ.filter fun e : Fin 6 => x + fccShifts3Z (Fin.castAdd 6 e) ∈ S).card

/-- Compact `A = 4` `FCC` cluster (`5` bonds). -/
def fccClusterA4 : Finset (ℤ × ℤ × ℤ) :=
  {(0, 0, 0), (1, 1, 0), (1, -1, 0), (1, 0, 1)}

/-- Compact `A = 13` `FCC` central-site + `12`-NN shell cluster (`36` bonds). -/
def fccClusterA13 : Finset (ℤ × ℤ × ℤ) :=
  insert (0, 0, 0) (Finset.univ.image fccShifts3Z)

/-- Volume-preserving prolate ellipsoid (`a = R(1 + ε), b = R(1 + ε)^(-1/2)`) surface area integrand. -/
noncomputable def ellipSurfIntegrand (ε x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2)

/-- First `ε`-derivative integrand of `ellipSurfIntegrand`. -/
noncomputable def ellipSurfIntegrand_d1 (ε x : ℝ) : ℝ :=
  let w := (1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2
  let w1 := (1 - x ^ 2) - 2 * x ^ 2 / (1 + ε) ^ 3
  w1 / (4 * Real.sqrt w)

/-- Second `ε`-derivative integrand of `ellipSurfIntegrand`. -/
noncomputable def ellipSurfIntegrand_d2 (ε x : ℝ) : ℝ :=
  let w := (1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2
  let w1 := (1 - x ^ 2) - 2 * x ^ 2 / (1 + ε) ^ 3
  let w2 := 6 * x ^ 2 / (1 + ε) ^ 4
  (2 * w * w2 - w1 ^ 2) / (8 * w * Real.sqrt w)

/-- Dimensionless surface-area ratio `S(ε) / S(0)` of the volume-preserving prolate ellipsoid. -/
noncomputable def ellipSurfFactor (ε : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ellipSurfIntegrand ε x

/-- Exact `ε`-derivative `d/dε ellipSurfFactor ε`. -/
noncomputable def ellipSurfFactor_d1 (ε : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ellipSurfIntegrand_d1 ε x

/-- Volume-preserving prolate ellipsoid Coulomb self-energy integrand. -/
noncomputable def ellipCoulIntegrand (ε t : ℝ) : ℝ :=
  1 / Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2))

/-- First `ε`-derivative integrand of `ellipCoulIntegrand`. -/
noncomputable def ellipCoulIntegrand_d1 (ε t : ℝ) : ℝ :=
  let v := (1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)
  let v1 := 2 * (1 + ε) * t ^ 2 - (1 - t ^ 2) / (1 + ε) ^ 2;
  -(v1 / (2 * v * Real.sqrt v))

/-- Second `ε`-derivative integrand of `ellipCoulIntegrand`. -/
noncomputable def ellipCoulIntegrand_d2 (ε t : ℝ) : ℝ :=
  let v := (1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)
  let v1 := 2 * (1 + ε) * t ^ 2 - (1 - t ^ 2) / (1 + ε) ^ 2
  let v2 := 2 * t ^ 2 + 2 * (1 - t ^ 2) / (1 + ε) ^ 3
  (3 * v1 ^ 2 - 2 * v * v2) / (4 * v ^ 2 * Real.sqrt v)

/-- Dimensionless Coulomb self-energy ratio `E_C(ε) / E_C(0)` of the volume-preserving prolate ellipsoid. -/
noncomputable def ellipCoulFactor (ε : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ellipCoulIntegrand ε t

/-- Exact `ε`-derivative `d/dε ellipCoulFactor ε`. -/
noncomputable def ellipCoulFactor_d1 (ε : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ellipCoulIntegrand_d1 ε t

private lemma yukawa_864_lap :
    ∀ (i : Fin 12) (j : Fin 12) (k : Fin 6),
      15 * yukawaNat i.val j.val (2 * k.val + (i.val + j.val) % 2) -
        yukawaShiftSumNat i.val j.val (2 * k.val + (i.val + j.val) % 2) =
        if i = 0 ∧ j = 0 ∧ k = 0 then (12 * (yukawaDenom : ℤ)) else 0 := by
  decide +kernel

private lemma yukawa_864_sum :
    ((List.finRange 12).map fun i : Fin 12 =>
      ((List.finRange 12).map fun j : Fin 12 =>
        ((List.finRange 6).map fun k : Fin 6 =>
          yukawaNat i.val j.val (2 * k.val + (i.val + j.val) % 2)).sum).sum).sum =
        4 * (yukawaDenom : ℤ) := by
  decide +kernel

private lemma yukawa_864_pos :
    ∀ (i : Fin 12) (j : Fin 12) (k : Fin 6),
      0 < yukawaNat i.val j.val (2 * k.val + (i.val + j.val) % 2) := by
  decide +kernel

private lemma yukawa_864_max :
    ∀ (i : Fin 12) (j : Fin 12) (k : Fin 6),
      ¬ (i = 0 ∧ j = 0 ∧ k = 0) →
        yukawaNat i.val j.val (2 * k.val + (i.val + j.val) % 2) < (21591008597979752 : ℤ) := by
  decide +kernel

private def fccSiteNat' (i j : Fin 12) (k : Fin 6) : Grid12 :=
  ![((i.val : ℕ) : ZMod 12), ((j.val : ℕ) : ZMod 12),
    ((2 * k.val + (i.val + j.val) % 2 : ℕ) : ZMod 12)]

private lemma fccSiteNat'_mem (i j : Fin 12) (k : Fin 6) :
    fccSiteNat' i j k ∈ fccSumHom.ker := by
  show halfMod12 (fccSiteNat' i j k 0 + fccSiteNat' i j k 1 + fccSiteNat' i j k 2) = 0
  unfold fccSiteNat' halfMod12
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hcast : ((i.val : ZMod 12) + (j.val : ZMod 12) +
      ((2 * k.val + (i.val + j.val) % 2 : ℕ) : ZMod 12)) =
      ((i.val + j.val + (2 * k.val + (i.val + j.val) % 2) : ℕ) : ZMod 12) := by
    push_cast; ring
  rw [hcast, map_natCast, ZMod.natCast_eq_zero_iff]
  exact ⟨(i.val + j.val) / 2 + k.val + (i.val + j.val) % 2, by omega⟩

private def fccEquivNat' : (Fin 12 × Fin 12 × Fin 6) ≃ FCC12 where
  toFun p := ⟨fccSiteNat' p.1 p.2.1 p.2.2, fccSiteNat'_mem p.1 p.2.1 p.2.2⟩
  invFun x :=
    (⟨(x.1 0).val, ZMod.val_lt (x.1 0)⟩,
     ⟨(x.1 1).val, ZMod.val_lt (x.1 1)⟩,
     ⟨(x.1 2).val / 2, by have h := ZMod.val_lt (x.1 2); omega⟩)
  left_inv p := by
    rcases p with ⟨i, j, k⟩
    ext
    · simp [fccSiteNat', ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    · simp [fccSiteNat', ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
    · simp only [fccSiteNat', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ZMod.val_natCast]
      have hlt : 2 * k.val + (i.val + j.val) % 2 < 12 := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
  right_inv x := by
    ext a
    rcases fin3_cases a with rfl | rfl | rfl
    · simp [fccSiteNat']
    · simp [fccSiteNat']
    · simp only [fccSiteNat', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hx : halfMod12 (x.1 0 + x.1 1 + x.1 2) = 0 := x.2
      unfold halfMod12 at hx
      have hcast : x.1 0 + x.1 1 + x.1 2 =
          (((x.1 0).val + (x.1 1).val + (x.1 2).val : ℕ) : ZMod 12) := by
        push_cast; simp only [ZMod.natCast_zmod_val]
      rw [hcast, map_natCast, ZMod.natCast_eq_zero_iff] at hx
      have heven : 2 * ((x.1 2).val / 2) + ((x.1 0).val + (x.1 1).val) % 2 = (x.1 2).val := by
        rcases hx with ⟨q, hq⟩; omega
      rw [heven, ZMod.natCast_zmod_val]

private lemma yukawaNat_mod (a b c : ℕ) :
    yukawaNat (a % 12) (b % 12) (c % 12) = yukawaNat a b c := by
  unfold yukawaNat fold12
  simp only [Nat.mod_mod]

private lemma yukawaG_FCC_props :
    (∀ x : FCC12, (1 / 12 : ℝ) * (-lapFCC yukawaG_FCC x) + (1 / 4 : ℝ) * yukawaG_FCC x =
      if x = 0 then 1 else 0) ∧
    ∑ x : FCC12, yukawaG_FCC x = 4 ∧
    (∀ x : FCC12, 0 < yukawaG_FCC x) ∧
    (∀ x : FCC12, x ≠ 0 → yukawaG_FCC x < yukawaG_FCC 0) := by
  have hlap_chk := yukawa_864_lap
  have hsum_chk := yukawa_864_sum
  have hpos_chk := yukawa_864_pos
  have hmax_chk := yukawa_864_max
  have heq0 : fccEquivNat' (0, 0, 0) = 0 := by
    ext m; fin_cases m <;> simp [fccEquivNat', fccSiteNat']
  have hsum_G : ∑ x : FCC12, yukawaG_FCC x = 4 := by
    have h0 : ∑ x : FCC12, yukawaNat (x.1 0).val (x.1 1).val (x.1 2).val = 4 * (yukawaDenom : ℤ) := by
      rw [← Equiv.sum_comp fccEquivNat']
      simp only [Fintype.sum_prod_type]
      have hev : ∀ (i : Fin 12) (j : Fin 12) (k : Fin 6),
          yukawaNat ((fccEquivNat' (i, j, k)).1 0).val ((fccEquivNat' (i, j, k)).1 1).val
            ((fccEquivNat' (i, j, k)).1 2).val =
            yukawaNat i.val j.val (2 * k.val + (i.val + j.val) % 2) := by
        intro i j k
        simp only [fccEquivNat', Equiv.coe_fn_mk, fccSiteNat', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ZMod.val_natCast]
        rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt,
          Nat.mod_eq_of_lt (by omega : 2 * k.val + (i.val + j.val) % 2 < 12)]
      simp_rw [hev, Fin.sum_univ_def]
      exact hsum_chk
    unfold yukawaG_FCC
    rw [← Finset.sum_div, ← Int.cast_sum, h0]
    have hd : (yukawaDenom : ℝ) ≠ 0 := by unfold yukawaDenom; norm_num
    push_cast; field_simp [hd]
  have hlap_eval : ∀ x : FCC12,
      (1 / 12 : ℝ) * (-lapFCC yukawaG_FCC x) + (1 / 4 : ℝ) * yukawaG_FCC x =
      ((15 * yukawaNat (x.1 0).val (x.1 1).val (x.1 2).val -
        yukawaShiftSumNat (x.1 0).val (x.1 1).val (x.1 2).val : ℤ) : ℝ) / (12 * (yukawaDenom : ℝ)) := by
    intro x
    have hlap : -lapFCC yukawaG_FCC x = 12 * yukawaG_FCC x - ∑ e : Fin 12, yukawaG_FCC (x + fccShiftVec e) := by
      unfold lapFCC divFCC d0FCC
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hshift_nat : ∀ e : Fin 12,
        yukawaNat ((x + fccShiftVec e).1 0).val ((x + fccShiftVec e).1 1).val
          ((x + fccShiftVec e).1 2).val =
          yukawaNat ((x.1 0).val + (fccShifts12 e 0).val)
            ((x.1 1).val + (fccShifts12 e 1).val)
            ((x.1 2).val + (fccShifts12 e 2).val) := fun e => by
      have hv : ∀ m : Fin 3, ((x + fccShiftVec e).1 m).val =
          ((x.1 m).val + (fccShifts12 e m).val) % 12 := fun m => by
        change (x.1 m + fccShifts12 e m).val = _; exact ZMod.val_add (x.1 m) (fccShifts12 e m)
      rw [hv 0, hv 1, hv 2, yukawaNat_mod]
    have hshifts_val :
        (∑ e : Fin 12, yukawaNat ((x + fccShiftVec e).1 0).val ((x + fccShiftVec e).1 1).val
          ((x + fccShiftVec e).1 2).val) =
          yukawaShiftSumNat (x.1 0).val (x.1 1).val (x.1 2).val := by
      simp_rw [hshift_nat]
      rw [Fin.sum_univ_def]
      have hfin12 : List.finRange 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
      have h0 : (fccShifts12 0 0).val = 1 ∧ (fccShifts12 0 1).val = 1 ∧ (fccShifts12 0 2).val = 0 := by decide
      have h1 : (fccShifts12 1 0).val = 1 ∧ (fccShifts12 1 1).val = 11 ∧ (fccShifts12 1 2).val = 0 := by decide
      have h2 : (fccShifts12 2 0).val = 1 ∧ (fccShifts12 2 1).val = 0 ∧ (fccShifts12 2 2).val = 1 := by decide
      have h3 : (fccShifts12 3 0).val = 1 ∧ (fccShifts12 3 1).val = 0 ∧ (fccShifts12 3 2).val = 11 := by decide
      have h4 : (fccShifts12 4 0).val = 0 ∧ (fccShifts12 4 1).val = 1 ∧ (fccShifts12 4 2).val = 1 := by decide
      have h5 : (fccShifts12 5 0).val = 0 ∧ (fccShifts12 5 1).val = 1 ∧ (fccShifts12 5 2).val = 11 := by decide
      have h6 : (fccShifts12 6 0).val = 11 ∧ (fccShifts12 6 1).val = 11 ∧ (fccShifts12 6 2).val = 0 := by decide
      have h7 : (fccShifts12 7 0).val = 11 ∧ (fccShifts12 7 1).val = 1 ∧ (fccShifts12 7 2).val = 0 := by decide
      have h8 : (fccShifts12 8 0).val = 11 ∧ (fccShifts12 8 1).val = 0 ∧ (fccShifts12 8 2).val = 11 := by decide
      have h9 : (fccShifts12 9 0).val = 11 ∧ (fccShifts12 9 1).val = 0 ∧ (fccShifts12 9 2).val = 1 := by decide
      have h10 : (fccShifts12 10 0).val = 0 ∧ (fccShifts12 10 1).val = 11 ∧ (fccShifts12 10 2).val = 11 := by decide
      have h11 : (fccShifts12 11 0).val = 0 ∧ (fccShifts12 11 1).val = 11 ∧ (fccShifts12 11 2).val = 1 := by decide
      rw [hfin12]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
        h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2,
        h6.1, h6.2.1, h6.2.2, h7.1, h7.2.1, h7.2.2, h8.1, h8.2.1, h8.2.2,
        h9.1, h9.2.1, h9.2.2, h10.1, h10.2.1, h10.2.2, h11.1, h11.2.1, h11.2.2]
      unfold yukawaShiftSumNat
      ring
    rw [hlap]
    unfold yukawaG_FCC
    rw [← Finset.sum_div, ← Int.cast_sum, hshifts_val]
    push_cast
    ring
  have hcoord : ∀ x : FCC12, ∃ (i j : Fin 12) (k : Fin 6),
      fccEquivNat' (i, j, k) = x ∧ (x.1 0).val = i.val ∧ (x.1 1).val = j.val ∧
      (x.1 2).val = 2 * k.val + (i.val + j.val) % 2 ∧ ((x = 0) ↔ (i = 0 ∧ j = 0 ∧ k = 0)) := fun x => by
    have hx := (fccEquivNat'.apply_symm_apply x).symm
    rcases hijk : fccEquivNat'.symm x with ⟨i, j, k⟩
    rw [hijk] at hx
    refine ⟨i, j, k, hx.symm, ?_, ?_, ?_, ?_⟩
    · rw [hx]; simp [fccEquivNat', fccSiteNat', ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    · rw [hx]; simp [fccEquivNat', fccSiteNat', ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
    · rw [hx]; simp only [fccEquivNat', Equiv.coe_fn_mk, fccSiteNat', Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, ZMod.val_natCast]; omega
    · constructor
      · intro h
        have h0 : fccEquivNat' (i, j, k) = fccEquivNat' (0, 0, 0) := by rw [← hx, h, heq0]
        have hinj := fccEquivNat'.injective h0
        exact ⟨congrArg Prod.fst hinj, congrArg (fun p => p.2.1) hinj, congrArg (fun p => p.2.2) hinj⟩
      · rintro ⟨rfl, rfl, rfl⟩; rw [hx, heq0]
  have hd_pos : (0 : ℝ) < (yukawaDenom : ℝ) := by unfold yukawaDenom; norm_num
  refine ⟨fun x => ?_, hsum_G, fun x => ?_, fun x hx => ?_⟩
  · rcases hcoord x with ⟨i, j, k, _, hx0, hx1, hx2, hxeq⟩
    rw [hlap_eval x, hx0, hx1, hx2, hlap_chk i j k]
    by_cases h0 : x = 0
    · have hijk : i = 0 ∧ j = 0 ∧ k = 0 := hxeq.mp h0
      simp only [h0, hijk, ↓reduceIte]
      push_cast
      exact div_self (mul_ne_zero (by norm_num) hd_pos.ne')
    · have hne : ¬ (i = 0 ∧ j = 0 ∧ k = 0) := fun h => h0 (hxeq.mpr h)
      simp only [h0, hne, ↓reduceIte]; simp
  · rcases hcoord x with ⟨i, j, k, _, hx0, hx1, hx2, _⟩
    unfold yukawaG_FCC
    rw [hx0, hx1, hx2]
    exact div_pos (by exact_mod_cast hpos_chk i j k) hd_pos
  · rcases hcoord x with ⟨i, j, k, _, hx0, hx1, hx2, hxeq⟩
    have hne : ¬ (i = 0 ∧ j = 0 ∧ k = 0) := fun h => hx (hxeq.mpr h)
    have h0val : yukawaNat ((0 : FCC12).1 0).val ((0 : FCC12).1 1).val ((0 : FCC12).1 2).val =
        (21591008597979752 : ℤ) := by decide +kernel
    unfold yukawaG_FCC
    apply div_lt_div_of_pos_right _ hd_pos
    rw [hx0, hx1, hx2, h0val]
    exact_mod_cast hmax_chk i j k hne

private lemma su4_64_projectors :
    (∀ f p, PS64 f p + PM64 f p + PA64 f p = f p) ∧
    (∀ f p, PS64 (PS64 f) p = PS64 f p) ∧
    (∀ f p, PM64 (PM64 f) p = PM64 f p) ∧
    (∀ f p, PA64 (PA64 f) p = PA64 f p) ∧
    (∀ f p, PS64 (PM64 f) p = 0 ∧ PS64 (PA64 f) p = 0 ∧ PM64 (PA64 f) p = 0) ∧
    (∑ p : Fin 4 × Fin 4 × Fin 4, PS64 (fun q => if q = p then 1 else 0) p = 20 ∧
     ∑ p : Fin 4 × Fin 4 × Fin 4, PM64 (fun q => if q = p then 1 else 0) p = 40 ∧
     ∑ p : Fin 4 × Fin 4 × Fin 4, PA64 (fun q => if q = p then 1 else 0) p = 4) := by
  have htr : (∑ p : Fin 4 × Fin 4 × Fin 4,
        ((1 : ℤ) + (if (p.2.1, p.1, p.2.2) = p then 1 else 0) + (if (p.1, p.2.2, p.2.1) = p then 1 else 0) +
         (if (p.2.2, p.2.1, p.1) = p then 1 else 0) + (if (p.2.1, p.2.2, p.1) = p then 1 else 0) +
         (if (p.2.2, p.1, p.2.1) = p then 1 else 0))) = 120 ∧
      (∑ p : Fin 4 × Fin 4 × Fin 4,
        ((2 : ℤ) - (if (p.2.1, p.2.2, p.1) = p then 1 else 0) - (if (p.2.2, p.1, p.2.1) = p then 1 else 0))) = 120 ∧
      (∑ p : Fin 4 × Fin 4 × Fin 4,
        ((1 : ℤ) - (if (p.2.1, p.1, p.2.2) = p then 1 else 0) - (if (p.1, p.2.2, p.2.1) = p then 1 else 0) -
         (if (p.2.2, p.2.1, p.1) = p then 1 else 0) + (if (p.2.1, p.2.2, p.1) = p then 1 else 0) +
         (if (p.2.2, p.1, p.2.1) = p then 1 else 0))) = 24 := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f p; unfold PS64 PM64 PA64; ring
  · intro f p; unfold PS64; ring
  · intro f p; unfold PM64; ring
  · intro f p; unfold PA64; ring
  · intro f p; unfold PS64 PM64 PA64; refine ⟨by ring, by ring, by ring⟩
  · have htrS : (∑ p : Fin 4 × Fin 4 × Fin 4, PS64 (fun q => if q = p then 1 else 0) p) =
        (1 / 6 : ℂ) * ((120 : ℤ) : ℂ) := by
      unfold PS64
      rw [← Finset.mul_sum]
      congr 1
      rw [← htr.1]
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [eq_comm]
    have htrM : (∑ p : Fin 4 × Fin 4 × Fin 4, PM64 (fun q => if q = p then 1 else 0) p) =
        (1 / 3 : ℂ) * ((120 : ℤ) : ℂ) := by
      unfold PM64
      rw [← Finset.mul_sum]
      congr 1
      rw [← htr.2.1]
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [eq_comm]
    have htrA : (∑ p : Fin 4 × Fin 4 × Fin 4, PA64 (fun q => if q = p then 1 else 0) p) =
        (1 / 6 : ℂ) * ((24 : ℤ) : ℂ) := by
      unfold PA64
      rw [← Finset.mul_sum]
      congr 1
      rw [← htr.2.2]
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [eq_comm]
    rw [htrS, htrM, htrA]
    norm_num

private def fccShiftsList12 : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1),
   (0, 1, 1), (0, 1, -1), (-1, -1, 0), (-1, 1, 0),
   (-1, 0, -1), (-1, 0, 1), (0, -1, -1), (0, -1, 1)]

private lemma fccShiftsZ_opp12 (e : Fin 12) (j : Fin 3) :
    fccShiftsZ (fccOpp12 e) j = -fccShiftsZ e j := by
  fin_cases e <;> fin_cases j <;> decide

private lemma sum_fin12_shifts_eq {α : Type*} [AddCommMonoid α] (F : ℤ × ℤ × ℤ → α) :
    (∑ e : Fin 12, F (fccShiftsZ e 0, fccShiftsZ e 1, fccShiftsZ e 2)) =
    (fccShiftsList12.map F).sum := by
  rw [Fin.sum_univ_def]
  have hfin12 : List.finRange 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
  have h0 : (fccShiftsZ 0 0, fccShiftsZ 0 1, fccShiftsZ 0 2) = (1, 1, 0) := by decide
  have h1 : (fccShiftsZ 1 0, fccShiftsZ 1 1, fccShiftsZ 1 2) = (1, -1, 0) := by decide
  have h2 : (fccShiftsZ 2 0, fccShiftsZ 2 1, fccShiftsZ 2 2) = (1, 0, 1) := by decide
  have h3 : (fccShiftsZ 3 0, fccShiftsZ 3 1, fccShiftsZ 3 2) = (1, 0, -1) := by decide
  have h4 : (fccShiftsZ 4 0, fccShiftsZ 4 1, fccShiftsZ 4 2) = (0, 1, 1) := by decide
  have h5 : (fccShiftsZ 5 0, fccShiftsZ 5 1, fccShiftsZ 5 2) = (0, 1, -1) := by decide
  have h6 : (fccShiftsZ 6 0, fccShiftsZ 6 1, fccShiftsZ 6 2) = (-1, -1, 0) := by decide
  have h7 : (fccShiftsZ 7 0, fccShiftsZ 7 1, fccShiftsZ 7 2) = (-1, 1, 0) := by decide
  have h8 : (fccShiftsZ 8 0, fccShiftsZ 8 1, fccShiftsZ 8 2) = (-1, 0, -1) := by decide
  have h9 : (fccShiftsZ 9 0, fccShiftsZ 9 1, fccShiftsZ 9 2) = (-1, 0, 1) := by decide
  have h10 : (fccShiftsZ 10 0, fccShiftsZ 10 1, fccShiftsZ 10 2) = (0, -1, -1) := by decide
  have h11 : (fccShiftsZ 11 0, fccShiftsZ 11 1, fccShiftsZ 11 2) = (0, -1, 1) := by decide
  rw [hfin12]
  simp only [List.map_cons, List.map_nil, fccShiftsList12,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private def dirCardList : ℕ :=
  ((List.finRange 11).map fun x : Fin 11 =>
    ((List.finRange 11).map fun y : Fin 11 =>
      ((List.finRange 11).map fun z : Fin 11 =>
        if (x.val + y.val + z.val) % 2 = 1 then 1 else 0).sum).sum).sum

private lemma dirCardList_eq : dirCardList = 665 := by decide +kernel

private lemma dirYukawa_chk :
    ∀ (x y z : Fin 11), (x.val + y.val + z.val) % 2 = 1 →
      yukawaNat (x.val + 7) (y.val + 7) (z.val + 7) =
        let o := dirAbsOrb (x, y, z)
        yukawaOrd3 o.1 o.2.1 o.2.2 := by
  decide +kernel

private def dirAbsOrbNat (x y z : ℕ) : ℕ × ℕ × ℕ :=
  let a := if x ≤ 5 then 5 - x else x - 5
  let b := if y ≤ 5 then 5 - y else y - 5
  let c := if z ≤ 5 then 5 - z else z - 5
  let (u, v) := if a ≤ b then (a, b) else (b, a)
  let (u', w1) := if u ≤ c then (u, c) else (c, u)
  let (v', w') := if v ≤ w1 then (v, w1) else (w1, v)
  (u', v', w')

private def dirShiftVal (orbFn : ℕ → ℕ → ℕ → ℤ) (x y z : ℕ) (d : ℤ × ℤ × ℤ) : ℤ :=
  let nx : ℤ := (x : ℤ) + d.1
  let ny : ℤ := (y : ℤ) + d.2.1
  let nz : ℤ := (z : ℤ) + d.2.2
  if 0 ≤ nx ∧ nx < 11 ∧ 0 ≤ ny ∧ ny < 11 ∧ 0 ≤ nz ∧ nz < 11 ∧
      (nx.toNat + ny.toNat + nz.toNat) % 2 = 1 then
    let o := dirAbsOrbNat nx.toNat ny.toNat nz.toNat
    orbFn o.1 o.2.1 o.2.2
  else 0

private lemma dirShiftOpt_orb_sum_eq (orbFn : ℕ → ℕ → ℕ → ℤ) (p : DirFCC) :
    (∑ e : Fin 12,
      match dirShiftOpt p e with
      | some q => let oq := dirAbsOrb q.1; orbFn oq.1 oq.2.1 oq.2.2
      | none => 0) =
    (fccShiftsList12.map (dirShiftVal orbFn p.1.1.val p.1.2.1.val p.1.2.2.val)).sum := by
  rw [← sum_fin12_shifts_eq (dirShiftVal orbFn p.1.1.val p.1.2.1.val p.1.2.2.val)]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold dirShiftOpt dirShiftVal
  dsimp only
  by_cases hc : 0 ≤ (p.1.1.val : ℤ) + fccShiftsZ e 0 ∧ (p.1.1.val : ℤ) + fccShiftsZ e 0 < 11 ∧
      0 ≤ (p.1.2.1.val : ℤ) + fccShiftsZ e 1 ∧ (p.1.2.1.val : ℤ) + fccShiftsZ e 1 < 11 ∧
      0 ≤ (p.1.2.2.val : ℤ) + fccShiftsZ e 2 ∧ (p.1.2.2.val : ℤ) + fccShiftsZ e 2 < 11 ∧
      (((p.1.1.val : ℤ) + fccShiftsZ e 0).toNat + ((p.1.2.1.val : ℤ) + fccShiftsZ e 1).toNat +
        ((p.1.2.2.val : ℤ) + fccShiftsZ e 2).toNat) % 2 = 1
  · simp [hc]; rfl
  · simp [hc]

private lemma sum_dirFCC_eq_list (f : Fin 11 × Fin 11 × Fin 11 → ℤ) :
    (∑ p : DirFCC, f p.1) =
    ((List.finRange 11).map fun x : Fin 11 =>
      ((List.finRange 11).map fun y : Fin 11 =>
        ((List.finRange 11).map fun z : Fin 11 =>
          if (x.val + y.val + z.val) % 2 = 1 then f (x, y, z) else 0).sum).sum).sum := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin 11 × Fin 11 × Fin 11 => (p.1.val + p.2.1.val + p.2.2.val) % 2 = 1)
    (by simp) f]
  rw [Finset.sum_filter]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_def]

private lemma dirSinglet_chk :
    ∀ (x y z : Fin 11), (x.val + y.val + z.val) % 2 = 1 →
      let o := dirAbsOrb (x, y, z)
      let px := phiSingletOrb o.1 o.2.1 o.2.2
      0 < px ∧
      (let nbSum : ℤ := (fccShiftsList12.map (dirShiftVal phiSingletOrb x.val y.val z.val)).sum
        if (x, y, z) = (5, 5, 5) then
          0 < (yukawaDenom : ℤ) * (92 * px - nbSum)
        else
          0 < (yukawaDenom : ℤ) * (12 * px - nbSum) - 30 * yukawaOrd3 o.1 o.2.1 o.2.2 * px) := by
  decide +kernel

private def dirDeutQuadList (g : ℤ) : ℤ :=
  ((List.finRange 11).map fun x : Fin 11 =>
    ((List.finRange 11).map fun y : Fin 11 =>
      ((List.finRange 11).map fun z : Fin 11 =>
        if (x.val + y.val + z.val) % 2 = 1 then
          let o := dirAbsOrb (x, y, z)
          let px := psiDeutOrb o.1 o.2.1 o.2.2
          let nbSum := (fccShiftsList12.map (dirShiftVal psiDeutOrb x.val y.val z.val)).sum
          px * (if (x, y, z) = (5, 5, 5) then (yukawaDenom : ℤ) * (92 * px - nbSum)
                else (yukawaDenom : ℤ) * (12 * px - nbSum) - g * yukawaOrd3 o.1 o.2.1 o.2.2 * px)
        else 0).sum).sum).sum

private lemma dirDeutQuad40_neg : dirDeutQuadList 40 < 0 := by decide +kernel
private lemma dirDeutQuad50_neg : dirDeutQuadList 50 < 0 := by decide +kernel

private lemma dirFCC_card_symm_and_yukawa_eq :
    Fintype.card DirFCC = 665 ∧
    (∀ p q : DirFCC, ∀ e : Fin 12,
      dirShiftOpt p e = some q ↔ dirShiftOpt q (fccOpp12 e) = some p) ∧
    (∀ p : DirFCC, yukawaG_FCC (dirToFCC12 p) =
      ((yukawaOrd3 (dirAbsOrb p.1).1 (dirAbsOrb p.1).2.1 (dirAbsOrb p.1).2.2 : ℤ) : ℝ) / (yukawaDenom : ℝ)) := by
  have hcard : Fintype.card DirFCC = 665 := by
    rw [Fintype.card_subtype, Finset.card_filter]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_def]
    exact dirCardList_eq
  have hsymm_fwd : ∀ (p q : DirFCC) (e : Fin 12),
      dirShiftOpt p e = some q → dirShiftOpt q (fccOpp12 e) = some p := by
    intro p q e h
    unfold dirShiftOpt at h
    dsimp only at h
    split at h
    · rename_i hp
      obtain ⟨rfl⟩ := Option.some.inj h
      have hopp0 := fccShiftsZ_opp12 e 0
      have hopp1 := fccShiftsZ_opp12 e 1
      have hopp2 := fccShiftsZ_opp12 e 2
      have hnx : (((p.1.1.val : ℤ) + fccShiftsZ e 0).toNat : ℤ) = (p.1.1.val : ℤ) + fccShiftsZ e 0 :=
        Int.toNat_of_nonneg hp.1
      have hny : (((p.1.2.1.val : ℤ) + fccShiftsZ e 1).toNat : ℤ) = (p.1.2.1.val : ℤ) + fccShiftsZ e 1 :=
        Int.toNat_of_nonneg hp.2.2.1
      have hnz : (((p.1.2.2.val : ℤ) + fccShiftsZ e 2).toNat : ℤ) = (p.1.2.2.val : ℤ) + fccShiftsZ e 2 :=
        Int.toNat_of_nonneg hp.2.2.2.2.1
      have hpx := p.1.1.isLt
      have hpy := p.1.2.1.isLt
      have hpz := p.1.2.2.isLt
      have hpar := p.2
      unfold dirShiftOpt
      dsimp only
      split
      · refine congrArg some (Subtype.ext ?_)
        have hx_nat : ((((p.1.1.val : ℤ) + fccShiftsZ e 0).toNat : ℤ) + fccShiftsZ (fccOpp12 e) 0).toNat = p.1.1.val := by
          rw [hnx, hopp0, show (p.1.1.val : ℤ) + fccShiftsZ e 0 + -fccShiftsZ e 0 = (p.1.1.val : ℤ) by ring, Int.toNat_natCast]
        have hy_nat : ((((p.1.2.1.val : ℤ) + fccShiftsZ e 1).toNat : ℤ) + fccShiftsZ (fccOpp12 e) 1).toNat = p.1.2.1.val := by
          rw [hny, hopp1, show (p.1.2.1.val : ℤ) + fccShiftsZ e 1 + -fccShiftsZ e 1 = (p.1.2.1.val : ℤ) by ring, Int.toNat_natCast]
        have hz_nat : ((((p.1.2.2.val : ℤ) + fccShiftsZ e 2).toNat : ℤ) + fccShiftsZ (fccOpp12 e) 2).toNat = p.1.2.2.val := by
          rw [hnz, hopp2, show (p.1.2.2.val : ℤ) + fccShiftsZ e 2 + -fccShiftsZ e 2 = (p.1.2.2.val : ℤ) by ring, Int.toNat_natCast]
        exact Prod.ext (Fin.ext (by dsimp only; exact hx_nat))
          (Prod.ext (Fin.ext (by dsimp only; exact hy_nat)) (Fin.ext (by dsimp only; exact hz_nat)))
      · rename_i hq
        exfalso
        apply hq
        rw [hnx, hny, hnz, hopp0, hopp1, hopp2]
        have hx' : ((p.1.1.val : ℤ) + fccShiftsZ e 0 + -fccShiftsZ e 0) = (p.1.1.val : ℤ) := by ring
        have hy' : ((p.1.2.1.val : ℤ) + fccShiftsZ e 1 + -fccShiftsZ e 1) = (p.1.2.1.val : ℤ) := by ring
        have hz' : ((p.1.2.2.val : ℤ) + fccShiftsZ e 2 + -fccShiftsZ e 2) = (p.1.2.2.val : ℤ) := by ring
        rw [hx', hy', hz', Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
        omega
    · cases h
  refine ⟨hcard, fun p q e => ?_, fun p => ?_⟩
  · constructor
    · exact hsymm_fwd p q e
    · intro h
      have h2 := hsymm_fwd q p (fccOpp12 e) h
      rw [fccOpp12_invol_local e] at h2
      exact h2
  · unfold yukawaG_FCC dirToFCC12
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ZMod.val_natCast]
    rw [yukawaNat_mod, dirYukawa_chk p.1.1 p.1.2.1 p.1.2.2 p.2]

private lemma dirFCC_witness_and_trial_checks :
    (∀ (p : Fin 11 × Fin 11 × Fin 11) (hp : (p.1.val + p.2.1.val + p.2.2.val) % 2 = 1),
      let o := dirAbsOrb p
      let px := phiSingletOrb o.1 o.2.1 o.2.2
      0 < px ∧
      (let nbSum : ℤ := ∑ e : Fin 12,
          match dirShiftOpt ⟨p, hp⟩ e with
          | some q => let oq := dirAbsOrb q.1; phiSingletOrb oq.1 oq.2.1 oq.2.2
          | none => 0
        if p = (5, 5, 5) then
          0 < (yukawaDenom : ℤ) * (92 * px - nbSum)
        else
          0 < (yukawaDenom : ℤ) * (12 * px - nbSum) - 30 * yukawaOrd3 o.1 o.2.1 o.2.2 * px)) ∧
    (∑ p : DirFCC,
      let o := dirAbsOrb p.1
      let px := psiDeutOrb o.1 o.2.1 o.2.2
      let nbSum : ℤ := ∑ e : Fin 12,
        match dirShiftOpt p e with
        | some q => let oq := dirAbsOrb q.1; psiDeutOrb oq.1 oq.2.1 oq.2.2
        | none => 0
      px * (if p.1 = (5, 5, 5) then (yukawaDenom : ℤ) * (92 * px - nbSum)
            else (yukawaDenom : ℤ) * (12 * px - nbSum) - 40 * yukawaOrd3 o.1 o.2.1 o.2.2 * px)) < 0 ∧
    (∑ p : DirFCC,
      let o := dirAbsOrb p.1
      let px := psiDeutOrb o.1 o.2.1 o.2.2
      let nbSum : ℤ := ∑ e : Fin 12,
        match dirShiftOpt p e with
        | some q => let oq := dirAbsOrb q.1; psiDeutOrb oq.1 oq.2.1 oq.2.2
        | none => 0
      px * (if p.1 = (5, 5, 5) then (yukawaDenom : ℤ) * (92 * px - nbSum)
            else (yukawaDenom : ℤ) * (12 * px - nbSum) - 50 * yukawaOrd3 o.1 o.2.1 o.2.2 * px)) < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩ hp
    dsimp only
    rw [dirShiftOpt_orb_sum_eq phiSingletOrb ⟨(x, y, z), hp⟩]
    exact dirSinglet_chk x y z hp
  · let F40 : Fin 11 × Fin 11 × Fin 11 → ℤ := fun q =>
      let o := dirAbsOrb q
      let px := psiDeutOrb o.1 o.2.1 o.2.2
      let nbSum := (fccShiftsList12.map (dirShiftVal psiDeutOrb q.1.val q.2.1.val q.2.2.val)).sum
      px * (if q = (5, 5, 5) then (yukawaDenom : ℤ) * (92 * px - nbSum)
            else (yukawaDenom : ℤ) * (12 * px - nbSum) - 40 * yukawaOrd3 o.1 o.2.1 o.2.2 * px)
    have hrew : (∑ p : DirFCC,
        let o := dirAbsOrb p.1
        let px := psiDeutOrb o.1 o.2.1 o.2.2
        let nbSum : ℤ := ∑ e : Fin 12,
          match dirShiftOpt p e with
          | some q => let oq := dirAbsOrb q.1; psiDeutOrb oq.1 oq.2.1 oq.2.2
          | none => 0
        px * (if p.1 = (5, 5, 5) then (yukawaDenom : ℤ) * (92 * px - nbSum)
              else (yukawaDenom : ℤ) * (12 * px - nbSum) - 40 * yukawaOrd3 o.1 o.2.1 o.2.2 * px)) =
        ∑ p : DirFCC, F40 p.1 :=
      Finset.sum_congr rfl fun p _ => by dsimp only [F40]; rw [dirShiftOpt_orb_sum_eq psiDeutOrb p]
    rw [hrew, sum_dirFCC_eq_list F40]
    exact dirDeutQuad40_neg
  · let F50 : Fin 11 × Fin 11 × Fin 11 → ℤ := fun q =>
      let o := dirAbsOrb q
      let px := psiDeutOrb o.1 o.2.1 o.2.2
      let nbSum := (fccShiftsList12.map (dirShiftVal psiDeutOrb q.1.val q.2.1.val q.2.2.val)).sum
      px * (if q = (5, 5, 5) then (yukawaDenom : ℤ) * (92 * px - nbSum)
            else (yukawaDenom : ℤ) * (12 * px - nbSum) - 50 * yukawaOrd3 o.1 o.2.1 o.2.2 * px)
    have hrew : (∑ p : DirFCC,
        let o := dirAbsOrb p.1
        let px := psiDeutOrb o.1 o.2.1 o.2.2
        let nbSum : ℤ := ∑ e : Fin 12,
          match dirShiftOpt p e with
          | some q => let oq := dirAbsOrb q.1; psiDeutOrb oq.1 oq.2.1 oq.2.2
          | none => 0
        px * (if p.1 = (5, 5, 5) then (yukawaDenom : ℤ) * (92 * px - nbSum)
              else (yukawaDenom : ℤ) * (12 * px - nbSum) - 50 * yukawaOrd3 o.1 o.2.1 o.2.2 * px)) =
        ∑ p : DirFCC, F50 p.1 :=
      Finset.sum_congr rfl fun p _ => by dsimp only [F50]; rw [dirShiftOpt_orb_sum_eq psiDeutOrb p]
    rw [hrew, sum_dirFCC_eq_list F50]
    exact dirDeutQuad50_neg

private lemma doob_h_transform_posdef {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → Fin 12 → Option V)
    (hadj : ∀ p q e, adj p e = some q ↔ adj q (fccOpp12 e) = some p)
    (W : V → ℝ)
    (H : (V → ℝ) → V → ℝ)
    (hH : ∀ ψ p, H ψ p = 12 * ψ p - (∑ e : Fin 12, match adj p e with | some q => ψ q | none => 0) + W p * ψ p)
    (φ : V → ℝ) (hφ_pos : ∀ p, 0 < φ p) (hHφ_pos : ∀ p, 0 < H φ p)
    (ψ : V → ℝ) (hψ_ne : ∃ p, ψ p ≠ 0) :
    0 < ∑ p : V, ψ p * H ψ p := by
  let u : V → ℝ := fun p => ψ p / φ p
  have hψ_eq : ∀ p, ψ p = φ p * u p := fun p => by dsimp [u]; field_simp [(hφ_pos p).ne']
  have hdiag : ∑ p : V, φ p * H φ p * u p ^ 2 =
      ∑ p : V, ((12 + W p) * ψ p ^ 2 -
        u p ^ 2 * φ p * ∑ e : Fin 12, match adj p e with | some q => φ q | none => 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hH φ p, hψ_eq p]
    ring
  have hedge : (∑ p : V, ∑ e : Fin 12, match adj p e with
        | some q => (1 / 2 : ℝ) * φ p * φ q * (u p - u q) ^ 2
        | none => 0) =
      (∑ p : V, u p ^ 2 * φ p * ∑ e : Fin 12, match adj p e with | some q => φ q | none => 0) -
      ∑ p : V, ψ p * ∑ e : Fin 12, match adj p e with | some q => ψ q | none => 0 := by
    let term : V → Fin 12 → ℝ := fun p e =>
      match adj p e with
      | some q => (1 / 2 : ℝ) * φ p * φ q * (u p ^ 2 + u q ^ 2) - ψ p * ψ q
      | none => 0
    have h1 : ∀ p e, (match adj p e with | some q => (1 / 2 : ℝ) * φ p * φ q * (u p - u q) ^ 2 | none => 0) =
        term p e := fun p e => by
      cases he : adj p e with
      | none => simp [term, he]
      | some q =>
        simp only [term, he]
        rw [hψ_eq p, hψ_eq q]
        ring
    simp_rw [h1]
    have hsplit : ∀ p, ∑ e : Fin 12, term p e =
        (1 / 2 : ℝ) * (u p ^ 2 * φ p * ∑ e : Fin 12, match adj p e with | some q => φ q | none => 0) +
        (1 / 2 : ℝ) * (∑ e : Fin 12, match adj p e with | some q => φ p * φ q * u q ^ 2 | none => 0) -
        ψ p * ∑ e : Fin 12, match adj p e with | some q => ψ q | none => 0 := fun p => by
      simp only [term]
      have ha : ∀ e : Fin 12,
          (match adj p e with | some q => (1 / 2 : ℝ) * φ p * φ q * (u p ^ 2 + u q ^ 2) - ψ p * ψ q | none => 0) =
          (1 / 2 : ℝ) * (u p ^ 2 * φ p * (match adj p e with | some q => φ q | none => 0)) +
          (1 / 2 : ℝ) * (match adj p e with | some q => φ p * φ q * u q ^ 2 | none => 0) -
          ψ p * (match adj p e with | some q => ψ q | none => 0) := fun e => by
        cases adj p e
        · simp
        · simp; ring
      simp_rw [ha, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsym : (∑ p : V, ∑ e : Fin 12, match adj p e with | some q => φ p * φ q * u q ^ 2 | none => 0) =
        ∑ p : V, u p ^ 2 * φ p * ∑ e : Fin 12, match adj p e with | some q => φ q | none => 0 := by
      rw [Finset.sum_comm]
      have hswap : ∀ e : Fin 12,
          (∑ p : V, match adj p e with | some q => φ p * φ q * u q ^ 2 | none => 0) =
          ∑ q : V, u q ^ 2 * φ q * match adj q (fccOpp12 e) with | some p => φ p | none => 0 := fun e => by
        let f : V → V → ℝ := fun p q => if adj p e = some q then φ p * φ q * u q ^ 2 else 0
        have hl : ∀ p : V, (match adj p e with | some q => φ p * φ q * u q ^ 2 | none => 0) = ∑ q : V, f p q := fun p => by
          cases he : adj p e with
          | none => simp [f, he]
          | some q =>
            simp only [f, he, Option.some.injEq]
            rw [Finset.sum_ite_eq]
            simp only [Finset.mem_univ, ↓reduceIte]
        have hr : ∀ q : V, (u q ^ 2 * φ q * match adj q (fccOpp12 e) with | some p => φ p | none => 0) =
            ∑ p : V, f p q := fun q => by
          cases he : adj q (fccOpp12 e) with
          | none =>
            have hnone : ∀ p : V, adj p e ≠ some q := fun p hp => by
              have := (hadj p q e).mp hp; rw [he] at this; cases this
            simp only [mul_zero]
            symm
            exact Finset.sum_eq_zero fun p _ => by simp [f, hnone p]
          | some p =>
            have hpq : adj p e = some q := (hadj p q e).mpr he
            have huniq : ∀ p' : V, adj p' e = some q ↔ p' = p := fun p' => by
              constructor
              · intro h'; have := (hadj p' q e).mp h'; rw [he] at this; exact Option.some.inj this.symm
              · rintro rfl; exact hpq
            simp only [f, huniq]
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            ring
        simp_rw [hl, hr]
        exact Finset.sum_comm
      simp_rw [hswap]
      let eOpp : Fin 12 ≃ Fin 12 := ⟨fccOpp12, fccOpp12, fccOpp12_invol_local, fccOpp12_invol_local⟩
      have heOpp : ∀ e : Fin 12, fccOpp12 e = eOpp e := fun _ => rfl
      simp_rw [heOpp]
      rw [Equiv.sum_comp eOpp (fun e => ∑ q : V, u q ^ 2 * φ q * match adj q e with | some p => φ p | none => 0)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
    have hsym_half : (∑ p : V, (1 / 2 : ℝ) * ∑ e : Fin 12, match adj p e with | some q => φ p * φ q * u q ^ 2 | none => 0) =
        ∑ p : V, (1 / 2 : ℝ) * (u p ^ 2 * φ p * ∑ e : Fin 12, match adj p e with | some q => φ q | none => 0) := by
      rw [← Finset.mul_sum, hsym, Finset.mul_sum]
    rw [hsym_half, ← Finset.sum_add_distrib]
    have hhalf_add : (∑ p : V, ((1 / 2 : ℝ) * (u p ^ 2 * φ p * ∑ e : Fin 12, match adj p e with | some q => φ q | none => 0) +
        (1 / 2 : ℝ) * (u p ^ 2 * φ p * ∑ e : Fin 12, match adj p e with | some q => φ q | none => 0))) =
        ∑ p : V, (u p ^ 2 * φ p * ∑ e : Fin 12, match adj p e with | some q => φ q | none => 0) := by
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hhalf_add]
  have hid : ∑ p : V, ψ p * H ψ p =
      (∑ p : V, φ p * H φ p * u p ^ 2) +
      (∑ p : V, ∑ e : Fin 12, match adj p e with
        | some q => (1 / 2 : ℝ) * φ p * φ q * (u p - u q) ^ 2
        | none => 0) := by
    rw [hdiag, hedge]
    have hLHS : ∑ p : V, ψ p * H ψ p =
        (∑ p : V, (12 + W p) * ψ p ^ 2) -
        ∑ p : V, ψ p * ∑ e : Fin 12, match adj p e with | some q => ψ q | none => 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hH ψ p]; ring
    rw [hLHS, Finset.sum_sub_distrib]
    ring
  rw [hid]
  have h1_nn : ∀ p : V, 0 ≤ φ p * H φ p * u p ^ 2 := fun p =>
    mul_nonneg (mul_nonneg (hφ_pos p).le (hHφ_pos p).le) (sq_nonneg _)
  have h2_nn : 0 ≤ ∑ p : V, ∑ e : Fin 12, match adj p e with
      | some q => (1 / 2 : ℝ) * φ p * φ q * (u p - u q) ^ 2
      | none => 0 := by
    refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun e _ => ?_
    cases adj p e with
    | none => exact le_rfl
    | some q => exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hφ_pos p).le) (hφ_pos q).le) (sq_nonneg _)
  obtain ⟨p0, hp0⟩ := hψ_ne
  have hu0 : u p0 ≠ 0 := by dsimp [u]; exact div_ne_zero hp0 (hφ_pos p0).ne'
  have hp0_pos : 0 < φ p0 * H φ p0 * u p0 ^ 2 :=
    mul_pos (mul_pos (hφ_pos p0) (hHφ_pos p0)) (sq_pos_of_ne_zero hu0)
  have hsum1_pos : 0 < ∑ p : V, φ p * H φ p * u p ^ 2 :=
    Finset.sum_pos' (fun p _ => h1_nn p) ⟨p0, Finset.mem_univ p0, hp0_pos⟩
  linarith

private lemma dirFCC_deuteron_vs_singlet :
    (∀ ψ : DirFCC → ℝ, (∃ p : DirFCC, ψ p ≠ 0) →
      0 < ∑ p : DirFCC, ψ p * H_NN_dir 80 (gEffChannel (63 / 2) (-2) (5 / 2) (-3) (-3)) ψ p) ∧
    (∑ p : DirFCC, psiDeuteron p * H_NN_dir 80 (gEffChannel (63 / 2) (-2) (5 / 2) 1 (-3)) psiDeuteron p < 0) ∧
    (∑ p : DirFCC, psiDeuteron p * H_NN_dir 80 50 psiDeuteron p < 0) := by
  have hg30 : gEffChannel (63 / 2) (-2) (5 / 2) (-3) (-3) = 30 := by unfold gEffChannel; norm_num
  have hg40 : gEffChannel (63 / 2) (-2) (5 / 2) 1 (-3) = 40 := by unfold gEffChannel; norm_num
  rw [hg30, hg40]
  obtain ⟨_, hsymm, hyuk⟩ := dirFCC_card_symm_and_yukawa_eq
  obtain ⟨hwit, hdeut40, hdeut50⟩ := dirFCC_witness_and_trial_checks
  have hd_pos : (0 : ℝ) < (yukawaDenom : ℝ) := by unfold yukawaDenom; norm_num
  have hφ_pos : ∀ p : DirFCC, 0 < phiSinglet p := fun p => by
    unfold phiSinglet
    exact Int.cast_pos.mpr (hwit p.1 p.2).1
  have hH_rew : ∀ (g : ℝ) (u : DirFCC → ℝ) (p : DirFCC),
      H_NN_dir 80 g u p = 12 * u p - (∑ e : Fin 12, match dirShiftOpt p e with | some q => u q | none => 0) +
        (if p = dirOrigin then (80 : ℝ) else -g *
          ((yukawaOrd3 (dirAbsOrb p.1).1 (dirAbsOrb p.1).2.1 (dirAbsOrb p.1).2.2 : ℤ) : ℝ) / (yukawaDenom : ℝ)) * u p := by
    intro g u p
    unfold H_NN_dir
    rw [hyuk p]
    ring_nf
  have hHφ_pos : ∀ p : DirFCC, 0 < H_NN_dir 80 30 phiSinglet p := fun p => by
    have hchk := (hwit p.1 p.2).2
    rw [hH_rew 30 phiSinglet p]
    have hp_eq : p = dirOrigin ↔ p.1 = (5, 5, 5) := ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have hnb_eq : (∑ e : Fin 12, match dirShiftOpt p e with | some q => phiSinglet q | none => 0) =
        ∑ e : Fin 12, ((match dirShiftOpt p e with
          | some q => let oq := dirAbsOrb q.1; phiSingletOrb oq.1 oq.2.1 oq.2.2
          | none => 0 : ℤ) : ℝ) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      cases dirShiftOpt p e <;> simp [phiSinglet]
    by_cases hp : p = dirOrigin
    · have hp1 : p.1 = (5, 5, 5) := hp_eq.mp hp
      have hif : (if p = dirOrigin then (80 : ℝ) else
          -(30 : ℝ) * ((yukawaOrd3 (dirAbsOrb p.1).1 (dirAbsOrb p.1).2.1 (dirAbsOrb p.1).2.2 : ℤ) : ℝ) /
            (yukawaDenom : ℝ)) = 80 := by simp [hp]
      rw [hif]
      have hchk' : (0 : ℤ) < (yukawaDenom : ℤ) * (92 * phiSingletOrb (dirAbsOrb p.1).1 (dirAbsOrb p.1).2.1 (dirAbsOrb p.1).2.2 -
          ∑ e : Fin 12, match dirShiftOpt p e with
            | some q => let oq := dirAbsOrb q.1; phiSingletOrb oq.1 oq.2.1 oq.2.2
            | none => 0) := by
        dsimp only at hchk
        split at hchk
        · exact hchk
        · rename_i h5
          exact absurd hp1 h5
      have hchkR : (0 : ℝ) < (yukawaDenom : ℝ) * (92 * phiSinglet p -
          ∑ e : Fin 12, match dirShiftOpt p e with | some q => phiSinglet q | none => 0) := by
        rw [hnb_eq]; unfold phiSinglet
        have hR : (0 : ℝ) < (((yukawaDenom : ℤ) * (92 * phiSingletOrb (dirAbsOrb p.1).1 (dirAbsOrb p.1).2.1 (dirAbsOrb p.1).2.2 -
            ∑ e : Fin 12, match dirShiftOpt p e with
              | some q => let oq := dirAbsOrb q.1; phiSingletOrb oq.1 oq.2.1 oq.2.2
              | none => 0) : ℤ) : ℝ) := Int.cast_pos.mpr hchk'
        push_cast at hR; exact hR
      have hsub : 0 < 92 * phiSinglet p - ∑ e : Fin 12, match dirShiftOpt p e with | some q => phiSinglet q | none => 0 :=
        pos_of_mul_pos_right hchkR hd_pos.le
      linarith
    · have hp1 : p.1 ≠ (5, 5, 5) := fun h => hp (hp_eq.mpr h)
      simp only [hp, ↓reduceIte]
      simp only [hp1, ↓reduceIte] at hchk
      have hchkR : 0 < (yukawaDenom : ℝ) * (12 * phiSinglet p -
          ∑ e : Fin 12, match dirShiftOpt p e with | some q => phiSinglet q | none => 0) -
          30 * (yukawaOrd3 (dirAbsOrb p.1).1 (dirAbsOrb p.1).2.1 (dirAbsOrb p.1).2.2 : ℝ) * phiSinglet p := by
        rw [hnb_eq]; unfold phiSinglet
        have hR : (0 : ℝ) < (((yukawaDenom : ℤ) * (12 * phiSingletOrb (dirAbsOrb p.1).1 (dirAbsOrb p.1).2.1 (dirAbsOrb p.1).2.2 -
            ∑ e : Fin 12, match dirShiftOpt p e with
              | some q => let oq := dirAbsOrb q.1; phiSingletOrb oq.1 oq.2.1 oq.2.2
              | none => 0) -
            30 * yukawaOrd3 (dirAbsOrb p.1).1 (dirAbsOrb p.1).2.1 (dirAbsOrb p.1).2.2 *
              phiSingletOrb (dirAbsOrb p.1).1 (dirAbsOrb p.1).2.1 (dirAbsOrb p.1).2.2 : ℤ) : ℝ) :=
          Int.cast_pos.mpr hchk
        push_cast at hR; exact hR
      have hdiv := div_pos hchkR hd_pos
      have hrew : ((yukawaDenom : ℝ) * (12 * phiSinglet p -
          ∑ e : Fin 12, match dirShiftOpt p e with | some q => phiSinglet q | none => 0) -
          30 * (yukawaOrd3 (dirAbsOrb p.1).1 (dirAbsOrb p.1).2.1 (dirAbsOrb p.1).2.2 : ℝ) * phiSinglet p) / (yukawaDenom : ℝ) =
          12 * phiSinglet p - (∑ e : Fin 12, match dirShiftOpt p e with | some q => phiSinglet q | none => 0) +
          -30 * (yukawaOrd3 (dirAbsOrb p.1).1 (dirAbsOrb p.1).2.1 (dirAbsOrb p.1).2.2 : ℝ) / (yukawaDenom : ℝ) * phiSinglet p := by
        field_simp [hd_pos.ne']
        ring
      linarith [hdiv, hrew]
  refine ⟨fun ψ hψ => ?_, ?_, ?_⟩
  · let W : DirFCC → ℝ := fun p => if p = dirOrigin then 80 else -30 * yukawaG_FCC (dirToFCC12 p)
    exact doob_h_transform_posdef dirShiftOpt hsymm W (H_NN_dir 80 30)
      (fun u p => by
        dsimp only [W]; unfold H_NN_dir
        refine congrArg (fun s => 12 * u p - s + (if p = dirOrigin then (80 : ℝ) else -30 * yukawaG_FCC (dirToFCC12 p)) * u p) ?_
        exact Finset.sum_congr rfl fun e _ => by cases dirShiftOpt p e <;> rfl)
      phiSinglet hφ_pos hHφ_pos ψ hψ
  · have hsum_eq : (yukawaDenom : ℝ) * ∑ p : DirFCC, psiDeuteron p * H_NN_dir 80 40 psiDeuteron p =
        ((∑ p : DirFCC,
          let o := dirAbsOrb p.1
          let px := psiDeutOrb o.1 o.2.1 o.2.2
          let nbSum : ℤ := ∑ e : Fin 12,
            match dirShiftOpt p e with
            | some q => let oq := dirAbsOrb q.1; psiDeutOrb oq.1 oq.2.1 oq.2.2
            | none => 0
          px * (if p.1 = (5, 5, 5) then (yukawaDenom : ℤ) * (92 * px - nbSum)
                else (yukawaDenom : ℤ) * (12 * px - nbSum) - 40 * yukawaOrd3 o.1 o.2.1 o.2.2 * px) : ℤ) : ℝ) := by
      rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hH_rew 40 psiDeuteron p]
      have hp_eq : p = dirOrigin ↔ p.1 = (5, 5, 5) := ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      have hnb_eq : (∑ e : Fin 12, match dirShiftOpt p e with | some q => psiDeuteron q | none => 0) =
          ∑ e : Fin 12, ((match dirShiftOpt p e with
            | some q => let oq := dirAbsOrb q.1; psiDeutOrb oq.1 oq.2.1 oq.2.2
            | none => 0 : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl fun e _ => ?_; cases dirShiftOpt p e <;> simp [psiDeuteron]
      rw [hnb_eq]
      by_cases hp : p = dirOrigin
      · simp [hp, dirOrigin]; unfold psiDeuteron; ring
      · have hp1 : p.1 ≠ (5, 5, 5) := fun h => hp (hp_eq.mpr h)
        simp only [hp, hp1, ↓reduceIte]; unfold psiDeuteron
        field_simp [hd_pos.ne']; ring
    have hltR : (yukawaDenom : ℝ) * ∑ p : DirFCC, psiDeuteron p * H_NN_dir 80 40 psiDeuteron p < 0 := by
      rw [hsum_eq]; exact Int.cast_lt_zero.mpr hdeut40
    have hdiv := div_neg_of_neg_of_pos hltR hd_pos
    rwa [mul_div_cancel_left₀ _ hd_pos.ne'] at hdiv
  · have hsum_eq : (yukawaDenom : ℝ) * ∑ p : DirFCC, psiDeuteron p * H_NN_dir 80 50 psiDeuteron p =
        ((∑ p : DirFCC,
          let o := dirAbsOrb p.1
          let px := psiDeutOrb o.1 o.2.1 o.2.2
          let nbSum : ℤ := ∑ e : Fin 12,
            match dirShiftOpt p e with
            | some q => let oq := dirAbsOrb q.1; psiDeutOrb oq.1 oq.2.1 oq.2.2
            | none => 0
          px * (if p.1 = (5, 5, 5) then (yukawaDenom : ℤ) * (92 * px - nbSum)
                else (yukawaDenom : ℤ) * (12 * px - nbSum) - 50 * yukawaOrd3 o.1 o.2.1 o.2.2 * px) : ℤ) : ℝ) := by
      rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hH_rew 50 psiDeuteron p]
      have hp_eq : p = dirOrigin ↔ p.1 = (5, 5, 5) := ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      have hnb_eq : (∑ e : Fin 12, match dirShiftOpt p e with | some q => psiDeuteron q | none => 0) =
          ∑ e : Fin 12, ((match dirShiftOpt p e with
            | some q => let oq := dirAbsOrb q.1; psiDeutOrb oq.1 oq.2.1 oq.2.2
            | none => 0 : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl fun e _ => ?_; cases dirShiftOpt p e <;> simp [psiDeuteron]
      rw [hnb_eq]
      by_cases hp : p = dirOrigin
      · simp [hp, dirOrigin]; unfold psiDeuteron; ring
      · have hp1 : p.1 ≠ (5, 5, 5) := fun h => hp (hp_eq.mpr h)
        simp only [hp, hp1, ↓reduceIte]; unfold psiDeuteron
        field_simp [hd_pos.ne']; ring
    have hltR : (yukawaDenom : ℝ) * ∑ p : DirFCC, psiDeuteron p * H_NN_dir 80 50 psiDeuteron p < 0 := by
      rw [hsum_eq]; exact Int.cast_lt_zero.mpr hdeut50
    have hdiv := div_neg_of_neg_of_pos hltR hd_pos
    rwa [mul_div_cancel_left₀ _ hd_pos.ne'] at hdiv

private lemma fccShifts3Z_vals :
    fccShifts3Z 0 = (1, 1, 0) ∧ fccShifts3Z 1 = (1, -1, 0) ∧ fccShifts3Z 2 = (1, 0, 1) ∧
    fccShifts3Z 3 = (1, 0, -1) ∧ fccShifts3Z 4 = (0, 1, 1) ∧ fccShifts3Z 5 = (0, 1, -1) ∧
    fccShifts3Z 6 = (-1, -1, 0) ∧ fccShifts3Z 7 = (-1, 1, 0) ∧ fccShifts3Z 8 = (-1, 0, -1) ∧
    fccShifts3Z 9 = (-1, 0, 1) ∧ fccShifts3Z 10 = (0, -1, -1) ∧ fccShifts3Z 11 = (0, -1, 1) := by
  decide

private lemma fccShifts3Z_opp_pair (e : Fin 6) :
    fccShifts3Z ⟨e.val + 6, by omega⟩ = -fccShifts3Z (Fin.castAdd 6 e) ∧
    (0 < (fccShifts3Z (Fin.castAdd 6 e)).1 ∨
      ((fccShifts3Z (Fin.castAdd 6 e)).1 = 0 ∧ 0 < (fccShifts3Z (Fin.castAdd 6 e)).2.1)) := by
  fin_cases e <;> decide

private lemma list_toFinset_card_and_sum {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (f : α → ℕ) :
    l.toFinset.card = l.length ∧ ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
    have ha' : a ∉ t.toFinset := by simpa [List.mem_toFinset] using ha
    rcases ih ht with ⟨hc, hs⟩
    rw [List.toFinset_cons, Finset.card_insert_of_notMem ha', Finset.sum_insert ha', hc, hs]
    exact ⟨by simp, by simp⟩

private lemma list_toFinset_card {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) :
    l.toFinset.card = l.length :=
  (list_toFinset_card_and_sum l hl (fun _ => 0)).1

private lemma list_toFinset_sum {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum :=
  (list_toFinset_card_and_sum l hl f).2

private lemma fcc_cluster_examples_chk :
    fccClusterA4.card = 4 ∧ fccClusterBonds fccClusterA4 = 5 ∧
    fccClusterA13.card = 13 ∧ fccClusterBonds fccClusterA13 = 36 := by
  have hvals := fccShifts3Z_vals
  let lA4 : List (ℤ × ℤ × ℤ) := [(0, 0, 0), (1, 1, 0), (1, -1, 0), (1, 0, 1)]
  let lA13 : List (ℤ × ℤ × ℤ) := [(0, 0, 0), (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1),
    (0, 1, 1), (0, 1, -1), (-1, -1, 0), (-1, 1, 0), (-1, 0, -1), (-1, 0, 1),
    (0, -1, -1), (0, -1, 1)]
  have hndA4 : lA4.Nodup := by decide
  have hndA13 : lA13.Nodup := by decide
  have hA4_eq : fccClusterA4 = lA4.toFinset := by
    ext z; simp [fccClusterA4, lA4]
  have hA13 : fccClusterA13 = lA13.toFinset := by
    ext z
    simp [fccClusterA13, lA13]
    constructor
    · rintro (rfl | ⟨e, rfl⟩)
      · left; rfl
      · right; fin_cases e <;> simp [hvals]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · left; rfl
      · exact Or.inr ⟨0, hvals.1⟩
      · exact Or.inr ⟨1, hvals.2.1⟩
      · exact Or.inr ⟨2, hvals.2.2.1⟩
      · exact Or.inr ⟨3, hvals.2.2.2.1⟩
      · exact Or.inr ⟨4, hvals.2.2.2.2.1⟩
      · exact Or.inr ⟨5, hvals.2.2.2.2.2.1⟩
      · exact Or.inr ⟨6, hvals.2.2.2.2.2.2.1⟩
      · exact Or.inr ⟨7, hvals.2.2.2.2.2.2.2.1⟩
      · exact Or.inr ⟨8, hvals.2.2.2.2.2.2.2.2.1⟩
      · exact Or.inr ⟨9, hvals.2.2.2.2.2.2.2.2.2.1⟩
      · exact Or.inr ⟨10, hvals.2.2.2.2.2.2.2.2.2.2.1⟩
      · exact Or.inr ⟨11, hvals.2.2.2.2.2.2.2.2.2.2.2⟩
  have hcA4 : fccClusterA4.card = 4 := by
    rw [hA4_eq]
    exact list_toFinset_card lA4 hndA4
  have hcA13 : fccClusterA13.card = 13 := by
    rw [hA13]
    exact list_toFinset_card lA13 hndA13
  have hcard6 : ∀ (S : Finset (ℤ × ℤ × ℤ)) (x : ℤ × ℤ × ℤ),
      (Finset.univ.filter fun e : Fin 6 => x + fccShifts3Z (Fin.castAdd 6 e) ∈ S).card =
      (if x + (1, 1, 0) ∈ S then 1 else 0) + (if x + (1, -1, 0) ∈ S then 1 else 0) +
      (if x + (1, 0, 1) ∈ S then 1 else 0) + (if x + (1, 0, -1) ∈ S then 1 else 0) +
      (if x + (0, 1, 1) ∈ S then 1 else 0) + (if x + (0, 1, -1) ∈ S then 1 else 0) := by
    intro S x
    rw [Finset.card_filter, Fin.sum_univ_six]
    have h0 : fccShifts3Z (Fin.castAdd 6 (0 : Fin 6)) = (1, 1, 0) := hvals.1
    have h1 : fccShifts3Z (Fin.castAdd 6 (1 : Fin 6)) = (1, -1, 0) := hvals.2.1
    have h2 : fccShifts3Z (Fin.castAdd 6 (2 : Fin 6)) = (1, 0, 1) := hvals.2.2.1
    have h3 : fccShifts3Z (Fin.castAdd 6 (3 : Fin 6)) = (1, 0, -1) := hvals.2.2.2.1
    have h4 : fccShifts3Z (Fin.castAdd 6 (4 : Fin 6)) = (0, 1, 1) := hvals.2.2.2.2.1
    have h5 : fccShifts3Z (Fin.castAdd 6 (5 : Fin 6)) = (0, 1, -1) := hvals.2.2.2.2.2.1
    rw [h0, h1, h2, h3, h4, h5]
  have hbA4 : fccClusterBonds fccClusterA4 = 5 := by
    unfold fccClusterBonds
    simp_rw [hcard6, hA4_eq, List.mem_toFinset]
    rw [list_toFinset_sum lA4 hndA4]
    decide
  have hbA13 : fccClusterBonds fccClusterA13 = 36 := by
    unfold fccClusterBonds
    simp_rw [hcard6, hA13, List.mem_toFinset]
    rw [list_toFinset_sum lA13 hndA13]
    decide
  exact ⟨hcA4, hbA4, hcA13, hbA13⟩

private lemma fcc_saturation_all_clusters (S : Finset (ℤ × ℤ × ℤ)) (hS : S.Nonempty) :
    2 * fccClusterBonds S = ∑ x ∈ S, (Finset.univ.filter fun e : Fin 12 => x + fccShifts3Z e ∈ S).card ∧
    fccClusterBonds S ≤ 6 * (S.card - 1) ∧
    fccClusterBonds S < 6 * S.card ∧
    12 ≤ 12 * S.card - 2 * fccClusterBonds S := by
  have hhalf : ∑ x ∈ S, (Finset.univ.filter fun e : Fin 12 => x + fccShifts3Z e ∈ S).card =
      2 * fccClusterBonds S := by
    have hsplit12 : ∀ x : ℤ × ℤ × ℤ,
        (Finset.univ.filter fun e : Fin 12 => x + fccShifts3Z e ∈ S).card =
        (Finset.univ.filter fun e : Fin 6 => x + fccShifts3Z (Fin.castAdd 6 e) ∈ S).card +
        (Finset.univ.filter fun e : Fin 6 => x + fccShifts3Z ⟨e.val + 6, by omega⟩ ∈ S).card := by
      intro x
      simp only [Finset.card_filter, Fin.sum_univ_def]
      have hl12 : List.finRange 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
      have hl6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl
      rw [hl12, hl6]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hc0 : Fin.castAdd 6 (0 : Fin 6) = 0 := rfl
      have hc1 : Fin.castAdd 6 (1 : Fin 6) = 1 := rfl
      have hc2 : Fin.castAdd 6 (2 : Fin 6) = 2 := rfl
      have hc3 : Fin.castAdd 6 (3 : Fin 6) = 3 := rfl
      have hc4 : Fin.castAdd 6 (4 : Fin 6) = 4 := rfl
      have hc5 : Fin.castAdd 6 (5 : Fin 6) = 5 := rfl
      have hd0 : (⟨(0 : Fin 6).val + 6, by omega⟩ : Fin 12) = 6 := rfl
      have hd1 : (⟨(1 : Fin 6).val + 6, by omega⟩ : Fin 12) = 7 := rfl
      have hd2 : (⟨(2 : Fin 6).val + 6, by omega⟩ : Fin 12) = 8 := rfl
      have hd3 : (⟨(3 : Fin 6).val + 6, by omega⟩ : Fin 12) = 9 := rfl
      have hd4 : (⟨(4 : Fin 6).val + 6, by omega⟩ : Fin 12) = 10 := rfl
      have hd5 : (⟨(5 : Fin 6).val + 6, by omega⟩ : Fin 12) = 11 := rfl
      rw [hc0, hc1, hc2, hc3, hc4, hc5, hd0, hd1, hd2, hd3, hd4, hd5]
      omega
    simp_rw [hsplit12, Finset.sum_add_distrib]
    have hneg_eq : (∑ x ∈ S, (Finset.univ.filter fun e : Fin 6 => x + fccShifts3Z ⟨e.val + 6, by omega⟩ ∈ S).card) =
        fccClusterBonds S := by
      unfold fccClusterBonds
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_comm (s := S) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hopp := (fccShifts3Z_opp_pair e).1
      let s := fccShifts3Z (Fin.castAdd 6 e)
      have hev : ∀ x : ℤ × ℤ × ℤ,
          (if x + fccShifts3Z ⟨e.val + 6, by omega⟩ ∈ S then 1 else 0) =
          (if x - s ∈ S then 1 else 0) := fun x => by
        rw [hopp]; rfl
      simp_rw [hev]
      have hbi : (∑ x ∈ S, (if x - s ∈ S then (1 : ℕ) else 0)) =
          ∑ y ∈ S, (if y + s ∈ S then (1 : ℕ) else 0) := by
        calc ∑ x ∈ S, (if x - s ∈ S then (1 : ℕ) else 0)
            = ∑ x ∈ S, ∑ y ∈ S, (if x - s = y then (1 : ℕ) else 0) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : x - s ∈ S <;> simp [hx, eq_comm]
          _ = ∑ y ∈ S, ∑ x ∈ S, (if y + s = x then (1 : ℕ) else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
                have hiff : x - s = y ↔ y + s = x := by rw [sub_eq_iff_eq_add, add_comm, eq_comm]
                simp [hiff]
          _ = ∑ y ∈ S, (if y + s ∈ S then (1 : ℕ) else 0) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                by_cases hy : y + s ∈ S <;> simp [hy, eq_comm]
      exact hbi
    rw [hneg_eq]
    unfold fccClusterBonds
    omega
  -- Find lexicographically maximal element of S in (ℤ × ℤ × ℤ)
  have hmax1 : ∃ x0 ∈ S, ∀ y ∈ S, y.1 ≤ x0.1 := by
    obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image S (fun x => x.1) hS
    exact ⟨x0, hx0, hmax⟩
  obtain ⟨x1, hx1, hx1_max⟩ := hmax1
  let S1 := S.filter (fun x => x.1 = x1.1)
  have hS1 : S1.Nonempty := ⟨x1, Finset.mem_filter.mpr ⟨hx1, rfl⟩⟩
  obtain ⟨x_max, hxmax_mem, hxmax_max⟩ := Finset.exists_max_image S1 (fun x => x.2.1) hS1
  have hxmax_S : x_max ∈ S := (Finset.mem_filter.mp hxmax_mem).1
  have hxmax_fst : x_max.1 = x1.1 := (Finset.mem_filter.mp hxmax_mem).2
  have hxmax_zero : (Finset.univ.filter fun e : Fin 6 => x_max + fccShifts3Z (Fin.castAdd 6 e) ∈ S).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ hmem
    have hpos := (fccShifts3Z_opp_pair e).2
    rcases hpos with hx_pos | ⟨hx_z, hy_pos⟩
    · have hle := hx1_max (x_max + fccShifts3Z (Fin.castAdd 6 e)) hmem
      have hfst : (x_max + fccShifts3Z (Fin.castAdd 6 e)).1 = x_max.1 + (fccShifts3Z (Fin.castAdd 6 e)).1 := rfl
      omega
    · have hle1 := hx1_max (x_max + fccShifts3Z (Fin.castAdd 6 e)) hmem
      have hfst : (x_max + fccShifts3Z (Fin.castAdd 6 e)).1 = x_max.1 := by
        change x_max.1 + (fccShifts3Z (Fin.castAdd 6 e)).1 = x_max.1; rw [hx_z, add_zero]
      have hmem1 : x_max + fccShifts3Z (Fin.castAdd 6 e) ∈ S1 :=
        Finset.mem_filter.mpr ⟨hmem, hfst.trans hxmax_fst⟩
      have hle2 := hxmax_max (x_max + fccShifts3Z (Fin.castAdd 6 e)) hmem1
      have hsnd : (x_max + fccShifts3Z (Fin.castAdd 6 e)).2.1 = x_max.2.1 + (fccShifts3Z (Fin.castAdd 6 e)).2.1 := rfl
      omega
  have hle_sum : fccClusterBonds S ≤ 6 * (S.card - 1) := by
    unfold fccClusterBonds
    rw [← Finset.add_sum_erase S _ hxmax_S, hxmax_zero, zero_add]
    calc ∑ x ∈ S.erase x_max, (Finset.univ.filter fun e : Fin 6 => x + fccShifts3Z (Fin.castAdd 6 e) ∈ S).card
        ≤ ∑ _x ∈ S.erase x_max, 6 := by
          refine Finset.sum_le_sum fun x _ => ?_
          calc (Finset.univ.filter fun e : Fin 6 => x + fccShifts3Z (Fin.castAdd 6 e) ∈ S).card
              ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_filter_le _ _
            _ = 6 := Fintype.card_fin 6
      _ = 6 * (S.card - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hxmax_S, smul_eq_mul, mul_comm]
  have hcard_pos : 1 ≤ S.card := Finset.Nonempty.card_pos hS
  refine ⟨hhalf.symm, hle_sum, by omega, by omega⟩

private lemma ellipSurf_pt_and_bd :
    let s : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
    (∀ ε ∈ s, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (4 / 9 : ℝ) ≤ (1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) ∧
    (∀ ε ∈ s, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun e => ellipSurfIntegrand e x) (ellipSurfIntegrand_d1 ε x) ε) ∧
    (∀ ε ∈ s, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun e => ellipSurfIntegrand_d1 e x) (ellipSurfIntegrand_d2 ε x) ε) ∧
    (∀ ε ∈ s, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖ellipSurfIntegrand_d1 ε x‖ ≤ 10) ∧
    (∀ ε ∈ s, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖ellipSurfIntegrand_d2 ε x‖ ≤ 500) := by
  intro s
  have h1eps_range : ∀ ε ∈ s, (1 / 2 : ℝ) < 1 + ε ∧ 1 + ε < 3 / 2 := fun ε hε => ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hw_bounds : ∀ ε ∈ s, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (4 / 9 : ℝ) ≤ (1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2 := by
    intro ε hε x hx
    obtain ⟨hl, hu⟩ := h1eps_range ε hε
    have hx2 : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := ⟨sq_nonneg x, by nlinarith only [hx.1, hx.2]⟩
    have hinv : (4 / 9 : ℝ) ≤ 1 / (1 + ε) ^ 2 := by
      have hsq : (1 + ε) ^ 2 ≤ 9 / 4 := by
        have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + ε) hu.le 2
        norm_num at h; exact h
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h1 : (4 / 9 : ℝ) * (1 - x ^ 2) ≤ (1 + ε) * (1 - x ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [hx2.2])
    have h2 : (4 / 9 : ℝ) * x ^ 2 ≤ (1 / (1 + ε) ^ 2) * x ^ 2 :=
      mul_le_mul_of_nonneg_right hinv hx2.1
    linarith
  have hw_deriv1 : ∀ (x : ℝ), ∀ ε ∈ s,
      HasDerivAt (fun e => (1 + e) * (1 - x ^ 2) + (1 / (1 + e) ^ 2) * x ^ 2)
        ((1 - x ^ 2) - 2 * x ^ 2 / (1 + ε) ^ 3) ε := by
    intro x ε hε
    obtain ⟨hl, _⟩ := h1eps_range ε hε
    have hlin : HasDerivAt (fun e : ℝ => 1 + e) 1 ε := (hasDerivAt_id' ε).const_add 1
    have hpow2 : HasDerivAt (fun e : ℝ => (1 + e) ^ 2) (2 * (1 + ε)) ε := by
      simpa using hlin.fun_pow 2
    have hinv : HasDerivAt (fun e : ℝ => 1 / (1 + e) ^ 2) (-2 / (1 + ε) ^ 3) ε := by
      have h := (hasDerivAt_const ε (1 : ℝ)).fun_div hpow2 (pow_ne_zero 2 (by linarith))
      refine h.congr_deriv ?_; field_simp [show 1 + ε ≠ 0 by linarith]; ring
    have h1 := hlin.mul_const (1 - x ^ 2)
    have h2 := hinv.mul_const (x ^ 2)
    refine (h1.fun_add h2).congr_deriv ?_; ring
  have hw_deriv2 : ∀ (x : ℝ), ∀ ε ∈ s,
      HasDerivAt (fun e => (1 - x ^ 2) - 2 * x ^ 2 / (1 + e) ^ 3) (6 * x ^ 2 / (1 + ε) ^ 4) ε := by
    intro x ε hε
    obtain ⟨hl, _⟩ := h1eps_range ε hε
    have hlin : HasDerivAt (fun e : ℝ => 1 + e) 1 ε := (hasDerivAt_id' ε).const_add 1
    have hpow3 : HasDerivAt (fun e : ℝ => (1 + e) ^ 3) (3 * (1 + ε) ^ 2) ε := by
      simpa using hlin.fun_pow 3
    have hdiv : HasDerivAt (fun e : ℝ => 2 * x ^ 2 / (1 + e) ^ 3) (-6 * x ^ 2 / (1 + ε) ^ 4) ε := by
      have h := (hasDerivAt_const ε (2 * x ^ 2)).fun_div hpow3 (pow_ne_zero 3 (by linarith))
      refine h.congr_deriv ?_; field_simp [show 1 + ε ≠ 0 by linarith]; ring
    refine ((hasDerivAt_const ε (1 - x ^ 2)).fun_sub hdiv).congr_deriv ?_; ring
  have hS_d1_pt : ∀ ε ∈ s, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun e => ellipSurfIntegrand e x) (ellipSurfIntegrand_d1 ε x) ε := by
    intro ε hε x hx
    have hw_pos : 0 < (1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2 := by
      linarith [hw_bounds ε hε x hx]
    have hsqrt := ((hw_deriv1 x ε hε).sqrt hw_pos.ne').const_mul (1 / 2 : ℝ)
    refine hsqrt.congr_deriv ?_
    unfold ellipSurfIntegrand_d1
    dsimp only
    ring
  have hS_d2_pt : ∀ ε ∈ s, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun e => ellipSurfIntegrand_d1 e x) (ellipSurfIntegrand_d2 ε x) ε := by
    intro ε hε x hx
    have hw_pos : 0 < (1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2 := by
      linarith [hw_bounds ε hε x hx]
    have hsq_pos : 0 < Real.sqrt ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) :=
      Real.sqrt_pos.mpr hw_pos
    have hsqrt := (hw_deriv1 x ε hε).sqrt hw_pos.ne'
    have hden := hsqrt.const_mul (4 : ℝ)
    have hq := (hw_deriv2 x ε hε).fun_div hden (mul_ne_zero (by norm_num) hsq_pos.ne')
    refine hq.congr_deriv ?_
    unfold ellipSurfIntegrand_d2
    dsimp only
    generalize hW : (1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2 = W at hw_pos hsq_pos ⊢
    generalize (1 - x ^ 2) - 2 * x ^ 2 / (1 + ε) ^ 3 = w1
    generalize 6 * x ^ 2 / (1 + ε) ^ 4 = w2
    set sqW := Real.sqrt W
    have hsq2 : sqW ^ 2 = W := Real.sq_sqrt hw_pos.le
    field_simp [hsq_pos.ne', hw_pos.ne']
    ring_nf
    simp only [hsq2]
    ring
  have hS_d1_bd : ∀ ε ∈ s, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖ellipSurfIntegrand_d1 ε x‖ ≤ 10 := by
    intro ε hε x hx
    obtain ⟨hl, hu⟩ := h1eps_range ε hε
    have hw_lo := hw_bounds ε hε x hx
    have hsq_lo : (2 / 3 : ℝ) ≤ Real.sqrt ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) := by
      rw [show (2 / 3 : ℝ) = Real.sqrt (4 / 9) by norm_num]
      exact Real.sqrt_le_sqrt hw_lo
    have hden_pos : 0 < 4 * Real.sqrt ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) := by linarith
    have hx2 : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := ⟨sq_nonneg x, by nlinarith only [hx.1, hx.2]⟩
    have hinv3 : 0 ≤ 1 / (1 + ε) ^ 3 ∧ 1 / (1 + ε) ^ 3 ≤ 8 := by
      have h3 : (1 / 8 : ℝ) ≤ (1 + ε) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hl.le 3
        norm_num at h; exact h
      exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    have hw1_bd : |(1 - x ^ 2) - 2 * x ^ 2 / (1 + ε) ^ 3| ≤ 17 := by
      rw [abs_le]
      have hprod : 2 * x ^ 2 / (1 + ε) ^ 3 ≤ 16 := by
        calc 2 * x ^ 2 / (1 + ε) ^ 3 = (2 * x ^ 2) * (1 / (1 + ε) ^ 3) := by ring
          _ ≤ 2 * 8 := mul_le_mul (by linarith [hx2.2]) hinv3.2 (by positivity) (by norm_num)
          _ = 16 := by norm_num
      have hnn : 0 ≤ 2 * x ^ 2 / (1 + ε) ^ 3 := by positivity
      constructor <;> linarith [hx2.1, hx2.2]
    rw [Real.norm_eq_abs]
    unfold ellipSurfIntegrand_d1
    dsimp only
    rw [abs_div, abs_of_pos hden_pos]
    exact (div_le_iff₀ hden_pos).mpr (by linarith [hw1_bd, hsq_lo])
  have hS_d2_bd : ∀ ε ∈ s, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖ellipSurfIntegrand_d2 ε x‖ ≤ 500 := by
    intro ε hε x hx
    obtain ⟨hl, hu⟩ := h1eps_range ε hε
    have hw_lo := hw_bounds ε hε x hx
    have hsq_lo : (2 / 3 : ℝ) ≤ Real.sqrt ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) := by
      rw [show (2 / 3 : ℝ) = Real.sqrt (4 / 9) by norm_num]
      exact Real.sqrt_le_sqrt hw_lo
    have hx2 : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := ⟨sq_nonneg x, by nlinarith only [hx.1, hx.2]⟩
    have hw_up : (1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2 ≤ 4 := by
      have h2 : 1 / (1 + ε) ^ 2 ≤ 4 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hl.le 2
        norm_num at h; exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have ha : (1 + ε) * (1 - x ^ 2) ≤ (3 / 2) * (1 - x ^ 2) :=
        mul_le_mul_of_nonneg_right hu.le (by linarith [hx2.2])
      have hb : (1 / (1 + ε) ^ 2) * x ^ 2 ≤ 4 * x ^ 2 :=
        mul_le_mul_of_nonneg_right h2 hx2.1
      linarith [hx2.1, hx2.2]
    have hden_pos : 0 < 8 * ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) *
        Real.sqrt ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) := by
      have hw_pos : 0 < (1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2 := by linarith
      have hsq_pos : 0 < Real.sqrt ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) := by linarith
      positivity
    have hden_lo : (64 / 27 : ℝ) ≤ 8 * ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) *
        Real.sqrt ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) := by
      have hmul := mul_le_mul hw_lo hsq_lo (by norm_num) (by linarith [hw_lo])
      linarith
    have hinv3 : 1 / (1 + ε) ^ 3 ≤ 8 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hl.le 3
      norm_num at h; exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hinv4 : 1 / (1 + ε) ^ 4 ≤ 16 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hl.le 4
      norm_num at h; exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hw1_bd : |(1 - x ^ 2) - 2 * x ^ 2 / (1 + ε) ^ 3| ≤ 17 := by
      rw [abs_le]
      have hprod : 2 * x ^ 2 / (1 + ε) ^ 3 ≤ 16 := by
        calc 2 * x ^ 2 / (1 + ε) ^ 3 = (2 * x ^ 2) * (1 / (1 + ε) ^ 3) := by ring
          _ ≤ 2 * 8 := mul_le_mul (by linarith [hx2.2]) hinv3 (by positivity) (by norm_num)
          _ = 16 := by norm_num
      have hnn : 0 ≤ 2 * x ^ 2 / (1 + ε) ^ 3 := by positivity
      constructor <;> linarith [hx2.1, hx2.2]
    have hw2_bd : 0 ≤ 6 * x ^ 2 / (1 + ε) ^ 4 ∧ 6 * x ^ 2 / (1 + ε) ^ 4 ≤ 96 := by
      refine ⟨by positivity, ?_⟩
      calc 6 * x ^ 2 / (1 + ε) ^ 4 = (6 * x ^ 2) * (1 / (1 + ε) ^ 4) := by ring
        _ ≤ 6 * 16 := mul_le_mul (by linarith [hx2.2]) hinv4 (by positivity) (by norm_num)
        _ = 96 := by norm_num
    have hnum_bd : |2 * ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) * (6 * x ^ 2 / (1 + ε) ^ 4) -
        ((1 - x ^ 2) - 2 * x ^ 2 / (1 + ε) ^ 3) ^ 2| ≤ 1100 := by
      have hw1_sq : ((1 - x ^ 2) - 2 * x ^ 2 / (1 + ε) ^ 3) ^ 2 ≤ 289 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hw1_bd 2
        rw [sq_abs] at h
        norm_num at h; exact h
      have hw1_nn : 0 ≤ ((1 - x ^ 2) - 2 * x ^ 2 / (1 + ε) ^ 3) ^ 2 := sq_nonneg _
      have hterm1 : 0 ≤ 2 * ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) * (6 * x ^ 2 / (1 + ε) ^ 4) ∧
          2 * ((1 + ε) * (1 - x ^ 2) + (1 / (1 + ε) ^ 2) * x ^ 2) * (6 * x ^ 2 / (1 + ε) ^ 4) ≤ 768 := by
        have hprod := mul_le_mul hw_up hw2_bd.2 hw2_bd.1 (by norm_num)
        refine ⟨mul_nonneg (mul_nonneg (by norm_num) (by linarith [hw_lo])) hw2_bd.1, by linarith⟩
      rw [abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs]
    unfold ellipSurfIntegrand_d2
    dsimp only
    rw [abs_div, abs_of_pos hden_pos]
    have hmul := mul_le_mul_of_nonneg_right hden_lo (by norm_num : (0 : ℝ) ≤ 500)
    exact (div_le_iff₀ hden_pos).mpr (by linarith [hnum_bd, hmul])
  exact ⟨hw_bounds, hS_d1_pt, hS_d2_pt, hS_d1_bd, hS_d2_bd⟩

private lemma ellipSurf_second_deriv_at_zero :
    ellipSurfFactor 0 = 1 ∧
    (∀ ε ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt ellipSurfFactor (ellipSurfFactor_d1 ε) ε) ∧
    ellipSurfFactor_d1 0 = 0 ∧
    HasDerivAt ellipSurfFactor_d1 (4 / 5) 0 := by
  let s : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hs_open : IsOpen s := isOpen_Ioo
  obtain ⟨hw_bounds, hS_d1_pt, hS_d2_pt, hS_d1_bd, hS_d2_bd⟩ := ellipSurf_pt_and_bd
  have hS0 : ellipSurfFactor 0 = 1 := by
    unfold ellipSurfFactor ellipSurfIntegrand
    have hfun : (fun x : ℝ => (1 / 2 : ℝ) * Real.sqrt ((1 + 0) * (1 - x ^ 2) + 1 / (1 + 0) ^ 2 * x ^ 2)) =
        fun _ => (1 / 2 : ℝ) := by
      ext x; ring_nf; norm_num
    rw [hfun, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hSd1_0 : ellipSurfFactor_d1 0 = 0 := by
    unfold ellipSurfFactor_d1 ellipSurfIntegrand_d1
    have hfun : (fun x : ℝ => ((1 - x ^ 2) - 2 * x ^ 2 / (1 + 0) ^ 3) /
        (4 * Real.sqrt ((1 + 0) * (1 - x ^ 2) + 1 / (1 + 0) ^ 2 * x ^ 2))) =
        fun x : ℝ => (1 - 3 * x ^ 2) / 4 := by
      ext x
      have hw : (1 + (0 : ℝ)) * (1 - x ^ 2) + 1 / (1 + (0 : ℝ)) ^ 2 * x ^ 2 = 1 := by ring
      rw [hw, Real.sqrt_one]; ring
    rw [hfun]
    let F : ℝ → ℝ := fun x => (x - x ^ 3) / 4
    have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F ((1 - 3 * x ^ 2) / 4) x := fun x _ => by
      have hid := hasDerivAt_id' x
      refine ((hid.fun_sub (hid.fun_pow 3)).div_const 4).congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by continuity) _ _)]
    dsimp [F]; norm_num
  have hSd2_0_int : ∫ x in (-1 : ℝ)..1, ellipSurfIntegrand_d2 0 x = 4 / 5 := by
    unfold ellipSurfIntegrand_d2
    have hfun : (fun x : ℝ =>
        (2 * ((1 + 0) * (1 - x ^ 2) + 1 / (1 + 0) ^ 2 * x ^ 2) * (6 * x ^ 2 / (1 + 0) ^ 4) -
         ((1 - x ^ 2) - 2 * x ^ 2 / (1 + 0) ^ 3) ^ 2) /
        (8 * ((1 + 0) * (1 - x ^ 2) + 1 / (1 + 0) ^ 2 * x ^ 2) *
          Real.sqrt ((1 + 0) * (1 - x ^ 2) + 1 / (1 + 0) ^ 2 * x ^ 2))) =
        fun x : ℝ => (-1 + 18 * x ^ 2 - 9 * x ^ 4) / 8 := by
      ext x
      have hw : (1 + (0 : ℝ)) * (1 - x ^ 2) + 1 / (1 + (0 : ℝ)) ^ 2 * x ^ 2 = 1 := by ring
      rw [hw, Real.sqrt_one]
      ring
    rw [hfun]
    let F : ℝ → ℝ := fun x => (-x + 6 * x ^ 3 - (9 / 5) * x ^ 5) / 8
    have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F ((-1 + 18 * x ^ 2 - 9 * x ^ 4) / 8) x := fun x _ => by
      have hid := hasDerivAt_id' x
      have h1 := ((hid.neg.fun_add ((hid.fun_pow 3).const_mul 6)).fun_sub ((hid.fun_pow 5).const_mul (9 / 5))).div_const 8
      refine h1.congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by continuity) _ _)]
    dsimp [F]; norm_num
  have hcontS_all : ∀ e ∈ s, ContinuousOn (fun x => ellipSurfIntegrand e x) (Set.uIcc (-1) 1) := by
    intro e _
    unfold ellipSurfIntegrand
    have hw_cont : Continuous (fun x : ℝ => (1 + e) * (1 - x ^ 2) + (1 / (1 + e) ^ 2) * x ^ 2) :=
      (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).add
        (continuous_const.mul (continuous_id.pow 2))
    exact (continuous_const.mul (Real.continuous_sqrt.comp hw_cont)).continuousOn
  have hcontS1_all : ∀ e ∈ s, ContinuousOn (fun x => ellipSurfIntegrand_d1 e x) (Set.uIcc (-1) 1) := by
    intro e he
    rw [Set.uIcc_of_le (by norm_num)]
    intro x hx
    have hw_pos : 0 < (1 + e) * (1 - x ^ 2) + (1 / (1 + e) ^ 2) * x ^ 2 := by
      linarith [hw_bounds e he x hx]
    have hden_ne : 4 * Real.sqrt ((1 + e) * (1 - x ^ 2) + (1 / (1 + e) ^ 2) * x ^ 2) ≠ 0 :=
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr hw_pos)).ne'
    have hw_cont : Continuous (fun x : ℝ => (1 + e) * (1 - x ^ 2) + (1 / (1 + e) ^ 2) * x ^ 2) :=
      (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).add
        (continuous_const.mul (continuous_id.pow 2))
    have hw1_cont : Continuous (fun x : ℝ => (1 - x ^ 2) - 2 * x ^ 2 / (1 + e) ^ 3) :=
      (continuous_const.sub (continuous_id.pow 2)).sub
        ((continuous_const.mul (continuous_id.pow 2)).div_const ((1 + e) ^ 3))
    have hden_cont : Continuous (fun x : ℝ => 4 * Real.sqrt ((1 + e) * (1 - x ^ 2) + (1 / (1 + e) ^ 2) * x ^ 2)) :=
      continuous_const.mul (Real.continuous_sqrt.comp hw_cont)
    unfold ellipSurfIntegrand_d1
    dsimp only
    exact (hw1_cont.continuousAt.div hden_cont.continuousAt hden_ne).continuousWithinAt
  have hS_d1_all : ∀ ε ∈ s, HasDerivAt ellipSurfFactor (ellipSurfFactor_d1 ε) ε := by
    intro ε hε
    have hmeasS : ∀ᶠ e in 𝓝 ε, AEStronglyMeasurable (fun x => ellipSurfIntegrand e x) (volume.restrict (Set.uIoc (-1) 1)) := by
      filter_upwards [hs_open.mem_nhds hε] with e he
      exact ((hcontS_all e he).intervalIntegrable).def'.aestronglyMeasurable
    have hmeasS1 : AEStronglyMeasurable (fun x => ellipSurfIntegrand_d1 ε x) (volume.restrict (Set.uIoc (-1) 1)) := by
      exact ((hcontS1_all ε hε).intervalIntegrable).def'.aestronglyMeasurable
    have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (hs_open.mem_nhds hε) hmeasS (hcontS_all ε hε).intervalIntegrable hmeasS1
      (Filter.Eventually.of_forall fun x hx e he =>
        hS_d1_bd e he x (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hx)))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x hx e he =>
        hS_d1_pt e he x (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hx)))
    exact hint.2
  have hS_d2_0 : HasDerivAt ellipSurfFactor_d1 (4 / 5) 0 := by
    have h0s : (0 : ℝ) ∈ s := ⟨by norm_num, by norm_num⟩
    have hcontS2 : ContinuousOn (fun x => ellipSurfIntegrand_d2 0 x) (Set.uIcc (-1) 1) := by
      rw [Set.uIcc_of_le (by norm_num)]
      intro x hx
      have hw_pos : 0 < (1 + (0 : ℝ)) * (1 - x ^ 2) + (1 / (1 + (0 : ℝ)) ^ 2) * x ^ 2 := by
        linarith [hw_bounds 0 h0s x hx]
      have hden_ne : 8 * ((1 + (0 : ℝ)) * (1 - x ^ 2) + (1 / (1 + (0 : ℝ)) ^ 2) * x ^ 2) *
          Real.sqrt ((1 + (0 : ℝ)) * (1 - x ^ 2) + (1 / (1 + (0 : ℝ)) ^ 2) * x ^ 2) ≠ 0 := by
        have hsq := Real.sqrt_pos.mpr hw_pos; positivity
      have hw_cont : Continuous (fun x : ℝ => (1 + (0 : ℝ)) * (1 - x ^ 2) + (1 / (1 + (0 : ℝ)) ^ 2) * x ^ 2) :=
        (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).add
          (continuous_const.mul (continuous_id.pow 2))
      have hw1_cont : Continuous (fun x : ℝ => (1 - x ^ 2) - 2 * x ^ 2 / (1 + (0 : ℝ)) ^ 3) :=
        (continuous_const.sub (continuous_id.pow 2)).sub
          ((continuous_const.mul (continuous_id.pow 2)).div_const ((1 + (0 : ℝ)) ^ 3))
      have hw2_cont : Continuous (fun x : ℝ => 6 * x ^ 2 / (1 + (0 : ℝ)) ^ 4) :=
        (continuous_const.mul (continuous_id.pow 2)).div_const ((1 + (0 : ℝ)) ^ 4)
      have hnum_cont : Continuous (fun x : ℝ =>
          2 * ((1 + (0 : ℝ)) * (1 - x ^ 2) + (1 / (1 + (0 : ℝ)) ^ 2) * x ^ 2) * (6 * x ^ 2 / (1 + (0 : ℝ)) ^ 4) -
          ((1 - x ^ 2) - 2 * x ^ 2 / (1 + (0 : ℝ)) ^ 3) ^ 2) :=
        ((continuous_const.mul hw_cont).mul hw2_cont).sub (hw1_cont.pow 2)
      have hden_cont : Continuous (fun x : ℝ =>
          8 * ((1 + (0 : ℝ)) * (1 - x ^ 2) + (1 / (1 + (0 : ℝ)) ^ 2) * x ^ 2) *
          Real.sqrt ((1 + (0 : ℝ)) * (1 - x ^ 2) + (1 / (1 + (0 : ℝ)) ^ 2) * x ^ 2)) :=
        (continuous_const.mul hw_cont).mul (Real.continuous_sqrt.comp hw_cont)
      unfold ellipSurfIntegrand_d2
      dsimp only
      exact (hnum_cont.continuousAt.div hden_cont.continuousAt hden_ne).continuousWithinAt
    have hmeasS1 : ∀ᶠ e in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun x => ellipSurfIntegrand_d1 e x) (volume.restrict (Set.uIoc (-1) 1)) := by
      filter_upwards [hs_open.mem_nhds h0s] with e he
      exact ((hcontS1_all e he).intervalIntegrable).def'.aestronglyMeasurable
    have hmeasS2 : AEStronglyMeasurable (fun x => ellipSurfIntegrand_d2 0 x) (volume.restrict (Set.uIoc (-1) 1)) := by
      exact (hcontS2.intervalIntegrable).def'.aestronglyMeasurable
    have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (hs_open.mem_nhds h0s) hmeasS1 (hcontS1_all 0 h0s).intervalIntegrable hmeasS2
      (Filter.Eventually.of_forall fun x hx e he =>
        hS_d2_bd e he x (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hx)))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x hx e he =>
        hS_d2_pt e he x (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hx)))
    rw [hSd2_0_int] at hint
    exact hint.2
  exact ⟨hS0, hS_d1_all, hSd1_0, hS_d2_0⟩

private lemma ellipCoul_pt_and_bd :
    let s : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
    (∀ ε ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 4 : ℝ) ≤ (1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) ∧
    (∀ ε ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun e => ellipCoulIntegrand e t) (ellipCoulIntegrand_d1 ε t) ε) ∧
    (∀ ε ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun e => ellipCoulIntegrand_d1 e t) (ellipCoulIntegrand_d2 ε t) ε) ∧
    (∀ ε ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ellipCoulIntegrand_d1 ε t‖ ≤ 20) ∧
    (∀ ε ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ellipCoulIntegrand_d2 ε t‖ ≤ 5000) := by
  intro s
  have h1eps_range : ∀ ε ∈ s, (1 / 2 : ℝ) < 1 + ε ∧ 1 + ε < 3 / 2 := fun ε hε => ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hv_bounds : ∀ ε ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 4 : ℝ) ≤ (1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2) := by
    intro ε hε t ht
    obtain ⟨hl, hu⟩ := h1eps_range ε hε
    have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg t, by nlinarith only [ht.1, ht.2]⟩
    have hsq_lo : (1 / 4 : ℝ) ≤ (1 + ε) ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hl.le 2
      norm_num at h; exact h
    have hinv_lo : (2 / 3 : ℝ) ≤ 1 / (1 + ε) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have h1 : (1 / 4 : ℝ) * t ^ 2 ≤ (1 + ε) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hsq_lo ht2.1
    have h2 : (1 / 4 : ℝ) * (1 - t ^ 2) ≤ (1 / (1 + ε)) * (1 - t ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hinv_lo]) (by linarith [ht2.2])
    linarith
  have hv_deriv1 : ∀ (t : ℝ), ∀ ε ∈ s,
      HasDerivAt (fun e => (1 + e) ^ 2 * t ^ 2 + (1 / (1 + e)) * (1 - t ^ 2))
        (2 * (1 + ε) * t ^ 2 - (1 - t ^ 2) / (1 + ε) ^ 2) ε := by
    intro t ε hε
    obtain ⟨hl, _⟩ := h1eps_range ε hε
    have hlin : HasDerivAt (fun e : ℝ => 1 + e) 1 ε := (hasDerivAt_id' ε).const_add 1
    have hpow2 : HasDerivAt (fun e : ℝ => (1 + e) ^ 2) (2 * (1 + ε)) ε := by
      simpa using hlin.fun_pow 2
    have hinv : HasDerivAt (fun e : ℝ => 1 / (1 + e)) (-1 / (1 + ε) ^ 2) ε := by
      have h := (hasDerivAt_const ε (1 : ℝ)).fun_div hlin (by linarith)
      refine h.congr_deriv ?_; field_simp [show 1 + ε ≠ 0 by linarith]; ring
    refine ((hpow2.mul_const (t ^ 2)).fun_add (hinv.mul_const (1 - t ^ 2))).congr_deriv ?_; ring
  have hv_deriv2 : ∀ (t : ℝ), ∀ ε ∈ s,
      HasDerivAt (fun e => 2 * (1 + e) * t ^ 2 - (1 - t ^ 2) / (1 + e) ^ 2)
        (2 * t ^ 2 + 2 * (1 - t ^ 2) / (1 + ε) ^ 3) ε := by
    intro t ε hε
    obtain ⟨hl, _⟩ := h1eps_range ε hε
    have hlin : HasDerivAt (fun e : ℝ => 1 + e) 1 ε := (hasDerivAt_id' ε).const_add 1
    have hpow2 : HasDerivAt (fun e : ℝ => (1 + e) ^ 2) (2 * (1 + ε)) ε := by
      simpa using hlin.fun_pow 2
    have hdiv : HasDerivAt (fun e : ℝ => (1 - t ^ 2) / (1 + e) ^ 2) (-2 * (1 - t ^ 2) / (1 + ε) ^ 3) ε := by
      have h := (hasDerivAt_const ε (1 - t ^ 2)).fun_div hpow2 (pow_ne_zero 2 (by linarith))
      refine h.congr_deriv ?_; field_simp [show 1 + ε ≠ 0 by linarith]; ring
    refine (((hlin.const_mul 2).mul_const (t ^ 2)).fun_sub hdiv).congr_deriv ?_; ring
  have hC_d1_pt : ∀ ε ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun e => ellipCoulIntegrand e t) (ellipCoulIntegrand_d1 ε t) ε := by
    intro ε hε t ht
    have hv_pos : 0 < (1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2) := by
      linarith [hv_bounds ε hε t ht]
    have hsq_pos : 0 < Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) :=
      Real.sqrt_pos.mpr hv_pos
    have hsqrt := (hv_deriv1 t ε hε).sqrt hv_pos.ne'
    have hinv := (hasDerivAt_const ε (1 : ℝ)).fun_div hsqrt hsq_pos.ne'
    refine hinv.congr_deriv ?_
    unfold ellipCoulIntegrand_d1
    dsimp only
    generalize hV : (1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2) = V at hv_pos hsq_pos ⊢
    generalize 2 * (1 + ε) * t ^ 2 - (1 - t ^ 2) / (1 + ε) ^ 2 = v1
    set sqV := Real.sqrt V
    have hsq2 : sqV ^ 2 = V := Real.sq_sqrt hv_pos.le
    field_simp [hsq_pos.ne', hv_pos.ne']
    ring_nf
    rw [hsq2]
    ring
  have hC_d2_pt : ∀ ε ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun e => ellipCoulIntegrand_d1 e t) (ellipCoulIntegrand_d2 ε t) ε := by
    intro ε hε t ht
    have hv_pos : 0 < (1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2) := by
      linarith [hv_bounds ε hε t ht]
    have hsq_pos : 0 < Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) :=
      Real.sqrt_pos.mpr hv_pos
    have hv1 := hv_deriv1 t ε hε
    have hv2 := hv_deriv2 t ε hε
    have hsqrt := hv1.sqrt hv_pos.ne'
    have hden := (hv1.const_mul 2).fun_mul hsqrt
    have hq := (hv2.fun_div hden (mul_ne_zero (mul_ne_zero (by norm_num) hv_pos.ne') hsq_pos.ne')).fun_neg
    refine hq.congr_deriv ?_
    unfold ellipCoulIntegrand_d2
    dsimp only
    generalize hV : (1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2) = V at hv_pos hsq_pos ⊢
    generalize 2 * (1 + ε) * t ^ 2 - (1 - t ^ 2) / (1 + ε) ^ 2 = v1
    generalize 2 * t ^ 2 + 2 * (1 - t ^ 2) / (1 + ε) ^ 3 = v2
    set sqV := Real.sqrt V
    have hsq2 : sqV ^ 2 = V := Real.sq_sqrt hv_pos.le
    field_simp [hsq_pos.ne', hv_pos.ne']
    ring_nf
    simp only [hsq2]
    ring
  have hC_d1_bd : ∀ ε ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ellipCoulIntegrand_d1 ε t‖ ≤ 20 := by
    intro ε hε t ht
    obtain ⟨hl, hu⟩ := h1eps_range ε hε
    have hv_lo := hv_bounds ε hε t ht
    have hsq_lo : (1 / 2 : ℝ) ≤ Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]; exact Real.sqrt_le_sqrt hv_lo
    have hden_pos : 0 < 2 * ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) *
        Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) := by
      have hv_pos : 0 < (1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2) := by linarith
      have hsq_pos : 0 < Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) := by linarith
      positivity
    have hden_lo : (1 / 4 : ℝ) ≤ 2 * ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) *
        Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) := by
      have hmul := mul_le_mul hv_lo hsq_lo (by norm_num) (by linarith [hv_lo])
      linarith
    have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg t, by nlinarith only [ht.1, ht.2]⟩
    have hinv2 : 1 / (1 + ε) ^ 2 ≤ 4 := by
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hl.le 2
      norm_num at h2
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hv1_bd : |2 * (1 + ε) * t ^ 2 - (1 - t ^ 2) / (1 + ε) ^ 2| ≤ 5 := by
      rw [abs_le]
      have hprod1 : 0 ≤ 2 * (1 + ε) * t ^ 2 ∧ 2 * (1 + ε) * t ^ 2 ≤ 3 := by
        refine ⟨by positivity, ?_⟩
        have hm := mul_le_mul_of_nonneg_right (by linarith [hu] : 2 * (1 + ε) ≤ 3) ht2.1
        linarith [ht2.2]
      have hprod2 : 0 ≤ (1 - t ^ 2) / (1 + ε) ^ 2 ∧ (1 - t ^ 2) / (1 + ε) ^ 2 ≤ 4 := by
        refine ⟨div_nonneg (by linarith [ht2.2]) (by positivity), ?_⟩
        calc (1 - t ^ 2) / (1 + ε) ^ 2 = (1 - t ^ 2) * (1 / (1 + ε) ^ 2) := by ring
          _ ≤ 1 * 4 := mul_le_mul (by linarith [ht2.1]) hinv2 (by positivity) (by norm_num)
          _ = 4 := by norm_num
      constructor <;> linarith
    rw [Real.norm_eq_abs]
    unfold ellipCoulIntegrand_d1
    dsimp only
    rw [abs_neg, abs_div, abs_of_pos hden_pos]
    have hmul := mul_le_mul_of_nonneg_right hden_lo (by norm_num : (0 : ℝ) ≤ 20)
    exact (div_le_iff₀ hden_pos).mpr (by linarith [hv1_bd, hmul])
  have hC_d2_bd : ∀ ε ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ellipCoulIntegrand_d2 ε t‖ ≤ 5000 := by
    intro ε hε t ht
    obtain ⟨hl, hu⟩ := h1eps_range ε hε
    have hv_lo := hv_bounds ε hε t ht
    have hsq_lo : (1 / 2 : ℝ) ≤ Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]; exact Real.sqrt_le_sqrt hv_lo
    have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg t, by nlinarith only [ht.1, ht.2]⟩
    have hv_up : (1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2) ≤ 3 := by
      have hsq : (1 + ε) ^ 2 ≤ 9 / 4 := by
        have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + ε) hu.le 2
        norm_num at h; exact h
      have hinv : 1 / (1 + ε) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have ha : (1 + ε) ^ 2 * t ^ 2 ≤ (9 / 4) * t ^ 2 := mul_le_mul_of_nonneg_right hsq ht2.1
      have hb : (1 / (1 + ε)) * (1 - t ^ 2) ≤ 2 * (1 - t ^ 2) :=
        mul_le_mul_of_nonneg_right hinv (by linarith [ht2.2])
      linarith [ht2.1, ht2.2]
    have hden_pos : 0 < 4 * ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) ^ 2 *
        Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) := by
      have hv_pos : 0 < (1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2) := by linarith
      have hsq_pos : 0 < Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) := by linarith
      positivity
    have hden_lo : (1 / 8 : ℝ) ≤ 4 * ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) ^ 2 *
        Real.sqrt ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) := by
      have hv2_lo : (1 / 16 : ℝ) ≤ ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hv_lo 2
        linarith [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
      have hmul := mul_le_mul hv2_lo hsq_lo (by norm_num) (by positivity)
      linarith
    have hinv2 : 1 / (1 + ε) ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hl.le 2
      norm_num at h; exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hinv3 : 1 / (1 + ε) ^ 3 ≤ 8 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hl.le 3
      norm_num at h; exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hv1_bd : |2 * (1 + ε) * t ^ 2 - (1 - t ^ 2) / (1 + ε) ^ 2| ≤ 5 := by
      rw [abs_le]
      have hprod1 : 0 ≤ 2 * (1 + ε) * t ^ 2 ∧ 2 * (1 + ε) * t ^ 2 ≤ 3 := by
        refine ⟨by positivity, ?_⟩
        have hm := mul_le_mul_of_nonneg_right (by linarith [hu] : 2 * (1 + ε) ≤ 3) ht2.1
        linarith [ht2.2]
      have hprod2 : 0 ≤ (1 - t ^ 2) / (1 + ε) ^ 2 ∧ (1 - t ^ 2) / (1 + ε) ^ 2 ≤ 4 := by
        refine ⟨div_nonneg (by linarith [ht2.2]) (by positivity), ?_⟩
        calc (1 - t ^ 2) / (1 + ε) ^ 2 = (1 - t ^ 2) * (1 / (1 + ε) ^ 2) := by ring
          _ ≤ 1 * 4 := mul_le_mul (by linarith [ht2.1]) hinv2 (by positivity) (by norm_num)
          _ = 4 := by norm_num
      constructor <;> linarith
    have hv2_bd : 0 ≤ 2 * t ^ 2 + 2 * (1 - t ^ 2) / (1 + ε) ^ 3 ∧
        2 * t ^ 2 + 2 * (1 - t ^ 2) / (1 + ε) ^ 3 ≤ 18 := by
      refine ⟨add_nonneg (by positivity) (div_nonneg (by linarith [ht2.2]) (by positivity)), ?_⟩
      have hprod2 : 2 * (1 - t ^ 2) / (1 + ε) ^ 3 ≤ 16 := by
        calc 2 * (1 - t ^ 2) / (1 + ε) ^ 3 = (2 * (1 - t ^ 2)) * (1 / (1 + ε) ^ 3) := by ring
          _ ≤ 2 * 8 := mul_le_mul (by linarith [ht2.1]) hinv3 (by positivity) (by norm_num)
          _ = 16 := by norm_num
      linarith [ht2.2]
    have hnum_bd : |3 * (2 * (1 + ε) * t ^ 2 - (1 - t ^ 2) / (1 + ε) ^ 2) ^ 2 -
        2 * ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) * (2 * t ^ 2 + 2 * (1 - t ^ 2) / (1 + ε) ^ 3)| ≤ 200 := by
      have hv1_sq : (2 * (1 + ε) * t ^ 2 - (1 - t ^ 2) / (1 + ε) ^ 2) ^ 2 ≤ 25 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hv1_bd 2
        rw [sq_abs] at h
        norm_num at h; exact h
      have hv1_nn : 0 ≤ (2 * (1 + ε) * t ^ 2 - (1 - t ^ 2) / (1 + ε) ^ 2) ^ 2 := sq_nonneg _
      have hterm2 : 0 ≤ 2 * ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) * (2 * t ^ 2 + 2 * (1 - t ^ 2) / (1 + ε) ^ 3) ∧
          2 * ((1 + ε) ^ 2 * t ^ 2 + (1 / (1 + ε)) * (1 - t ^ 2)) * (2 * t ^ 2 + 2 * (1 - t ^ 2) / (1 + ε) ^ 3) ≤ 108 := by
        have hprod := mul_le_mul hv_up hv2_bd.2 hv2_bd.1 (by norm_num)
        refine ⟨mul_nonneg (mul_nonneg (by norm_num) (by linarith [hv_lo])) hv2_bd.1, by linarith⟩
      rw [abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs]
    unfold ellipCoulIntegrand_d2
    dsimp only
    rw [abs_div, abs_of_pos hden_pos]
    have hmul := mul_le_mul_of_nonneg_right hden_lo (by norm_num : (0 : ℝ) ≤ 5000)
    exact (div_le_iff₀ hden_pos).mpr (by linarith [hnum_bd, hmul])
  exact ⟨hv_bounds, hC_d1_pt, hC_d2_pt, hC_d1_bd, hC_d2_bd⟩

private lemma ellipCoul_second_deriv_at_zero :
    ellipCoulFactor 0 = 1 ∧
    (∀ ε ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt ellipCoulFactor (ellipCoulFactor_d1 ε) ε) ∧
    ellipCoulFactor_d1 0 = 0 ∧
    HasDerivAt ellipCoulFactor_d1 (-(2 / 5)) 0 := by
  let s : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hs_open : IsOpen s := isOpen_Ioo
  obtain ⟨hv_bounds, hC_d1_pt, hC_d2_pt, hC_d1_bd, hC_d2_bd⟩ := ellipCoul_pt_and_bd
  have hC0 : ellipCoulFactor 0 = 1 := by
    unfold ellipCoulFactor ellipCoulIntegrand
    have hfun : (fun t : ℝ => 1 / Real.sqrt ((1 + 0) ^ 2 * t ^ 2 + 1 / (1 + 0) * (1 - t ^ 2))) =
        fun _ => (1 : ℝ) := by
      ext t; ring_nf; norm_num
    rw [hfun, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hCd1_0 : ellipCoulFactor_d1 0 = 0 := by
    unfold ellipCoulFactor_d1 ellipCoulIntegrand_d1
    have hfun : (fun t : ℝ => -((2 * (1 + 0) * t ^ 2 - (1 - t ^ 2) / (1 + 0) ^ 2) /
        (2 * ((1 + 0) ^ 2 * t ^ 2 + 1 / (1 + 0) * (1 - t ^ 2)) *
          Real.sqrt ((1 + 0) ^ 2 * t ^ 2 + 1 / (1 + 0) * (1 - t ^ 2))))) =
        fun t : ℝ => (1 - 3 * t ^ 2) / 2 := by
      ext t
      have hv : (1 + (0 : ℝ)) ^ 2 * t ^ 2 + 1 / (1 + (0 : ℝ)) * (1 - t ^ 2) = 1 := by ring
      rw [hv, Real.sqrt_one]; ring
    rw [hfun]
    let F : ℝ → ℝ := fun t => (t - t ^ 3) / 2
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - 3 * t ^ 2) / 2) t := fun t _ => by
      have hid := hasDerivAt_id' t
      refine ((hid.fun_sub (hid.fun_pow 3)).div_const 2).congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by continuity) _ _)]
    dsimp [F]; norm_num
  have hCd2_0_int : ∫ t in (0 : ℝ)..1, ellipCoulIntegrand_d2 0 t = -(2 / 5) := by
    unfold ellipCoulIntegrand_d2
    have hfun : (fun t : ℝ =>
        (3 * (2 * (1 + 0) * t ^ 2 - (1 - t ^ 2) / (1 + 0) ^ 2) ^ 2 -
         2 * ((1 + 0) ^ 2 * t ^ 2 + 1 / (1 + 0) * (1 - t ^ 2)) * (2 * t ^ 2 + 2 * (1 - t ^ 2) / (1 + 0) ^ 3)) /
        (4 * ((1 + 0) ^ 2 * t ^ 2 + 1 / (1 + 0) * (1 - t ^ 2)) ^ 2 *
          Real.sqrt ((1 + 0) ^ 2 * t ^ 2 + 1 / (1 + 0) * (1 - t ^ 2)))) =
        fun t : ℝ => (3 * (3 * t ^ 2 - 1) ^ 2 - 4) / 4 := by
      ext t
      have hv : (1 + (0 : ℝ)) ^ 2 * t ^ 2 + 1 / (1 + (0 : ℝ)) * (1 - t ^ 2) = 1 := by ring
      rw [hv, Real.sqrt_one]; ring
    rw [hfun]
    let F : ℝ → ℝ := fun t => ((27 / 5) * t ^ 5 - 6 * t ^ 3 - t) / 4
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((3 * (3 * t ^ 2 - 1) ^ 2 - 4) / 4) t := fun t _ => by
      have hid := hasDerivAt_id' t
      have h1 := (((hid.fun_pow 5).const_mul (27 / 5)).fun_sub ((hid.fun_pow 3).const_mul 6)).fun_sub hid
      refine (h1.div_const 4).congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by continuity) _ _)]
    dsimp [F]; norm_num
  have hcontC_all : ∀ e ∈ s, ContinuousOn (fun t => ellipCoulIntegrand e t) (Set.uIcc 0 1) := by
    intro e he
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    have hv_pos : 0 < (1 + e) ^ 2 * t ^ 2 + (1 / (1 + e)) * (1 - t ^ 2) := by
      linarith [hv_bounds e he t ht]
    have hden_ne : Real.sqrt ((1 + e) ^ 2 * t ^ 2 + (1 / (1 + e)) * (1 - t ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr hv_pos).ne'
    have hv_cont : Continuous (fun t : ℝ => (1 + e) ^ 2 * t ^ 2 + (1 / (1 + e)) * (1 - t ^ 2)) :=
      (continuous_const.mul (continuous_id.pow 2)).add
        (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))
    unfold ellipCoulIntegrand
    exact (continuousAt_const.div (Real.continuous_sqrt.comp hv_cont).continuousAt hden_ne).continuousWithinAt
  have hcontC1_all : ∀ e ∈ s, ContinuousOn (fun t => ellipCoulIntegrand_d1 e t) (Set.uIcc 0 1) := by
    intro e he
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    have hv_pos : 0 < (1 + e) ^ 2 * t ^ 2 + (1 / (1 + e)) * (1 - t ^ 2) := by
      linarith [hv_bounds e he t ht]
    have hden_ne : 2 * ((1 + e) ^ 2 * t ^ 2 + (1 / (1 + e)) * (1 - t ^ 2)) *
        Real.sqrt ((1 + e) ^ 2 * t ^ 2 + (1 / (1 + e)) * (1 - t ^ 2)) ≠ 0 := by
      have hsq := Real.sqrt_pos.mpr hv_pos; positivity
    have hv_cont : Continuous (fun t : ℝ => (1 + e) ^ 2 * t ^ 2 + (1 / (1 + e)) * (1 - t ^ 2)) :=
      (continuous_const.mul (continuous_id.pow 2)).add
        (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))
    have hv1_cont : Continuous (fun t : ℝ => 2 * (1 + e) * t ^ 2 - (1 - t ^ 2) / (1 + e) ^ 2) :=
      (continuous_const.mul (continuous_id.pow 2)).sub
        ((continuous_const.sub (continuous_id.pow 2)).div_const ((1 + e) ^ 2))
    have hden_cont : Continuous (fun t : ℝ =>
        2 * ((1 + e) ^ 2 * t ^ 2 + (1 / (1 + e)) * (1 - t ^ 2)) *
        Real.sqrt ((1 + e) ^ 2 * t ^ 2 + (1 / (1 + e)) * (1 - t ^ 2))) :=
      (continuous_const.mul hv_cont).mul (Real.continuous_sqrt.comp hv_cont)
    unfold ellipCoulIntegrand_d1
    dsimp only
    exact (hv1_cont.continuousAt.div hden_cont.continuousAt hden_ne).neg.continuousWithinAt
  have hC_d1_all : ∀ ε ∈ s, HasDerivAt ellipCoulFactor (ellipCoulFactor_d1 ε) ε := by
    intro ε hε
    have hmeasC : ∀ᶠ e in 𝓝 ε, AEStronglyMeasurable (fun t => ellipCoulIntegrand e t) (volume.restrict (Set.uIoc 0 1)) := by
      filter_upwards [hs_open.mem_nhds hε] with e he
      exact ((hcontC_all e he).intervalIntegrable).def'.aestronglyMeasurable
    have hmeasC1 : AEStronglyMeasurable (fun t => ellipCoulIntegrand_d1 ε t) (volume.restrict (Set.uIoc 0 1)) := by
      exact ((hcontC1_all ε hε).intervalIntegrable).def'.aestronglyMeasurable
    have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (hs_open.mem_nhds hε) hmeasC (hcontC_all ε hε).intervalIntegrable hmeasC1
      (Filter.Eventually.of_forall fun t ht e he =>
        hC_d1_bd e he t (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t ht e he =>
        hC_d1_pt e he t (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)))
    exact hint.2
  have hC_d2_0 : HasDerivAt ellipCoulFactor_d1 (-(2 / 5)) 0 := by
    have h0s : (0 : ℝ) ∈ s := ⟨by norm_num, by norm_num⟩
    have hcontC2 : ContinuousOn (fun t => ellipCoulIntegrand_d2 0 t) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num)]
      intro t ht
      have hv_pos : 0 < (1 + (0 : ℝ)) ^ 2 * t ^ 2 + (1 / (1 + (0 : ℝ))) * (1 - t ^ 2) := by
        linarith [hv_bounds 0 h0s t ht]
      have hden_ne : 4 * ((1 + (0 : ℝ)) ^ 2 * t ^ 2 + (1 / (1 + (0 : ℝ))) * (1 - t ^ 2)) ^ 2 *
          Real.sqrt ((1 + (0 : ℝ)) ^ 2 * t ^ 2 + (1 / (1 + (0 : ℝ))) * (1 - t ^ 2)) ≠ 0 := by
        have hsq := Real.sqrt_pos.mpr hv_pos; positivity
      have hv_cont : Continuous (fun t : ℝ => (1 + (0 : ℝ)) ^ 2 * t ^ 2 + (1 / (1 + (0 : ℝ))) * (1 - t ^ 2)) :=
        (continuous_const.mul (continuous_id.pow 2)).add
          (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)))
      have hv1_cont : Continuous (fun t : ℝ => 2 * (1 + (0 : ℝ)) * t ^ 2 - (1 - t ^ 2) / (1 + (0 : ℝ)) ^ 2) :=
        (continuous_const.mul (continuous_id.pow 2)).sub
          ((continuous_const.sub (continuous_id.pow 2)).div_const ((1 + (0 : ℝ)) ^ 2))
      have hv2_cont : Continuous (fun t : ℝ => 2 * t ^ 2 + 2 * (1 - t ^ 2) / (1 + (0 : ℝ)) ^ 3) :=
        (continuous_const.mul (continuous_id.pow 2)).add
          ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).div_const ((1 + (0 : ℝ)) ^ 3))
      have hnum_cont : Continuous (fun t : ℝ =>
          3 * (2 * (1 + (0 : ℝ)) * t ^ 2 - (1 - t ^ 2) / (1 + (0 : ℝ)) ^ 2) ^ 2 -
          2 * ((1 + (0 : ℝ)) ^ 2 * t ^ 2 + (1 / (1 + (0 : ℝ))) * (1 - t ^ 2)) *
            (2 * t ^ 2 + 2 * (1 - t ^ 2) / (1 + (0 : ℝ)) ^ 3)) :=
        (continuous_const.mul (hv1_cont.pow 2)).sub ((continuous_const.mul hv_cont).mul hv2_cont)
      have hden_cont : Continuous (fun t : ℝ =>
          4 * ((1 + (0 : ℝ)) ^ 2 * t ^ 2 + (1 / (1 + (0 : ℝ))) * (1 - t ^ 2)) ^ 2 *
          Real.sqrt ((1 + (0 : ℝ)) ^ 2 * t ^ 2 + (1 / (1 + (0 : ℝ))) * (1 - t ^ 2))) :=
        (continuous_const.mul (hv_cont.pow 2)).mul (Real.continuous_sqrt.comp hv_cont)
      unfold ellipCoulIntegrand_d2
      dsimp only
      exact (hnum_cont.continuousAt.div hden_cont.continuousAt hden_ne).continuousWithinAt
    have hmeasC1 : ∀ᶠ e in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun t => ellipCoulIntegrand_d1 e t) (volume.restrict (Set.uIoc 0 1)) := by
      filter_upwards [hs_open.mem_nhds h0s] with e he
      exact ((hcontC1_all e he).intervalIntegrable).def'.aestronglyMeasurable
    have hmeasC2 : AEStronglyMeasurable (fun t => ellipCoulIntegrand_d2 0 t) (volume.restrict (Set.uIoc 0 1)) := by
      exact (hcontC2.intervalIntegrable).def'.aestronglyMeasurable
    have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (hs_open.mem_nhds h0s) hmeasC1 (hcontC1_all 0 h0s).intervalIntegrable hmeasC2
      (Filter.Eventually.of_forall fun t ht e he =>
        hC_d2_bd e he t (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t ht e he =>
        hC_d2_pt e he t (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)))
    rw [hCd2_0_int] at hint
    exact hint.2
  exact ⟨hC0, hC_d1_all, hCd1_0, hC_d2_0⟩

/-- **Section 2 Headline Theorem (`CRY-158`, `shape, not a result`):**
Closes all Audit CS2 blockers for the atomic nucleus (`open_class: limit` due to phenomenological
couplings and Nilsson parameters):
1. Exact `44`-orbit `FCC12` Yukawa Green's function `yukawaG_FCC` (`mu = 1/2`), sum rule `4`, positivity.
2. `StrongForce.psiBaryon` (`C_2 = 0`), `64 = 20 + 40 + 4` `S_3` spin-isospin projectors on `(Fin 4)^3`,
   and `SU(4)` `-3` degeneracy broken by `g_S (sigma_1 . sigma_2)` (`30` vs `40`).
3. Full `665`-site `FCC12` Dirichlet proof: EVERY nonzero singlet wavefunction has strictly positive
   energy (`E > 0`, unbound via Doob `h`-transform witness), while `(S = 1, I = 0)` deuteron has
   negative energy (`E < 0`, bound via `psiDeuteron`).
4. Exact `FCC` bond-counting nuclear saturation (`fccClusterBonds S <= 6 * (S.card - 1) < 6 * S.card`
   for EVERY finite nonempty `FCC` cluster `S`, plus `A = 4` (`5` bonds) and `A = 13` (`36` bonds)).
5. Non-circular `HasDerivAt` + `intervalIntegral` derivation of the Bohr-Wheeler ellipsoidal
   deformation derivatives `(4/5, -2/5)` linking directly to `fissCoeff`, `Z_beta`, and Nilsson
   magic numbers `[2, 8, 20, 28, 50, 82, 126]`. -/
theorem AtomicNucleus_FCC12YukawaDeuteronBinding_Saturation_And_BohrWheelerFission_CRY158 :
    ((∀ x : FCC12, (1 / 12 : ℝ) * (-lapFCC yukawaG_FCC x) + (1 / 4 : ℝ) * yukawaG_FCC x =
        if x = 0 then 1 else 0) ∧
      ∑ x : FCC12, yukawaG_FCC x = 4 ∧
      (∀ x : FCC12, 0 < yukawaG_FCC x) ∧
      (∀ x : FCC12, x ≠ 0 → yukawaG_FCC x < yukawaG_FCC 0)) ∧
    ((StrongForce.C2_3x3x3 StrongForce.psiBaryon = 0 ∧
       (∀ f p, PS64 f p + PM64 f p + PA64 f p = f p) ∧
       (∀ f p, PS64 (PS64 f) p = PS64 f p ∧ PM64 (PM64 f) p = PM64 f p ∧ PA64 (PA64 f) p = PA64 f p) ∧
       (∀ f p, PS64 (PM64 f) p = 0 ∧ PS64 (PA64 f) p = 0 ∧ PM64 (PA64 f) p = 0) ∧
       (∑ p : Fin 4 × Fin 4 × Fin 4, PS64 (fun q => if q = p then 1 else 0) p = 20 ∧
        ∑ p : Fin 4 × Fin 4 × Fin 4, PM64 (fun q => if q = p then 1 else 0) p = 40 ∧
        ∑ p : Fin 4 × Fin 4 × Fin 4, PA64 (fun q => if q = p then 1 else 0) p = 4)) ∧
      (ClassicGRKerrRNBirkhoffAndPlanckLocking.sigmaDotZ16 * ClassicGRKerrRNBirkhoffAndPlanckLocking.P01_Z4 =
        ClassicGRKerrRNBirkhoffAndPlanckLocking.P01_Z4 ∧
       ClassicGRKerrRNBirkhoffAndPlanckLocking.sigmaDotZ16 * ClassicGRKerrRNBirkhoffAndPlanckLocking.P10_Z4 =
        (-3 : ℤ) • ClassicGRKerrRNBirkhoffAndPlanckLocking.P10_Z4 ∧
       ClassicGRKerrRNBirkhoffAndPlanckLocking.sigmaTauC16 *
        ClassicGRKerrRNBirkhoffAndPlanckLocking.P01_Z4.map (Int.cast : ℤ → ℂ) =
        (-3 : ℂ) • ClassicGRKerrRNBirkhoffAndPlanckLocking.P01_Z4.map (Int.cast : ℤ → ℂ) ∧
       ClassicGRKerrRNBirkhoffAndPlanckLocking.sigmaTauC16 *
        ClassicGRKerrRNBirkhoffAndPlanckLocking.P10_Z4.map (Int.cast : ℤ → ℂ) =
        (-3 : ℂ) • ClassicGRKerrRNBirkhoffAndPlanckLocking.P10_Z4.map (Int.cast : ℤ → ℂ))) ∧
    (Fintype.card DirFCC = 665 ∧
      (∀ ψ : DirFCC → ℝ, (∃ p : DirFCC, ψ p ≠ 0) →
        0 < ∑ p : DirFCC, ψ p * H_NN_dir 80 (gEffChannel (63 / 2) (-2) (5 / 2) (-3) (-3)) ψ p) ∧
      (∑ p : DirFCC, psiDeuteron p * H_NN_dir 80 (gEffChannel (63 / 2) (-2) (5 / 2) 1 (-3)) psiDeuteron p < 0) ∧
      (∑ p : DirFCC, psiDeuteron p * H_NN_dir 80 50 psiDeuteron p < 0)) ∧
    ((∀ S : Finset (ℤ × ℤ × ℤ), S.Nonempty →
        2 * fccClusterBonds S = ∑ x ∈ S, (Finset.univ.filter fun e : Fin 12 => x + fccShifts3Z e ∈ S).card ∧
        fccClusterBonds S ≤ 6 * (S.card - 1) ∧
        fccClusterBonds S < 6 * S.card ∧
        12 ≤ 12 * S.card - 2 * fccClusterBonds S) ∧
      (fccClusterA4.card = 4 ∧ fccClusterBonds fccClusterA4 = 5 ∧
       fccClusterA13.card = 13 ∧ fccClusterBonds fccClusterA13 = 36)) ∧
    ((ellipSurfFactor 0 = 1 ∧ ellipCoulFactor 0 = 1 ∧
      ellipSurfFactor_d1 0 = 0 ∧ ellipCoulFactor_d1 0 = 0 ∧
      HasDerivAt ellipSurfFactor_d1 (4 / 5) 0 ∧
      HasDerivAt ellipCoulFactor_d1 (-(2 / 5)) 0) ∧
      (∀ _aV aS aC aA A Z : ℝ, 0 < aS → 0 < aC → 0 < aA → 0 < A →
        let E_S := aS * A ^ ((2 : ℝ) / 3)
        let E_C := aC * Z ^ 2 / A ^ ((1 : ℝ) / 3)
        let E_def := fun ε => E_S * ellipSurfFactor ε + E_C * ellipCoulFactor ε
        let E_def' := fun ε => E_S * ellipSurfFactor_d1 ε + E_C * ellipCoulFactor_d1 ε
        (∀ ε ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt E_def (E_def' ε) ε) ∧
        E_def' 0 = 0 ∧
        HasDerivAt E_def' (2 * ClassicGRKerrRNBirkhoffAndPlanckLocking.fissCoeff aS aC A Z) 0 ∧
        (2 * ClassicGRKerrRNBirkhoffAndPlanckLocking.fissCoeff aS aC A Z < 0 ↔ 2 * aS / aC < Z ^ 2 / A) ∧
        (0 < ClassicGRKerrRNBirkhoffAndPlanckLocking.Z_beta aC aA A ∧
         ClassicGRKerrRNBirkhoffAndPlanckLocking.Z_beta aC aA A < A / 2)) ∧
      ClassicGRKerrRNBirkhoffAndPlanckLocking.sortNats
        (((ClassicGRKerrRNBirkhoffAndPlanckLocking.sortGapsDesc
          (ClassicGRKerrRNBirkhoffAndPlanckLocking.cumGapsAux 0
            (ClassicGRKerrRNBirkhoffAndPlanckLocking.sortShells
              (ClassicGRKerrRNBirkhoffAndPlanckLocking.nilssonShells true)))).take 7).map Prod.snd) =
        [2, 8, 20, 28, 50, 82, 126]) := by
  have hGR := ClassicGRKerrRNBirkhoffAndPlanckLocking.PlanckLocking_And_AtomicNucleus.2
  obtain ⟨hBar, hSU4, hLDM, hNil⟩ := hGR
  have hS := ellipSurf_second_deriv_at_zero
  have hC := ellipCoul_second_deriv_at_zero
  obtain ⟨hBind1, hBind2, hBind3⟩ := dirFCC_deuteron_vs_singlet
  obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6⟩ := su4_64_projectors
  refine ⟨yukawaG_FCC_props,
    ⟨⟨hBar.1, hP1, fun f p => ⟨hP2 f p, hP3 f p, hP4 f p⟩, hP5, hP6⟩,
     ⟨hSU4.2.1, hSU4.2.2.1, hSU4.2.2.2.1, hSU4.2.2.2.2.1⟩⟩,
    ⟨dirFCC_card_symm_and_yukawa_eq.1, hBind1, hBind2, hBind3⟩,
    ⟨fcc_saturation_all_clusters, fcc_cluster_examples_chk⟩,
    ⟨⟨hS.1, hC.1, hS.2.2.1, hC.2.2.1, hS.2.2.2, hC.2.2.2⟩, ?_, hNil.2.1⟩⟩
  intro aV aS aC aA A Z haS haC haA hA E_S E_C E_def E_def'
  have hL := hLDM aV aS aC aA A Z haS haC haA hA
  refine ⟨fun ε hε => ((hS.2.1 ε hε).const_mul E_S).fun_add ((hC.2.1 ε hε).const_mul E_C),
    by dsimp only [E_def']; rw [hS.2.2.1, hC.2.2.1]; ring, ?_,
    ⟨fun h => hL.2.2.2.2.2.mp (by linarith), fun h => by have := hL.2.2.2.2.2.mpr h; linarith⟩,
    hL.2.2.2.2.1⟩
  have hd2 := (hS.2.2.2.const_mul E_S).fun_add (hC.2.2.2.const_mul E_C)
  refine hd2.congr_deriv ?_
  dsimp only [E_S, E_C]
  unfold ClassicGRKerrRNBirkhoffAndPlanckLocking.fissCoeff
  ring


/-! ## §3. Moduli Stabilization & Inflation (`CRY-141`): Maldacena-Nunez AdS No-Go, Positive-Casimir Runaway, `(+, -, +)` `EscA`/`EscB` de Sitter Windows, & Slow-Roll `η`-Problem / Inflection Trade-Off -/

/-- General power-law Einstein-frame moduli potential `V(b) = ∑_{i ∈ s} A_i b^{-n_i}`. -/
noncomputable def moduliPotentialSum {ι : Type*} (s : Finset ι) (A n : ι → ℝ) (b : ℝ) : ℝ :=
  ∑ i ∈ s, A i * b ^ (-n i)

/-- First `b`-derivative of `moduliPotentialSum`: `∑_{i ∈ s} (-n_i) A_i b^{-n_i - 1}`. -/
noncomputable def moduliPotentialSum_d1 {ι : Type*} (s : Finset ι) (A n : ι → ℝ) (b : ℝ) : ℝ :=
  ∑ i ∈ s, (-n i) * A i * b ^ (-n i - 1)

/-- Three-term `(+, -, +)` Einstein-frame moduli potential `A_1 b^{-n_1} - A_2 b^{-n_2} + A_3 b^{-n_3}`. -/
noncomputable def moduliPot3 (A1 A2 A3 n1 n2 n3 b : ℝ) : ℝ :=
  A1 * b ^ (-n1) - A2 * b ^ (-n2) + A3 * b ^ (-n3)

/-- First `b`-derivative of `moduliPot3`. -/
noncomputable def moduliPot3_d1 (A1 A2 A3 n1 n2 n3 b : ℝ) : ℝ :=
  -n1 * A1 * b ^ (-n1 - 1) + n2 * A2 * b ^ (-n2 - 1) - n3 * A3 * b ^ (-n3 - 1)

/-- Second `b`-derivative of `moduliPot3`. -/
noncomputable def moduliPot3_d2 (A1 A2 A3 n1 n2 n3 b : ℝ) : ℝ :=
  n1 * (n1 + 1) * A1 * b ^ (-n1 - 2) - n2 * (n2 + 1) * A2 * b ^ (-n2 - 2) +
    n3 * (n3 + 1) * A3 * b ^ (-n3 - 2)

/-- Canonical `4 + d` radion normalization factor `κ_d = √(d (d + 2) / 2)` (`φ = κ_d ln b`). -/
noncomputable def kappaRadion (d : ℝ) : ℝ :=
  Real.sqrt (d * (d + 2) / 2)

/-- Potential slow-roll parameter `ε_V = (1/2) (V_φ / V)^2 = (1/2) (b V_b / (κ_d V))^2`. -/
noncomputable def epsVSlowRoll (V V' kappa b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (b * V' / (kappa * V)) ^ 2

/-- Potential slow-roll curvature parameter `η_V = V_{φφ} / V = (b^2 V_{bb} + b V_b) / (κ_d^2 V)`. -/
noncomputable def etaVSlowRoll (V V' V'' kappa b : ℝ) : ℝ :=
  (b ^ 2 * V'' + b * V') / (kappa ^ 2 * V)

private lemma hasDerivAt_neg_rpow (n b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun x : ℝ => x ^ (-n)) (-n * b ^ (-n - 1)) b :=
  Real.hasDerivAt_rpow_const (Or.inl hb.ne')

private lemma maldacena_nunez_and_runaway {ι : Type*} (s : Finset ι) (A n : ι → ℝ) :
    (∀ b : ℝ, 0 < b →
      HasDerivAt (moduliPotentialSum s A n) (moduliPotentialSum_d1 s A n b) b) ∧
    (∀ (A_curv n1 b0 : ℝ), 0 < n1 → 0 < b0 →
      (∀ k ∈ s, n1 < n k ∧ 0 ≤ A k) →
      (-n1 * A_curv * b0 ^ (-n1 - 1) + moduliPotentialSum_d1 s A n b0 = 0) →
      (A_curv * b0 ^ (-n1) + moduliPotentialSum s A n b0 =
        ∑ k ∈ s, (1 - n k / n1) * A k * b0 ^ (-n k) ∧
       A_curv * b0 ^ (-n1) + moduliPotentialSum s A n b0 ≤ 0 ∧
       ((∃ k ∈ s, 0 < A k) → A_curv * b0 ^ (-n1) + moduliPotentialSum s A n b0 < 0))) ∧
    ((∀ i ∈ s, 0 < n i ∧ 0 ≤ A i) → (∃ i ∈ s, 0 < A i) →
      ∀ b : ℝ, 0 < b → moduliPotentialSum_d1 s A n b < 0) := by
  refine ⟨fun b hb => ?_, ?_, ?_⟩
  · have hterm : ∀ i ∈ s, HasDerivAt (fun x : ℝ => A i * x ^ (-n i)) ((-n i) * A i * b ^ (-n i - 1)) b :=
      fun i _ => ((hasDerivAt_neg_rpow (n i) b hb).const_mul (A i)).congr_deriv (by ring)
    have hsum := HasDerivAt.fun_sum fun i hi => hterm i hi
    have hfun : (fun x => ∑ i ∈ s, A i * x ^ (-n i)) = moduliPotentialSum s A n := rfl
    rw [hfun] at hsum
    exact hsum
  · intro A_curv n1 b0 hn1 hb0 hcond hstat
    have hpow_split : ∀ p : ℝ, b0 ^ (-p - 1) = b0 ^ (-p) / b0 := fun p => by
      rw [Real.rpow_sub hb0, Real.rpow_one]
    have hmul_b0 : b0 * (-n1 * A_curv * b0 ^ (-n1 - 1) + moduliPotentialSum_d1 s A n b0) = 0 := by
      rw [hstat, mul_zero]
    have hstat2 : -n1 * (A_curv * b0 ^ (-n1)) + ∑ k ∈ s, (-n k) * A k * b0 ^ (-n k) = 0 := by
      unfold moduliPotentialSum_d1 at hmul_b0
      rw [mul_add, Finset.mul_sum] at hmul_b0
      have hr1 : b0 * (-n1 * A_curv * b0 ^ (-n1 - 1)) = -n1 * (A_curv * b0 ^ (-n1)) := by
        rw [hpow_split n1]; field_simp [hb0.ne']
      have hr2 : ∑ k ∈ s, b0 * ((-n k) * A k * b0 ^ (-n k - 1)) =
          ∑ k ∈ s, (-n k) * A k * b0 ^ (-n k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hpow_split (n k)]; field_simp [hb0.ne']
      rw [hr1, hr2] at hmul_b0
      exact hmul_b0
    have hA1 : A_curv * b0 ^ (-n1) = ∑ k ∈ s, -(n k / n1) * A k * b0 ^ (-n k) := by
      have hdiv : n1 * (A_curv * b0 ^ (-n1)) = ∑ k ∈ s, (-n k) * A k * b0 ^ (-n k) := by linarith
      have hdiv2 := congrArg (fun z => z / n1) hdiv
      rw [mul_div_cancel_left₀ _ hn1.ne', Finset.sum_div] at hdiv2
      rw [hdiv2]
      refine Finset.sum_congr rfl fun k _ => by ring
    have heq : A_curv * b0 ^ (-n1) + moduliPotentialSum s A n b0 =
        ∑ k ∈ s, (1 - n k / n1) * A k * b0 ^ (-n k) := by
      rw [hA1]
      unfold moduliPotentialSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hterm_le : ∀ k ∈ s, (1 - n k / n1) * A k * b0 ^ (-n k) ≤ 0 := fun k hk => by
      obtain ⟨hnk, hAk⟩ := hcond k hk
      have hgt1 : 1 < n k / n1 := (one_lt_div hn1).mpr hnk
      have hbp : 0 < b0 ^ (-n k) := Real.rpow_pos_of_pos hb0 _
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hAk) hbp.le
    have hle0 : A_curv * b0 ^ (-n1) + moduliPotentialSum s A n b0 ≤ 0 := by
      rw [heq]; exact Finset.sum_nonpos hterm_le
    refine ⟨heq, hle0, ?_⟩
    classical
    rintro ⟨k0, hk0, hAk0⟩
    obtain ⟨hnk0, _⟩ := hcond k0 hk0
    have hgt1 : 1 < n k0 / n1 := (one_lt_div hn1).mpr hnk0
    have hbp : 0 < b0 ^ (-n k0) := Real.rpow_pos_of_pos hb0 _
    have hk0_lt : (1 - n k0 / n1) * A k0 * b0 ^ (-n k0) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hAk0) hbp
    have hsplit : ∑ k ∈ s, (1 - n k / n1) * A k * b0 ^ (-n k) =
        ((1 - n k0 / n1) * A k0 * b0 ^ (-n k0)) +
        ∑ k ∈ s.erase k0, (1 - n k / n1) * A k * b0 ^ (-n k) :=
      (Finset.add_sum_erase s _ hk0).symm
    have hrest_le : ∑ k ∈ s.erase k0, (1 - n k / n1) * A k * b0 ^ (-n k) ≤ 0 :=
      Finset.sum_nonpos fun k hk => hterm_le k (Finset.mem_of_mem_erase hk)
    rw [heq, hsplit]; linarith
  · classical
    rintro hcond ⟨i0, hi0, hAi0⟩ b hb
    unfold moduliPotentialSum_d1
    have hterm_le : ∀ i ∈ s, (-n i) * A i * b ^ (-n i - 1) ≤ 0 := fun i hi => by
      obtain ⟨hni, hAi⟩ := hcond i hi
      have hbp : 0 < b ^ (-n i - 1) := Real.rpow_pos_of_pos hb _
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hAi) hbp.le
    have hsplit : ∑ i ∈ s, (-n i) * A i * b ^ (-n i - 1) =
        ((-n i0) * A i0 * b ^ (-n i0 - 1)) +
        ∑ i ∈ s.erase i0, (-n i) * A i * b ^ (-n i - 1) :=
      (Finset.add_sum_erase s _ hi0).symm
    obtain ⟨hni0, _⟩ := hcond i0 hi0
    have hbp0 : 0 < b ^ (-n i0 - 1) := Real.rpow_pos_of_pos hb _
    have hi0_lt : (-n i0) * A i0 * b ^ (-n i0 - 1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hAi0) hbp0
    have hrest_le : ∑ i ∈ s.erase i0, (-n i) * A i * b ^ (-n i - 1) ≤ 0 :=
      Finset.sum_nonpos fun i hi => hterm_le i (Finset.mem_of_mem_erase hi)
    rw [hsplit]; linarith

private lemma moduliPot3_derivs (A1 A2 A3 n1 n2 n3 b : ℝ) (hb : 0 < b) :
    HasDerivAt (moduliPot3 A1 A2 A3 n1 n2 n3) (moduliPot3_d1 A1 A2 A3 n1 n2 n3 b) b ∧
    HasDerivAt (moduliPot3_d1 A1 A2 A3 n1 n2 n3) (moduliPot3_d2 A1 A2 A3 n1 n2 n3 b) b := by
  have h1 : HasDerivAt (moduliPot3 A1 A2 A3 n1 n2 n3) (moduliPot3_d1 A1 A2 A3 n1 n2 n3 b) b := by
    have hd1_1 := (hasDerivAt_neg_rpow n1 b hb).const_mul A1
    have hd1_2 := (hasDerivAt_neg_rpow n2 b hb).const_mul A2
    have hd1_3 := (hasDerivAt_neg_rpow n3 b hb).const_mul A3
    refine ((hd1_1.fun_sub hd1_2).fun_add hd1_3).congr_deriv ?_
    unfold moduliPot3_d1; ring
  have h2 : HasDerivAt (moduliPot3_d1 A1 A2 A3 n1 n2 n3) (moduliPot3_d2 A1 A2 A3 n1 n2 n3 b) b := by
    have hrp2 : ∀ p : ℝ, HasDerivAt (fun x : ℝ => x ^ (-p - 1)) ((-p - 1) * b ^ (-p - 2)) b := fun p => by
      have h := Real.hasDerivAt_rpow_const (p := -p - 1) (Or.inl hb.ne')
      refine h.congr_deriv ?_; rw [show -p - 1 - 1 = -p - 2 by ring]
    have hd2_1 := (hrp2 n1).const_mul (-n1 * A1)
    have hd2_2 := (hrp2 n2).const_mul (n2 * A2)
    have hd2_3 := (hrp2 n3).const_mul (n3 * A3)
    refine ((hd2_1.fun_add hd2_2).fun_sub hd2_3).congr_deriv ?_
    unfold moduliPot3_d2; ring
  exact ⟨h1, h2⟩

private lemma moduliPot3_dS_window_iff {A1 A2 A3 n1 n2 n3 b0 : ℝ}
    (hA1 : 0 < A1) (_hA2 : 0 < A2) (hA3 : 0 < A3)
    (hn1 : 0 < n1) (h12 : n1 < n2) (h23 : n2 < n3) (hb0 : 0 < b0) :
    let u1 := A1 * b0 ^ (-n1)
    let u2 := A2 * b0 ^ (-n2)
    let u3 := A3 * b0 ^ (-n3)
    (moduliPot3_d1 A1 A2 A3 n1 n2 n3 b0 = 0 ∧
     0 < moduliPot3 A1 A2 A3 n1 n2 n3 b0 ∧
     0 < moduliPot3_d2 A1 A2 A3 n1 n2 n3 b0) ↔
    (u2 = (n1 * u1 + n3 * u3) / n2 ∧
     (n1 / n3) * ((n2 - n1) / (n3 - n2)) < u3 / u1 ∧
     u3 / u1 < (n2 - n1) / (n3 - n2)) := by
  intro u1 u2 u3
  have hn2 : 0 < n2 := lt_trans hn1 h12
  have hn3 : 0 < n3 := lt_trans hn2 h23
  have hu1 : 0 < u1 := mul_pos hA1 (Real.rpow_pos_of_pos hb0 _)
  have hu3 : 0 < u3 := mul_pos hA3 (Real.rpow_pos_of_pos hb0 _)
  have hpow1 : ∀ p : ℝ, b0 ^ (-p - 1) = b0 ^ (-p) / b0 := fun p => by
    rw [Real.rpow_sub hb0, Real.rpow_one]
  have hpow2 : ∀ p : ℝ, b0 ^ (-p - 2) = b0 ^ (-p) / b0 ^ 2 := fun p => by
    rw [Real.rpow_sub hb0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hV_eq : moduliPot3 A1 A2 A3 n1 n2 n3 b0 = u1 - u2 + u3 := rfl
  have hd1_eq : moduliPot3_d1 A1 A2 A3 n1 n2 n3 b0 = (-n1 * u1 + n2 * u2 - n3 * u3) / b0 := by
    unfold moduliPot3_d1
    rw [hpow1 n1, hpow1 n2, hpow1 n3]
    dsimp only [u1, u2, u3]; ring
  have hd2_eq : moduliPot3_d2 A1 A2 A3 n1 n2 n3 b0 =
      (n1 * (n1 + 1) * u1 - n2 * (n2 + 1) * u2 + n3 * (n3 + 1) * u3) / b0 ^ 2 := by
    unfold moduliPot3_d2
    rw [hpow2 n1, hpow2 n2, hpow2 n3]
    dsimp only [u1, u2, u3]; ring
  have hd1_iff : moduliPot3_d1 A1 A2 A3 n1 n2 n3 b0 = 0 ↔ u2 = (n1 * u1 + n3 * u3) / n2 := by
    rw [hd1_eq, div_eq_zero_iff]
    constructor
    · intro h
      have h0 := h.resolve_right hb0.ne'
      field_simp [hn2.ne']; linarith
    · intro hu
      left; rw [hu]; field_simp [hn2.ne']; ring
  have hpos_of_u2 : u2 = (n1 * u1 + n3 * u3) / n2 →
      (0 < u1 - u2 + u3 ↔ u3 / u1 < (n2 - n1) / (n3 - n2)) := fun hu => by
    rw [hu]
    have heq : u1 - (n1 * u1 + n3 * u3) / n2 + u3 = ((n2 - n1) * u1 - (n3 - n2) * u3) / n2 := by
      field_simp [hn2.ne']; ring
    rw [heq, div_pos_iff_of_pos_right hn2, sub_pos, div_lt_div_iff₀ hu1 (sub_pos.mpr h23)]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hstab_of_u2 : u2 = (n1 * u1 + n3 * u3) / n2 →
      (0 < (n1 * (n1 + 1) * u1 - n2 * (n2 + 1) * u2 + n3 * (n3 + 1) * u3) / b0 ^ 2 ↔
       (n1 / n3) * ((n2 - n1) / (n3 - n2)) < u3 / u1) := fun hu => by
    rw [hu]
    have heq : (n1 * (n1 + 1) * u1 - n2 * (n2 + 1) * ((n1 * u1 + n3 * u3) / n2) + n3 * (n3 + 1) * u3) =
        n3 * (n3 - n2) * u3 - n1 * (n2 - n1) * u1 := by
      field_simp [hn2.ne']; ring
    rw [heq, div_pos_iff_of_pos_right (sq_pos_of_pos hb0), sub_pos]
    have hprod_eq : (n1 / n3) * ((n2 - n1) / (n3 - n2)) = (n1 * (n2 - n1)) / (n3 * (n3 - n2)) :=
      div_mul_div_comm _ _ _ _
    rw [hprod_eq, div_lt_div_iff₀ (mul_pos hn3 (sub_pos.mpr h23)) hu1]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  constructor
  · rintro ⟨hd1, hV, hd2⟩
    have hu := hd1_iff.mp hd1
    rw [hV_eq] at hV
    rw [hd2_eq] at hd2
    exact ⟨hu, (hstab_of_u2 hu).mp hd2, (hpos_of_u2 hu).mp hV⟩
  · rintro ⟨hu, hlo, hhi⟩
    exact ⟨hd1_iff.mpr hu, by rw [hV_eq]; exact (hpos_of_u2 hu).mpr hhi,
      by rw [hd2_eq]; exact (hstab_of_u2 hu).mpr hlo⟩

private lemma moduli_slow_roll_eta_and_tradeoff {n1 n2 n3 κ r : ℝ}
    (hn1 : 0 < n1) (h12 : n1 < n2) (h23 : n2 < n3) (hκ : 0 < κ)
    (hr_lo : n1 / n3 < r) (hr_hi : r < 1) :
    let A1 : ℝ := 1
    let A3 : ℝ := r * ((n2 - n1) / (n3 - n2))
    let A2 : ℝ := (n1 * A1 + n3 * A3) / n2
    0 < A1 ∧ 0 < A2 ∧ 0 < A3 ∧
    moduliPot3_d1 A1 A2 A3 n1 n2 n3 1 = 0 ∧
    0 < moduliPot3 A1 A2 A3 n1 n2 n3 1 ∧
    0 < moduliPot3_d2 A1 A2 A3 n1 n2 n3 1 ∧
    epsVSlowRoll (moduliPot3 A1 A2 A3 n1 n2 n3 1) (moduliPot3_d1 A1 A2 A3 n1 n2 n3 1) κ 1 = 0 ∧
    etaVSlowRoll (moduliPot3 A1 A2 A3 n1 n2 n3 1) (moduliPot3_d1 A1 A2 A3 n1 n2 n3 1)
      (moduliPot3_d2 A1 A2 A3 n1 n2 n3 1) κ 1 = n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)) := by
  intro A1 A3 A2
  have hn2 : 0 < n2 := lt_trans hn1 h12
  have hn3 : 0 < n3 := lt_trans hn2 h23
  have hr_pos : 0 < r := lt_trans (div_pos hn1 hn3) hr_lo
  have hA1 : 0 < A1 := one_pos
  have hA3 : 0 < A3 := mul_pos hr_pos (div_pos (sub_pos.mpr h12) (sub_pos.mpr h23))
  have hA2 : 0 < A2 := div_pos (add_pos (mul_pos hn1 hA1) (mul_pos hn3 hA3)) hn2
  have hwin := moduliPot3_dS_window_iff hA1 hA2 hA3 hn1 h12 h23 one_pos
  have hu1 : A1 * (1 : ℝ) ^ (-n1) = 1 := by dsimp [A1]; simp
  have hu3 : A3 * (1 : ℝ) ^ (-n3) = r * ((n2 - n1) / (n3 - n2)) := by dsimp [A3]; simp
  have hu2 : A2 * (1 : ℝ) ^ (-n2) = (n1 * 1 + n3 * A3) / n2 := by dsimp [A2, A1]; simp
  have hlo : (n1 / n3) * ((n2 - n1) / (n3 - n2)) < (A3 * (1 : ℝ) ^ (-n3)) / (A1 * (1 : ℝ) ^ (-n1)) := by
    rw [hu1, hu3, div_one]
    exact mul_lt_mul_of_pos_right hr_lo (div_pos (sub_pos.mpr h12) (sub_pos.mpr h23))
  have hhi : (A3 * (1 : ℝ) ^ (-n3)) / (A1 * (1 : ℝ) ^ (-n1)) < (n2 - n1) / (n3 - n2) := by
    rw [hu1, hu3, div_one]
    calc r * ((n2 - n1) / (n3 - n2)) < 1 * ((n2 - n1) / (n3 - n2)) :=
          mul_lt_mul_of_pos_right hr_hi (div_pos (sub_pos.mpr h12) (sub_pos.mpr h23))
      _ = (n2 - n1) / (n3 - n2) := one_mul _
  have hst := hwin.mpr ⟨by simpa [A1] using hu2, hlo, hhi⟩
  have heps : epsVSlowRoll (moduliPot3 A1 A2 A3 n1 n2 n3 1) (moduliPot3_d1 A1 A2 A3 n1 n2 n3 1) κ 1 = 0 := by
    unfold epsVSlowRoll
    rw [hst.1]
    simp
  have heta : etaVSlowRoll (moduliPot3 A1 A2 A3 n1 n2 n3 1) (moduliPot3_d1 A1 A2 A3 n1 n2 n3 1)
      (moduliPot3_d2 A1 A2 A3 n1 n2 n3 1) κ 1 = n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)) := by
    unfold etaVSlowRoll moduliPot3 moduliPot3_d2
    rw [hst.1]
    dsimp only [A1, A2, A3]
    simp
    have h23_ne : n3 - n2 ≠ 0 := (sub_pos.mpr h23).ne'
    have h12_ne : n2 - n1 ≠ 0 := (sub_pos.mpr h12).ne'
    have h1r_ne : 1 - r ≠ 0 := (sub_pos.mpr hr_hi).ne'
    have hV_eq : 1 - (n1 + n3 * (r * ((n2 - n1) / (n3 - n2)))) / n2 + r * ((n2 - n1) / (n3 - n2)) =
        ((n2 - n1) * (1 - r)) / n2 := by
      field_simp [hn2.ne', h23_ne]; ring
    rw [hV_eq]
    field_simp [hn2.ne', h23_ne, h12_ne, hκ.ne', h1r_ne]; ring
  exact ⟨hA1, hA2, hA3, hst.1, hst.2.1, hst.2.2, heps, heta⟩

private lemma friedmann_quasideSitter_acceleration_and_horizon
    (a a' a'' H H' : ℝ → ℝ) (t ε_H : ℝ)
    (ha_pos : 0 < a t) (hH_pos : 0 < H t)
    (ha' : HasDerivAt a (a' t) t) (hH_d : HasDerivAt H (H' t) t)
    (hH_def : ∀ s, H s = a' s / a s)
    (ha_d2 : HasDerivAt a' (a'' t) t)
    (hε_def : H' t / H t ^ 2 = -ε_H) (hε_lt : ε_H < 1) :
    HasDerivAt H (a'' t / a t - H t ^ 2) t ∧
    a'' t / a t = H t ^ 2 * (1 - ε_H) ∧
    0 < a'' t / a t ∧
    HasDerivAt (fun s => 1 / (a s * H s)) (-(1 - ε_H) / a t) t ∧
    -(1 - ε_H) / a t < 0 := by
  have hH_quot : HasDerivAt H ((a'' t * a t - a' t * a' t) / a t ^ 2) t := by
    have h := ha_d2.fun_div ha' ha_pos.ne'
    have hfun : (fun s => a' s / a s) = H := (funext hH_def).symm
    rw [hfun] at h
    exact h
  have hH'_eq : H' t = a'' t / a t - H t ^ 2 := by
    have heq := hH_d.unique hH_quot
    rw [heq, hH_def t]
    field_simp [ha_pos.ne']
  have hH_der2 : HasDerivAt H (a'' t / a t - H t ^ 2) t := by
    rwa [← hH'_eq]
  have hH'_from_eps : H' t = -ε_H * H t ^ 2 := by
    field_simp [hH_pos.ne'] at hε_def; linarith
  have ha''_eq : a'' t / a t = H t ^ 2 * (1 - ε_H) := by
    calc a'' t / a t = H' t + H t ^ 2 := by linarith [hH'_eq]
      _ = -ε_H * H t ^ 2 + H t ^ 2 := by rw [hH'_from_eps]
      _ = H t ^ 2 * (1 - ε_H) := by ring
  have ha''_pos : 0 < a'' t / a t := by
    rw [ha''_eq]; exact mul_pos (sq_pos_of_pos hH_pos) (sub_pos.mpr hε_lt)
  have hcomov_d : HasDerivAt (fun s => 1 / (a s * H s)) (-(1 - ε_H) / a t) t := by
    have hprod := ha'.fun_mul hH_d
    have hinv := (hasDerivAt_const t (1 : ℝ)).fun_div hprod (mul_pos ha_pos hH_pos).ne'
    refine hinv.congr_deriv ?_
    have ha'_eq : a' t = H t * a t := by rw [hH_def t]; field_simp [ha_pos.ne']
    rw [ha'_eq, hH'_from_eps]
    field_simp [ha_pos.ne', hH_pos.ne']; ring
  have hcomov_neg : -(1 - ε_H) / a t < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hε_lt)) ha_pos
  exact ⟨hH_der2, ha''_eq, ha''_pos, hcomov_d, hcomov_neg⟩

private lemma inflection_slow_roll_delta (n1 n2 n3 κ δ : ℝ)
    (hn1 : 0 < n1) (h12 : n1 < n2) (h23 : n2 < n3) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ r : ℝ, n1 / n3 < r ∧ r < 1 ∧ 0 < n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)) ∧
      n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)) < δ := by
  have hn2 : 0 < n2 := lt_trans hn1 h12
  have hn3 : 0 < n3 := lt_trans hn2 h23
  have hdiff : 0 < 1 - n1 / n3 := sub_pos.mpr ((div_lt_one hn3).mpr (lt_trans h12 h23))
  let c : ℝ := n2 * n3 / (κ ^ 2 * (1 - n1 / n3))
  have hc : 0 < c := by positivity
  let Δ : ℝ := min ((1 - n1 / n3) / 2) (δ / (4 * c))
  have hΔ_pos : 0 < Δ := lt_min (by positivity) (by positivity)
  let r : ℝ := n1 / n3 + Δ
  have hr_lo : n1 / n3 < r := by linarith
  have hr_hi : r < 1 := by
    have h1 : Δ ≤ (1 - n1 / n3) / 2 := min_le_left _ _
    dsimp only [r]; linarith
  have h1r_lo : (1 - n1 / n3) / 2 ≤ 1 - r := by
    have h1 : Δ ≤ (1 - n1 / n3) / 2 := min_le_left _ _
    dsimp only [r]; linarith
  have hnum_eq : n3 * r - n1 = n3 * Δ := by dsimp only [r]; field_simp [hn3.ne']; ring
  have heta_pos : 0 < n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)) := by
    have : 0 < n3 * r - n1 := by rw [hnum_eq]; exact mul_pos hn3 hΔ_pos
    exact div_pos (mul_pos hn2 this) (mul_pos (sq_pos_of_pos hκ) (sub_pos.mpr hr_hi))
  have hden_ge : κ ^ 2 * ((1 - n1 / n3) / 2) ≤ κ ^ 2 * (1 - r) :=
    mul_le_mul_of_nonneg_left h1r_lo (sq_nonneg κ)
  have hden_pos : 0 < κ ^ 2 * ((1 - n1 / n3) / 2) := by positivity
  have hdiv_le : n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)) ≤
      n2 * (n3 * Δ) / (κ ^ 2 * ((1 - n1 / n3) / 2)) := by
    rw [hnum_eq]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
  have hstep : n2 * (n3 * Δ) / (κ ^ 2 * ((1 - n1 / n3) / 2)) = 2 * c * Δ := by
    have hc_eq : c * (κ ^ 2 * (1 - n1 / n3)) = n2 * n3 := by
      dsimp only [c]
      exact div_mul_cancel₀ _ (mul_pos (sq_pos_of_pos hκ) hdiff).ne'
    rw [div_eq_iff (mul_pos (sq_pos_of_pos hκ) (half_pos hdiff)).ne']
    calc n2 * (n3 * Δ) = (n2 * n3) * Δ := by ring
      _ = (c * (κ ^ 2 * (1 - n1 / n3))) * Δ := by rw [hc_eq]
      _ = 2 * c * Δ * (κ ^ 2 * ((1 - n1 / n3) / 2)) := by ring
  have hΔ2 : Δ ≤ δ / (4 * c) := min_le_right _ _
  have hbd : 2 * c * Δ ≤ δ / 2 := by
    have hm := mul_le_mul_of_nonneg_left hΔ2 (by positivity : 0 ≤ 4 * c)
    rw [mul_div_cancel₀ _ (by positivity : 4 * c ≠ 0)] at hm
    linarith
  exact ⟨r, hr_lo, hr_hi, heta_pos, by linarith⟩

/-- **Section 3 Headline Theorem (`CRY-141`, `shape, not a result`):**
1. Classical Maldacena-Nunez / Freund-Rubin AdS no-go (`V_cl(b_0) <= 0`) and positive-Casimir
   `+ H^d` runaway no-go (`V'(b) < 0` everywhere).
2. Exact `(+, -, +)` metastable de Sitter stabilization window (`iff`), instantiated for `11D`
   `EscA` (`(9, 18, 21)`: `9/7 < u_3/u_1 < 3`) and `EscB` (`(7, 9, 18)`: `7/81 < u_3/u_1 < 2/9`).
3. Canonical radion `κ_7^2 = 63/2` slow-roll parameters `(ε_V, η_V)` at the stationary metastable
   dS minimum `b_0 = 1` (`V'(1) = 0, V''(1) > 0, ε_V(1) = 0`): generic `η`-problem (`36/7 > 1`
   in `EscA`, `19/7 > 1` in `EscB` at `r = 3/5`), shallow-minimum inflection-threshold limit
   achieving `0 < η_V(1) < δ` for ANY `δ > 0` as `r -> (n_1/n_3)^+`, Minkowski-limit `η_V -> +∞`
   exit trade-off, and uncoupled quasi-de Sitter Friedmann kinematic acceleration + shrinking
   comoving Hubble horizon. -/
theorem Inflation_MaldacenaNunezNoGo_DeSitterModuliWindows_And_SlowRollTradeoff_CRY141 :
    ((∀ {ι : Type*} (s : Finset ι) (A n : ι → ℝ) (A_curv n1 b0 : ℝ),
        0 < n1 → 0 < b0 → (∀ k ∈ s, n1 < n k ∧ 0 ≤ A k) →
        (-n1 * A_curv * b0 ^ (-n1 - 1) + moduliPotentialSum_d1 s A n b0 = 0) →
        A_curv * b0 ^ (-n1) + moduliPotentialSum s A n b0 = ∑ k ∈ s, (1 - n k / n1) * A k * b0 ^ (-n k) ∧
        A_curv * b0 ^ (-n1) + moduliPotentialSum s A n b0 ≤ 0) ∧
      (∀ {ι : Type*} (s : Finset ι) (A n : ι → ℝ),
        (∀ i ∈ s, 0 < n i ∧ 0 ≤ A i) → (∃ i ∈ s, 0 < A i) →
        ∀ b : ℝ, 0 < b → moduliPotentialSum_d1 s A n b < 0)) ∧
    ((∀ A1 A2 A3 n1 n2 n3 b0 : ℝ,
        0 < A1 → 0 < A2 → 0 < A3 → 0 < n1 → n1 < n2 → n2 < n3 → 0 < b0 →
        let u1 := A1 * b0 ^ (-n1); let u2 := A2 * b0 ^ (-n2); let u3 := A3 * b0 ^ (-n3)
        HasDerivAt (moduliPot3 A1 A2 A3 n1 n2 n3) (moduliPot3_d1 A1 A2 A3 n1 n2 n3 b0) b0 ∧
        HasDerivAt (moduliPot3_d1 A1 A2 A3 n1 n2 n3) (moduliPot3_d2 A1 A2 A3 n1 n2 n3 b0) b0 ∧
        ((moduliPot3_d1 A1 A2 A3 n1 n2 n3 b0 = 0 ∧
          0 < moduliPot3 A1 A2 A3 n1 n2 n3 b0 ∧
          0 < moduliPot3_d2 A1 A2 A3 n1 n2 n3 b0) ↔
         (u2 = (n1 * u1 + n3 * u3) / n2 ∧
          (n1 / n3) * ((n2 - n1) / (n3 - n2)) < u3 / u1 ∧
          u3 / u1 < (n2 - n1) / (n3 - n2)))) ∧
      ((9 / 7 : ℝ) = (9 / 21 : ℝ) * ((18 - 9) / (21 - 18)) ∧ (3 : ℝ) = (18 - 9) / (21 - 18) ∧
       (7 / 81 : ℝ) = (7 / 18 : ℝ) * ((9 - 7) / (18 - 9)) ∧ (2 / 9 : ℝ) = (9 - 7) / (18 - 9))) ∧
    ((kappaRadion 7 ^ 2 = 63 / 2) ∧
      (∀ n1 n2 n3 κ r : ℝ, 0 < n1 → n1 < n2 → n2 < n3 → 0 < κ → n1 / n3 < r → r < 1 →
        let A1 : ℝ := 1; let A3 : ℝ := r * ((n2 - n1) / (n3 - n2)); let A2 : ℝ := (n1 * A1 + n3 * A3) / n2
        0 < A1 ∧ 0 < A2 ∧ 0 < A3 ∧
        moduliPot3_d1 A1 A2 A3 n1 n2 n3 1 = 0 ∧ 0 < moduliPot3 A1 A2 A3 n1 n2 n3 1 ∧
        0 < moduliPot3_d2 A1 A2 A3 n1 n2 n3 1 ∧
        epsVSlowRoll (moduliPot3 A1 A2 A3 n1 n2 n3 1) (moduliPot3_d1 A1 A2 A3 n1 n2 n3 1) κ 1 = 0 ∧
        etaVSlowRoll (moduliPot3 A1 A2 A3 n1 n2 n3 1) (moduliPot3_d1 A1 A2 A3 n1 n2 n3 1)
          (moduliPot3_d2 A1 A2 A3 n1 n2 n3 1) κ 1 = n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r))) ∧
      (18 * (21 * (3 / 5 : ℝ) - 9) / ((63 / 2) * (1 - 3 / 5)) = 36 / 7 ∧
       9 * (18 * (3 / 5 : ℝ) - 7) / ((63 / 2) * (1 - 3 / 5)) = 19 / 7) ∧
      (∀ n1 n2 n3 κ δ : ℝ, 0 < n1 → n1 < n2 → n2 < n3 → 0 < κ → 0 < δ →
        ∃ r : ℝ, n1 / n3 < r ∧ r < 1 ∧ 0 < n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)) ∧
          n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)) < δ) ∧
      (∀ n1 n2 n3 κ M : ℝ, 0 < n1 → n1 < n2 → n2 < n3 → 0 < κ → 0 < M →
        ∃ r : ℝ, n1 / n3 < r ∧ r < 1 ∧ M < n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)))) ∧
    (∀ (a a' a'' H H' : ℝ → ℝ) (t ε_H : ℝ),
      0 < a t → 0 < H t → HasDerivAt a (a' t) t → HasDerivAt H (H' t) t →
      (∀ s, H s = a' s / a s) → HasDerivAt a' (a'' t) t →
      H' t / H t ^ 2 = -ε_H → ε_H < 1 →
      a'' t / a t = H t ^ 2 * (1 - ε_H) ∧ 0 < a'' t / a t ∧
      HasDerivAt (fun s => 1 / (a s * H s)) (-(1 - ε_H) / a t) t ∧ -(1 - ε_H) / a t < 0) := by
  refine ⟨⟨fun s A n A_curv n1 b0 hn1 hb0 hcond hstat => ?_,
      fun s A n hcond hex b hb => (maldacena_nunez_and_runaway s A n).2.2 hcond hex b hb⟩,
    ⟨fun A1 A2 A3 n1 n2 n3 b0 hA1 hA2 hA3 hn1 h12 h23 hb0 => ?_,
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩,
    ⟨?_, fun n1 n2 n3 κ r hn1 h12 h23 hκ hr1 hr2 => moduli_slow_roll_eta_and_tradeoff hn1 h12 h23 hκ hr1 hr2,
      ⟨by norm_num, by norm_num⟩, ?_, ?_⟩,
    fun a a' a'' H H' t ε_H ha hH ha' hH' hHd ha'' hε hlt => ?_⟩
  · have h := (maldacena_nunez_and_runaway s A n).2.1 A_curv n1 b0 hn1 hb0 hcond hstat
    exact ⟨h.1, h.2.1⟩
  · obtain ⟨hd1, hd2⟩ := moduliPot3_derivs A1 A2 A3 n1 n2 n3 b0 hb0
    exact ⟨hd1, hd2, moduliPot3_dS_window_iff hA1 hA2 hA3 hn1 h12 h23 hb0⟩
  · unfold kappaRadion; rw [Real.sq_sqrt (by norm_num)]; norm_num
  · exact inflection_slow_roll_delta
  · intro n1 n2 n3 κ M hn1 h12 h23 hκ hM
    have hn2 : 0 < n2 := lt_trans hn1 h12
    have hn3 : 0 < n3 := lt_trans hn2 h23
    have hdiff : 0 < 1 - n1 / n3 := sub_pos.mpr ((div_lt_one hn3).mpr (lt_trans h12 h23))
    let c0 : ℝ := n2 * (n3 - n1) / (2 * κ ^ 2)
    have hc0 : 0 < c0 := div_pos (mul_pos hn2 (sub_pos.mpr (lt_trans h12 h23))) (by positivity)
    let η : ℝ := min ((1 - n1 / n3) / 2) (c0 / (2 * M))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    let r : ℝ := 1 - η
    have hr_lo : n1 / n3 < r := by
      have h1 : η ≤ (1 - n1 / n3) / 2 := min_le_left _ _
      dsimp only [r]; linarith
    have hr_hi : r < 1 := by dsimp only [r]; linarith
    have hnum_ge : (n3 - n1) / 2 ≤ n3 * r - n1 := by
      have h1 : (1 + n1 / n3) / 2 ≤ r := by
        have : η ≤ (1 - n1 / n3) / 2 := min_le_left _ _
        dsimp only [r]; linarith
      have hm := mul_le_mul_of_nonneg_left h1 hn3.le
      calc (n3 - n1) / 2 = n3 * ((1 + n1 / n3) / 2) - n1 := by field_simp [hn3.ne']; ring
        _ ≤ n3 * r - n1 := by linarith
    have heta_gt : M < n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)) := by
      have h1r : 1 - r = η := by dsimp only [r]; ring
      rw [h1r]
      have h1 : c0 / η ≤ n2 * (n3 * r - n1) / (κ ^ 2 * η) := by
        rw [div_le_div_iff₀ hη_pos (mul_pos (sq_pos_of_pos hκ) hη_pos)]
        have hc0_eq : c0 * (κ ^ 2 * η) = (n2 * ((n3 - n1) / 2)) * η := by
          dsimp only [c0]; field_simp [hκ.ne']
        rw [hc0_eq]
        nlinarith [mul_le_mul_of_nonneg_left hnum_ge hn2.le, hη_pos]
      have h2 : 2 * M ≤ c0 / η := by
        rw [le_div_iff₀ hη_pos]
        have hle := min_le_right ((1 - n1 / n3) / 2) (c0 / (2 * M))
        have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * M)
        rw [mul_div_cancel₀ _ (by positivity : 2 * M ≠ 0)] at hm
        exact hm
      linarith
    exact ⟨r, hr_lo, hr_hi, heta_gt⟩
  · have h := friedmann_quasideSitter_acceleration_and_horizon a a' a'' H H' t ε_H ha hH ha' hH' hHd ha'' hε hlt
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩


/-! ## §4. Bundled Master Theorem & Standard-Axiom Audits -/

/-- **Bundled Clean-Crystal Master Theorem (`CRY-139` + `CRY-158` + `CRY-141`, `shape, not a result`):**
Combines all three Wave-9 clean-crystal pillars in one statement:
1. `StructureFormation_FCC12JeansInstability_And_DustFLRWClumping_CRY139` (`CRY-139`)
2. `AtomicNucleus_FCC12YukawaDeuteronBinding_Saturation_And_BohrWheelerFission_CRY158` (`CRY-158`)
3. `Inflation_MaldacenaNunezNoGo_DeSitterModuliWindows_And_SlowRollTradeoff_CRY141` (`CRY-141`). -/
theorem FCC12Jeans_DeuteronNucleus_And_ModuliInflation_master :
    ((∀ (k : FCCBrillouin864) (x : FCC12),
        (1 / 4 : ℂ) * lapFCC_C (fccMode k) x = -((omegaFCC_grid k ^ 2 : ℝ) : ℂ) * fccMode k x) ∧
      ((∀ δ : FCC12 → ℝ, ∑ x : FCC12, lapFCC δ x = 0) ∧
        (∀ (G ρ₀ a : ℝ) (δ : FCC12 → ℝ), ∑ y : FCC12, δ y = 0 →
          ∀ x : FCC12, (1 / 4 : ℝ) * lapFCC (Phi_grav_FCC G ρ₀ a δ) x = 4 * Real.pi * G * ρ₀ * a ^ 2 * δ x)) ∧
      ((((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).filter (fun k => fccModeCollapses k = true)).card = 18 ∧
       (((Finset.univ : Finset FCCBrillouin864).erase (0, 0, 0)).filter (fun k => fccModeCollapses k = false)).card = 845) ∧
      (∀ α1 α2 : ℝ, α1 < 2 / 3 → 25 / 36 < α2 →
        Tendsto (deltaDustGrow α1) atTop atTop ∧
        Tendsto (deltaDustOsc α2) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ => deltaDustGrow α1 t / t ^ (-(1 / 6 : ℝ))) atTop atTop)) ∧
    (((∀ x : FCC12, (1 / 12 : ℝ) * (-lapFCC yukawaG_FCC x) + (1 / 4 : ℝ) * yukawaG_FCC x =
          if x = 0 then 1 else 0) ∧
        ∑ x : FCC12, yukawaG_FCC x = 4) ∧
      (StrongForce.C2_3x3x3 StrongForce.psiBaryon = 0 ∧
        (∑ p : Fin 4 × Fin 4 × Fin 4, PS64 (fun q => if q = p then 1 else 0) p = 20 ∧
         ∑ p : Fin 4 × Fin 4 × Fin 4, PM64 (fun q => if q = p then 1 else 0) p = 40 ∧
         ∑ p : Fin 4 × Fin 4 × Fin 4, PA64 (fun q => if q = p then 1 else 0) p = 4)) ∧
      (Fintype.card DirFCC = 665 ∧
        (∀ ψ : DirFCC → ℝ, (∃ p : DirFCC, ψ p ≠ 0) →
          0 < ∑ p : DirFCC, ψ p * H_NN_dir 80 (gEffChannel (63 / 2) (-2) (5 / 2) (-3) (-3)) ψ p) ∧
        (∑ p : DirFCC, psiDeuteron p * H_NN_dir 80 (gEffChannel (63 / 2) (-2) (5 / 2) 1 (-3)) psiDeuteron p < 0)) ∧
      ((∀ S : Finset (ℤ × ℤ × ℤ), S.Nonempty → fccClusterBonds S < 6 * S.card) ∧
        fccClusterBonds fccClusterA4 = 5 ∧ fccClusterBonds fccClusterA13 = 36) ∧
      ((HasDerivAt ellipSurfFactor_d1 (4 / 5) 0 ∧ HasDerivAt ellipCoulFactor_d1 (-(2 / 5)) 0) ∧
        (∀ aS aC A Z : ℝ, 0 < aS → 0 < aC → 0 < A →
          (2 * ClassicGRKerrRNBirkhoffAndPlanckLocking.fissCoeff aS aC A Z < 0 ↔ 2 * aS / aC < Z ^ 2 / A)) ∧
        ClassicGRKerrRNBirkhoffAndPlanckLocking.sortNats
          (((ClassicGRKerrRNBirkhoffAndPlanckLocking.sortGapsDesc
            (ClassicGRKerrRNBirkhoffAndPlanckLocking.cumGapsAux 0
              (ClassicGRKerrRNBirkhoffAndPlanckLocking.sortShells
                (ClassicGRKerrRNBirkhoffAndPlanckLocking.nilssonShells true)))).take 7).map Prod.snd) =
          [2, 8, 20, 28, 50, 82, 126])) ∧
    ((∀ {ι : Type} (s : Finset ι) (A n : ι → ℝ) (A_curv n1 b0 : ℝ),
        0 < n1 → 0 < b0 → (∀ k ∈ s, n1 < n k ∧ 0 ≤ A k) →
        (-n1 * A_curv * b0 ^ (-n1 - 1) + moduliPotentialSum_d1 s A n b0 = 0) →
        A_curv * b0 ^ (-n1) + moduliPotentialSum s A n b0 ≤ 0) ∧
      (∀ A1 A2 A3 n1 n2 n3 b0 : ℝ,
        0 < A1 → 0 < A2 → 0 < A3 → 0 < n1 → n1 < n2 → n2 < n3 → 0 < b0 →
        ((moduliPot3_d1 A1 A2 A3 n1 n2 n3 b0 = 0 ∧
          0 < moduliPot3 A1 A2 A3 n1 n2 n3 b0 ∧
          0 < moduliPot3_d2 A1 A2 A3 n1 n2 n3 b0) ↔
         (A2 * b0 ^ (-n2) = (n1 * (A1 * b0 ^ (-n1)) + n3 * (A3 * b0 ^ (-n3))) / n2 ∧
          (n1 / n3) * ((n2 - n1) / (n3 - n2)) < (A3 * b0 ^ (-n3)) / (A1 * b0 ^ (-n1)) ∧
          (A3 * b0 ^ (-n3)) / (A1 * b0 ^ (-n1)) < (n2 - n1) / (n3 - n2)))) ∧
      (kappaRadion 7 ^ 2 = 63 / 2 ∧
        18 * (21 * (3 / 5 : ℝ) - 9) / ((63 / 2) * (1 - 3 / 5)) = 36 / 7 ∧
        9 * (18 * (3 / 5 : ℝ) - 7) / ((63 / 2) * (1 - 3 / 5)) = 19 / 7) ∧
      (∀ n1 n2 n3 κ δ : ℝ, 0 < n1 → n1 < n2 → n2 < n3 → 0 < κ → 0 < δ →
        ∃ r : ℝ, n1 / n3 < r ∧ r < 1 ∧ 0 < n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)) ∧
          n2 * (n3 * r - n1) / (κ ^ 2 * (1 - r)) < δ) ∧
      (∀ (a a' a'' H H' : ℝ → ℝ) (t ε_H : ℝ),
        0 < a t → 0 < H t → HasDerivAt a (a' t) t → HasDerivAt H (H' t) t →
        (∀ s, H s = a' s / a s) → HasDerivAt a' (a'' t) t →
        H' t / H t ^ 2 = -ε_H → ε_H < 1 →
        0 < a'' t / a t ∧ -(1 - ε_H) / a t < 0)) := by
  have hSF := StructureFormation_FCC12JeansInstability_And_DustFLRWClumping_CRY139
  have hAN := AtomicNucleus_FCC12YukawaDeuteronBinding_Saturation_And_BohrWheelerFission_CRY158
  have hIN := Inflation_MaldacenaNunezNoGo_DeSitterModuliWindows_And_SlowRollTradeoff_CRY141.{0, 0}
  refine ⟨⟨fun k x => (hSF.1.1 k x).1, ⟨hSF.2.1.1, hSF.2.1.2.2.2⟩,
      ⟨hSF.2.2.1.2.1, hSF.2.2.1.2.2.1⟩, fun α1 α2 h1 h2 =>
        ⟨(hSF.2.2.2.1 α1 h1).2.2.2, (hSF.2.2.2.2.1 α2 h2).2.2.2, (hSF.2.2.2.2.2 α1 α2 h1 h2).2⟩⟩,
    ⟨⟨hAN.1.1, hAN.1.2.1⟩, ⟨hAN.2.1.1.1, hAN.2.1.1.2.2.2.2⟩,
      ⟨hAN.2.2.1.1, hAN.2.2.1.2.1, hAN.2.2.1.2.2.1⟩,
      ⟨fun S hS => (hAN.2.2.2.1.1 S hS).2.2.1, hAN.2.2.2.1.2.2.1, hAN.2.2.2.1.2.2.2.2⟩,
      ⟨⟨hAN.2.2.2.2.1.2.2.2.2.1, hAN.2.2.2.2.1.2.2.2.2.2⟩,
        fun aS aC A Z haS haC hA => (hAN.2.2.2.2.2.1 0 aS aC 1 A Z haS haC zero_lt_one hA).2.2.2.1,
        hAN.2.2.2.2.2.2⟩⟩,
    ⟨fun {ι} s A n A_curv n1 b0 hn1 hb0 hcond hstat =>
        (hIN.1.1 s A n A_curv n1 b0 hn1 hb0 hcond hstat).2,
      fun A1 A2 A3 n1 n2 n3 b0 hA1 hA2 hA3 hn1 h12 h23 hb0 =>
        (hIN.2.1.1 A1 A2 A3 n1 n2 n3 b0 hA1 hA2 hA3 hn1 h12 h23 hb0).2.2,
      ⟨hIN.2.2.1.1, hIN.2.2.1.2.2.1⟩, hIN.2.2.1.2.2.2.1, fun a a' a'' H H' t ε_H ha hH ha' hH' hHd ha'' hε hlt =>
        ⟨(hIN.2.2.2 a a' a'' H H' t ε_H ha hH ha' hH' hHd ha'' hε hlt).2.1,
         (hIN.2.2.2 a a' a'' H H' t ε_H ha hH ha' hH' hHd ha'' hε hlt).2.2.2⟩⟩⟩

end Reached.FCC12JeansDeuteronNucleusAndModuliInflation

#print axioms Reached.FCC12JeansDeuteronNucleusAndModuliInflation.StructureFormation_FCC12JeansInstability_And_DustFLRWClumping_CRY139
#print axioms Reached.FCC12JeansDeuteronNucleusAndModuliInflation.AtomicNucleus_FCC12YukawaDeuteronBinding_Saturation_And_BohrWheelerFission_CRY158
#print axioms Reached.FCC12JeansDeuteronNucleusAndModuliInflation.Inflation_MaldacenaNunezNoGo_DeSitterModuliWindows_And_SlowRollTradeoff_CRY141
#print axioms Reached.FCC12JeansDeuteronNucleusAndModuliInflation.FCC12Jeans_DeuteronNucleus_And_ModuliInflation_master
