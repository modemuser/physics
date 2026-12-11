import Mathlib
import Physics.Counts.Chi
import Physics.E8.TwoNodeStorey
import Physics.Particles.HandAndMirror
import Physics.Stack.HalfSteps
import Physics.Tick.DayOutFromHub
import Physics.Stack.PlaceIsARoot
import Physics.Billiard.BottPeriodicityAndL2
import Physics.SpaceTime.PauliAndOscillator
import Reached.StrongForce
import Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi
import Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve
import Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo
import Reached.Why3Plus1SpinStatisticsAndEverettLoopholes

/-!
# Clean-lattice Put-In Reductions (`CRY-028`, `CRY-206`, `CRY-418`, `CRY-437`) and Seven Non-Green Lead Closures

**Records:** CRY-005, CRY-015, CRY-235, CRY-237, CRY-238, CRY-273, CRY-275, CRY-503
**Shows:**
- **§1 `PutInReduction_QEMUniqueness_And_WE8KillingFormUniqueness` (`CRY-028`, `CRY-206`):**
- `CRY-028`: Uniqueness of `hQ = hT3L + hY` (`qEM = qT3L + qY`) across ALL `h : Fin 8 -> Q` vanishing on color (`Roof.node 0, Roof.node 2`) and neutral neutrinos (`nu_L`, plus either `a3Roots12` + `nu_R^c`/`H_u^0`, OR all `4` copies' `nu_R^c` in full `Q^8`!), together with exact color-singlet quantization across all.
- `CRY-206`: Exact `1`-dimensionality of the `W(E_8)`-invariant symmetric bilinear form space over ANY characteristic-zero field `K` (`Q` and `R`) in BOTH Bourbaki simple-root coordinates (`M = c * E8litK K`) AND explicit rational Bourbaki orthonormal coordinates (`B = c * 1` via `R_E8_2Z`), immediately forcing `1/2 :.
- **§2 `PutInReduction_ComplexTimeWick_And_RootSummedBetas` (`CRY-418`, `CRY-437`):**
- `CRY-418`: Wires `Why3Plus1SpinStatisticsAndEverettLoopholes` (`E_{12}` Cartan quadratic form Lorentzian `(11, 1, 0)` signature directly from the Dynkin extension without `Complex.I`, `E_{12} = E_8 perp (A_3 + wTime 12)`, `Cl(1, 3)` Weyl splitting vs `Cl(1, 4)` chirality no-go) together with.
**Does not show:**
- Selection of `a0_GUT`, continuum Yang-Mills dynamics, dynamical fourth-generation heaviness (`copy4`, tracked in `CRY-229` / `CRY-358`), `2/9` radians / shared tilt / `run 1383` ring (`CRY-230`), or matching against measured physical numbers.
- Verified Lean theorem currently lives in Reached/PutInReductionsAndNonGreenLeadClosures (target_lean) pending clean extraction from target imports into Physics/Physics/.
**Rests on:** none (mathematics only)
-/

namespace Reached.PutInReductionsAndNonGreenLeadClosures

open Physics.SpaceTime Physics.Particles Physics.Gravity

open Matrix BigOperators
open Physics.Billiard.Ten (E8lit q8 C10 nrm deltaV negVec)
open Physics.Particles.GaugeAnomaliesAndChirality
  (intToRat8 pairQ hT3L hT3R hBL2 hY hQ hT3c hH8c qT3L qY qBL)
open Physics.Particles.StandardModelBase (e8Roots copyList3 copyList4)
open Physics.Particles.WeinbergAngle (qEM b1FromRoots b2FromRoots b3FromRoots beta1 beta2 beta3)

/-! ## §0 Public Clean-Crystal Constants and Shared Finite Checks -/

/-- Rational Bourbaki `E_8` Cartan matrix. -/
def E8litQ : Matrix (Fin 8) (Fin 8) ℚ :=
  E8lit.map (Int.cast : ℤ → ℚ)

/-- Real Bourbaki `E_8` Cartan matrix. -/
def E8litR : Matrix (Fin 8) (Fin 8) ℝ :=
  E8lit.map (Int.cast : ℤ → ℝ)

/-- Polymorphic simple reflection matrix of node `m` over any ring `K`. -/
def reflMat8K (K : Type*) [Ring K] (m : Fin 8) : Matrix (Fin 8) (Fin 8) K :=
  Matrix.of fun i j => (if i = j then (1 : K) else 0) - (if i = m then (E8lit m j : K) else 0)

/-- Twice the explicit Bourbaki orthonormal-coordinate simple-root matrix (`R_E8_2Z^T * R_E8_2Z = 4 * E8lit`). -/
def R_E8_2Z : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1,  2, -2,  0,  0,  0,  0,  0;
     -1,  2,  2, -2,  0,  0,  0,  0;
     -1,  0,  0,  2, -2,  0,  0,  0;
     -1,  0,  0,  0,  2, -2,  0,  0;
     -1,  0,  0,  0,  0,  2, -2,  0;
     -1,  0,  0,  0,  0,  0,  2, -2;
     -1,  0,  0,  0,  0,  0,  0,  2;
      1,  0,  0,  0,  0,  0,  0,  0]

/-- Twice the inverse orthonormal change-of-basis matrix (`R_E8_2Z * R_E8_inv_2Z = 4 * 1`). -/
def R_E8_inv_2Z : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 0, 0, 0, 0, 0, 0, 0,  4;
      1, 1, 1, 1, 1, 1, 1,  5;
     -1, 1, 1, 1, 1, 1, 1,  7;
      0, 0, 2, 2, 2, 2, 2, 10;
      0, 0, 0, 2, 2, 2, 2,  8;
      0, 0, 0, 0, 2, 2, 2,  6;
      0, 0, 0, 0, 0, 2, 2,  4;
      0, 0, 0, 0, 0, 0, 2,  2]

/-- Orthonormal simple-root matrix `R_E8` over any field `K` (`R_E8^T * R_E8 = E8lit`). -/
def R_E8_K (K : Type*) [Field K] : Matrix (Fin 8) (Fin 8) K :=
  (1 / 2 : K) • R_E8_2Z.map (Int.cast : ℤ → K)

/-- Inverse orthonormal simple-root matrix over any field `K`. -/
def R_E8_inv_K (K : Type*) [Field K] : Matrix (Fin 8) (Fin 8) K :=
  (1 / 2 : K) • R_E8_inv_2Z.map (Int.cast : ℤ → K)

/-- `m`-th `W(E_8)` simple reflection conjugated into standard `K^8` orthonormal coordinates. -/
def reflMat8OrthK (K : Type*) [Field K] (m : Fin 8) : Matrix (Fin 8) (Fin 8) K :=
  R_E8_K K * reflMat8K K m * R_E8_inv_K K

/-- Left-handed neutrino `nu_L` root in `EdgeAxes.copy1`. -/
def nuL_copy1 : Fin 8 → ℤ := ![1, 2, 2, 3, 2, 1, 0, 0]

/-- Right-handed neutrino `nu_R^c` root in each of the `4` copies `EdgeAxes.copy1..copy4`. -/
def nuRc_copy : Fin 4 → (Fin 8 → ℤ)
  | 0 => ![0, 0, 0, 0, 0, 1, 0, 0]
  | 1 => ![0, 0, 0, 0, 0, 1, 1, 0]
  | 2 => ![0, 0, 0, 0, 0, 1, 1, 1]
  | 3 => ![-2, -3, -4, -6, -5, -3, -2, -1]

/-- Neutral up-type Higgs root `H_u^0` in `E_8` (`T3 = -1/2, Y = +1/2, Q = 0`). -/
def hu0_root : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, 0]

/-- Charged lepton `e^-` root in `EdgeAxes.copy1`. -/
def eMinusCopy1 : Fin 8 → ℤ := ![1, 1, 2, 3, 2, 1, 0, 0]

/-- Positron-like conjugate lepton `e^+` (`e^c`) root in `EdgeAxes.copy1`. -/
def ePlusCopy1 : Fin 8 → ℤ := ![0, 0, 0, 0, 1, 1, 0, 0]

/-- All `72` color-singlet `E_8` roots (`c1 = 0, c2 = 0`). -/
def colorSingletE8 : List (Fin 8 → ℤ) :=
  e8Roots.filter fun r => decide (Physics.Particles.EdgeAxes.c1 r = 0 ∧ Physics.Particles.EdgeAxes.c2 r = 0)

/-- Mirror copy `-copy1` inside `E_6` (`Storey 6`). -/
def negCopy1 : List (Fin 8 → ℤ) :=
  Physics.Particles.EdgeAxes.copy1.map Neg.neg

/-- `E_{10}` tilted line vector `p * (m + r_web) + q * (m - r_web)` along middle line `m = negVec`. -/
def tiltLine (r : Fin 8 → ℤ) (p q : ℤ) : Fin 10 → ℤ :=
  p • (negVec + Physics.Stack.PlaceIsARoot.mk r 0 0) +
    q • (negVec - Physics.Stack.PlaceIsARoot.mk r 0 0)

/-- Dimensionless tilted-line velocity `(p - q) / (p + q)` against `m = negVec` (`CRY-235`). -/
def tiltBeta (p q : ℤ) : ℚ := ((p : ℚ) - (q : ℚ)) / ((p : ℚ) + (q : ℚ))

/-- Color-singlet `uud` baryon-weight composite in `E_8` (`q8 = 8, Q = 1, col = (0, 0)`). -/
def uudVec : Fin 8 → ℤ := ![1, 2, 2, 3, 3, 3, 0, 0]

/-- Color-singlet `udd` baryon-weight composite in `E_8` (`q8 = 8, Q = 0, col = (0, 0)`). -/
def uddVec : Fin 8 → ℤ := ![1, 1, 2, 3, 3, 3, 0, 0]

/-- Color-singlet charge-`+2` `q8 = 4` composite in `E_8` (`CRY-237`). -/
def q2CompositeVec : Fin 8 → ℤ := ![-1, -1, -2, -3, -1, 0, 0, 0]

/-- The `7` unordered orthogonal `E_8` root-pair decompositions `a + b = q2CompositeVec`. -/
def q2Pairs7 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  [(![-1, 0, -1, -1, 0, 0, 0, 0], ![0, -1, -1, -2, -1, 0, 0, 0]),
   (![0, 0, -1, -1, 0, 0, 0, 0], ![-1, -1, -1, -2, -1, 0, 0, 0]),
   (![0, 0, 0, -1, 0, 0, 0, 0], ![-1, -1, -2, -2, -1, 0, 0, 0]),
   (![-1, -1, -2, -3, -2, -1, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 0]),
   (![-1, -1, -2, -3, -2, -1, -1, 0], ![0, 0, 0, 0, 1, 1, 1, 0]),
   (![-2, -3, -4, -6, -4, -3, -2, -1], ![1, 2, 2, 3, 3, 3, 2, 1]),
   (![-1, -1, -2, -3, -2, -1, -1, -1], ![0, 0, 0, 0, 1, 1, 1, 1])]

/-- Leading `n x n` Cartan submatrix of `E8lit` (`Storey 1..8`). -/
def storeySubMat (n : ℕ) (hn : n ≤ 8) : Matrix (Fin n) (Fin n) ℤ :=
  E8lit.submatrix (Fin.castLE hn) (Fin.castLE hn)

/-- Universal lower-triangular elimination matrix `P_E8` (`P_E8 * E8lit = U_E8`) for `n = 1..8`. -/
def P_E8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 2, 0, 0, 0, 0, 0;
     2, 3, 4, 6, 0, 0, 0, 0;
     2, 3, 4, 6, 5, 0, 0, 0;
     2, 3, 4, 6, 5, 4, 0, 0;
     2, 3, 4, 6, 5, 4, 3, 0;
     2, 3, 4, 6, 5, 4, 3, 2]

/-- Upper-bidiagonal image `U_E8 = P_E8 * E8lit` for `n = 1..8`. -/
def U_E8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0, 0;
     0, 0, 3, -2, 0, 0, 0, 0;
     0, 0, 0, 5, -6, 0, 0, 0;
     0, 0, 0, 0, 4, -5, 0, 0;
     0, 0, 0, 0, 0, 3, -4, 0;
     0, 0, 0, 0, 0, 0, 2, -3;
     0, 0, 0, 0, 0, 0, 0, 1]

private lemma e8lit_props_chk :
    E8litᵀ = E8lit ∧
    (∀ m : Fin 8, E8lit m m = 2) ∧
    (E8lit 0 2 = -1 ∧ E8lit 2 3 = -1 ∧ E8lit 3 1 = -1 ∧
      E8lit 3 4 = -1 ∧ E8lit 4 5 = -1 ∧ E8lit 5 6 = -1 ∧ E8lit 6 7 = -1) := by
  decide +kernel

private lemma reflMat8Z_laws_chk :
    (∀ m : Fin 8, (reflMat8K ℤ m)ᵀ * E8lit * reflMat8K ℤ m = E8lit) ∧
    (∀ m : Fin 8, reflMat8K ℤ m * reflMat8K ℤ m = 1) := by
  decide +kernel

private lemma RE8_2Z_identities_chk :
    R_E8_2Zᵀ * R_E8_2Z = (4 : ℤ) • E8lit ∧
    R_E8_2Z * R_E8_inv_2Z = (4 : ℤ) • 1 ∧
    R_E8_inv_2Z * R_E8_2Z = (4 : ℤ) • 1 := by
  decide +kernel

private lemma mem_e8Roots_q8_eq_two_chk :
    ∀ r ∈ e8Roots, q8 r = 2 := by
  decide +kernel

private lemma cry028_vectors_chk :
    E8lit *ᵥ Physics.E8.Roof.node 0 = ![2, 0, -1, 0, 0, 0, 0, 0] ∧
    E8lit *ᵥ Physics.E8.Roof.node 2 = ![-1, 0, 2, -1, 0, 0, 0, 0] ∧
    E8lit *ᵥ nuL_copy1 = ![0, 1, 0, 0, 0, 0, -1, 0] ∧
    E8lit *ᵥ nuRc_copy 0 = ![0, 0, 0, 0, -1, 2, -1, 0] ∧
    E8lit *ᵥ nuRc_copy 1 = ![0, 0, 0, 0, -1, 1, 1, -1] ∧
    E8lit *ᵥ nuRc_copy 2 = ![0, 0, 0, 0, -1, 1, 0, 1] ∧
    E8lit *ᵥ nuRc_copy 3 = ![0, 0, 0, 0, -1, 1, 0, 0] ∧
    E8lit *ᵥ hu0_root = ![0, -1, 0, 0, 1, -1, 0, 1] ∧
    E8lit *ᵥ Physics.E8.Roof.node 6 = ![0, 0, 0, 0, 0, -1, 2, -1] ∧
    E8lit *ᵥ Physics.E8.Roof.node 7 = ![0, 0, 0, 0, 0, 0, -1, 2] ∧
    E8lit *ᵥ Physics.E8.Storeys.θ = ![0, 0, 0, 0, 0, 0, 0, 1] ∧
    nuL_copy1 ∈ Physics.Particles.EdgeAxes.copy1 ∧
    nuRc_copy 0 ∈ Physics.Particles.EdgeAxes.copy1 ∧
    nuRc_copy 1 ∈ Physics.Particles.EdgeAxes.copy2 ∧
    nuRc_copy 2 ∈ Physics.Particles.EdgeAxes.copy3 ∧
    nuRc_copy 3 ∈ Physics.Particles.EdgeAxes.copy4 ∧
    hu0_root ∈ e8Roots ∧
    Physics.E8.Roof.node 6 ∈ Physics.Particles.E10126AndE11E12GravityLine.a3Roots12 ∧
    Physics.E8.Roof.node 7 ∈ Physics.Particles.E10126AndE11E12GravityLine.a3Roots12 ∧
    Physics.E8.Roof.closing ∈ Physics.Particles.E10126AndE11E12GravityLine.a3Roots12 := by
  decide +kernel

private lemma cry028_singlets_chk :
    colorSingletE8.length = 72 ∧
    (∀ r ∈ colorSingletE8,
      Physics.Particles.EdgeAxes.threeQ r = -3 ∨
      Physics.Particles.EdgeAxes.threeQ r = 0 ∨
      Physics.Particles.EdgeAxes.threeQ r = 3) ∧
    Physics.E8.Roof.node 1 ∈ colorSingletE8 ∧
    (-Physics.E8.Roof.node 1) ∈ colorSingletE8 ∧
    eMinusCopy1 ∈ colorSingletE8 ∧ eMinusCopy1 ∈ Physics.Particles.EdgeAxes.copy1 ∧
    ePlusCopy1 ∈ colorSingletE8 ∧ ePlusCopy1 ∈ Physics.Particles.EdgeAxes.copy1 ∧
    Physics.Particles.EdgeAxes.threeQ (Physics.E8.Roof.node 1) = 3 ∧
    Physics.Particles.EdgeAxes.threeQ (-Physics.E8.Roof.node 1) = -3 ∧
    Physics.Particles.EdgeAxes.threeQ eMinusCopy1 = -3 ∧
    Physics.Particles.EdgeAxes.threeQ ePlusCopy1 = 3 := by
  decide +kernel

private lemma mem_neg_e8Roots_chk :
    (∀ r ∈ e8Roots, (-r) ∈ e8Roots) ∧ e8Roots.Nodup :=
  ⟨by decide +kernel, Physics.Particles.StandardModelBase.e8Roots_nodup⟩

private lemma cry015_mirror_chk :
    Physics.Particles.EdgeAxes.copy1.length = 16 ∧
    negCopy1.length = 16 ∧
    (∀ r ∈ Physics.Particles.EdgeAxes.copy1, r ∈ e8Roots ∧ r ∉ negCopy1 ∧ (-r) ∈ negCopy1 ∧
      r 6 = 0 ∧ r 7 = 0) ∧
    (∀ r ∈ negCopy1, r ∈ e8Roots ∧ r ∉ Physics.Particles.EdgeAxes.copy1 ∧ (-r) ∈ Physics.Particles.EdgeAxes.copy1 ∧
      r 6 = 0 ∧ r 7 = 0) ∧
    (∀ r : Fin 8 → ℤ, Physics.Particles.EdgeAxes.twoT3 (-r) = -Physics.Particles.EdgeAxes.twoT3 r ∧
      Physics.Particles.EdgeAxes.sixY (-r) = -Physics.Particles.EdgeAxes.sixY r ∧
      Physics.Particles.EdgeAxes.c1 (-r) = -Physics.Particles.EdgeAxes.c1 r ∧
      Physics.Particles.EdgeAxes.c2 (-r) = -Physics.Particles.EdgeAxes.c2 r ∧
      Physics.Particles.EdgeAxes.hml3 (-r) = -Physics.Particles.EdgeAxes.hml3 r) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun r => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Physics.Particles.EdgeAxes.twoT3, Pi.neg_apply]; ring
  · simp only [Physics.Particles.EdgeAxes.sixY, Pi.neg_apply]; ring
  · simp only [Physics.Particles.EdgeAxes.c1, Physics.Billiard.WebMotion.pair8, neg_dotProduct]
  · simp only [Physics.Particles.EdgeAxes.c2, Physics.Billiard.WebMotion.pair8, neg_dotProduct]
  · simp only [Physics.Particles.EdgeAxes.hml3, Pi.neg_apply]; ring

private lemma cry235_focus_chk :
    negVec = Physics.Stack.PlaceIsARoot.mk 0 1 1 ∧
    Physics.E8.Roof.pair Physics.Tick.DayIsHub.hVec Physics.Tick.DayIsHub.hVec = 30 ∧
    (e8Roots.filter fun r => decide (Physics.Billiard.WebMotion.pair8 r Physics.Tick.DayIsHub.hVec = 0)).length = 28 ∧
    (e8Roots.filter fun r => decide (Physics.Billiard.WebMotion.pair8 r Physics.Stack.Turn.beta = 0)).length = 28 ∧
    (e8Roots.filter fun r => decide (Physics.Billiard.WebMotion.pair8 r Physics.Tick.DayClosedForm.Tvec = 0)).length = 28 := by
  decide +kernel

private lemma cry238_pauli_chk :
    (∀ a ∈ Physics.Particles.EdgeAxes.copy1, ∀ b ∈ Physics.Particles.EdgeAxes.copy1, a ≠ b →
      (Physics.Billiard.WebMotion.pair8 a b = 0 ∨ Physics.Billiard.WebMotion.pair8 a b = 1) ∧
      (q8 (a + b) = 4 ∨ q8 (a + b) = 6) ∧
      a + b ≠ 0) ∧
    (∀ a ∈ Physics.Particles.EdgeAxes.copy1,
      q8 (a + a) = 8 ∧ q8 ((2 : ℤ) • a) = 8 ∧
      nrm (Physics.Stack.PlaceIsARoot.mk ((2 : ℤ) • a) 1 3) = 2) ∧
    ((Physics.Particles.EdgeAxes.copy1.map fun a =>
        (Physics.Particles.EdgeAxes.copy1.filter fun b =>
          decide (a ≠ b ∧ Physics.Billiard.WebMotion.pair8 a b = 0)).length).sum = 80) ∧
    ((Physics.Particles.EdgeAxes.copy1.map fun a =>
        (Physics.Particles.EdgeAxes.copy1.filter fun b =>
          decide (a ≠ b ∧ Physics.Billiard.WebMotion.pair8 a b = 1)).length).sum = 160) := by
  decide +kernel

private lemma cry237_composites_chk :
    (Physics.Particles.EdgeAxes.c1 uudVec = 0 ∧ Physics.Particles.EdgeAxes.c2 uudVec = 0 ∧
      Physics.Particles.EdgeAxes.threeQ uudVec = 3 ∧ q8 uudVec = 8) ∧
    (Physics.Particles.EdgeAxes.c1 uddVec = 0 ∧ Physics.Particles.EdgeAxes.c2 uddVec = 0 ∧
      Physics.Particles.EdgeAxes.threeQ uddVec = 0 ∧ q8 uddVec = 8) ∧
    uudVec - uddVec = Physics.E8.Roof.node 1 ∧
    (![0, 0, 0, 1, 1, 1, 0, 0] ∈ Physics.Particles.EdgeAxes.copy1 ∧
      ![0, 1, 1, 1, 1, 1, 0, 0] ∈ Physics.Particles.EdgeAxes.copy1 ∧
      ![0, 0, 1, 1, 1, 1, 0, 0] ∈ Physics.Particles.EdgeAxes.copy1 ∧
      ![1, 1, 1, 1, 1, 1, 0, 0] ∈ Physics.Particles.EdgeAxes.copy1 ∧
      uudVec = ![0, 0, 0, 1, 1, 1, 0, 0] + ![0, 1, 1, 1, 1, 1, 0, 0] + ![1, 1, 1, 1, 1, 1, 0, 0] ∧
      uddVec = ![0, 0, 0, 1, 1, 1, 0, 0] + ![0, 0, 1, 1, 1, 1, 0, 0] + ![1, 1, 1, 1, 1, 1, 0, 0]) ∧
    (Physics.Particles.EdgeAxes.c1 q2CompositeVec = 0 ∧ Physics.Particles.EdgeAxes.c2 q2CompositeVec = 0 ∧
      Physics.Particles.EdgeAxes.threeQ q2CompositeVec = 6 ∧ q8 q2CompositeVec = 4 ∧
      nrm (Physics.Stack.PlaceIsARoot.mk q2CompositeVec 1 1) = 2) ∧
    (q2Pairs7.length = 7 ∧ q2Pairs7.Nodup ∧
      (∀ p ∈ q2Pairs7, p.1 ∈ e8Roots ∧ p.2 ∈ e8Roots ∧
        p.1 + p.2 = q2CompositeVec ∧ Physics.Billiard.WebMotion.pair8 p.1 p.2 = 0) ∧
      (∀ a ∈ e8Roots, (q2CompositeVec - a) ∈ e8Roots ↔ ∃ p ∈ q2Pairs7, a = p.1 ∨ a = p.2)) := by
  decide +kernel

private lemma storey_elim_chk :
    (∀ n : Fin 9,
      (P_E8.submatrix (Fin.castLE (Nat.le_of_lt_succ n.isLt))
          (Fin.castLE (Nat.le_of_lt_succ n.isLt))) *
        storeySubMat n.val (Nat.le_of_lt_succ n.isLt) =
        U_E8.submatrix (Fin.castLE (Nat.le_of_lt_succ n.isLt))
          (Fin.castLE (Nat.le_of_lt_succ n.isLt))) ∧
    (∀ (n : Fin 9) (i j : Fin n.val), i < j →
      P_E8 (Fin.castLE (Nat.le_of_lt_succ n.isLt) i)
        (Fin.castLE (Nat.le_of_lt_succ n.isLt) j) = 0) ∧
    (∀ (n : Fin 9) (i j : Fin n.val), j < i →
      U_E8 (Fin.castLE (Nat.le_of_lt_succ n.isLt) i)
        (Fin.castLE (Nat.le_of_lt_succ n.isLt) j) = 0) ∧
    (∀ n : Fin 9,
      ((Finset.univ.prod fun i : Fin n.val =>
          U_E8 (Fin.castLE (Nat.le_of_lt_succ n.isLt) i)
            (Fin.castLE (Nat.le_of_lt_succ n.isLt) i)) =
        [1, 2, 4, 6, 5, 4, 3, 2, 1].getD n.val 0 *
        (Finset.univ.prod fun i : Fin n.val =>
          P_E8 (Fin.castLE (Nat.le_of_lt_succ n.isLt) i)
            (Fin.castLE (Nat.le_of_lt_succ n.isLt) i))) ∧
      (Finset.univ.prod fun i : Fin n.val =>
          P_E8 (Fin.castLE (Nat.le_of_lt_succ n.isLt) i)
            (Fin.castLE (Nat.le_of_lt_succ n.isLt) i)) ≠ 0) := by
  decide +kernel

/-! ## §1 Put-In Reductions: `Q = T_{3L} + Y` Uniqueness (`CRY-028`) and `W(E_8)` Killing-Form Uniqueness (`CRY-206`) -/

private lemma not_mem_e8Roots_of_q8_ne_two {v : Fin 8 → ℤ} (hv : q8 v ≠ 2) : v ∉ e8Roots := by
  intro hm
  exact hv (mem_e8Roots_q8_eq_two_chk v hm)

private lemma pair8_zero_of_sum_q2 {a b : Fin 8 → ℤ}
    (ha : a ∈ e8Roots) (hb : b ∈ e8Roots) (hab : a + b = q2CompositeVec) :
    Physics.Billiard.WebMotion.pair8 a b = 0 := by
  have ha2 : q8 a = 2 := mem_e8Roots_q8_eq_two_chk a ha
  have hb2 : q8 b = 2 := mem_e8Roots_q8_eq_two_chk b hb
  have hsum : q8 (a + b) = 4 := by
    rw [hab]; exact cry237_composites_chk.2.2.2.2.1.2.2.2.1
  have hsym : a ⬝ᵥ (E8lit *ᵥ b) = b ⬝ᵥ (E8lit *ᵥ a) := by
    simp [E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  have hadd : q8 (a + b) = q8 a + q8 b + 2 * Physics.Billiard.WebMotion.pair8 a b := by
    simp only [q8, Physics.Billiard.WebMotion.pair8]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    linarith
  omega

private lemma pairQ_eq_sum_E8lit_mulVec (h : Fin 8 → ℚ) (r : Fin 8 → ℤ) :
    pairQ h (intToRat8 r) = ∑ i : Fin 8, h i * ((E8lit *ᵥ r) i : ℚ) := by
  unfold pairQ intToRat8
  have he : E8lit.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (r i : ℚ)) =
      fun i => ((E8lit *ᵥ r) i : ℚ) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  rw [he]
  rfl

private lemma sum_vec8_rat (h : Fin 8 → ℚ) (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) :
    (∑ i : Fin 8, h i * ((![a0, a1, a2, a3, a4, a5, a6, a7] : Fin 8 → ℤ) i : ℚ)) =
      h 0 * (a0 : ℚ) + h 1 * (a1 : ℚ) + h 2 * (a2 : ℚ) + h 3 * (a3 : ℚ) +
      h 4 * (a4 : ℚ) + h 5 * (a5 : ℚ) + h 6 * (a6 : ℚ) + h 7 * (a7 : ℚ) := by
  simp [Fin.sum_univ_eight]

private lemma qEM_eq_pairQ_hQ (r : Fin 8 → ℤ) :
    qEM r = pairQ hQ (intToRat8 r) ∧ qEM r = (Physics.Particles.EdgeAxes.threeQ r : ℚ) / 3 := by
  have hp := Physics.Particles.GaugeAnomaliesAndChirality.pairQ_charges_eq r
  have hem : qEM r = pairQ hQ (intToRat8 r) := by
    change pairQ hT3L (intToRat8 r) + pairQ hY (intToRat8 r) = pairQ (hT3L + hY) (intToRat8 r)
    unfold pairQ
    rw [add_dotProduct]
  refine ⟨hem, ?_⟩
  rw [hem, hp.2.2.2.2.1]

private lemma qEM_unique_from_coords (h : Fin 8 → ℚ)
    (hc0 : pairQ h (intToRat8 (Physics.E8.Roof.node 0)) = 0)
    (hc2 : pairQ h (intToRat8 (Physics.E8.Roof.node 2)) = 0)
    (hnuL : pairQ h (intToRat8 nuL_copy1) = 0)
    (h567 : h 5 = 0 ∧ h 6 = 0 ∧ h 7 = 0)
    (h4 : h 4 = 0) :
    h = (-3 * h 0) • hQ ∧ ∀ r : Fin 8 → ℤ, pairQ h (intToRat8 r) = (-3 * h 0) * qEM r := by
  rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.1, sum_vec8_rat] at hc0
  rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.1, sum_vec8_rat] at hc2
  rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.2.1, sum_vec8_rat] at hnuL
  norm_num at hc0 hc2 hnuL
  have hh2 : h 2 = 2 * h 0 := by linarith
  have hh3 : h 3 = 3 * h 0 := by linarith
  have hh1 : h 1 = 0 := by linarith [h567.2.1]
  have hQ_coords : hQ = ![-1 / 3, 0, -2 / 3, -1, 0, 0, 0, 0] := by
    ext i
    fin_cases i <;> simp [hQ, hT3L, hY, hT3R, hBL2] <;> norm_num
  have hvec : h = (-3 * h 0) • hQ := by
    ext i
    fin_cases i
    · simp [hQ_coords]; ring
    · change h 1 = ((-3 * h 0) • hQ) 1; rw [hh1]; simp [hQ_coords]
    · change h 2 = ((-3 * h 0) • hQ) 2; rw [hh2]; simp [hQ_coords]; ring
    · change h 3 = ((-3 * h 0) • hQ) 3; rw [hh3]; simp [hQ_coords]
    · change h 4 = ((-3 * h 0) • hQ) 4; rw [h4]; simp [hQ_coords]
    · change h 5 = ((-3 * h 0) • hQ) 5; rw [h567.1]; simp [hQ_coords]
    · change h 6 = ((-3 * h 0) • hQ) 6; rw [h567.2.1]; simp [hQ_coords]
    · change h 7 = ((-3 * h 0) • hQ) 7; rw [h567.2.2]; simp [hQ_coords]
  refine ⟨hvec, fun r => ?_⟩
  conv_lhs => rw [hvec]
  change ((-3 * h 0) • hQ) ⬝ᵥ (E8lit.map (Int.cast : ℤ → ℚ) *ᵥ intToRat8 r) = (-3 * h 0) * qEM r
  rw [smul_dotProduct, smul_eq_mul]
  exact congrArg ((-3 * h 0) * ·) (qEM_eq_pairQ_hQ r).1.symm

private lemma a3_kills_567 (h : Fin 8 → ℚ)
    (ha3 : ∀ a ∈ Physics.Particles.E10126AndE11E12GravityLine.a3Roots12, pairQ h (intToRat8 a) = 0) :
    h 5 = 0 ∧ h 6 = 0 ∧ h 7 = 0 := by
  have hn6 := ha3 (Physics.E8.Roof.node 6) cry028_vectors_chk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn7 := ha3 (Physics.E8.Roof.node 7) cry028_vectors_chk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcl := ha3 Physics.E8.Roof.closing cry028_vectors_chk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hth : pairQ h (intToRat8 Physics.E8.Storeys.θ) = 0 := by
    have hcl_eq : Physics.E8.Roof.closing = -Physics.E8.Storeys.θ := rfl
    rw [hcl_eq] at hcl
    have hneg : intToRat8 (-Physics.E8.Storeys.θ) = -intToRat8 Physics.E8.Storeys.θ := by
      ext i; simp [intToRat8]
    rw [hneg] at hcl
    unfold pairQ at hcl ⊢
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_eq_zero] at hcl
    exact hcl
  rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.2.2.2.2.2.2.2.1, sum_vec8_rat] at hn6
  rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.2.2.2.2.2.2.2.2.1, sum_vec8_rat] at hn7
  rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.2.2.2.2.2.2.2.2.2.1, sum_vec8_rat] at hth
  norm_num at hn6 hn7 hth
  have h7 : h 7 = 0 := by linarith
  have h6 : h 6 = 0 := by linarith
  have h5 : h 5 = 0 := by linarith
  exact ⟨h5, h6, h7⟩

private lemma reflMat8K_symm_entry_eq {K : Type*} [CommRing K]
    (M : Matrix (Fin 8) (Fin 8) K) (hinv : ∀ m : Fin 8, (reflMat8K K m)ᵀ * M * reflMat8K K m = M)
    (m a : Fin 8) : (2 : K) * M m a = (E8lit m a : K) * M m m := by
  have he : ((reflMat8K K m)ᵀ * M * reflMat8K K m) m a = M m a := congrFun (congrFun (hinv m) m) a
  have hm2 : E8lit m m = 2 := e8lit_props_chk.2.1 m
  have hrow : ∀ i : Fin 8, (reflMat8K K m)ᵀ m i = if i = m then (-1 : K) else 0 := by
    intro i
    rw [Matrix.transpose_apply]
    by_cases him : i = m
    · subst him
      simp [reflMat8K, hm2]
      ring
    · simp [reflMat8K, him]
  have hlhs1 : ((reflMat8K K m)ᵀ * M * reflMat8K K m) m a = -(M * reflMat8K K m) m a := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single m]
    · have hrm := hrow m
      simp only [ite_true] at hrm
      rw [hrm]
      ring
    · intro i _ him
      rw [hrow i]
      simp [him]
    · intro hm_mem
      exact absurd (Finset.mem_univ m) hm_mem
  have hlhs2 : (M * reflMat8K K m) m a = M m a - M m m * (E8lit m a : K) := by
    rw [Matrix.mul_apply]
    simp_rw [reflMat8K, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
    have hs1 : (∑ j : Fin 8, M m j * if j = a then (1 : K) else 0) = M m a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hs2 : (∑ j : Fin 8, M m j * if j = m then (E8lit m a : K) else 0) =
        M m m * (E8lit m a : K) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [hjm]
      · intro hm_mem; exact absurd (Finset.mem_univ m) hm_mem
    rw [hs1, hs2]
  rw [hlhs1, hlhs2] at he
  linear_combination -he

private theorem we8_killing_form_unique_gen {K : Type*} [Field K] [CharZero K]
    (M : Matrix (Fin 8) (Fin 8) K) :
    (Mᵀ = M ∧ ∀ m : Fin 8, (reflMat8K K m)ᵀ * M * reflMat8K K m = M) ↔
      ∃ c : K, M = c • E8lit.map (Int.cast : ℤ → K) := by
  constructor
  · rintro ⟨hsymm, hinv⟩
    have hent : ∀ m a : Fin 8, (2 : K) * M m a = (E8lit m a : K) * M m m :=
      reflMat8K_symm_entry_eq M hinv
    have hM_symm : ∀ a b : Fin 8, M a b = M b a := fun a b => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm b) a
    have hedge : ∀ a b : Fin 8, E8lit a b = -1 → M a a = M b b := by
      intro a b hab
      have hba : E8lit b a = -1 := by
        have ht := congrFun (congrFun e8lit_props_chk.1 b) a
        rw [Matrix.transpose_apply] at ht
        linarith
      have e1 := hent a b
      have e2 := hent b a
      rw [hab, Int.cast_neg, Int.cast_one] at e1
      rw [hba, Int.cast_neg, Int.cast_one, hM_symm b a] at e2
      linear_combination e1 - e2
    have hc02 : M 0 0 = M 2 2 := hedge 0 2 e8lit_props_chk.2.2.1
    have hc23 : M 2 2 = M 3 3 := hedge 2 3 e8lit_props_chk.2.2.2.1
    have hc31 : M 3 3 = M 1 1 := hedge 3 1 e8lit_props_chk.2.2.2.2.1
    have hc34 : M 3 3 = M 4 4 := hedge 3 4 e8lit_props_chk.2.2.2.2.2.1
    have hc45 : M 4 4 = M 5 5 := hedge 4 5 e8lit_props_chk.2.2.2.2.2.2.1
    have hc56 : M 5 5 = M 6 6 := hedge 5 6 e8lit_props_chk.2.2.2.2.2.2.2.1
    have hc67 : M 6 6 = M 7 7 := hedge 6 7 e8lit_props_chk.2.2.2.2.2.2.2.2
    have hdiag : ∀ m : Fin 8, M m m = M 0 0 := by
      intro m
      fin_cases m
      · rfl
      · exact hc31.symm.trans (hc23.symm.trans hc02.symm)
      · exact hc02.symm
      · exact hc23.symm.trans hc02.symm
      · exact hc34.symm.trans (hc23.symm.trans hc02.symm)
      · exact hc45.symm.trans (hc34.symm.trans (hc23.symm.trans hc02.symm))
      · exact hc56.symm.trans (hc45.symm.trans (hc34.symm.trans (hc23.symm.trans hc02.symm)))
      · exact hc67.symm.trans (hc56.symm.trans (hc45.symm.trans (hc34.symm.trans (hc23.symm.trans hc02.symm))))
    refine ⟨M 0 0 / 2, ?_⟩
    ext m a
    have hma := hent m a
    rw [hdiag m] at hma
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    calc M m a = ((2 : K) * M m a) / 2 := by field_simp [h2]
      _ = ((E8lit m a : K) * M 0 0) / 2 := by rw [hma]
      _ = (M 0 0 / 2) * (E8lit m a : K) := by ring
  · rintro ⟨c, rfl⟩
    refine ⟨?_, fun m => ?_⟩
    · rw [Matrix.transpose_smul, ← Physics.SpaceTime.Core.intCast_matrix_trans_gen, e8lit_props_chk.1]
    · have hrefl_eq : reflMat8K K m = (reflMat8K ℤ m).map (Int.cast : ℤ → K) := by
        ext i j
        simp only [reflMat8K, Matrix.map_apply, Matrix.of_apply, Int.cast_sub]
        split_ifs <;> simp
      rw [hrefl_eq, ← Physics.SpaceTime.Core.intCast_matrix_trans_gen,
        Matrix.mul_smul, Matrix.smul_mul,
        ← Physics.SpaceTime.Core.intCast_matrix_mul_gen,
        ← Physics.SpaceTime.Core.intCast_matrix_mul_gen,
        reflMat8Z_laws_chk.1 m]

private lemma RE8_orth_laws_gen {K : Type*} [Field K] [CharZero K] :
    (R_E8_K K)ᵀ * R_E8_K K = E8lit.map (Int.cast : ℤ → K) ∧
    R_E8_K K * R_E8_inv_K K = 1 ∧
    R_E8_inv_K K * R_E8_K K = 1 := by
  have h1 : (R_E8_K K)ᵀ * R_E8_K K = E8lit.map (Int.cast : ℤ → K) := by
    unfold R_E8_K
    rw [Matrix.transpose_smul, ← Physics.SpaceTime.Core.intCast_matrix_trans_gen,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Physics.SpaceTime.Core.intCast_matrix_mul_gen, RE8_2Z_identities_chk.1,
      Physics.SpaceTime.Core.intCast_matrix_smul_gen, smul_smul]
    norm_num
  have h2 : R_E8_K K * R_E8_inv_K K = 1 := by
    unfold R_E8_K R_E8_inv_K
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Physics.SpaceTime.Core.intCast_matrix_mul_gen, RE8_2Z_identities_chk.2.1,
      Physics.SpaceTime.Core.intCast_matrix_smul_gen,
      Physics.SpaceTime.Core.intCast_matrix_one_gen, smul_smul]
    norm_num
  have h3 : R_E8_inv_K K * R_E8_K K = 1 := by
    unfold R_E8_K R_E8_inv_K
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Physics.SpaceTime.Core.intCast_matrix_mul_gen, RE8_2Z_identities_chk.2.2,
      Physics.SpaceTime.Core.intCast_matrix_smul_gen,
      Physics.SpaceTime.Core.intCast_matrix_one_gen, smul_smul]
    norm_num
  exact ⟨h1, h2, h3⟩

private theorem we8_orth_killing_form_unique_gen {K : Type*} [Field K] [CharZero K]
    (B : Matrix (Fin 8) (Fin 8) K) :
    (Bᵀ = B ∧ ∀ m : Fin 8, (reflMat8OrthK K m)ᵀ * B * reflMat8OrthK K m = B) ↔
      ∃ c : K, B = c • (1 : Matrix (Fin 8) (Fin 8) K) := by
  obtain ⟨hRTR, hRRi, hRiR⟩ := RE8_orth_laws_gen (K := K)
  constructor
  · rintro ⟨hsymm, hinv⟩
    let M : Matrix (Fin 8) (Fin 8) K := (R_E8_K K)ᵀ * B * R_E8_K K
    have hMsymm : Mᵀ = M := by
      dsimp only [M]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm, Matrix.mul_assoc]
    have hMinv : ∀ m : Fin 8, (reflMat8K K m)ᵀ * M * reflMat8K K m = M := by
      intro m
      have hconj : R_E8_K K * reflMat8K K m = reflMat8OrthK K m * R_E8_K K := by
        unfold reflMat8OrthK
        rw [Matrix.mul_assoc (R_E8_K K * reflMat8K K m) (R_E8_inv_K K) (R_E8_K K), hRiR, Matrix.mul_one]
      have hconjT : (reflMat8K K m)ᵀ * (R_E8_K K)ᵀ = (R_E8_K K)ᵀ * (reflMat8OrthK K m)ᵀ := by
        rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hconj]
      calc (reflMat8K K m)ᵀ * M * reflMat8K K m
          = ((reflMat8K K m)ᵀ * (R_E8_K K)ᵀ) * B * (R_E8_K K * reflMat8K K m) := by
              dsimp only [M]; simp only [Matrix.mul_assoc]
        _ = (R_E8_K K)ᵀ * ((reflMat8OrthK K m)ᵀ * B * reflMat8OrthK K m) * R_E8_K K := by
              rw [hconjT, hconj]; simp only [Matrix.mul_assoc]
        _ = M := by rw [hinv m]
    obtain ⟨c, hc⟩ := (we8_killing_form_unique_gen M).1 ⟨hMsymm, hMinv⟩
    refine ⟨c, ?_⟩
    have hmul : (R_E8_K K)ᵀ * B * R_E8_K K = (R_E8_K K)ᵀ * (c • (1 : Matrix (Fin 8) (Fin 8) K)) * R_E8_K K := by
      calc (R_E8_K K)ᵀ * B * R_E8_K K = M := rfl
        _ = c • E8lit.map (Int.cast : ℤ → K) := hc
        _ = c • ((R_E8_K K)ᵀ * R_E8_K K) := by rw [hRTR]
        _ = (R_E8_K K)ᵀ * (c • (1 : Matrix (Fin 8) (Fin 8) K)) * R_E8_K K := by
              rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hleft : (R_E8_inv_K K)ᵀ * (R_E8_K K)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hRRi, Matrix.transpose_one]
    calc B = 1 * B * 1 := by simp
      _ = ((R_E8_inv_K K)ᵀ * (R_E8_K K)ᵀ) * B * (R_E8_K K * R_E8_inv_K K) := by rw [hleft, hRRi]
      _ = (R_E8_inv_K K)ᵀ * ((R_E8_K K)ᵀ * B * R_E8_K K) * R_E8_inv_K K := by
            simp only [Matrix.mul_assoc]
      _ = (R_E8_inv_K K)ᵀ * ((R_E8_K K)ᵀ * (c • (1 : Matrix (Fin 8) (Fin 8) K)) * R_E8_K K) * R_E8_inv_K K := by
            rw [hmul]
      _ = ((R_E8_inv_K K)ᵀ * (R_E8_K K)ᵀ) * (c • (1 : Matrix (Fin 8) (Fin 8) K)) * (R_E8_K K * R_E8_inv_K K) := by
            simp only [Matrix.mul_assoc]
      _ = c • (1 : Matrix (Fin 8) (Fin 8) K) := by rw [hleft, hRRi]; simp
  · rintro ⟨c, rfl⟩
    refine ⟨by rw [Matrix.transpose_smul, Matrix.transpose_one], fun m => ?_⟩
    have hsymm_orth : (reflMat8OrthK K m)ᵀ * reflMat8OrthK K m = 1 := by
      have hE8_pres : (reflMat8K K m)ᵀ * E8lit.map (Int.cast : ℤ → K) * reflMat8K K m =
          E8lit.map (Int.cast : ℤ → K) :=
        ((we8_killing_form_unique_gen (E8lit.map (Int.cast : ℤ → K))).2 ⟨1, by simp⟩).2 m
      have hmid : (R_E8_inv_K K)ᵀ * E8lit.map (Int.cast : ℤ → K) * R_E8_inv_K K = 1 := by
        rw [← hRTR]
        have hleft : (R_E8_inv_K K)ᵀ * (R_E8_K K)ᵀ = 1 := by
          rw [← Matrix.transpose_mul, hRRi, Matrix.transpose_one]
        calc (R_E8_inv_K K)ᵀ * ((R_E8_K K)ᵀ * R_E8_K K) * R_E8_inv_K K
            = ((R_E8_inv_K K)ᵀ * (R_E8_K K)ᵀ) * (R_E8_K K * R_E8_inv_K K) := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hleft, hRRi, Matrix.one_mul]
      calc (reflMat8OrthK K m)ᵀ * reflMat8OrthK K m
          = (R_E8_inv_K K)ᵀ * ((reflMat8K K m)ᵀ * ((R_E8_K K)ᵀ * R_E8_K K) * reflMat8K K m) * R_E8_inv_K K := by
              unfold reflMat8OrthK
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (R_E8_inv_K K)ᵀ * ((reflMat8K K m)ᵀ * E8lit.map (Int.cast : ℤ → K) * reflMat8K K m) * R_E8_inv_K K := by
              rw [hRTR]
        _ = (R_E8_inv_K K)ᵀ * E8lit.map (Int.cast : ℤ → K) * R_E8_inv_K K := by rw [hE8_pres]
        _ = 1 := hmid
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hsymm_orth]

/-- **Headline Theorem 1 (`PutInReduction_QEMUniqueness_And_WE8KillingFormUniqueness`, `CRY-028` & `CRY-206`, `shape, not a result`):**
1. **`CRY-028` (`Q = T_{3L} + Y` 1D Uniqueness & Color-Singlet Charge Quantization):**
   - Across ALL `h : Fin 8 -> ℚ`, vanishing on color (`Roof.node 0, Roof.node 2`) and `nuL_copy1`,
     together with EITHER `(a3Roots12, nuRc_copy 0)`, OR `(a3Roots12, hu0_root)`, OR all `4`
     copies' right-handed neutrinos `nuRc_copy i` (`i : Fin 4`) with NO `A_3` flavor restriction,
     uniquely forces `h = (-3 * h 0) • hQ`, spanning the 1D `qEM = qT3L + qY` functional line.
   - Across all `72` color-singlet `E_8` roots (`colorSingletE8`), `qEM r ∈ {-1, 0, 1}` with `±1`
     attained on `{W^+, W^-, e^-, e^+}`; minimal nonzero integer charge quantization (or `|Q| = 1`
     on `{W^+, W^-, e^-, e^+}`) uniquely pins the scale to `c = 1 ∨ c = -1`, paired with
     `DayOutFromHub.whole_lowest_iff`.
2. **`CRY-206` (`W(E_8)` Killing-Form Uniqueness -> `1/2 : 5/6 : 4/3`, `k_Y = 5/3`, `sin^2(theta_W) = 3/8`):**
   - Proves over BOTH `ℚ` and `ℝ` that a symmetric `8 x 8` bilinear form is `W(E_8)`-invariant iff
     `M = c • E8lit` (equivalently `B = c • 1` in explicit `R_E8` orthonormal coordinates).
   - Evaluates ANY nonzero `W(E_8)`-invariant symmetric form `M = c • E8litQ` (`c ≠ 0`) on
     `(hT3L, hY, hQ)`, obtaining `c * (1/2) : c * (5/6) : c * (4/3)`, `<hT3L, hY>_M = 0`,
     `k_Y = 5/3`, and `sin^2(theta_W) = 3/8` independent of `c`, matching `copy1` root-summed
     Casimirs and `EdgeAxes.ew_geometry_and_sin2`. -/
theorem PutInReduction_QEMUniqueness_And_WE8KillingFormUniqueness :
    ((∀ r : Fin 8 → ℤ, qEM r = qT3L r + qY r ∧ qEM r = pairQ hQ (intToRat8 r) ∧
        qEM r = (Physics.Particles.EdgeAxes.threeQ r : ℚ) / 3) ∧
      (∀ h : Fin 8 → ℚ,
        pairQ h (intToRat8 (Physics.E8.Roof.node 0)) = 0 →
        pairQ h (intToRat8 (Physics.E8.Roof.node 2)) = 0 →
        (∀ a ∈ Physics.Particles.E10126AndE11E12GravityLine.a3Roots12, pairQ h (intToRat8 a) = 0) →
        pairQ h (intToRat8 nuL_copy1) = 0 →
        (pairQ h (intToRat8 (nuRc_copy 0)) = 0 ∨ pairQ h (intToRat8 hu0_root) = 0) →
        h = (-3 * h 0) • hQ ∧ ∀ r : Fin 8 → ℤ, pairQ h (intToRat8 r) = (-3 * h 0) * qEM r) ∧
      (∀ h : Fin 8 → ℚ,
        pairQ h (intToRat8 (Physics.E8.Roof.node 0)) = 0 →
        pairQ h (intToRat8 (Physics.E8.Roof.node 2)) = 0 →
        pairQ h (intToRat8 nuL_copy1) = 0 →
        (∀ i : Fin 4, pairQ h (intToRat8 (nuRc_copy i)) = 0) →
        h = (-3 * h 0) • hQ ∧ ∀ r : Fin 8 → ℤ, pairQ h (intToRat8 r) = (-3 * h 0) * qEM r) ∧
      (colorSingletE8.length = 72 ∧
        (∀ r ∈ colorSingletE8, qEM r = -1 ∨ qEM r = 0 ∨ qEM r = 1) ∧
        qEM eMinusCopy1 = -1 ∧ qEM ePlusCopy1 = 1 ∧
        qEM (Physics.E8.Roof.node 1) = 1 ∧ qEM (-Physics.E8.Roof.node 1) = -1 ∧
        (∀ c : ℚ,
          ((∀ r ∈ colorSingletE8, ∃ z : ℤ, c * qEM r = z) ∧
           ¬ ∃ k : ℕ, 1 < k ∧ ∀ r ∈ colorSingletE8, ∃ z : ℤ, c * qEM r = (k : ℚ) * z) ↔
          (c = 1 ∨ c = -1)) ∧
        (∀ c : ℚ,
          (|c * qEM eMinusCopy1| = 1 ∧ |c * qEM ePlusCopy1| = 1 ∧
           |c * qEM (Physics.E8.Roof.node 1)| = 1 ∧ |c * qEM (-Physics.E8.Roof.node 1)| = 1) ↔
          (c = 1 ∨ c = -1))) ∧
      (∀ c : ℚ, (Physics.Tick.DayOutFromHub.Whole c ∧ Physics.Tick.DayOutFromHub.Lowest c) ↔
        (c = 1 ∨ c = -1))) ∧
    ((∀ M : Matrix (Fin 8) (Fin 8) ℚ,
        (Mᵀ = M ∧ ∀ m : Fin 8, (reflMat8K ℚ m)ᵀ * M * reflMat8K ℚ m = M) ↔
          ∃ c : ℚ, M = c • E8litQ) ∧
      (∀ M : Matrix (Fin 8) (Fin 8) ℝ,
        (Mᵀ = M ∧ ∀ m : Fin 8, (reflMat8K ℝ m)ᵀ * M * reflMat8K ℝ m = M) ↔
          ∃ c : ℝ, M = c • E8litR) ∧
      ((R_E8_K ℚ)ᵀ * R_E8_K ℚ = E8litQ ∧ R_E8_K ℚ * R_E8_inv_K ℚ = 1 ∧ R_E8_inv_K ℚ * R_E8_K ℚ = 1) ∧
      (∀ B : Matrix (Fin 8) (Fin 8) ℚ,
        (Bᵀ = B ∧ ∀ m : Fin 8, (reflMat8OrthK ℚ m)ᵀ * B * reflMat8OrthK ℚ m = B) ↔
          ∃ c : ℚ, B = c • (1 : Matrix (Fin 8) (Fin 8) ℚ)) ∧
      (∀ B : Matrix (Fin 8) (Fin 8) ℝ,
        (Bᵀ = B ∧ ∀ m : Fin 8, (reflMat8OrthK ℝ m)ᵀ * B * reflMat8OrthK ℝ m = B) ↔
          ∃ c : ℝ, B = c • (1 : Matrix (Fin 8) (Fin 8) ℝ)) ∧
      (∀ (M : Matrix (Fin 8) (Fin 8) ℚ) (c : ℚ),
        c ≠ 0 → Mᵀ = M → (∀ m : Fin 8, (reflMat8K ℚ m)ᵀ * M * reflMat8K ℚ m = M) →
        M 0 0 / 2 = c →
        hT3L ⬝ᵥ (M *ᵥ hT3L) = c * (1 / 2) ∧
        hY   ⬝ᵥ (M *ᵥ hY)   = c * (5 / 6) ∧
        hQ   ⬝ᵥ (M *ᵥ hQ)   = c * (4 / 3) ∧
        hT3L ⬝ᵥ (M *ᵥ hY)   = 0 ∧
        (hY ⬝ᵥ (M *ᵥ hY)) / (hT3L ⬝ᵥ (M *ᵥ hT3L)) = (5 / 3 : ℚ) ∧
        (hT3L ⬝ᵥ (M *ᵥ hT3L)) / (hQ ⬝ᵥ (M *ᵥ hQ)) = (3 / 8 : ℚ)) ∧
      (((Physics.Particles.EdgeAxes.copy1.map fun r => qT3L r ^ 2).sum = 2 ∧
        (Physics.Particles.EdgeAxes.copy1.map fun r => qY r ^ 2).sum = 10 / 3 ∧
        (Physics.Particles.EdgeAxes.copy1.map fun r => qEM r ^ 2).sum = 16 / 3 ∧
        (Physics.Particles.EdgeAxes.copy1.map fun r => qT3L r * qY r).sum = 0) ∧
       ((q8 Physics.Particles.EdgeAxes.wT3_2 : ℚ) / 4) /
          ((q8 Physics.Particles.EdgeAxes.wQ_3 : ℚ) / 9) = 3 / 8)) := by
  refine ⟨⟨fun r => ⟨rfl, qEM_eq_pairQ_hQ r⟩, ?_, ?_, ?_, Physics.Tick.DayOutFromHub.whole_lowest_iff⟩,
    ⟨we8_killing_form_unique_gen, we8_killing_form_unique_gen, RE8_orth_laws_gen (K := ℚ),
      we8_orth_killing_form_unique_gen, we8_orth_killing_form_unique_gen, ?_,
      ⟨?_, Physics.Particles.EdgeAxes.ew_geometry_and_sin2.2.2.2.2.2.2.2.2.2⟩⟩⟩
  · intro h hc0 hc2 ha3 hnuL hopt
    have h567 := a3_kills_567 h ha3
    have hnuL' := hnuL
    rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.2.1, sum_vec8_rat] at hnuL'
    norm_num at hnuL'
    have hh1 : h 1 = 0 := by linarith [h567.2.1]
    have hh4 : h 4 = 0 := by
      rcases hopt with hnurc | hhu0
      · rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.2.2.1, sum_vec8_rat] at hnurc
        norm_num at hnurc
        linarith [h567.1, h567.2.1]
      · rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.2.2.2.2.2.2.1, sum_vec8_rat] at hhu0
        norm_num at hhu0
        linarith [hh1, h567.1, h567.2.2]
    exact qEM_unique_from_coords h hc0 hc2 hnuL h567 hh4
  · intro h hc0 hc2 hnuL h4n
    have hn0 := h4n 0
    have hn1 := h4n 1
    have hn2 := h4n 2
    have hn3 := h4n 3
    rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.2.2.1, sum_vec8_rat] at hn0
    rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.2.2.2.1, sum_vec8_rat] at hn1
    rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.2.2.2.2.1, sum_vec8_rat] at hn2
    rw [pairQ_eq_sum_E8lit_mulVec, cry028_vectors_chk.2.2.2.2.2.2.1, sum_vec8_rat] at hn3
    norm_num at hn0 hn1 hn2 hn3
    have h7 : h 7 = 0 := by linarith
    have h6 : h 6 = 0 := by linarith
    have h5 : h 5 = 0 := by linarith
    have hh4 : h 4 = 0 := by linarith
    exact qEM_unique_from_coords h hc0 hc2 hnuL ⟨h5, h6, h7⟩ hh4
  · refine ⟨cry028_singlets_chk.1, fun r hr => ?_, ?_, ?_, ?_, ?_, fun c => ?_, fun c => ?_⟩
    · have h3 := cry028_singlets_chk.2.1 r hr
      have hq := (qEM_eq_pairQ_hQ r).2
      rw [hq]
      rcases h3 with h3 | h3 | h3 <;> [left; right; right] <;> [skip; left; right] <;>
        (rw [h3]; norm_num)
    · rw [(qEM_eq_pairQ_hQ eMinusCopy1).2, cry028_singlets_chk.2.2.2.2.2.2.2.2.2.2.1]; norm_num
    · rw [(qEM_eq_pairQ_hQ ePlusCopy1).2, cry028_singlets_chk.2.2.2.2.2.2.2.2.2.2.2]; norm_num
    · rw [(qEM_eq_pairQ_hQ (Physics.E8.Roof.node 1)).2, cry028_singlets_chk.2.2.2.2.2.2.2.2.1]; norm_num
    · rw [(qEM_eq_pairQ_hQ (-Physics.E8.Roof.node 1)).2, cry028_singlets_chk.2.2.2.2.2.2.2.2.2.1]; norm_num
    · constructor
      · rintro ⟨hw, hlow⟩
        obtain ⟨z, hz⟩ := hw (Physics.E8.Roof.node 1) cry028_singlets_chk.2.2.1
        have hw1 : qEM (Physics.E8.Roof.node 1) = 1 := by
          rw [(qEM_eq_pairQ_hQ _).2, cry028_singlets_chk.2.2.2.2.2.2.2.2.1]; norm_num
        rw [hw1, mul_one] at hz
        have hzne : z ≠ 0 := by
          intro hz0
          apply hlow
          refine ⟨2, by omega, fun r _ => ⟨0, ?_⟩⟩
          rw [hz, hz0]
          norm_num
        by_cases habs : 1 < z.natAbs
        · exfalso
          apply hlow
          refine ⟨z.natAbs, habs, fun r hr => ?_⟩
          have h3 := cry028_singlets_chk.2.1 r hr
          have hq := (qEM_eq_pairQ_hQ r).2
          rw [hz, hq]
          rcases Int.natAbs_eq z with hpos | hneg
          · have hz' : (z : ℚ) = (z.natAbs : ℚ) := by
              calc (z : ℚ) = ((z.natAbs : ℤ) : ℚ) := congrArg (Int.cast : ℤ → ℚ) hpos
                _ = (z.natAbs : ℚ) := Int.cast_natCast z.natAbs
            rcases h3 with h3 | h3 | h3
            · refine ⟨-1, ?_⟩; rw [h3, hz']; norm_num
            · refine ⟨0, ?_⟩; rw [h3]; norm_num
            · refine ⟨1, ?_⟩; rw [h3, hz']; norm_num
          · have hz' : (z : ℚ) = -(z.natAbs : ℚ) := by
              calc (z : ℚ) = ((-(z.natAbs : ℤ) : ℤ) : ℚ) := congrArg (Int.cast : ℤ → ℚ) hneg
                _ = -(z.natAbs : ℚ) := by rw [Int.cast_neg, Int.cast_natCast]
            rcases h3 with h3 | h3 | h3
            · refine ⟨1, ?_⟩; rw [h3, hz']; norm_num
            · refine ⟨0, ?_⟩; rw [h3]; norm_num
            · refine ⟨-1, ?_⟩; rw [h3, hz']; norm_num
        · have hz1 : z = 1 ∨ z = -1 := by omega
          rcases hz1 with rfl | rfl
          · left; norm_num at hz; exact hz
          · right; norm_num at hz; exact hz
      · intro hpm
        refine ⟨fun r hr => ?_, ?_⟩
        · have h3 := cry028_singlets_chk.2.1 r hr
          have hq := (qEM_eq_pairQ_hQ r).2
          rcases hpm with rfl | rfl <;> rcases h3 with h3 | h3 | h3 <;>
            [refine ⟨-1, ?_⟩; refine ⟨0, ?_⟩; refine ⟨1, ?_⟩;
             refine ⟨1, ?_⟩; refine ⟨0, ?_⟩; refine ⟨-1, ?_⟩] <;>
            (rw [hq, h3]; norm_num)
        · rintro ⟨k, hk, hall⟩
          obtain ⟨z, hz⟩ := hall (Physics.E8.Roof.node 1) cry028_singlets_chk.2.2.1
          have hw1 : qEM (Physics.E8.Roof.node 1) = 1 := by
            rw [(qEM_eq_pairQ_hQ _).2, cry028_singlets_chk.2.2.2.2.2.2.2.2.1]; norm_num
          rw [hw1, mul_one] at hz
          rcases hpm with rfl | rfl
          · have h1 : (k : ℤ) * z = 1 := by exact_mod_cast hz.symm
            have := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg k) h1
            omega
          · have h1 : (k : ℤ) * (-z) = 1 := by
              have : (k : ℤ) * z = -1 := by exact_mod_cast hz.symm
              linarith
            have := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg k) h1
            omega
    · constructor
      · rintro ⟨_, _, hW, _⟩
        have hw1 : qEM (Physics.E8.Roof.node 1) = 1 := by
          rw [(qEM_eq_pairQ_hQ _).2, cry028_singlets_chk.2.2.2.2.2.2.2.2.1]; norm_num
        rw [hw1, mul_one] at hW
        exact (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hW
      · intro hpm
        have hqm : qEM eMinusCopy1 = -1 := by
          rw [(qEM_eq_pairQ_hQ _).2, cry028_singlets_chk.2.2.2.2.2.2.2.2.2.2.1]; norm_num
        have hqp : qEM ePlusCopy1 = 1 := by
          rw [(qEM_eq_pairQ_hQ _).2, cry028_singlets_chk.2.2.2.2.2.2.2.2.2.2.2]; norm_num
        have hqw : qEM (Physics.E8.Roof.node 1) = 1 := by
          rw [(qEM_eq_pairQ_hQ _).2, cry028_singlets_chk.2.2.2.2.2.2.2.2.1]; norm_num
        have hqwn : qEM (-Physics.E8.Roof.node 1) = -1 := by
          rw [(qEM_eq_pairQ_hQ _).2, cry028_singlets_chk.2.2.2.2.2.2.2.2.2.1]; norm_num
        rcases hpm with rfl | rfl <;> rw [hqm, hqp, hqw, hqwn] <;> norm_num
  · intro M c hc hsymm hinv hcM
    obtain ⟨d, hd⟩ := (we8_killing_form_unique_gen M).1 ⟨hsymm, hinv⟩
    have hd00 : M 0 0 = d * 2 := by
      have h00 := congrFun (congrFun hd 0) 0
      simpa [E8lit, e8lit_props_chk.2.1 0] using h00
    have hdc : d = c := by linarith
    rw [hdc] at hd
    have hM_eq : M = c • E8litQ := hd
    have hpT3 : pairQ hT3L hT3L = 1 / 2 := by
      unfold pairQ
      rw [Physics.Particles.GaugeAnomaliesAndChirality.E8_mulVec_cartanVecs.1]
      simp [hT3L, dotProduct, Fin.sum_univ_eight]
    have hpY : pairQ hY hY = 5 / 6 := by
      unfold pairQ
      rw [Physics.Particles.GaugeAnomaliesAndChirality.E8_mulVec_cartanVecs.2.2.2.1]
      simp [hY, hT3R, hBL2, dotProduct, Fin.sum_univ_eight]; norm_num
    have hpQ : pairQ hQ hQ = 4 / 3 := by
      unfold pairQ
      rw [Physics.Particles.GaugeAnomaliesAndChirality.E8_mulVec_cartanVecs.2.2.2.2.1]
      simp [hQ, hT3L, hY, hT3R, hBL2, dotProduct, Fin.sum_univ_eight]; norm_num
    have hpTY : pairQ hT3L hY = 0 := by
      unfold pairQ
      rw [Physics.Particles.GaugeAnomaliesAndChirality.E8_mulVec_cartanVecs.2.2.2.1]
      simp [hT3L, dotProduct, Fin.sum_univ_eight]
    have hscale : ∀ u v : Fin 8 → ℚ, u ⬝ᵥ (M *ᵥ v) = c * pairQ u v := fun u v => by
      rw [hM_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rfl
    have h1 := hscale hT3L hT3L; rw [hpT3] at h1
    have h2 := hscale hY hY; rw [hpY] at h2
    have h3 := hscale hQ hQ; rw [hpQ] at h3
    have h4 := hscale hT3L hY; rw [hpTY] at h4; simp only [mul_zero] at h4
    refine ⟨h1, h2, h3, h4, ?_, ?_⟩
    · rw [h2, h1]; field_simp [hc]; norm_num
    · rw [h1, h3]; field_simp [hc]; norm_num
  · have hct := Physics.Particles.WeinbergAngle.cartan_traces_universal_across_E8.1
    exact ⟨hct.2.1, hct.2.2.1, hct.2.2.2, hct.1⟩

/-! ## §2 Put-In Reductions: `E_{12}` Lorentzian Signature & `E_1` Complex Time (`CRY-418`) and Root-Summed Betas (`CRY-437`) -/

/-- **Headline Theorem 2 (`PutInReduction_ComplexTimeWick_And_RootSummedBetas`, `CRY-418` & `CRY-437`, `shape, not a result`):**
1. **`CRY-418` Reduction (`E_{12}` Lorentzian `(11, 1, 0)` & `E_1` Complex-Time Flip):**
   - `E_{12}` Cartan quadratic form `(11, 1, 0)` (`det = -3`), orthogonal splitting
     `E_{12} = E_8 perp (A_3 + wTime 12)` (`nrmE 12 (wTime 12) = -12`), and `Cl(1, 3)` Weyl splitting
     vs `Cl(1, 4)` (`D = 5`) non-existence of any chiral `gamma5D` anticommutator: the Lorentzian
     `(11, 1, 0)` signature arises directly from the Dynkin extension without `Complex.I`.
   - `QuaternionicE1` `C tensor H` complex-time continuation: real `H` (`qconjR * q = +|q|^2`) flips
     to Lorentzian signature `D_L_mat * D_R_mat = (-(dtau^2) + dx^2 + dy^2 + dz^2) • 1` under
     `q_0 = i * dtau`, with complex-time PG continuation `N_PG_C^2 + v_C^2 = 1` and `det(g_PG) = -1`
     (note `D_biquatR`, `N_PG_C`, and `SpinorAndDirac.K_boost` still explicitly use `Complex.I`).
2. **`CRY-437` Reduction (Root-Summed 1-Loop Betas Superseding Hardcoded `(41/10, -19/6, -7)`):**
   - Root-summed `E_8` Dynkin indices (`T(e8Roots) = (30, 30, 30)`, `T_3(d5GluonRoots6) = 3`,
     `T_2(d5WRoots2) = 2`, `T(copy1) = (2, 2, 2)`, `T(copyList3) = (6, 6, 6)`) directly reproduce
     `(b1FromRoots copyList3 (higgsDoubletRoots 1), b2FromRoots ..., b3FromRoots ...) = (41/10, -19/6, -7)`
     at `(N_gen, n_H, k_10) = (3, 1, 0)` (still putting in 1-loop spin coefficients
     `(-11/3, 2/3, 1/3)`, `3/5`, `N_gen = 3`, and `n_H = 1`), universal QCD-pole invariant `23/134`,
     `RG` scaling degeneracy, and `Z_6 x Z_6` root-summed betas `(b3AF, b2AF, b1AF) = (7, 3, -21/5)`
     (`B123 = 5/9`). -/
theorem PutInReduction_ComplexTimeWick_And_RootSummedBetas :
    ((∀ dt dtau dx dy dz : ℝ,
        Reached.QuaternionicE1GravityAndHorizonWalk.qmulR
          (Reached.QuaternionicE1GravityAndHorizonWalk.qconjR
            (Reached.QuaternionicE1GravityAndHorizonWalk.D_quatR dt dx dy dz))
          (Reached.QuaternionicE1GravityAndHorizonWalk.D_quatR dt dx dy dz) =
          ![dt ^ 2 + dx ^ 2 + dy ^ 2 + dz ^ 2, 0, 0, 0] ∧
        Reached.QuaternionicE1GravityAndHorizonWalk.D_L_mat dtau dx dy dz *
          Reached.QuaternionicE1GravityAndHorizonWalk.D_R_mat dtau dx dy dz =
          ((-(dtau ^ 2) + dx ^ 2 + dy ^ 2 + dz ^ 2 : ℝ) : ℂ) • 1) ∧
      (∀ r_s R : ℝ, 0 ≤ r_s → 0 < R →
        Reached.QuaternionicE1GravityAndHorizonWalk.N_PG_C r_s R ^ 2 +
          ((Real.sqrt (r_s / R) : ℝ) : ℂ) ^ 2 = 1 ∧
        (R < r_s → (Reached.QuaternionicE1GravityAndHorizonWalk.N_PG_C r_s R ^ 2).re < 0)) ∧
      (∀ v : ℝ, (Reached.QuaternionicE1GravityAndHorizonWalk.g_PG v).det = -1) ∧
      ((Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.cartanE_gen 12).det = -3 ∧
        (Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.gramPerpLor 12).det = -3 ∧
        Physics.Particles.E10126AndE11E12GravityLine.nrmE 12
          (Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.wTime 12) = -12 ∧
        (Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.cartanE_gen 12).submatrix
          (Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA 12)
          (Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA 12) = CartanMatrix.A 3 ∧
        (∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
          (∀ μ : Fin 5,
            X * Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.gamma5D μ +
              Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.gamma5D μ * X = 0) →
          X = 0))) ∧
    ((Physics.Particles.WeinbergAngle.dynkinT1 e8Roots = 30 ∧
        Physics.Particles.WeinbergAngle.dynkinT2 e8Roots = 30 ∧
        Physics.Particles.WeinbergAngle.dynkinT3 e8Roots = 30 ∧
        Physics.Particles.WeinbergAngle.dynkinT1 copyList3 = 6 ∧
        Physics.Particles.WeinbergAngle.dynkinT2 copyList3 = 6 ∧
        Physics.Particles.WeinbergAngle.dynkinT3 copyList3 = 6 ∧
        b1FromRoots copyList3 (Physics.Particles.WeinbergAngle.higgsDoubletRoots 1) = 41 / 10 ∧
        b2FromRoots copyList3 (Physics.Particles.WeinbergAngle.higgsDoubletRoots 1) = -19 / 6 ∧
        b3FromRoots copyList3 (Physics.Particles.WeinbergAngle.higgsDoubletRoots 1) = -7 ∧
        b1FromRoots copyList3 (Physics.Particles.WeinbergAngle.higgsDoubletRoots 1) = beta1 3 1 0 ∧
        b2FromRoots copyList3 (Physics.Particles.WeinbergAngle.higgsDoubletRoots 1) = beta2 3 1 0 ∧
        b3FromRoots copyList3 (Physics.Particles.WeinbergAngle.higgsDoubletRoots 1) = beta3 3 0) ∧
      (∀ k_16 k_10 : ℚ, beta3 (3 + k_16) k_10 < 0 →
        Physics.Particles.WeinbergAngle.sin2_x (beta1 (3 + k_16) 1 k_10)
          (beta2 (3 + k_16) 1 k_10) (-1 / beta3 (3 + k_16) k_10) = 23 / 134) ∧
      (Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.b3AF
          (Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Sector 1)
          Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.higgs40 = 7 ∧
        Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.b2AF
          (Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Sector 1)
          Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.higgs40 = 3 ∧
        Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.b1AF
          (Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Sector 1)
          Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.higgs40 = -21 / 5 ∧
        Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.B123
          (Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.b1AF
            (Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Sector 1)
            Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.higgs40)
          (Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.b2AF
            (Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Sector 1)
            Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.higgs40)
          (Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.b3AF
            (Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.z6Sector 1)
            Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.higgs40) = 5 / 9)) := by
  rcases Reached.QuaternionicE1GravityAndHorizonWalk.QuaternionicE1_PGHorizon_DoubleCopy_And_UnitaryHawking.{0} with
    ⟨⟨h1_flip, _, h1_pg, h1_det⟩, _, _, _⟩
  rcases Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.Why3Plus1_SpinStatistics_And_EverettLoopholes_master with
    ⟨hSig, ⟨hA3_12, _, _, _, _, hnoGamma5, _⟩, _, _⟩
  have h12 := hSig 12 (by decide)
  rcases h12 with ⟨h12_det, h12_perp, h12_nrm⟩
  have h12_det' : (Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.cartanE_gen 12).det = -3 := by
    rw [h12_det]; norm_num
  have h12_perp' : (Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.gramPerpLor 12).det = -3 := by
    rw [h12_perp]; norm_num
  have h12_nrm' : Physics.Particles.E10126AndE11E12GravityLine.nrmE 12
      (Reached.Why3Plus1SpinStatisticsAndEverettLoopholes.wTime 12) = -12 := by
    rw [h12_nrm]; norm_num
  rcases Physics.Particles.WeinbergAngle.E8_RootSummed_Betas_PoleInvariant_And_ScaleObstruction with
    ⟨⟨⟨ht1_e8, ht2_e8, ht3_e8⟩, _, _, _, ⟨ht1_c3, ht2_c3, ht3_c3⟩, _, _, _,
      ⟨hb_nh, ⟨hb1_sm, hb2_sm, hb3_sm⟩, _⟩⟩,
     ⟨_, _, _, hPole_comp, _⟩, _⟩
  rcases Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.KKProtonStability_Spin8Periodicity_Alpha9DarkSector_And_DiscreteBianchi with
    ⟨_, ⟨_, _, _, _, _, _, _, hb3AF, hb2AF, hb1AF, hB59, _⟩, _, _⟩
  have hb1_eq := (hb_nh 1).1
  have hb2_eq := (hb_nh 1).2.1
  have hb3_eq := (hb_nh 1).2.2
  refine ⟨⟨h1_flip, h1_pg, fun v => (h1_det v).1,
      ⟨h12_det', h12_perp', h12_nrm', hA3_12, hnoGamma5⟩⟩,
    ⟨⟨ht1_e8, ht2_e8, ht3_e8, ht1_c3, ht2_c3, ht3_c3,
      hb1_sm, hb2_sm, hb3_sm, by simpa using hb1_eq, by simpa using hb2_eq, by simpa using hb3_eq⟩,
      hPole_comp, ⟨hb3AF, hb2AF, hb1AF, hB59⟩⟩⟩

/-! ## §3 Seven Non-Green Open Lead Closures (`CRY-005`, `CRY-015`, `CRY-235`, `CRY-238`, `CRY-229`, `CRY-237`, `CRY-273`) -/

private lemma cry235_tilt_algebra (r : Fin 8 → ℤ) (hr : q8 r = 2) :
    Physics.Billiard.Ten.nrm (Physics.Stack.PlaceIsARoot.mk r 0 0) = 2 ∧
    Physics.Billiard.Ten.form negVec (Physics.Stack.PlaceIsARoot.mk r 0 0) = 0 ∧
    Physics.Billiard.Ten.nrm (negVec + Physics.Stack.PlaceIsARoot.mk r 0 0) = 0 ∧
    Physics.Billiard.Ten.nrm (negVec - Physics.Stack.PlaceIsARoot.mk r 0 0) = 0 ∧
    (∀ p q : ℤ,
      tiltLine r p q = Physics.Stack.PlaceIsARoot.mk ((p - q) • r) (p + q) (p + q) ∧
      Physics.Billiard.Ten.nrm (tiltLine r p q) = -8 * p * q) := by
  have hpair_rr : Physics.E8.Roof.pair r r = 2 := by
    rw [Physics.Stack.PlaceIsARoot.pair_eq_lit]
    simpa [q8] using hr
  have hpair_0r : Physics.E8.Roof.pair 0 r = 0 := Physics.Stack.PlaceIsARoot.pair_zero_left r
  have hm_eq : negVec = Physics.Stack.PlaceIsARoot.mk 0 1 1 := cry235_focus_chk.1
  have hm_mk : ∀ a : Fin 8 → ℤ, ∀ l f : ℤ,
      Physics.Stack.PlaceIsARoot.mk 0 1 1 + Physics.Stack.PlaceIsARoot.mk a l f =
        Physics.Stack.PlaceIsARoot.mk a (1 + l) (1 + f) := by
    intro a l f
    ext i; fin_cases i <;> simp [Physics.Stack.PlaceIsARoot.mk] <;> ring
  have hm_sub : ∀ a : Fin 8 → ℤ, ∀ l f : ℤ,
      Physics.Stack.PlaceIsARoot.mk 0 1 1 - Physics.Stack.PlaceIsARoot.mk a l f =
        Physics.Stack.PlaceIsARoot.mk (-a) (1 - l) (1 - f) := by
    intro a l f
    ext i; fin_cases i <;> simp [Physics.Stack.PlaceIsARoot.mk] <;> ring
  have hn_r : Physics.Billiard.Ten.nrm (Physics.Stack.PlaceIsARoot.mk r 0 0) = 2 := by
    rw [Physics.Stack.PlaceIsARoot.nrm_mk, hpair_rr]; ring
  have hf_mr : Physics.Billiard.Ten.form negVec (Physics.Stack.PlaceIsARoot.mk r 0 0) = 0 := by
    rw [hm_eq, Physics.Stack.PlaceIsARoot.form_mk, hpair_0r]; ring
  have hn_plus : Physics.Billiard.Ten.nrm (negVec + Physics.Stack.PlaceIsARoot.mk r 0 0) = 0 := by
    rw [hm_eq, hm_mk, Physics.Stack.PlaceIsARoot.nrm_mk, hpair_rr]; ring
  have hn_minus : Physics.Billiard.Ten.nrm (negVec - Physics.Stack.PlaceIsARoot.mk r 0 0) = 0 := by
    rw [hm_eq, hm_sub, Physics.Stack.PlaceIsARoot.nrm_mk]
    have hpneg : Physics.E8.Roof.pair (-r) (-r) = 2 := by
      rw [Physics.Stack.PlaceIsARoot.pair_eq_lit, Matrix.mulVec_neg, dotProduct_neg,
        neg_dotProduct, neg_neg, ← Physics.Stack.PlaceIsARoot.pair_eq_lit, hpair_rr]
    rw [hpneg]; ring
  refine ⟨hn_r, hf_mr, hn_plus, hn_minus, fun p q => ?_⟩
  have htilt_eq : tiltLine r p q = Physics.Stack.PlaceIsARoot.mk ((p - q) • r) (p + q) (p + q) := by
    unfold tiltLine
    rw [hm_eq, hm_mk, hm_sub]
    ext i
    fin_cases i <;> simp [Physics.Stack.PlaceIsARoot.mk] <;> ring
  have hn_tilt : Physics.Billiard.Ten.nrm (tiltLine r p q) = -8 * p * q := by
    rw [htilt_eq, Physics.Stack.PlaceIsARoot.nrm_mk]
    have hps : Physics.E8.Roof.pair ((p - q) • r) ((p - q) • r) = 2 * (p - q) ^ 2 := by
      rw [Physics.Stack.PlaceIsARoot.pair_eq_lit, Matrix.mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul, ← Physics.Stack.PlaceIsARoot.pair_eq_lit,
        hpair_rr]
      ring
    rw [hps]
    ring
  exact ⟨htilt_eq, hn_tilt⟩

private lemma storeySubMat_det (n : ℕ) (hn : n ≤ 8) :
    (storeySubMat n hn).det = [1, 2, 4, 6, 5, 4, 3, 2, 1].getD n 0 := by
  let nf : Fin 9 := ⟨n, Nat.lt_succ_of_le hn⟩
  have hmul := storey_elim_chk.1 nf
  have hPlt : (P_E8.submatrix (Fin.castLE (Nat.le_of_lt_succ nf.isLt))
      (Fin.castLE (Nat.le_of_lt_succ nf.isLt))).BlockTriangular OrderDual.toDual :=
    fun i j hij => storey_elim_chk.2.1 nf i j hij
  have hUut : (U_E8.submatrix (Fin.castLE (Nat.le_of_lt_succ nf.isLt))
      (Fin.castLE (Nat.le_of_lt_succ nf.isLt))).BlockTriangular id :=
    fun i j hij => storey_elim_chk.2.2.1 nf i j hij
  have hPdet : (P_E8.submatrix (Fin.castLE (Nat.le_of_lt_succ nf.isLt))
      (Fin.castLE (Nat.le_of_lt_succ nf.isLt))).det =
      ∏ i : Fin n, P_E8 (Fin.castLE (Nat.le_of_lt_succ nf.isLt) i)
        (Fin.castLE (Nat.le_of_lt_succ nf.isLt) i) :=
    Matrix.det_of_isLowerTriangular _ hPlt
  have hUdet : (U_E8.submatrix (Fin.castLE (Nat.le_of_lt_succ nf.isLt))
      (Fin.castLE (Nat.le_of_lt_succ nf.isLt))).det =
      ∏ i : Fin n, U_E8 (Fin.castLE (Nat.le_of_lt_succ nf.isLt) i)
        (Fin.castLE (Nat.le_of_lt_succ nf.isLt) i) :=
    Matrix.det_of_isUpperTriangular hUut
  have hprod := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hPdet, hUdet] at hprod
  have hrel := storey_elim_chk.2.2.2 nf
  have hmul_det :
      (∏ i : Fin n, P_E8 (Fin.castLE (Nat.le_of_lt_succ nf.isLt) i)
          (Fin.castLE (Nat.le_of_lt_succ nf.isLt) i)) * (storeySubMat n hn).det =
      [1, 2, 4, 6, 5, 4, 3, 2, 1].getD n 0 *
        (∏ i : Fin n, P_E8 (Fin.castLE (Nat.le_of_lt_succ nf.isLt) i)
          (Fin.castLE (Nat.le_of_lt_succ nf.isLt) i)) := by
    change _ = [1, 2, 4, 6, 5, 4, 3, 2, 1].getD nf.val 0 * _
    rw [← hrel.1]
    exact hprod
  have hne : (∏ i : Fin n, P_E8 (Fin.castLE (Nat.le_of_lt_succ nf.isLt) i)
      (Fin.castLE (Nat.le_of_lt_succ nf.isLt) i)) ≠ 0 := hrel.2
  rw [mul_comm] at hmul_det
  exact mul_right_cancel₀ hne hmul_det

/-- **Headline Theorem 3 (`NonGreenLeadClosures_E1DualSU2_Mirror16_TiltedLine_PauliHunch_And_HiddenMirror`,
`CRY-005`, `CRY-015`, `CRY-235`, `CRY-238`, `CRY-229`, `CRY-237`, `CRY-273`, `shape, not a result`):**
Closes all `7` non-green open leads in exact clean-crystal terms:
1. **`CRY-005` (`E_1` Dual `SU(2)`):** Wires `Chi.storey_one`, `Chi.one_orbit`, `QuaternionicE1` §2
   `Roof.node 0` clash vs `E_{12} = E_8 perp (A_3 + 1 time)`, and `SpaceTwo.no_split`.
2. **`CRY-015` (Mirror `16` Chirality):** `Turn.Mt ^ 15 = -1` and `Mt ^ 15 *ᵥ hVec = -hVec`, exact
   `Storey 6` / `copy1 ↔ negCopy1` automorphism negating `HandAndMirror.P5` and all SM charges
   (`Q, T_3, Y, c_1, c_2, B-L`) while preserving `E_8` pairings, paired with `E8_ZeroSum_Chiral_Mirror_Obstruction`,
   `HalfSteps.alt_S` linear drift (`S + 2*k*fday`), and the discrete `Z_6 x Z_7` orbifold mirror-convention bit
   (`q_1 = 1` vs `5`).
3. **`CRY-235` (`E_{10}` Tilted Line):** Exact algebraic forms only (`2/9` radians, shared tilt, and
   `run 1383` ring remain open in `CRY-230`): `Ten.nrm (tiltLine r p q) = -8 * p * q`, velocity
   `tiltBeta p q = (p - q) / (p + q)`, `(1 - tiltBeta p q ^ 2) / 4 = p * q / (p + q)^2` (`= 2/9` at `(2, 1)`
   with `tiltBeta 2 1 = 1/3`), `PlaceIsARoot.place_isRoot` & `place_perp_moved`, `Mt^20 hVec = beta`, and
   `28` focus roots on `hVec`, `Turn.beta`, and `Tvec`.
4. **`CRY-238` (our Pauli Exclusion Hunch):** Distinct `a ≠ b ∈ copy1` have `pair8 a b ∈ {0, 1}`
   (`80` ordered pairs at `0`, `160` at `1`, zero at `-1` or `-2`) and `q8 (a + b) ∈ {4, 6}` (never a root),
   and `a + a` has `q8 = 8`, paired with `PauliAndOscillator` CAR `modeDag32 v ^ 2 = 0` and honest `CRY-240`
   frame-cost caveat `nrm (mk (2 • a) 1 3) = 2`.
5. **`CRY-229` (Non-SM Gauge/Higgs-Triplet Hiddenness Only):** `Z_5` `(1, 24)` `su5Hid20` SM-neutrality,
   `E_{10}` `alpha_9` height-1 dark stability, `Z_6 x Z_7` KK lifting of `d5Leptoquark12` / `d5Slab5_20` /
   `a3Roots12` / `coltrip36`, and `DW45` `V_YM = 0` lifting (`copy4` dynamical fourth-generation heaviness
   remains honestly open, tracked in `CRY-229` / `CRY-358`).
6. **`CRY-237` (Charge `2` & `uud`/`udd` Composites):** `uudVec` (`Q = 1, q8 = 8, col = 0`), `uddVec`
   (`Q = 0, q8 = 8, col = 0`, `uudVec - uddVec = W^+`), `q2CompositeVec` (`Q = 2, q8 = 4`, `7` orthogonal
   unordered root splits `q2Pairs7`, `mk q2CompositeVec 1 1` root), wired to `StrongForce.psiBaryon`.
7. **`CRY-273` (Mirror About the Stack):** Universal `det(cartanCN (10 + m)) = 9 - (10 + m)`,
   `MirrorLadder.s11_preserves_nrm` preserving the split `nrmExt` (`E_{10+m} = E_{10} + A_m`),
   `Storey 1..8` determinants `(2, 4, 6, 5, 4, 3, 2, 1)` matching `-(cartanCN (18 - n)).det` for `n = 3..8`
   and failing at `n = 1, 2`, `Roof.gram_det` `A_{8-n}` chain, and `BottPeriodicityAndL2` period-8 Bott
   periodicity extending indefinitely through `E_{38}` (superseding the `E_{18}` stopping conjecture). -/
theorem NonGreenLeadClosures_E1DualSU2_Mirror16_TiltedLine_PauliHunch_And_HiddenMirror :
    ((Physics.E8.Ground.Storey 1 = {Physics.Counts.Chi.chiRoot, -Physics.Counts.Chi.chiRoot} ∧
        Physics.Counts.Chi.chiAsColour = Physics.E8.Ground.Storey 1 ∧
        Physics.Counts.Chi.chiAsSpin = Physics.E8.Ground.Storey 1 ∧
        (∀ v : Fin 8 → ℤ, Physics.E8.Storeys.IsRoot Physics.E8.Storeys.E8 v ↔
          ∃ l : List (Fin 8), Physics.Counts.Chi.act l Physics.Counts.Chi.chiRoot = v) ∧
        Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0)
          (Reached.QuaternionicE1GravityAndHorizonWalk.secondFourSimple 0) = 1 ∧
        (Physics.Billiard.PocketLadder.cartanCN 12).submatrix
          Physics.Particles.E10126AndE11E12GravityLine.idxE12_E8
          Physics.Particles.E10126AndE11E12GravityLine.idxE12_A3 = 0 ∧
        (∀ (d : Fin 8 → ℝ),
          (d ∈ Physics.E8.TwoNodeStorey.LSpan Physics.E8.Roof.Leftover ∨
           d ∈ Physics.E8.TwoNodeStorey.LSpan Physics.E8.Roof.LeftoverCeil) →
          (∀ r ∈ Physics.E8.TwoNodeStorey.Sixteen,
            Physics.E8.TwoNodeStorey.pairR d r = 1 ∨ Physics.E8.TwoNodeStorey.pairR d r = -1) →
          ¬ ∃ r ∈ Physics.E8.TwoNodeStorey.Sixteen, ∃ r' ∈ Physics.E8.TwoNodeStorey.Sixteen,
            Physics.E8.TwoNodeStorey.pairR d r = 1 ∧ Physics.E8.TwoNodeStorey.pairR d r' = -1)) ∧
      ((Physics.Stack.Turn.Mt ^ 15 = -1 ∧
          Physics.Stack.Turn.Mt ^ 15 *ᵥ Physics.Tick.DayIsHub.hVec = -Physics.Tick.DayIsHub.hVec) ∧
        Physics.Particles.EdgeAxes.copy1.length = 16 ∧ negCopy1.length = 16 ∧
        (∀ r ∈ Physics.Particles.EdgeAxes.copy1, r ∈ e8Roots ∧ r ∉ negCopy1 ∧ (-r) ∈ negCopy1 ∧
          r 6 = 0 ∧ r 7 = 0) ∧
        (∀ r ∈ negCopy1, r ∈ e8Roots ∧ r ∉ Physics.Particles.EdgeAxes.copy1 ∧
          (-r) ∈ Physics.Particles.EdgeAxes.copy1 ∧ r 6 = 0 ∧ r 7 = 0) ∧
        (∀ v : Fin 8 → ℤ,
          Physics.Particles.HandAndMirror.P4 (-v) = Physics.Particles.HandAndMirror.P4 v ∧
          Physics.Particles.HandAndMirror.P5 (-v) = -Physics.Particles.HandAndMirror.P5 v ∧
          qEM (-v) = -qEM v ∧ qT3L (-v) = -qT3L v ∧ qY (-v) = -qY v ∧
          qBL (-v) = -qBL v ∧
          Physics.Particles.EdgeAxes.c1 (-v) = -Physics.Particles.EdgeAxes.c1 v ∧
          Physics.Particles.EdgeAxes.c2 (-v) = -Physics.Particles.EdgeAxes.c2 v) ∧
        (∀ (k : ℕ) (v : Fin 9 → ℤ),
          Physics.Stack.HalfSteps.S (Physics.Stack.HalfSteps.alt k v) =
            Physics.Stack.HalfSteps.S v + 2 * (k : ℤ) * Physics.Stack.HalfSteps.fday v) ∧
        (∀ f : (Fin 8 → ℤ) → ℚ,
          (∀ v : Fin 8 → ℤ, f (-v) = -f v) →
          ((e8Roots.map f).sum = 0)) ∧
        (((List.finRange 7).map fun k2 =>
          (Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.z6x7Sector 1 (k2.val : ℤ)).length).sum = 48)) ∧
      ((negVec = Physics.Stack.PlaceIsARoot.mk 0 1 1 ∧ nrm negVec = -2) ∧
        (∀ r : Fin 8 → ℤ, q8 r = 2 →
          Physics.Billiard.Ten.nrm (Physics.Stack.PlaceIsARoot.mk r 0 0) = 2 ∧
          Physics.Billiard.Ten.form negVec (Physics.Stack.PlaceIsARoot.mk r 0 0) = 0 ∧
          Physics.Billiard.Ten.nrm (negVec + Physics.Stack.PlaceIsARoot.mk r 0 0) = 0 ∧
          Physics.Billiard.Ten.nrm (negVec - Physics.Stack.PlaceIsARoot.mk r 0 0) = 0 ∧
          (∀ p q : ℤ,
            tiltLine r p q = Physics.Stack.PlaceIsARoot.mk ((p - q) • r) (p + q) (p + q) ∧
            Physics.Billiard.Ten.nrm (tiltLine r p q) = -8 * p * q)) ∧
        (∀ p q : ℤ, (p : ℚ) + q ≠ 0 →
          1 - tiltBeta p q ^ 2 = 4 * ((p : ℚ) * q) / ((p : ℚ) + q) ^ 2 ∧
          (1 - tiltBeta p q ^ 2) / 4 = ((p : ℚ) * q) / ((p : ℚ) + q) ^ 2) ∧
        (tiltBeta 2 1 = 1 / 3 ∧ (1 - tiltBeta 2 1 ^ 2) / 4 = 2 / 9) ∧
        (∀ x α : Fin 8 → ℤ, ∀ m : ℤ,
          Physics.E8.Storeys.IsRoot Physics.Billiard.Ten.C10 (Physics.Stack.PlaceIsARoot.place x) ∧
          (Physics.Billiard.Ten.form (Physics.Stack.PlaceIsARoot.place x)
              (Physics.Stack.PlaceIsARoot.ext9 (Physics.Stack.Nine.ofPair α m)) = 0 ↔
            Physics.Stack.PlaceIsARoot.ext9 (Physics.Stack.Nine.ofPair α m) =
              Physics.Stack.PlaceIsARoot.ext9 (Physics.Stack.MovedFrame.moved x α))) ∧
        Physics.Stack.Turn.Mt ^ 20 *ᵥ Physics.Tick.DayIsHub.hVec = Physics.Stack.Turn.beta ∧
        (e8Roots.filter fun r => decide (Physics.Billiard.WebMotion.pair8 r Physics.Tick.DayIsHub.hVec = 0)).length = 28 ∧
        (e8Roots.filter fun r => decide (Physics.Billiard.WebMotion.pair8 r Physics.Stack.Turn.beta = 0)).length = 28 ∧
        (e8Roots.filter fun r => decide (Physics.Billiard.WebMotion.pair8 r Physics.Tick.DayClosedForm.Tvec = 0)).length = 28) ∧
      ((∀ a ∈ Physics.Particles.EdgeAxes.copy1, ∀ b ∈ Physics.Particles.EdgeAxes.copy1, a ≠ b →
          (Physics.Billiard.WebMotion.pair8 a b = 0 ∨ Physics.Billiard.WebMotion.pair8 a b = 1) ∧
          (q8 (a + b) = 4 ∨ q8 (a + b) = 6) ∧
          (a + b) ∉ e8Roots ∧ a + b ≠ 0) ∧
        (∀ a ∈ Physics.Particles.EdgeAxes.copy1,
          q8 (a + a) = 8 ∧ q8 ((2 : ℤ) • a) = 8 ∧ ((2 : ℤ) • a) ∉ e8Roots ∧
          nrm (Physics.Stack.PlaceIsARoot.mk ((2 : ℤ) • a) 1 3) = 2) ∧
        (((Physics.Particles.EdgeAxes.copy1.map fun a =>
            (Physics.Particles.EdgeAxes.copy1.filter fun b =>
              decide (a ≠ b ∧ Physics.Billiard.WebMotion.pair8 a b = 0)).length).sum = 80) ∧
          ((Physics.Particles.EdgeAxes.copy1.map fun a =>
            (Physics.Particles.EdgeAxes.copy1.filter fun b =>
              decide (a ≠ b ∧ Physics.Billiard.WebMotion.pair8 a b = 1)).length).sum = 160)) ∧
        (∀ v : Fin 5 → ℂ,
          Physics.SpaceTime.PauliAndOscillator.modeDag32 v *
            Physics.SpaceTime.PauliAndOscillator.modeDag32 v = 0)) ∧
      -- CRY-229: non-SM gauge and Higgs-triplet hiddenness only (`copy4` dynamical heaviness remains open in `CRY-229` / `CRY-358`).
      ((∀ r ∈ e8Roots,
          Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.isSMNeutral r = true ↔
            r ∈ Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.su5Hid20) ∧
        Physics.E8.Storeys.IsRoot (Physics.Particles.E10126AndE11E12GravityLine.cartanE 10)
          Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.alpha9_10 ∧
        (∀ r ∈ Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.d5Leptoquark12,
          r ∉ Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.z6x7Sector 0 0) ∧
        (∀ r ∈ Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.d5Slab5_20,
          r ∉ Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.z6x7Sector 0 0) ∧
        (∀ r ∈ Physics.Particles.E10126AndE11E12GravityLine.a3Roots12,
          r ∉ Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.z6x7Sector 0 0) ∧
        (∀ r ∈ Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP.coltrip36,
          ¬ Reached.HiggsAndPhoton.E8Eq
              (Reached.HiggsAndPhoton.e8Bracket
                Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo.Phi_Dflat
                (Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo.E_root r))
              Reached.HiggsAndPhoton.e8Zero)) ∧
      (((Physics.Particles.EdgeAxes.c1 uudVec = 0 ∧ Physics.Particles.EdgeAxes.c2 uudVec = 0 ∧
          qEM uudVec = 1 ∧ q8 uudVec = 8 ∧ uudVec ∉ e8Roots) ∧
        (Physics.Particles.EdgeAxes.c1 uddVec = 0 ∧ Physics.Particles.EdgeAxes.c2 uddVec = 0 ∧
          qEM uddVec = 0 ∧ q8 uddVec = 8 ∧ uddVec ∉ e8Roots) ∧
        uudVec - uddVec = Physics.E8.Roof.node 1 ∧
        (Physics.Particles.EdgeAxes.c1 q2CompositeVec = 0 ∧ Physics.Particles.EdgeAxes.c2 q2CompositeVec = 0 ∧
          qEM q2CompositeVec = 2 ∧ q8 q2CompositeVec = 4 ∧ q2CompositeVec ∉ e8Roots ∧
          nrm (Physics.Stack.PlaceIsARoot.mk q2CompositeVec 1 1) = 2) ∧
        (q2Pairs7.length = 7 ∧ q2Pairs7.Nodup ∧
          (∀ p ∈ q2Pairs7, p.1 ∈ e8Roots ∧ p.2 ∈ e8Roots ∧
            p.1 + p.2 = q2CompositeVec ∧ Physics.Billiard.WebMotion.pair8 p.1 p.2 = 0) ∧
          (∀ a ∈ e8Roots, (q2CompositeVec - a) ∈ e8Roots ↔ ∃ p ∈ q2Pairs7, a = p.1 ∨ a = p.2)) ∧
        (∀ a ∈ e8Roots, ∀ b ∈ e8Roots, a + b = q2CompositeVec →
          Physics.Billiard.WebMotion.pair8 a b = 0) ∧
        Reached.StrongForce.C2_3x3x3 Reached.StrongForce.psiBaryon = 0)) ∧
      ((∀ m : ℕ, (Physics.Billiard.PocketLadder.cartanCN (10 + m)).det = 9 - ((10 + m : ℕ) : ℤ)) ∧
        (∀ (m : ℕ) (y : Fin 10 → ℤ) (k : Fin (m + 1) → ℤ),
          Physics.Billiard.MirrorLadder.nrmExt (m + 1)
            (Physics.Billiard.MirrorLadder.s11Y y k) (Physics.Billiard.MirrorLadder.s11K y k) =
            Physics.Billiard.MirrorLadder.nrmExt (m + 1) y k) ∧
        ((storeySubMat 1 (by decide)).det = 2 ∧ (storeySubMat 2 (by decide)).det = 4 ∧
         ∀ n : ℕ, ∀ hn : n ≤ 8, 3 ≤ n →
          (storeySubMat n hn).det = 9 - (n : ℤ) ∧
          (storeySubMat n hn).det + (Physics.Billiard.PocketLadder.cartanCN (18 - n)).det = 0) ∧
        (CartanMatrix.A 5).det = 6 ∧ (CartanMatrix.A 4).det = 5 ∧ (CartanMatrix.A 3).det = 4 ∧
          (CartanMatrix.A 2).det = 3 ∧ (CartanMatrix.A 1).det = 2 ∧
        (∀ k : ℕ, ∀ hk : 4 ≤ k,
          Physics.Billiard.BottPeriodicityAndL2.arfEN k hk = (((k - 4) / 2 : ℕ) : ZMod 2)))) := by
  rcases Reached.QuaternionicE1GravityAndHorizonWalk.QuaternionicE1_PGHorizon_DoubleCopy_And_UnitaryHawking.{0} with
    ⟨_, ⟨_, _, _, _, _, _, _, hClash, _⟩, _, _⟩
  rcases Physics.SpaceTime.PauliAndOscillator.CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor with
    ⟨_, ⟨_, hPauli, _⟩, _⟩
  rcases Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.KKProtonStability_Spin8Periodicity_Alpha9DarkSector_And_DiscreteBianchi with
    ⟨_, _, ⟨hAlpha9, _, _, _, hSMneut, _⟩, _⟩
  rcases Reached.Z5AnarchyDW45EscapeAndBlochHorizonNoGo.Z5Anarchy_DW45Escape_And_BlochHorizonNoGo_master with
    ⟨_, ⟨_, _, _, _, hColtripDW, _⟩, _⟩
  rcases Reached.StrongForce.StrongForce_SU3C_ColorSinglets_AsymptoticFreedom_And_WilsonAreaLaw with
    ⟨_, _, _, ⟨_, hBaryon, _⟩, _⟩
  rcases Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve.Z6xZ7_nondegenerate_dt_winner_and_kk_proton_stability with
    ⟨_, ⟨_, _, hLq, hS5, hA3, h48, _⟩, _, _⟩
  have hChiral : ∀ f : (Fin 8 → ℤ) → ℚ, (∀ v : Fin 8 → ℤ, f (-v) = -f v) → (e8Roots.map f).sum = 0 := by
    intro f hf
    have hperm : (e8Roots.map Neg.neg).Perm e8Roots := by
      refine (List.perm_ext_iff_of_nodup ?_ mem_neg_e8Roots_chk.2).2 fun x => ?_
      · exact List.Nodup.map neg_injective mem_neg_e8Roots_chk.2
      · constructor
        · intro hx
          rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
          exact mem_neg_e8Roots_chk.1 r hr
        · intro hx
          exact List.mem_map.mpr ⟨-x, mem_neg_e8Roots_chk.1 x hx, neg_neg x⟩
    have hsum_neg : (e8Roots.map f).sum = ((e8Roots.map Neg.neg).map f).sum :=
      (hperm.symm.map f).sum_eq
    have hsum_map : ((e8Roots.map Neg.neg).map f).sum = -(e8Roots.map f).sum := by
      rw [List.map_map]
      induction e8Roots with
      | nil => simp
      | cons r rs ih => simp only [List.map_cons, Function.comp_apply, hf r, List.sum_cons, ih]; ring
    linarith
  refine ⟨⟨Physics.Counts.Chi.storey_one, rfl, rfl, fun v => @Physics.Counts.Chi.one_orbit v,
      hClash, by decide, fun d hd h16 => Physics.E8.TwoNodeStorey.no_split d hd h16⟩,
    ⟨⟨Physics.Stack.Turn.Mt_pow.2.2.2.2.2.1, Physics.Tick.DayIsHubSixthOn.Mt15_h⟩,
      cry015_mirror_chk.1, cry015_mirror_chk.2.1,
      cry015_mirror_chk.2.2.1, cry015_mirror_chk.2.2.2.1, fun v => ?_,
      Physics.Stack.HalfSteps.alt_S, hChiral, h48⟩,
    ⟨⟨cry235_focus_chk.1, Physics.Billiard.Ten.nrm_negVec.2⟩,
      fun r hr => cry235_tilt_algebra r hr,
      fun p q hpq => ?_, ?_,
      fun x α m => ⟨Physics.Stack.PlaceIsARoot.place_isRoot x,
        Physics.Stack.PlaceIsARoot.place_perp_moved x α m⟩,
      Physics.Tick.DayIsHubSixthOn.Mt20_h,
      cry235_focus_chk.2.2.1, cry235_focus_chk.2.2.2.1, cry235_focus_chk.2.2.2.2⟩,
    ⟨fun a ha b hb hab => ?_, fun a ha => ?_,
      ⟨cry238_pauli_chk.2.2.1, cry238_pauli_chk.2.2.2⟩, fun v => hPauli v⟩,
    ⟨hSMneut, hAlpha9, hLq, hS5, hA3, hColtripDW⟩,
    ⟨⟨cry237_composites_chk.1.1, cry237_composites_chk.1.2.1, ?_, cry237_composites_chk.1.2.2.2,
        not_mem_e8Roots_of_q8_ne_two (by rw [cry237_composites_chk.1.2.2.2]; decide)⟩,
      ⟨cry237_composites_chk.2.1.1, cry237_composites_chk.2.1.2.1, ?_, cry237_composites_chk.2.1.2.2.2,
        not_mem_e8Roots_of_q8_ne_two (by rw [cry237_composites_chk.2.1.2.2.2]; decide)⟩,
      cry237_composites_chk.2.2.1,
      ⟨cry237_composites_chk.2.2.2.2.1.1, cry237_composites_chk.2.2.2.2.1.2.1, ?_,
        cry237_composites_chk.2.2.2.2.1.2.2.2.1,
        not_mem_e8Roots_of_q8_ne_two (by rw [cry237_composites_chk.2.2.2.2.1.2.2.2.1]; decide),
        cry237_composites_chk.2.2.2.2.1.2.2.2.2⟩,
      cry237_composites_chk.2.2.2.2.2, fun a ha b hb hab => pair8_zero_of_sum_q2 ha hb hab, hBaryon⟩,
    ⟨fun m => ?_, fun m y k => Physics.Billiard.MirrorLadder.s11_preserves_nrm y k,
      ⟨?_, ?_, fun n hn h3 => ?_⟩,
      Physics.E8.Roof.gram_det.1, Physics.E8.Roof.gram_det.2.1,
      Physics.E8.Roof.gram_det.2.2.1, Physics.E8.Roof.gram_det.2.2.2.1,
      Physics.E8.Roof.gram_det.2.2.2.2,
      fun k hk => (Physics.Billiard.BottPeriodicityAndL2.even_EN_symplectic_basis_and_Bott_period_8 k hk).2.1⟩⟩
  · have hP45 := Physics.Particles.HandAndMirror.product_neg v
    have hm := cry015_mirror_chk.2.2.2.2 v
    have hneg_pairQ : ∀ (h : Fin 8 → ℚ), pairQ h (intToRat8 (-v)) = -pairQ h (intToRat8 v) := by
      intro h
      have hneg_vec : intToRat8 (-v) = -intToRat8 v := by
        ext i; simp [intToRat8]
      unfold pairQ
      rw [hneg_vec, Matrix.mulVec_neg, dotProduct_neg]
    have hqT : qT3L (-v) = -qT3L v := hneg_pairQ hT3L
    have hqY : qY (-v) = -qY v := hneg_pairQ hY
    have hqE : qEM (-v) = -qEM v := by
      unfold qEM; rw [hqT, hqY]; ring
    have hqB : qBL (-v) = -qBL v := by
      change 2 * pairQ hBL2 (intToRat8 (-v)) = -(2 * pairQ hBL2 (intToRat8 v))
      rw [hneg_pairQ hBL2]; ring
    exact ⟨hP45.1, hP45.2, hqE, hqT, hqY, hqB, hm.2.2.1, hm.2.2.2.1⟩
  · unfold tiltBeta
    constructor <;> (field_simp [hpq]; ring)
  · constructor <;> (unfold tiltBeta; norm_num)
  · have h := cry238_pauli_chk.1 a ha b hb hab
    refine ⟨h.1, h.2.1, not_mem_e8Roots_of_q8_ne_two ?_, h.2.2⟩
    rcases h.2.1 with h4 | h6 <;> omega
  · have h := cry238_pauli_chk.2.1 a ha
    exact ⟨h.1, h.2.1, not_mem_e8Roots_of_q8_ne_two (by rw [h.2.1]; decide), h.2.2⟩
  · rw [(qEM_eq_pairQ_hQ uudVec).2, cry237_composites_chk.1.2.2.1]; norm_num
  · rw [(qEM_eq_pairQ_hQ uddVec).2, cry237_composites_chk.2.1.2.2.1]; norm_num
  · rw [(qEM_eq_pairQ_hQ q2CompositeVec).2, cry237_composites_chk.2.2.2.2.1.2.2.1]; norm_num
  · rw [Physics.Stack.RecurrenceAndLadder.cartanCN_det_eq_neg_succ m]
    push_cast; ring
  · exact storeySubMat_det 1 (by decide)
  · exact storeySubMat_det 2 (by decide)
  · have hs : (storeySubMat n hn).det = 9 - (n : ℤ) := by
      rw [storeySubMat_det n hn]
      interval_cases n <;> decide
    have hc : (Physics.Billiard.PocketLadder.cartanCN (18 - n)).det = -((9 - (n : ℤ))) := by
      have hm : 18 - n = 10 + (8 - n) := by omega
      rw [hm, Physics.Stack.RecurrenceAndLadder.cartanCN_det_eq_neg_succ (8 - n)]
      omega
    exact ⟨hs, by linarith⟩

/-! ## §4 Combined Master Theorem & `#print axioms` Verification -/

/-- **Combined Clean-Crystal Master Theorem (`PutInReductions_And_NonGreenLeads_master`, `shape, not a result`):**
Bundles all three pillars (`PutInReduction_QEMUniqueness_And_WE8KillingFormUniqueness`,
`PutInReduction_ComplexTimeWick_And_RootSummedBetas`, and
`NonGreenLeadClosures_E1DualSU2_Mirror16_TiltedLine_PauliHunch_And_HiddenMirror`) into one unified
clean-crystal verification covering `CRY-028`, `CRY-206`, `CRY-418`, `CRY-437`, and all `7`
non-green open leads `CRY-005`, `CRY-015`, `CRY-235`, `CRY-238`, `CRY-229`, `CRY-237`, `CRY-273`. -/
theorem PutInReductions_And_NonGreenLeads_master :
    (∀ h : Fin 8 → ℚ,
      pairQ h (intToRat8 (Physics.E8.Roof.node 0)) = 0 →
      pairQ h (intToRat8 (Physics.E8.Roof.node 2)) = 0 →
      pairQ h (intToRat8 nuL_copy1) = 0 →
      (∀ i : Fin 4, pairQ h (intToRat8 (nuRc_copy i)) = 0) →
      h = (-3 * h 0) • hQ) ∧
    (∀ B : Matrix (Fin 8) (Fin 8) ℚ,
      (Bᵀ = B ∧ ∀ m : Fin 8, (reflMat8OrthK ℚ m)ᵀ * B * reflMat8OrthK ℚ m = B) ↔
        ∃ c : ℚ, B = c • (1 : Matrix (Fin 8) (Fin 8) ℚ)) ∧
    ((∀ (M : Matrix (Fin 8) (Fin 8) ℚ) (c : ℚ),
      c ≠ 0 → Mᵀ = M → (∀ m : Fin 8, (reflMat8K ℚ m)ᵀ * M * reflMat8K ℚ m = M) → M 0 0 / 2 = c →
      (hY ⬝ᵥ (M *ᵥ hY)) / (hT3L ⬝ᵥ (M *ᵥ hT3L)) = (5 / 3 : ℚ) ∧
      (hT3L ⬝ᵥ (M *ᵥ hT3L)) / (hQ ⬝ᵥ (M *ᵥ hQ)) = (3 / 8 : ℚ)) ∧
     (∀ dtau dx dy dz : ℝ,
      Reached.QuaternionicE1GravityAndHorizonWalk.D_L_mat dtau dx dy dz *
        Reached.QuaternionicE1GravityAndHorizonWalk.D_R_mat dtau dx dy dz =
        ((-(dtau ^ 2) + dx ^ 2 + dy ^ 2 + dz ^ 2 : ℝ) : ℂ) • 1) ∧
     b1FromRoots copyList3 (Physics.Particles.WeinbergAngle.higgsDoubletRoots 1) = 41 / 10 ∧
     b2FromRoots copyList3 (Physics.Particles.WeinbergAngle.higgsDoubletRoots 1) = -19 / 6 ∧
     b3FromRoots copyList3 (Physics.Particles.WeinbergAngle.higgsDoubletRoots 1) = -7) ∧
    ((Physics.Billiard.PocketLadder.cartanCN 12).submatrix
        Physics.Particles.E10126AndE11E12GravityLine.idxE12_E8
        Physics.Particles.E10126AndE11E12GravityLine.idxE12_A3 = 0 ∧
     Physics.Stack.Turn.Mt ^ 15 = -1 ∧
     (tiltBeta 2 1 = 1 / 3 ∧ (1 - tiltBeta 2 1 ^ 2) / 4 = 2 / 9) ∧
     (∀ a ∈ Physics.Particles.EdgeAxes.copy1, q8 (a + a) = 8 ∧ ((2 : ℤ) • a) ∉ e8Roots) ∧
     (∀ r ∈ e8Roots,
       Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.isSMNeutral r = true ↔
         r ∈ Physics.Particles.KKProtonStabilitySpin8PeriodicityAndBianchi.su5Hid20) ∧
     (qEM uudVec = 1 ∧ qEM uddVec = 0 ∧ qEM q2CompositeVec = 2 ∧
       uudVec - uddVec = Physics.E8.Roof.node 1) ∧
     (∀ m : ℕ, (Physics.Billiard.PocketLadder.cartanCN (10 + m)).det = 9 - ((10 + m : ℕ) : ℤ)) ∧
     (∀ n : ℕ, ∀ hn : n ≤ 8, 3 ≤ n →
       (storeySubMat n hn).det + (Physics.Billiard.PocketLadder.cartanCN (18 - n)).det = 0)) := by
  obtain ⟨⟨_, _, h8D, _, _⟩, ⟨_, _, _, hOrthQ, _, hKratios, _⟩⟩ :=
    PutInReduction_QEMUniqueness_And_WE8KillingFormUniqueness
  obtain ⟨⟨hFlip, _, _, _⟩, ⟨hBetas, _, _⟩⟩ :=
    PutInReduction_ComplexTimeWick_And_RootSummedBetas
  obtain ⟨h005, h015, h235, h238, h229, h237, h273⟩ :=
    NonGreenLeadClosures_E1DualSU2_Mirror16_TiltedLine_PauliHunch_And_HiddenMirror
  refine ⟨fun h hc0 hc2 hnuL h4n => (h8D h hc0 hc2 hnuL h4n).1,
    hOrthQ,
    ⟨fun M c hc hsymm hinv hcM =>
      ⟨(hKratios M c hc hsymm hinv hcM).2.2.2.2.1, (hKratios M c hc hsymm hinv hcM).2.2.2.2.2⟩,
     fun dtau dx dy dz => (hFlip 0 dtau dx dy dz).2,
     hBetas.2.2.2.2.2.2.1, hBetas.2.2.2.2.2.2.2.1, hBetas.2.2.2.2.2.2.2.2.1⟩,
    ⟨h005.2.2.2.2.2.1, h015.1.1, h235.2.2.2.1,
     fun a ha => ⟨(h238.2.1 a ha).1, (h238.2.1 a ha).2.2.1⟩,
     h229.1,
     ⟨h237.1.2.2.1, h237.2.1.2.2.1, h237.2.2.2.1.2.2.1, h237.2.2.1⟩,
     h273.1,
     fun n hn h3 => (h273.2.2.1.2.2 n hn h3).2⟩⟩

#print axioms PutInReduction_QEMUniqueness_And_WE8KillingFormUniqueness
#print axioms PutInReduction_ComplexTimeWick_And_RootSummedBetas
#print axioms NonGreenLeadClosures_E1DualSU2_Mirror16_TiltedLine_PauliHunch_And_HiddenMirror
#print axioms PutInReductions_And_NonGreenLeads_master

end Reached.PutInReductionsAndNonGreenLeadClosures
